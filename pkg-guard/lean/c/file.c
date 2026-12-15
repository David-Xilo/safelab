/* File durability, locking, and sorted TSV lookup primitives for pkg-guard:
   - atomic durable write (mode 0600, fsync file, rename, fsync parent dir)
   - durable append (O_NOFOLLOW, mode 0600, write == 0 guard, fsync)
   - 0600 flock lock handle (LOCK_SH / LOCK_EX, O_NOFOLLOW)
   - binary search lookup on sorted index.tsv / advisories.tsv without reading the whole file
   - bounded reads of a regular file, by path or from one open file */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <lean/lean.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>
#include "common.h"

static lean_obj_res io_err_msg(const char *msg) {
    size_t len = strlen(msg);
    if (!is_valid_utf8((const uint8_t *)msg, len)) msg = "file error";
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static lean_obj_res io_err_path(const char *target, int err) {
    char message[512];
    const char *e = strerror(err);
    int n = snprintf(message, sizeof message, "%s: %s", target, e);
    if (n < 0 || (size_t)n >= sizeof message ||
        !is_valid_utf8((const uint8_t *)message, (size_t)n)) {
        return io_err_msg(e);
    }
    return lean_io_result_mk_error(
        lean_mk_io_user_error(lean_mk_string_from_bytes(message, (size_t)n)));
}

static int write_all(int fd, const uint8_t *p, size_t left) {
    while (left > 0) {
        ssize_t n = write(fd, p, left);
        if (n < 0) {
            if (errno == EINTR) continue;
            return errno;
        }
        if (n == 0) return EIO;
        p += n;
        left -= (size_t)n;
    }
    return 0;
}

static int fsync_parent_dir(const char *target) {
    const char *slash = strrchr(target, '/');
    char *dir = NULL;
    const char *dpath = ".";
    if (slash != NULL) {
        if (slash == target) {
            dpath = "/";
        } else {
            size_t dlen = (size_t)(slash - target);
            dir = malloc(dlen + 1);
            if (dir == NULL) return ENOMEM;
            memcpy(dir, target, dlen);
            dir[dlen] = '\0';
            dpath = dir;
        }
    }
    int dfd = open(dpath, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    free(dir);
    if (dfd < 0) return errno;
    int failed = 0;
    if (fsync(dfd) != 0 && errno != EINVAL && errno != EROFS) failed = errno;
    close(dfd);
    return failed;
}

LEAN_EXPORT lean_obj_res pkg_guard_write_atomic(b_lean_obj_arg path, b_lean_obj_arg data) {
    if (has_nul(path)) return io_err_msg("path holds a NUL byte");
    const char *target = lean_string_cstr(path);
    size_t len = strlen(target);
    char *tmp = malloc(len + 8);
    if (tmp == NULL) return io_err_msg("out of memory");
    memcpy(tmp, target, len);
    memcpy(tmp + len, "-XXXXXX", 8);
    int failed = 0;
    int renamed = 0;
    int fd = mkostemp(tmp, O_CLOEXEC);
    if (fd < 0) {
        failed = errno;
    } else {
        failed = write_all(fd, lean_sarray_cptr(data), lean_sarray_size(data));
        if (failed == 0 && fsync(fd) != 0) failed = errno;
        if (close(fd) != 0 && failed == 0) failed = errno;
        if (failed == 0) {
            if (rename(tmp, target) != 0) failed = errno;
            else renamed = 1;
        }
        if (!renamed) unlink(tmp);
    }
    free(tmp);
    if (failed == 0 && renamed) failed = fsync_parent_dir(target);
    if (failed == 0) return lean_io_result_mk_ok(lean_box(0));
    return io_err_path(target, failed);
}

LEAN_EXPORT lean_obj_res pkg_guard_install_atomic(b_lean_obj_arg src_obj, b_lean_obj_arg dst_obj) {
    if (has_nul(src_obj) || has_nul(dst_obj)) return io_err_msg("path holds a NUL byte");
    const char *src = lean_string_cstr(src_obj);
    const char *dst = lean_string_cstr(dst_obj);
    int fd = open(src, O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) return io_err_path(src, errno);
    struct stat st;
    int failed = 0;
    if (fstat(fd, &st) != 0) failed = errno;
    else if (!S_ISREG(st.st_mode)) failed = EINVAL;
    else {
        if ((st.st_mode & 0777) != 0600 && fchmod(fd, 0600) != 0) failed = errno;
        if (failed == 0 && fsync(fd) != 0) failed = errno;
    }
    if (close(fd) != 0 && failed == 0) failed = errno;
    if (failed == 0 && rename(src, dst) != 0) failed = errno;
    if (failed == 0) failed = fsync_parent_dir(dst);
    if (failed == 0) return lean_io_result_mk_ok(lean_box(0));
    return io_err_path(dst, failed);
}

/* Lines appended durably: O_APPEND | O_NOFOLLOW, mode 0600 when created, one write loop, fsync. */
LEAN_EXPORT lean_obj_res pkg_guard_append_sync(b_lean_obj_arg path, b_lean_obj_arg data) {
    if (has_nul(path)) return io_err_msg("path holds a NUL byte");
    const char *target = lean_string_cstr(path);
    int failed = 0;
    int fd = open(target, O_WRONLY | O_CREAT | O_APPEND | O_CLOEXEC | O_NOFOLLOW, 0600);
    if (fd < 0) {
        failed = errno;
    } else {
        failed = write_all(fd, lean_sarray_cptr(data), lean_sarray_size(data));
        if (failed == 0 && fsync(fd) != 0) failed = errno;
        if (close(fd) != 0 && failed == 0) failed = errno;
    }
    if (failed == 0) return lean_io_result_mk_ok(lean_box(0));
    return io_err_path(target, failed);
}

/* Flock handle with 0600 creation and O_NOFOLLOW. */
struct lock_handle {
    int fd;
};

static lean_external_class *lock_class;
static pthread_once_t lock_class_once = PTHREAD_ONCE_INIT;

static void lock_finalize(void *ptr) {
    struct lock_handle *h = ptr;
    if (h != NULL) {
        if (h->fd >= 0) close(h->fd);
        free(h);
    }
}

static void lock_foreach(void *ptr, b_lean_obj_arg fn) { (void)ptr; (void)fn; }

static void lock_class_init(void) {
    lock_class = lean_register_external_class(lock_finalize, lock_foreach);
}

LEAN_EXPORT lean_obj_res pkg_guard_lock_open(b_lean_obj_arg path, uint8_t exclusive) {
    if (has_nul(path)) return io_err_msg("lock path holds a NUL byte");
    const char *p = lean_string_cstr(path);
    int fd = open(p, O_RDWR | O_CREAT | O_CLOEXEC | O_NOFOLLOW, 0600);
    if (fd < 0 && !exclusive && (errno == EROFS || errno == EACCES)) {
        fd = open(p, O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
    } else if (fd >= 0) {
        struct stat st;
        if (fstat(fd, &st) == 0 && (st.st_mode & 0777) != 0600) {
            (void)fchmod(fd, 0600);
        }
    }
    if (fd < 0) return io_err_path(p, errno);
    int op = exclusive ? LOCK_EX : LOCK_SH;
    while (flock(fd, op) != 0) {
        if (errno == EINTR) continue;
        int e = errno;
        close(fd);
        return io_err_path(p, e);
    }
    struct lock_handle *h = malloc(sizeof *h);
    if (h == NULL) {
        close(fd);
        return io_err_msg("out of memory");
    }
    h->fd = fd;
    pthread_once(&lock_class_once, lock_class_init);
    return lean_io_result_mk_ok(lean_alloc_external(lock_class, h));
}

LEAN_EXPORT lean_obj_res pkg_guard_lock_close(b_lean_obj_arg obj) {
    struct lock_handle *h = lean_get_external_data(obj);
    if (h != NULL && h->fd >= 0) {
        close(h->fd);
        h->fd = -1;
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* Binary search on a sorted UTF-8 TSV file where each line starts with `<key>\t...`.
   Returns every line whose key equals `key`, in file order. */
#define TSV_CHUNK 4096
#define TSV_MAX_LINE (64u * 1024u * 1024u)

static int pread_some(int fd, uint8_t *buf, size_t n, off_t off, size_t *got) {
    while (1) {
        ssize_t r = pread(fd, buf, n, off);
        if (r < 0) {
            if (errno == EINTR) continue;
            return errno;
        }
        *got = (size_t)r;
        return 0;
    }
}

/* Largest line start offset <= pos and >= lo. */
static int find_line_start(int fd, off_t lo, off_t pos, off_t *out) {
    if (pos <= lo) {
        *out = lo;
        return 0;
    }
    uint8_t buf[TSV_CHUNK];
    off_t cur = pos;
    while (cur > lo) {
        off_t start = (cur - lo > (off_t)TSV_CHUNK) ? (cur - (off_t)TSV_CHUNK) : lo;
        size_t want = (size_t)(cur - start);
        size_t got = 0;
        int err = pread_some(fd, buf, want, start, &got);
        if (err != 0) return err;
        if (got == 0) { *out = lo; return 0; }
        for (size_t i = got; i > 0; i--) {
            if (buf[i - 1] == '\n') {
                *out = start + (off_t)i;
                return 0;
            }
        }
        cur = start;
    }
    *out = lo;
    return 0;
}

/* Reads one full line starting at `off` (stripping trailing \r\n). Sets `*next_off`. */
static int read_line_at(int fd, off_t off, off_t size,
                        uint8_t **buf, size_t *cap, size_t *len, off_t *next_off) {
    size_t used = 0;
    off_t cur = off;
    uint8_t chunk[TSV_CHUNK];
    int found_nl = 0;
    while (cur < size && !found_nl) {
        size_t want = (size - cur > (off_t)TSV_CHUNK) ? TSV_CHUNK : (size_t)(size - cur);
        size_t got = 0;
        int err = pread_some(fd, chunk, want, cur, &got);
        if (err != 0) return err;
        if (got == 0) break;
        size_t take = got;
        for (size_t i = 0; i < got; i++) {
            if (chunk[i] == '\n') {
                take = i;
                found_nl = 1;
                break;
            }
        }
        if (used + take > TSV_MAX_LINE) return EFBIG;
        if (used + take > *cap) {
            size_t ncap = (*cap == 0) ? 1024 : *cap;
            while (ncap < used + take) ncap *= 2;
            uint8_t *nb = realloc(*buf, ncap);
            if (nb == NULL) return ENOMEM;
            *buf = nb;
            *cap = ncap;
        }
        if (take > 0) memcpy(*buf + used, chunk, take);
        used += take;
        cur += (off_t)(found_nl ? (take + 1) : got);
    }
    if (used > 0 && (*buf)[used - 1] == '\r') used--;
    *len = used;
    *next_off = cur;
    return 0;
}

static int compare_line_key(const uint8_t *line, size_t len, const uint8_t *key, size_t klen) {
    size_t lk = len;
    for (size_t i = 0; i < len; i++) {
        if (line[i] == '\t') { lk = i; break; }
    }
    size_t common = lk < klen ? lk : klen;
    int c = (common == 0) ? 0 : memcmp(line, key, common);
    if (c != 0) return c;
    if (lk < klen) return -1;
    if (lk > klen) return 1;
    return 0;
}

LEAN_EXPORT lean_obj_res pkg_guard_tsv_lookup(b_lean_obj_arg path, b_lean_obj_arg key_obj) {
    if (has_nul(path) || has_nul(key_obj)) return io_err_msg("tsv lookup: NUL byte in argument");
    const char *p = lean_string_cstr(path);
    const uint8_t *key = (const uint8_t *)lean_string_cstr(key_obj);
    size_t klen = strlen((const char *)key);
    int fd = open(p, O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) return io_err_path(p, errno);
    struct stat st;
    if (fstat(fd, &st) != 0) {
        int e = errno;
        close(fd);
        return io_err_path(p, e);
    }
    if (!S_ISREG(st.st_mode)) {
        close(fd);
        return io_err_path(p, EINVAL);
    }
    off_t size = st.st_size;
    lean_object *arr = lean_mk_empty_array();
    if (size <= 0) {
        close(fd);
        return lean_io_result_mk_ok(arr);
    }
    uint8_t *line = NULL;
    size_t cap = 0;
    size_t llen = 0;
    off_t lo = 0, hi = size;
    int err = 0;
    while (lo < hi) {
        off_t mid = lo + (hi - lo) / 2;
        off_t ls = lo;
        err = find_line_start(fd, lo, mid, &ls);
        if (err != 0) break;
        off_t next_off = ls;
        err = read_line_at(fd, ls, size, &line, &cap, &llen, &next_off);
        if (err != 0) break;
        int cmp = compare_line_key(line, llen, key, klen);
        if (cmp < 0) {
            if (next_off <= lo) { err = EIO; break; }
            lo = next_off;
        } else {
            hi = ls;
        }
    }
    off_t cur = lo;
    while (err == 0 && cur < size) {
        off_t next_off = cur;
        err = read_line_at(fd, cur, size, &line, &cap, &llen, &next_off);
        if (err != 0) break;
        int cmp = compare_line_key(line, llen, key, klen);
        if (cmp != 0) break;
        if (!is_valid_utf8(line, llen)) {
            err = EILSEQ;
            break;
        }
        lean_object *s = lean_mk_string_from_bytes((const char *)line, llen);
        arr = lean_array_push(arr, s);
        if (next_off <= cur) break;
        cur = next_off;
    }
    free(line);
    close(fd);
    if (err != 0) {
        lean_dec(arr);
        if (err == EILSEQ) return io_err_msg("index line is not valid UTF-8");
        return io_err_path(p, err);
    }
    return lean_io_result_mk_ok(arr);
}

/* Batched TSV lookup on one open regular file:
   - Small key sets on large files: sorted monotone binary search with a 32-page (128 KiB) block cache.
   - Large key sets (> 64) or small files (<= 256 KiB): 256 KiB streaming scan with C hash table. */
#define TSV_MANY_SCAN_KEYS 64u
#define TSV_MANY_SMALL_FILE (256 * 1024)
#define TSV_SCAN_CHUNK (256u * 1024u)
#define TSV_PCACHE_SLOTS 32u
#define TSV_PCACHE_SHIFT 12u
#define TSV_PCACHE_SIZE (1u << TSV_PCACHE_SHIFT)

typedef struct {
    const uint8_t *ptr;
    size_t len;
    uint64_t hash;
} tsv_key;

typedef struct {
    off_t page;
    size_t len;
    uint8_t valid;
    uint8_t data[TSV_PCACHE_SIZE];
} tsv_cache_slot;

typedef struct {
    tsv_cache_slot slots[TSV_PCACHE_SLOTS];
} tsv_page_cache;

/* Per-process 128-bit random key for SipHash-2-4 to prevent hash-flooding DoS. */
static uint64_t hash_key[2];
static pthread_once_t hash_key_once = PTHREAD_ONCE_INIT;

static void hash_key_init(void) {
    uint64_t k[2] = {0, 0};
    size_t got = 0;
    uint8_t *dst = (uint8_t *)k;
#ifdef SYS_getrandom
    while (got < sizeof k) {
        long r = syscall(SYS_getrandom, dst + got, sizeof k - got, 0);
        if (r < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (r == 0) break;
        got += (size_t)r;
    }
#endif
    if (got < sizeof k) {
        int fd = open("/dev/urandom", O_RDONLY | O_CLOEXEC);
        if (fd >= 0) {
            while (got < sizeof k) {
                ssize_t r = read(fd, dst + got, sizeof k - got);
                if (r < 0) {
                    if (errno == EINTR) continue;
                    break;
                }
                if (r == 0) break;
                got += (size_t)r;
            }
            close(fd);
        }
    }
    if (got < sizeof k) {
        struct timespec ts = {0, 0};
        (void)clock_gettime(CLOCK_MONOTONIC, &ts);
        k[0] ^= (uint64_t)ts.tv_sec * 0x9e3779b97f4a7c15ULL ^ (uint64_t)ts.tv_nsec;
        k[1] ^= ((uint64_t)(uintptr_t)&hash_key_init) ^ ((uint64_t)getpid() << 32);
    }
    hash_key[0] = k[0];
    hash_key[1] = k[1];
}

void pkg_guard_tsv_hash_seed(uint64_t *k0, uint64_t *k1) {
    pthread_once(&hash_key_once, hash_key_init);
    *k0 = hash_key[0];
    *k1 = hash_key[1];
}

static uint64_t rotl64(uint64_t x, int b) {
    return (x << b) | (x >> (64 - b));
}

static uint64_t load_le64(const uint8_t *p) {
    return ((uint64_t)p[0])       | ((uint64_t)p[1] << 8)  |
           ((uint64_t)p[2] << 16) | ((uint64_t)p[3] << 24) |
           ((uint64_t)p[4] << 32) | ((uint64_t)p[5] << 40) |
           ((uint64_t)p[6] << 48) | ((uint64_t)p[7] << 56);
}

#define TSV_SIPROUND()         \
    do {                       \
        v0 += v1;              \
        v1 = rotl64(v1, 13);   \
        v1 ^= v0;              \
        v0 = rotl64(v0, 32);   \
        v2 += v3;              \
        v3 = rotl64(v3, 16);   \
        v3 ^= v2;              \
        v0 += v3;              \
        v3 = rotl64(v3, 21);   \
        v3 ^= v0;              \
        v2 += v1;              \
        v1 = rotl64(v1, 17);   \
        v1 ^= v2;              \
        v2 = rotl64(v2, 32);   \
    } while (0)

uint64_t pkg_guard_tsv_siphash24(const uint8_t *p, size_t n, uint64_t k0, uint64_t k1) {
    uint64_t v0 = 0x736f6d6570736575ULL ^ k0;
    uint64_t v1 = 0x646f72616e646f6dULL ^ k1;
    uint64_t v2 = 0x6c7967656e657261ULL ^ k0;
    uint64_t v3 = 0x7465646279746573ULL ^ k1;
    size_t blocks = n & ~(size_t)7u;
    for (size_t off = 0; off < blocks; off += 8) {
        uint64_t m = load_le64(p + off);
        v3 ^= m;
        TSV_SIPROUND();
        TSV_SIPROUND();
        v0 ^= m;
    }
    uint64_t b = ((uint64_t)(n & 0xffu)) << 56;
    size_t tail = n & 7u;
    for (size_t i = 0; i < tail; i++) {
        b |= ((uint64_t)p[blocks + i]) << (8u * i);
    }
    v3 ^= b;
    TSV_SIPROUND();
    TSV_SIPROUND();
    v0 ^= b;
    v2 ^= 0xffULL;
    TSV_SIPROUND();
    TSV_SIPROUND();
    TSV_SIPROUND();
    TSV_SIPROUND();
    return v0 ^ v1 ^ v2 ^ v3;
}

#undef TSV_SIPROUND

static int tsv_key_cmp(const void *a, const void *b) {
    const tsv_key *ka = (const tsv_key *)a;
    const tsv_key *kb = (const tsv_key *)b;
    size_t common = ka->len < kb->len ? ka->len : kb->len;
    int c = (common == 0) ? 0 : memcmp(ka->ptr, kb->ptr, common);
    if (c != 0) return c;
    if (ka->len < kb->len) return -1;
    if (ka->len > kb->len) return 1;
    return 0;
}

static int cached_pread_some(int fd, tsv_page_cache *cache, uint8_t *buf, size_t n,
                             off_t off, size_t *got) {
    off_t page = off >> TSV_PCACHE_SHIFT;
    size_t page_off = (size_t)(off & (off_t)(TSV_PCACHE_SIZE - 1u));
    size_t idx = (size_t)((uint64_t)page * 11400714819323198485ULL >> 59) & (TSV_PCACHE_SLOTS - 1u);
    tsv_cache_slot *slot = &cache->slots[idx];
    if (!slot->valid || slot->page != page) {
        size_t read_n = 0;
        int err = pread_some(fd, slot->data, TSV_PCACHE_SIZE, page << TSV_PCACHE_SHIFT, &read_n);
        if (err != 0) return err;
        slot->page = page;
        slot->len = read_n;
        slot->valid = 1;
    }
    if (page_off >= slot->len) {
        *got = 0;
        return 0;
    }
    size_t avail = slot->len - page_off;
    size_t take = n < avail ? n : avail;
    memcpy(buf, slot->data + page_off, take);
    *got = take;
    return 0;
}

static int find_line_start_cached(int fd, tsv_page_cache *cache, off_t lo, off_t pos, off_t *out) {
    if (pos <= lo) {
        *out = lo;
        return 0;
    }
    uint8_t buf[TSV_PCACHE_SIZE];
    off_t cur = pos;
    while (cur > lo) {
        off_t page_base = (cur - 1) & ~(off_t)(TSV_PCACHE_SIZE - 1u);
        off_t start = page_base > lo ? page_base : lo;
        size_t want = (size_t)(cur - start);
        size_t got = 0;
        int err = cached_pread_some(fd, cache, buf, want, start, &got);
        if (err != 0) return err;
        if (got == 0) { *out = lo; return 0; }
        for (size_t i = got; i > 0; i--) {
            if (buf[i - 1] == '\n') {
                *out = start + (off_t)i;
                return 0;
            }
        }
        cur = start;
    }
    *out = lo;
    return 0;
}

static int read_line_cached(int fd, tsv_page_cache *cache, off_t off, off_t size,
                            uint8_t **buf, size_t *cap, size_t *len, off_t *next_off) {
    size_t used = 0;
    off_t cur = off;
    uint8_t chunk[TSV_PCACHE_SIZE];
    int found_nl = 0;
    while (cur < size && !found_nl) {
        size_t want = (size - cur > (off_t)TSV_PCACHE_SIZE) ? TSV_PCACHE_SIZE : (size_t)(size - cur);
        size_t got = 0;
        int err = cached_pread_some(fd, cache, chunk, want, cur, &got);
        if (err != 0) return err;
        if (got == 0) break;
        const uint8_t *nl = memchr(chunk, '\n', got);
        size_t take = nl ? (size_t)(nl - chunk) : got;
        if (nl) found_nl = 1;
        if (used + take > TSV_MAX_LINE) return EFBIG;
        if (used + take > *cap) {
            size_t ncap = (*cap == 0) ? 1024 : *cap;
            while (ncap < used + take) ncap *= 2;
            uint8_t *nb = realloc(*buf, ncap);
            if (nb == NULL) return ENOMEM;
            *buf = nb;
            *cap = ncap;
        }
        if (take > 0) memcpy(*buf + used, chunk, take);
        used += take;
        cur += (off_t)(found_nl ? (take + 1) : got);
    }
    if (used > 0 && (*buf)[used - 1] == '\r') used--;
    *len = used;
    *next_off = cur;
    return 0;
}

static int tsv_scan_many_fd(int fd, const tsv_key *keys, size_t nkeys,
                            uint64_t k0, uint64_t k1, lean_object **arr_out) {
    if (nkeys > SIZE_MAX / (4u * sizeof(size_t))) return ENOMEM;
    size_t cap = 16;
    while (cap < nkeys * 2u) cap *= 2u;
    size_t mask = cap - 1u;
    size_t *slots = malloc(cap * sizeof *slots);
    if (!slots) return ENOMEM;
    for (size_t i = 0; i < cap; i++) slots[i] = SIZE_MAX;
    for (size_t i = 0; i < nkeys; i++) {
        size_t pos = (size_t)keys[i].hash & mask;
        while (slots[pos] != SIZE_MAX) {
            const tsv_key *ex = &keys[slots[pos]];
            if (ex->hash == keys[i].hash && ex->len == keys[i].len &&
                (ex->len == 0 || memcmp(ex->ptr, keys[i].ptr, ex->len) == 0)) {
                break;
            }
            pos = (pos + 1u) & mask;
        }
        if (slots[pos] == SIZE_MAX) slots[pos] = i;
    }

    uint8_t *buf = malloc(TSV_SCAN_CHUNK);
    uint8_t *carry = NULL;
    size_t carry_len = 0, carry_cap = 0;
    if (!buf) {
        free(slots);
        return ENOMEM;
    }

    lean_object *arr = *arr_out;
    int err = 0;
    for (;;) {
        ssize_t r = read(fd, buf, TSV_SCAN_CHUNK);
        if (r < 0) {
            if (errno == EINTR) continue;
            err = errno;
            break;
        }
        size_t got = (size_t)r;
        size_t pos = 0;
        while (pos < got) {
            const uint8_t *nl = memchr(buf + pos, '\n', got - pos);
            size_t seg_len = nl ? (size_t)(nl - (buf + pos)) : (got - pos);
            if (carry_len > 0 || !nl) {
                if (carry_len + seg_len > TSV_MAX_LINE) { err = EFBIG; break; }
                if (carry_len + seg_len > carry_cap) {
                    size_t ncap = carry_cap == 0 ? 4096 : carry_cap;
                    while (ncap < carry_len + seg_len) ncap *= 2u;
                    uint8_t *nb = realloc(carry, ncap);
                    if (!nb) { err = ENOMEM; break; }
                    carry = nb;
                    carry_cap = ncap;
                }
                if (seg_len > 0) memcpy(carry + carry_len, buf + pos, seg_len);
                carry_len += seg_len;
                if (!nl) {
                    pos = got;
                    break;
                }
            }
            const uint8_t *line;
            size_t llen;
            if (carry_len > 0) {
                line = carry;
                llen = carry_len;
                carry_len = 0;
            } else {
                line = buf + pos;
                llen = seg_len;
            }
            pos += seg_len + 1u;
            if (llen > 0 && line[llen - 1] == '\r') llen--;
            const uint8_t *tab = memchr(line, '\t', llen);
            size_t klen = tab ? (size_t)(tab - line) : llen;
            uint64_t h = pkg_guard_tsv_siphash24(line, klen, k0, k1);
            size_t hpos = (size_t)h & mask;
            int hit = 0;
            while (slots[hpos] != SIZE_MAX) {
                const tsv_key *k = &keys[slots[hpos]];
                if (k->hash == h && k->len == klen &&
                    (klen == 0 || memcmp(k->ptr, line, klen) == 0)) {
                    hit = 1;
                    break;
                }
                hpos = (hpos + 1u) & mask;
            }
            if (hit) {
                if (!is_valid_utf8(line, llen)) { err = EILSEQ; break; }
                arr = lean_array_push(arr, lean_mk_string_from_bytes((const char *)line, llen));
            }
        }
        if (err != 0 || got == 0) break;
    }
    if (err == 0 && carry_len > 0) {
        size_t llen = carry_len;
        if (llen > 0 && carry[llen - 1] == '\r') llen--;
        const uint8_t *tab = memchr(carry, '\t', llen);
        size_t klen = tab ? (size_t)(tab - carry) : llen;
        uint64_t h = pkg_guard_tsv_siphash24(carry, klen, k0, k1);
        size_t hpos = (size_t)h & mask;
        while (slots[hpos] != SIZE_MAX) {
            const tsv_key *k = &keys[slots[hpos]];
            if (k->hash == h && k->len == klen &&
                (klen == 0 || memcmp(k->ptr, carry, klen) == 0)) {
                if (!is_valid_utf8(carry, llen)) { err = EILSEQ; break; }
                arr = lean_array_push(arr, lean_mk_string_from_bytes((const char *)carry, llen));
                break;
            }
            hpos = (hpos + 1u) & mask;
        }
    }
    *arr_out = arr;
    free(carry);
    free(buf);
    free(slots);
    return err;
}

LEAN_EXPORT lean_obj_res pkg_guard_tsv_lookup_many(b_lean_obj_arg path, b_lean_obj_arg keys_obj) {
    if (has_nul(path)) return io_err_msg("tsv lookup: NUL byte in argument");
    size_t nkeys = lean_array_size(keys_obj);
    if (nkeys == 0) return lean_io_result_mk_ok(lean_mk_empty_array());
    tsv_key *keys = malloc(nkeys * sizeof *keys);
    if (!keys) return io_err_msg("out of memory");
    uint64_t k0 = 0, k1 = 0;
    pkg_guard_tsv_hash_seed(&k0, &k1);
    for (size_t i = 0; i < nkeys; i++) {
        b_lean_obj_arg kobj = lean_array_get_core(keys_obj, i);
        if (has_nul(kobj)) {
            free(keys);
            return io_err_msg("tsv lookup: NUL byte in argument");
        }
        const uint8_t *kp = (const uint8_t *)lean_string_cstr(kobj);
        size_t kl = lean_string_size(kobj) - 1u;
        keys[i] = (tsv_key){ .ptr = kp, .len = kl, .hash = pkg_guard_tsv_siphash24(kp, kl, k0, k1) };
    }

    const char *p = lean_string_cstr(path);
    int fd = open(p, O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) {
        int e = errno;
        free(keys);
        return io_err_path(p, e);
    }
    struct stat st;
    if (fstat(fd, &st) != 0) {
        int e = errno;
        close(fd);
        free(keys);
        return io_err_path(p, e);
    }
    if (!S_ISREG(st.st_mode)) {
        close(fd);
        free(keys);
        return io_err_path(p, EINVAL);
    }
    off_t size = st.st_size;
    lean_object *arr = lean_mk_empty_array();
    if (size <= 0) {
        close(fd);
        free(keys);
        return lean_io_result_mk_ok(arr);
    }

    int err = 0;
    if (nkeys > TSV_MANY_SCAN_KEYS || size <= TSV_MANY_SMALL_FILE) {
        err = tsv_scan_many_fd(fd, keys, nkeys, k0, k1, &arr);
    } else {
        qsort(keys, nkeys, sizeof *keys, tsv_key_cmp);
        tsv_page_cache *cache = calloc(1, sizeof *cache);
        if (!cache) {
            err = ENOMEM;
        } else {
            uint8_t *line = NULL;
            size_t cap = 0, llen = 0;
            off_t prev_lo = 0;
            for (size_t i = 0; i < nkeys && err == 0; i++) {
                if (i > 0 && tsv_key_cmp(&keys[i - 1], &keys[i]) == 0) continue;
                off_t lo = prev_lo, hi = size;
                while (lo < hi) {
                    off_t mid = lo + (hi - lo) / 2;
                    off_t ls = lo;
                    err = find_line_start_cached(fd, cache, lo, mid, &ls);
                    if (err != 0) break;
                    off_t next_off = ls;
                    err = read_line_cached(fd, cache, ls, size, &line, &cap, &llen, &next_off);
                    if (err != 0) break;
                    int cmp = compare_line_key(line, llen, keys[i].ptr, keys[i].len);
                    if (cmp < 0) {
                        if (next_off <= lo) { err = EIO; break; }
                        lo = next_off;
                    } else {
                        hi = ls;
                    }
                }
                off_t cur = lo;
                while (err == 0 && cur < size) {
                    off_t next_off = cur;
                    err = read_line_cached(fd, cache, cur, size, &line, &cap, &llen, &next_off);
                    if (err != 0) break;
                    int cmp = compare_line_key(line, llen, keys[i].ptr, keys[i].len);
                    if (cmp != 0) break;
                    if (!is_valid_utf8(line, llen)) { err = EILSEQ; break; }
                    arr = lean_array_push(arr, lean_mk_string_from_bytes((const char *)line, llen));
                    if (next_off <= cur) break;
                    cur = next_off;
                }
                prev_lo = cur;
            }
            free(line);
            free(cache);
        }
    }
    close(fd);
    free(keys);
    if (err != 0) {
        lean_dec(arr);
        if (err == EILSEQ) return io_err_msg("index line is not valid UTF-8");
        return io_err_path(p, err);
    }
    return lean_io_result_mk_ok(arr);
}

/* Bounded random-access read of a regular file without following symlinks or blocking on FIFOs.
   Used by the Lean ELF `.go.buildinfo` reader so large host binaries are never loaded whole. */
#define PREAD_MAX_BYTES (4u * 1024u * 1024u)

static int open_regular(const char *p, int *out) {
    int fd = open(p, O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) return errno;
    struct stat st;
    if (fstat(fd, &st) != 0) {
        int e = errno;
        close(fd);
        return e;
    }
    if (!S_ISREG(st.st_mode)) {
        close(fd);
        return EINVAL;
    }
    *out = fd;
    return 0;
}

static lean_obj_res read_at(int fd, const char *p, uint64_t offset, size_t max_len) {
    struct stat st;
    if (fstat(fd, &st) != 0) return io_err_path(p, errno);
    if (st.st_size <= 0 || offset >= (uint64_t)st.st_size || max_len == 0) {
        return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
    }
    uint64_t avail = (uint64_t)st.st_size - offset;
    size_t want = max_len;
    if (want > PREAD_MAX_BYTES) want = PREAD_MAX_BYTES;
    if ((uint64_t)want > avail) want = (size_t)avail;
    lean_object *bytes = lean_alloc_sarray(1, 0, want);
    uint8_t *dst = lean_sarray_cptr(bytes);
    size_t got = 0;
    int err = 0;
    while (got < want) {
        size_t chunk = 0;
        err = pread_some(fd, dst + got, want - got, (off_t)(offset + got), &chunk);
        if (err != 0) break;
        if (chunk == 0) break;
        got += chunk;
    }
    if (err != 0) {
        lean_dec(bytes);
        return io_err_path(p, err);
    }
    lean_sarray_set_size(bytes, got);
    return lean_io_result_mk_ok(bytes);
}

LEAN_EXPORT lean_obj_res pkg_guard_pread_regular(b_lean_obj_arg path, uint64_t offset,
                                                 size_t max_len) {
    if (has_nul(path)) return io_err_msg("path holds a NUL byte");
    const char *p = lean_string_cstr(path);
    int fd = -1;
    int err = open_regular(p, &fd);
    if (err != 0) return io_err_path(p, err);
    lean_obj_res out = read_at(fd, p, offset, max_len);
    close(fd);
    return out;
}

/* A regular file opened once and read at offsets: every read is of the file opened, even after
   a rename over its path, so a scan never splices two versions of the index. */
struct regular_handle {
    int fd;
    char *path;
};

static lean_external_class *regular_class;
static pthread_once_t regular_class_once = PTHREAD_ONCE_INIT;

static void regular_finalize(void *ptr) {
    struct regular_handle *h = ptr;
    if (h != NULL) {
        if (h->fd >= 0) close(h->fd);
        free(h->path);
        free(h);
    }
}

static void regular_foreach(void *ptr, b_lean_obj_arg fn) { (void)ptr; (void)fn; }

static void regular_class_init(void) {
    regular_class = lean_register_external_class(regular_finalize, regular_foreach);
}

LEAN_EXPORT lean_obj_res pkg_guard_regular_open(b_lean_obj_arg path) {
    if (has_nul(path)) return io_err_msg("path holds a NUL byte");
    const char *p = lean_string_cstr(path);
    int fd = -1;
    int err = open_regular(p, &fd);
    if (err != 0) return io_err_path(p, err);
    struct regular_handle *h = malloc(sizeof *h);
    char *copy = strdup(p);
    if (h == NULL || copy == NULL) {
        free(h);
        free(copy);
        close(fd);
        return io_err_msg("out of memory");
    }
    h->fd = fd;
    h->path = copy;
    pthread_once(&regular_class_once, regular_class_init);
    return lean_io_result_mk_ok(lean_alloc_external(regular_class, h));
}

LEAN_EXPORT lean_obj_res pkg_guard_regular_read(b_lean_obj_arg file, uint64_t offset,
                                                size_t max_len) {
    struct regular_handle *h = lean_get_external_data(file);
    return read_at(h->fd, h->path, offset, max_len);
}
