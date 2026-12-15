/* A zip archive as a Lean object: how many members, each one's name and bytes. */
#include <lean/lean.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <zip.h>
#include "common.h"

#define ZIP_MAX_ENTRIES_CEILING     2000000ULL
#define ZIP_MAX_TOTAL_BYTES_CEILING ((uint64_t)32 << 30)

struct zip_handle {
    zip_t *archive;
    uint64_t max_entries;
    uint64_t max_total_bytes;
    _Atomic uint64_t bytes_read;
};

static lean_external_class *archive_class;
static pthread_once_t archive_class_once = PTHREAD_ONCE_INIT;

static void archive_finalize(void *ptr) {
    struct zip_handle *h = ptr;
    if (h != NULL) {
        if (h->archive != NULL) zip_discard(h->archive);
        free(h);
    }
}
static void archive_foreach(void *archive, b_lean_obj_arg fn) { (void)archive; (void)fn; }
static void archive_class_init(void) {
    archive_class = lean_register_external_class(archive_finalize, archive_foreach);
}

static lean_obj_res io_error(const char *message) {
    size_t len = strlen(message);
    if (!is_valid_utf8((const uint8_t *)message, len)) message = "zip error";
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}

LEAN_EXPORT lean_obj_res pkg_guard_zip_open(b_lean_obj_arg path, uint64_t max_entries,
                                            uint64_t max_total_bytes) {
    if (has_nul(path)) return io_error("zip path holds a NUL byte");
    if (max_entries == 0 || max_entries > ZIP_MAX_ENTRIES_CEILING ||
        max_total_bytes == 0 || max_total_bytes > ZIP_MAX_TOTAL_BYTES_CEILING) {
        return io_error("zip archive limits out of range");
    }
    int code = 0;
    zip_t *archive = zip_open(lean_string_cstr(path), ZIP_RDONLY, &code);
    if (archive == NULL) {
        zip_error_t error;
        zip_error_init_with_code(&error, code);
        lean_obj_res res = io_error(zip_error_strerror(&error));
        zip_error_fini(&error);
        return res;
    }
    zip_int64_t n = zip_get_num_entries(archive, 0);
    if (n < 0 || (uint64_t)n > max_entries) {
        zip_discard(archive);
        return io_error("zip archive has too many entries");
    }
    uint64_t declared_total = 0;
    for (zip_uint64_t i = 0; i < (zip_uint64_t)n; i++) {
        zip_stat_t st;
        zip_stat_init(&st);
        if (zip_stat_index(archive, i, 0, &st) != 0) {
            lean_obj_res res = io_error(zip_strerror(archive));
            zip_discard(archive);
            return res;
        }
        if (!(st.valid & ZIP_STAT_SIZE)) {
            zip_discard(archive);
            return io_error("zip member size unknown");
        }
        if (st.size > max_total_bytes - declared_total) {
            zip_discard(archive);
            return io_error("zip archive uncompressed size exceeds limit");
        }
        declared_total += st.size;
    }
    struct zip_handle *h = malloc(sizeof *h);
    if (h == NULL) {
        zip_discard(archive);
        return io_error("out of memory");
    }
    h->archive = archive;
    h->max_entries = max_entries;
    h->max_total_bytes = max_total_bytes;
    atomic_init(&h->bytes_read, 0);
    pthread_once(&archive_class_once, archive_class_init);
    return lean_io_result_mk_ok(lean_alloc_external(archive_class, h));
}

LEAN_EXPORT lean_obj_res pkg_guard_zip_count(b_lean_obj_arg archive) {
    struct zip_handle *h = lean_get_external_data(archive);
    zip_int64_t n = zip_get_num_entries(h->archive, 0);
    if (n < 0 || (uint64_t)n > h->max_entries) return io_error("zip archive has too many entries");
    return lean_io_result_mk_ok(lean_box((size_t)n));
}

LEAN_EXPORT lean_obj_res pkg_guard_zip_name(b_lean_obj_arg archive, size_t index) {
    struct zip_handle *h = lean_get_external_data(archive);
    zip_t *z = h->archive;
    const char *name = zip_get_name(z, index, 0);
    if (name == NULL) return io_error(zip_strerror(z));
    size_t len = strlen(name);
    if (!is_valid_utf8((const uint8_t *)name, len))
        return io_error("zip member name is not valid UTF-8");
    return lean_io_result_mk_ok(lean_mk_string_from_bytes(name, len));
}

/* A member past limit is an error before anything is allocated for it. Reads one byte past
   st.size so libzip reaches EOF, detects understated st.size, and verifies the CRC32. */
LEAN_EXPORT lean_obj_res pkg_guard_zip_read(b_lean_obj_arg archive, size_t index, size_t limit) {
    struct zip_handle *h = lean_get_external_data(archive);
    zip_t *z = h->archive;
    zip_stat_t st;
    zip_stat_init(&st);
    if (zip_stat_index(z, index, 0, &st) != 0) return io_error(zip_strerror(z));
    if (!(st.valid & ZIP_STAT_SIZE) || st.size > limit) return io_error("zip member too large");
    uint64_t cur = atomic_load_explicit(&h->bytes_read, memory_order_relaxed);
    for (;;) {
        if (st.size > h->max_total_bytes || cur > h->max_total_bytes - st.size) {
            return io_error("zip archive cumulative uncompressed size exceeds limit");
        }
        if (atomic_compare_exchange_weak_explicit(&h->bytes_read, &cur, cur + st.size,
                                                  memory_order_relaxed, memory_order_relaxed)) {
            break;
        }
    }
    zip_file_t *member = zip_fopen_index(z, index, 0);
    if (member == NULL) return io_error(zip_strerror(z));
    lean_object *bytes = lean_alloc_sarray(1, 0, st.size);
    size_t got = 0;
    int read_err = 0;
    while (got < st.size) {
        zip_int64_t n = zip_fread(member, lean_sarray_cptr(bytes) + got, st.size - got);
        if (n < 0) { read_err = 1; break; }
        if (n == 0) break;
        got += (size_t)n;
    }
    /* Probe EOF even when got == st.size so libzip checks CRC32 and catches understated st.size. */
    uint8_t extra = 0;
    zip_int64_t tail = (read_err == 0 && got == st.size) ? zip_fread(member, &extra, 1) : -1;
    lean_sarray_set_size(bytes, got);
    if (zip_fclose(member) != 0 || read_err != 0 || got != st.size || tail != 0) {
        lean_dec(bytes);
        return io_error("zip member does not read back");
    }
    return lean_io_result_mk_ok(bytes);
}
