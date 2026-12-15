/* Opens a file without following any symlink (ancestor or leaf) or blocking on a FIFO,
   and reports what fstat says of the opened file, so that a swap after the checks changes nothing. */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <lean/lean.h>
#include <limits.h>
#include <linux/openat2.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

static int open_walk_nofollow(const char *cpath, int final_flags) {
    if (cpath[0] == '\0') { errno = ENOENT; return -1; }
    const char *p = cpath;
    int is_abs = (cpath[0] == '/');
    while (*p == '/') p++;
    if (*p == '\0') {
        return open(is_abs ? "/" : ".", final_flags);
    }
    /* O_PATH | O_DIRECTORY requires only search (x) permission on intermediate directories. */
    int cur = open(is_abs ? "/" : ".", O_PATH | O_DIRECTORY | O_CLOEXEC);
    if (cur < 0) return -1;
    while (*p != '\0') {
        const char *slash = strchr(p, '/');
        size_t seg_len = slash ? (size_t)(slash - p) : strlen(p);
        if (seg_len == 0) { p++; continue; }
        if (seg_len > NAME_MAX) { close(cur); errno = ENAMETOOLONG; return -1; }
        char seg[NAME_MAX + 1];
        memcpy(seg, p, seg_len);
        seg[seg_len] = '\0';
        const char *rest = slash;
        while (rest && *rest == '/') rest++;
        int last = (rest == NULL || *rest == '\0');
        int fl = last
            ? (slash != NULL ? (final_flags | O_DIRECTORY) : final_flags)
            : (O_PATH | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
        int next = openat(cur, seg, fl);
        int e = errno;
        if (next < 0 && e == ENOTDIR) {
            struct stat st = {0};
            if (fstatat(cur, seg, &st, AT_SYMLINK_NOFOLLOW) == 0 && S_ISLNK(st.st_mode))
                e = ELOOP;
        }
        close(cur);
        if (next < 0) { errno = e; return -1; }
        cur = next;
        if (last) return cur;
        p = rest;
    }
    return cur;
}

/* Shared with unix_path.c: opens `cpath` refusing symlinks in every ancestor and leaf. */
int shc_open_no_symlinks(const char *cpath, int flags) {
#ifdef SYS_openat2
    struct open_how how = {0};
    how.flags = (uint64_t)(unsigned int)flags;
    how.resolve = RESOLVE_NO_SYMLINKS;
    int fd = (int)syscall(SYS_openat2, AT_FDCWD, cpath, &how, sizeof how);
    if (fd >= 0 || (errno != ENOSYS && errno != EPERM && errno != EINVAL)) return fd;
#endif
    return open_walk_nofollow(cpath, flags);
}

/* Safehouse.Token.Facts: failure, regular, owner, caller, mode, size, bytes. Failure is 0,
   or an errno + 1 from open, or an errno + 1000000 from fstat or read. Bytes holds up to
   limit + 1 bytes of a regular file owned by the caller with no group or other bits. */
static lean_obj_res opened(size_t failure, int regular, uint32_t owner, uint32_t caller,
                           uint32_t mode, uint64_t size, lean_object *bytes) {
    lean_object *res = lean_alloc_ctor(0, 6, 0);
    lean_ctor_set(res, 0, lean_usize_to_nat(failure));
    lean_ctor_set(res, 1, lean_box(regular ? 1 : 0));
    lean_ctor_set(res, 2, lean_uint32_to_nat(owner));
    lean_ctor_set(res, 3, lean_uint32_to_nat(caller));
    lean_ctor_set(res, 4, lean_uint32_to_nat(mode));
    lean_ctor_set(res, 5, lean_uint64_to_nat(size));
    lean_object *full = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(full, 0, res);
    lean_ctor_set(full, 1, bytes);
    return full;
}

LEAN_EXPORT lean_obj_res safehouse_open_private(b_lean_obj_arg path, size_t limit) {
    lean_object *bytes = lean_alloc_sarray(1, 0, limit + 1);
    uid_t caller = geteuid();
    const char *cpath = lean_string_cstr(path);
    size_t path_len = lean_string_size(path) - 1;
    if (memchr(cpath, '\0', path_len) != NULL) {
        return lean_io_result_mk_ok(opened((size_t)EINVAL + 1, 0, 0, (uint32_t)caller, 0, 0, bytes));
    }
    int fd = shc_open_no_symlinks(cpath, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NOCTTY | O_NONBLOCK);
    if (fd < 0) {
        return lean_io_result_mk_ok(opened((size_t)errno + 1, 0, 0, (uint32_t)caller, 0, 0, bytes));
    }
    struct stat st = {0};
    size_t failure = 0, got = 0;
    if (fstat(fd, &st) != 0) {
        failure = (size_t)errno + 1000000;
    } else if (S_ISREG(st.st_mode) && st.st_uid == caller && (st.st_mode & 0077) == 0 &&
               st.st_size >= 0 && (uint64_t)st.st_size <= limit) {
        while (got < limit + 1) {
            ssize_t n = read(fd, lean_sarray_cptr(bytes) + got, limit + 1 - got);
            if (n < 0 && errno == EINTR) continue;
            if (n < 0) failure = (size_t)errno + 1000000;
            if (n <= 0) break;
            got += (size_t)n;
        }
    }
    close(fd);
    lean_sarray_set_size(bytes, got);
    return lean_io_result_mk_ok(opened(failure, failure == 0 && S_ISREG(st.st_mode), st.st_uid,
                                       (uint32_t)caller, st.st_mode,
                                       st.st_size >= 0 ? (uint64_t)st.st_size : 0, bytes));
}
