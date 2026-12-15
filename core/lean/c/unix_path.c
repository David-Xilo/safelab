/* Symlink-safe socket-directory/inode stat and pinned O_PATH connect for UnixPeer. */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <lean/lean.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

lean_obj_res shc_unix_mk_cred(size_t st, uint32_t pid, uint32_t uid, uint32_t gid);
lean_obj_res shc_unix_connect_path(const char *cp, size_t len, lean_object **conn_out);
int shc_open_no_symlinks(const char *cpath, int flags);

static int valid_abs_path(const char *p, size_t len, int allow_root) {
    if (len == 0 || p[0] != '/' || memchr(p, '\0', len) != NULL) return 0;
    if (len == 1) return allow_root;
    if (p[len - 1] == '/') return 0;
    size_t i = 1;
    while (i < len) {
        size_t j = i;
        while (j < len && p[j] != '/') j++;
        size_t seg = j - i;
        if (seg == 0 || (seg == 1 && p[i] == '.') || (seg == 2 && p[i] == '.' && p[i + 1] == '.'))
            return 0;
        i = j + 1;
    }
    return 1;
}
static lean_obj_res mk_stat(size_t st, uint32_t kind, uint32_t uid, uint32_t gid, uint32_t mode) {
    lean_object *o = lean_alloc_ctor(0, 5, 0);
    lean_ctor_set(o, 0, lean_usize_to_nat(st)); lean_ctor_set(o, 1, lean_uint32_to_nat(kind));
    lean_ctor_set(o, 2, lean_uint32_to_nat(uid)); lean_ctor_set(o, 3, lean_uint32_to_nat(gid));
    lean_ctor_set(o, 4, lean_uint32_to_nat(mode));
    return o;
}
static lean_obj_res stat_of(const struct stat *s) {
    uint32_t k = S_ISLNK(s->st_mode) ? 3 : S_ISDIR(s->st_mode) ? 1 : S_ISSOCK(s->st_mode) ? 2 : 0;
    return mk_stat(0, k, (uint32_t)s->st_uid, (uint32_t)s->st_gid, (uint32_t)(s->st_mode & 07777));
}
static int open_dir_nofollow(const char *cdir, size_t dlen, size_t *err_st) {
    if (!valid_abs_path(cdir, dlen, 1)) { *err_st = 3; return -1; }
    int dfd = shc_open_no_symlinks(cdir, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    if (dfd < 0) {
        int e = errno;
        if (e == ELOOP) { *err_st = 1; return -1; }
        if (e == ENOTDIR) {
            int pfd = shc_open_no_symlinks(cdir, O_PATH | O_NOFOLLOW | O_CLOEXEC);
            if (pfd >= 0) {
                struct stat pst = {0};
                int is_lnk = (fstat(pfd, &pst) == 0 && S_ISLNK(pst.st_mode));
                close(pfd);
                *err_st = is_lnk ? 1 : 2;
            } else {
                *err_st = (errno == ELOOP) ? 1 : 2;
            }
            return -1;
        }
        *err_st = (size_t)e + 100;
    }
    return dfd;
}
static lean_obj_res mk_conn_raw(lean_object *df, lean_object *ef, lean_object *cred, lean_object *conn) {
    lean_object *opt = lean_box(0), *o = lean_alloc_ctor(0, 4, 0);
    if (conn != NULL) { opt = lean_alloc_ctor(1, 1, 0); lean_ctor_set(opt, 0, conn); }
    lean_ctor_set(o, 0, df); lean_ctor_set(o, 1, ef);
    lean_ctor_set(o, 2, cred); lean_ctor_set(o, 3, opt);
    return lean_io_result_mk_ok(o);
}
static lean_obj_res pair_ok(lean_object *a, lean_object *b) {
    lean_object *p = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p, 0, a); lean_ctor_set(p, 1, b);
    return lean_io_result_mk_ok(p);
}
LEAN_EXPORT lean_obj_res safehouse_unix_stat_entry(b_lean_obj_arg dir_path, b_lean_obj_arg name) {
    const char *cdir = lean_string_cstr(dir_path), *cname = lean_string_cstr(name);
    size_t dlen = lean_string_size(dir_path) - 1, nlen = lean_string_size(name) - 1, err_st = 0;
    if ((!dlen && !nlen) || memchr(cdir, '\0', dlen) || memchr(cname, '\0', nlen))
        return pair_ok(mk_stat(3, 0, 0, 0, 0), mk_stat(3, 0, 0, 0, 0));
    struct stat dst = {0}, est = {0};
    if (!dlen) {
        if (!valid_abs_path(cname, nlen, 0))
            return pair_ok(mk_stat(0, 0, 0, 0, 0), mk_stat(3, 0, 0, 0, 0));
        int sfd = shc_open_no_symlinks(cname, O_PATH | O_NOFOLLOW | O_CLOEXEC);
        if (sfd < 0)
            return pair_ok(mk_stat(0, 0, 0, 0, 0), mk_stat(errno == ELOOP ? 1 : (size_t)errno + 100, 0, 0, 0, 0));
        lean_obj_res ef = !fstat(sfd, &est) ? stat_of(&est) : mk_stat((size_t)errno + 100, 0, 0, 0, 0);
        close(sfd);
        return pair_ok(mk_stat(0, 0, 0, 0, 0), ef);
    }
    if (nlen && (memchr(cname, '/', nlen) || !strcmp(cname, ".") || !strcmp(cname, "..")))
        return pair_ok(mk_stat(3, 0, 0, 0, 0), mk_stat(3, 0, 0, 0, 0));
    int dfd = open_dir_nofollow(cdir, dlen, &err_st);
    if (dfd < 0) return pair_ok(mk_stat(err_st, 0, 0, 0, 0), mk_stat(0, 0, 0, 0, 0));
    int dok = !fstat(dfd, &dst);
    lean_obj_res df = dok ? stat_of(&dst) : mk_stat((size_t)errno + 100, 0, 0, 0, 0);
    lean_obj_res ef = (dok && nlen) ? (!fstatat(dfd, cname, &est, AT_SYMLINK_NOFOLLOW) ? stat_of(&est) : mk_stat((size_t)errno + 100, 0, 0, 0, 0)) : mk_stat(0, 0, 0, 0, 0);
    close(dfd);
    return pair_ok(df, ef);
}
LEAN_EXPORT lean_obj_res safehouse_unix_connect_pinned(b_lean_obj_arg dir_path, b_lean_obj_arg name, uint32_t dir_uid, uint32_t dir_gid, uint32_t sock_uid, uint32_t sock_gid) {
    const char *cdir = lean_string_cstr(dir_path), *cname = lean_string_cstr(name);
    size_t dlen = lean_string_size(dir_path) - 1, nlen = lean_string_size(name) - 1, err_st = 0;
    if (!dlen || !nlen || memchr(cdir, '\0', dlen) || memchr(cname, '\0', nlen) ||
        memchr(cname, '/', nlen) || !strcmp(cname, ".") || !strcmp(cname, ".."))
        return mk_conn_raw(mk_stat(3, 0, 0, 0, 0), mk_stat(0, 0, 0, 0, 0), shc_unix_mk_cred(4, 0, 0, 0), NULL);
    int dfd = open_dir_nofollow(cdir, dlen, &err_st);
    if (dfd < 0) return mk_conn_raw(mk_stat(err_st, 0, 0, 0, 0), mk_stat(0, 0, 0, 0, 0), shc_unix_mk_cred(0, 0, 0, 0), NULL);
    struct stat dst = {0}, est = {0};
    if (fstat(dfd, &dst) != 0) {
        int e = errno; close(dfd);
        return mk_conn_raw(mk_stat((size_t)e + 100, 0, 0, 0, 0), mk_stat(0, 0, 0, 0, 0), shc_unix_mk_cred(0, 0, 0, 0), NULL);
    }
    lean_obj_res df = stat_of(&dst);
    if (!S_ISDIR(dst.st_mode) || dst.st_uid != dir_uid || dst.st_gid != dir_gid || (dst.st_mode & 07027) != 0) {
        close(dfd); return mk_conn_raw(df, mk_stat(0, 0, 0, 0, 0), shc_unix_mk_cred(0, 0, 0, 0), NULL);
    }
    int sfd = openat(dfd, cname, O_PATH | O_NOFOLLOW | O_CLOEXEC);
    int se = errno; close(dfd);
    if (sfd < 0) return mk_conn_raw(df, mk_stat((size_t)se + 100, 0, 0, 0, 0), shc_unix_mk_cred(0, 0, 0, 0), NULL);
    if (fstat(sfd, &est) != 0) {
        int e = errno; close(sfd);
        return mk_conn_raw(df, mk_stat((size_t)e + 100, 0, 0, 0, 0), shc_unix_mk_cred(0, 0, 0, 0), NULL);
    }
    lean_obj_res ef = stat_of(&est);
    if (!S_ISSOCK(est.st_mode) || est.st_uid != sock_uid || est.st_gid != sock_gid || (est.st_mode & 07117) != 0) {
        close(sfd); return mk_conn_raw(df, ef, shc_unix_mk_cred(0, 0, 0, 0), NULL);
    }
    char proc[64];
    int plen = snprintf(proc, sizeof proc, "/proc/self/fd/%d", sfd);
    lean_object *conn = NULL;
    lean_obj_res cred = (plen > 0 && (size_t)plen < sizeof proc) ? shc_unix_connect_path(proc, (size_t)plen, &conn) : shc_unix_mk_cred(4, 0, 0, 0);
    close(sfd);
    return mk_conn_raw(df, ef, cred, conn);
}
