/* Kernel SO_PEERCRED lookup and lean_external_class AF_UNIX stream handle for UnixPeer. */
#define _GNU_SOURCE
#include <errno.h>
#include <lean/lean.h>
#include <limits.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>

struct shc_unix_conn { _Atomic int fd; };
static lean_external_class *conn_class;
static pthread_once_t conn_class_once = PTHREAD_ONCE_INIT;

static void conn_finalize(void *p) {
    struct shc_unix_conn *c = (struct shc_unix_conn *)p;
    int fd = atomic_exchange(&c->fd, -1);
    if (fd >= 0) close(fd);
    free(c);
}
static void conn_foreach(void *p, b_lean_obj_arg fn) { (void)p; (void)fn; }
static void conn_class_init(void) { conn_class = lean_register_external_class(conn_finalize, conn_foreach); }

lean_obj_res shc_unix_mk_cred(size_t st, uint32_t pid, uint32_t uid, uint32_t gid) {
    lean_object *o = lean_alloc_ctor(0, 4, 0);
    lean_ctor_set(o, 0, lean_usize_to_nat(st)); lean_ctor_set(o, 1, lean_uint32_to_nat(pid));
    lean_ctor_set(o, 2, lean_uint32_to_nat(uid)); lean_ctor_set(o, 3, lean_uint32_to_nat(gid));
    return o;
}
static lean_obj_res alloc_conn(int fd) {
    struct shc_unix_conn *c = malloc(sizeof *c);
    if (c == NULL) { close(fd); return NULL; }
    atomic_init(&c->fd, fd);
    pthread_once(&conn_class_once, conn_class_init);
    return lean_alloc_external(conn_class, c);
}
static lean_obj_res read_peercred(int fd, int *ok_out) {
    *ok_out = 0;
    int dom = 0, stype = 0;
    socklen_t dlen = sizeof dom, tlen = sizeof stype;
    socklen_t slen = sizeof(struct sockaddr_storage), clen = sizeof(struct ucred);
    if (getsockopt(fd, SOL_SOCKET, SO_DOMAIN, &dom, &dlen) != 0)
        return shc_unix_mk_cred(errno == ENOTSOCK ? 1 : (size_t)errno + 100, 0, 0, 0);
    if (dom != AF_UNIX || getsockopt(fd, SOL_SOCKET, SO_TYPE, &stype, &tlen) != 0)
        return shc_unix_mk_cred((dom != AF_UNIX || errno == ENOTSOCK) ? 1 : (size_t)errno + 100, 0, 0, 0);
    if (stype != SOCK_STREAM && stype != SOCK_SEQPACKET) return shc_unix_mk_cred(1, 0, 0, 0);
    struct sockaddr_storage ss;
    if (getpeername(fd, (struct sockaddr *)&ss, &slen) != 0)
        return shc_unix_mk_cred((errno == ENOTCONN || errno == EINVAL) ? 2 : (size_t)errno + 100, 0, 0, 0);
    struct ucred cred = {0};
    if (getsockopt(fd, SOL_SOCKET, SO_PEERCRED, &cred, &clen) != 0)
        return shc_unix_mk_cred((size_t)errno + 100, 0, 0, 0);
    if (clen != sizeof cred || cred.pid <= 0 || cred.uid == (uid_t)-1 || cred.gid == (gid_t)-1)
        return shc_unix_mk_cred(3, 0, 0, 0);
    *ok_out = 1; return shc_unix_mk_cred(0, (uint32_t)cred.pid, (uint32_t)cred.uid, (uint32_t)cred.gid);
}
lean_obj_res shc_unix_connect_path(const char *cp, size_t len, lean_object **conn_out) {
    *conn_out = NULL;
    if (len < 2 || len > 107 || cp[0] != '/' || cp[len - 1] == '/' || memchr(cp, '\0', len))
        return shc_unix_mk_cred(4, 0, 0, 0);
    for (size_t i = 1; i < len; ) {
        size_t j = i;
        while (j < len && cp[j] != '/') j++;
        size_t seg = j - i;
        if (seg == 0 || (seg == 1 && cp[i] == '.') || (seg == 2 && cp[i] == '.' && cp[i + 1] == '.'))
            return shc_unix_mk_cred(4, 0, 0, 0);
        i = j + 1;
    }
    int fd = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (fd < 0) return shc_unix_mk_cred((size_t)errno + 100, 0, 0, 0);
    struct sockaddr_un a = { .sun_family = AF_UNIX };
    memcpy(a.sun_path, cp, len);
    if (connect(fd, (const struct sockaddr *)&a, (socklen_t)(offsetof(struct sockaddr_un, sun_path) + len + 1)) != 0) {
        int e = errno; close(fd); return shc_unix_mk_cred((size_t)e + 100, 0, 0, 0);
    }
    int ok = 0;
    lean_obj_res cred = read_peercred(fd, &ok);
    if (!ok) { close(fd); return cred; }
    lean_object *h = alloc_conn(fd);
    if (h == NULL) { lean_dec(cred); return shc_unix_mk_cred((size_t)ENOMEM + 100, 0, 0, 0); }
    *conn_out = h; return cred;
}
LEAN_EXPORT lean_obj_res safehouse_unix_own_id(uint8_t want_gid) {
    return lean_io_result_mk_ok(lean_uint32_to_nat(want_gid ? (uint32_t)getegid() : (uint32_t)geteuid()));
}
LEAN_EXPORT lean_obj_res safehouse_unix_peercred(uint32_t raw_fd) {
    int ok = 0;
    return lean_io_result_mk_ok(raw_fd > (uint32_t)INT_MAX ? shc_unix_mk_cred((size_t)EBADF + 100, 0, 0, 0) : read_peercred((int)raw_fd, &ok));
}
LEAN_EXPORT lean_obj_res safehouse_unix_conn_fd(b_lean_obj_arg h) {
    int fd = atomic_load(&((struct shc_unix_conn *)lean_get_external_data(h))->fd);
    return lean_io_result_mk_ok(lean_uint32_to_nat(fd < 0 ? 0u : (uint32_t)fd + 1u));
}
LEAN_EXPORT lean_obj_res safehouse_unix_conn_close(b_lean_obj_arg h) {
    int fd = atomic_exchange(&((struct shc_unix_conn *)lean_get_external_data(h))->fd, -1);
    if (fd >= 0) close(fd);
    return lean_io_result_mk_ok(lean_box(0));
}
LEAN_EXPORT lean_obj_res safehouse_unix_connect(b_lean_obj_arg path) {
    lean_object *conn = NULL, *opt = lean_box(0), *pair = lean_alloc_ctor(0, 2, 0);
    lean_obj_res cred = shc_unix_connect_path(lean_string_cstr(path), lean_string_size(path) - 1, &conn);
    if (conn != NULL) { opt = lean_alloc_ctor(1, 1, 0); lean_ctor_set(opt, 0, conn); }
    lean_ctor_set(pair, 0, cred); lean_ctor_set(pair, 1, opt); return lean_io_result_mk_ok(pair);
}
