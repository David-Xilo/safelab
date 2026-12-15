/* AF_UNIX stream server bind/accept, pinned non-blocking client connect, deadline-bounded fd I/O
   and user/group lookup shims. Peer credential verification (SO_PEERCRED) lives in safehouse-core
   (Safehouse.UnixPeer); this shim adds server binding/accept, bounded non-blocking connect for
   untrusted desktop sockets, stream I/O and ID lookup. */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <errno.h>
#include <fcntl.h>
#include <grp.h>
#include <lean/lean.h>
#include <limits.h>
#include <poll.h>
#include <pthread.h>
#include <pwd.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <time.h>
#include <unistd.h>

struct hub_unix_fd { _Atomic int fd; };

static lean_external_class *listener_class;
static lean_external_class *stream_class;
static pthread_once_t unix_classes_once = PTHREAD_ONCE_INIT;
static _Atomic uint64_t tmp_seq = 0;

static void fd_finalize(void *p) {
  struct hub_unix_fd *h = (struct hub_unix_fd *)p;
  int fd = atomic_exchange(&h->fd, -1);
  if (fd >= 0) close(fd);
  free(h);
}
static void fd_foreach(void *p, b_lean_obj_arg fn) { (void)p; (void)fn; }
static void unix_classes_init(void) {
  listener_class = lean_register_external_class(fd_finalize, fd_foreach);
  stream_class = lean_register_external_class(fd_finalize, fd_foreach);
}

static lean_obj_res io_err(const char *msg) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string_from_bytes(msg, strlen(msg))));
}
static lean_obj_res io_errno(const char *what, int err) {
  char msg[160];
  snprintf(msg, sizeof msg, "%s: errno %d", what, err);
  return io_err(msg);
}
static lean_obj_res alloc_fd_obj(lean_external_class *cls, int fd) {
  struct hub_unix_fd *h = malloc(sizeof *h);
  if (h == NULL) {
    close(fd);
    return io_err("unix socket: out of memory");
  }
  atomic_init(&h->fd, fd);
  return lean_io_result_mk_ok(lean_alloc_external(cls, h));
}

static int64_t mono_ms(void) {
  struct timespec ts = {0};
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (int64_t)ts.tv_sec * 1000 + (int64_t)(ts.tv_nsec / 1000000);
}

static int poll_wait(int fd, short events, int64_t deadline_ms) {
  for (;;) {
    int64_t rem = deadline_ms - mono_ms();
    if (rem <= 0) { errno = ETIMEDOUT; return 0; }
    int wait_ms = rem > INT_MAX ? INT_MAX : (int)rem;
    struct pollfd pfd = { .fd = fd, .events = events, .revents = 0 };
    int rc = poll(&pfd, 1, wait_ms);
    if (rc < 0 && errno == EINTR) continue;
    if (rc == 0) { errno = ETIMEDOUT; return 0; }
    if (rc < 0) return -1;
    return 1;
  }
}

static int probe_socket_live(int dfd, const char *cname) {
  int pfd = openat(dfd, cname, O_PATH | O_NOFOLLOW | O_CLOEXEC);
  if (pfd < 0) return 0;
  char proc[64];
  int plen = snprintf(proc, sizeof proc, "/proc/self/fd/%d", pfd);
  int probe = socket(AF_UNIX, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
  int live = 0;
  if (probe >= 0 && plen > 0 && (size_t)plen < sizeof proc) {
    struct sockaddr_un pa = { .sun_family = AF_UNIX };
    memcpy(pa.sun_path, proc, (size_t)plen);
    int rc = connect(probe, (const struct sockaddr *)&pa,
                     (socklen_t)(offsetof(struct sockaddr_un, sun_path) + (size_t)plen + 1));
    if (rc == 0 || errno == EINPROGRESS || errno == EAGAIN) live = 1;
  }
  if (probe >= 0) close(probe);
  close(pfd);
  return live;
}

/* Walks cdir from '/' component by component with O_NOFOLLOW so no ancestor or leaf is a symlink. */
static int open_dir_strict(const char *cdir, int *is_symlink) {
  *is_symlink = 0;
  if (cdir[0] != '/') { errno = EINVAL; return -1; }
  int cur = open("/", O_PATH | O_DIRECTORY | O_CLOEXEC);
  if (cur < 0) return -1;
  const char *p = cdir + 1;
  while (*p != '\0') {
    const char *slash = strchr(p, '/');
    size_t slen = slash ? (size_t)(slash - p) : strlen(p);
    if (slen == 0 || (slen == 1 && p[0] == '.') ||
        (slen == 2 && p[0] == '.' && p[1] == '.') || slen > NAME_MAX) {
      close(cur);
      errno = EINVAL;
      return -1;
    }
    char seg[NAME_MAX + 1];
    memcpy(seg, p, slen);
    seg[slen] = '\0';
    int next = openat(cur, seg, O_PATH | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    if (next < 0) {
      int e = errno;
      struct stat st = {0};
      if (e == ELOOP ||
          (e == ENOTDIR && fstatat(cur, seg, &st, AT_SYMLINK_NOFOLLOW) == 0 && S_ISLNK(st.st_mode)))
        *is_symlink = 1;
      close(cur);
      errno = e;
      return -1;
    }
    close(cur);
    cur = next;
    if (!slash) break;
    p = slash + 1;
    if (*p == '\0') {
      close(cur);
      errno = EINVAL;
      return -1;
    }
  }
  return cur;
}

LEAN_EXPORT lean_obj_res hub_unix_connect_verified(b_lean_obj_arg dir, b_lean_obj_arg name,
                                                   uint32_t dir_uid, uint32_t dir_gid,
                                                   uint32_t sock_uid, uint32_t sock_gid,
                                                   uint32_t timeout_ms) {
  pthread_once(&unix_classes_once, unix_classes_init);
  const char *cdir = lean_string_cstr(dir), *cname = lean_string_cstr(name);
  size_t dlen = lean_string_size(dir) - 1, nlen = lean_string_size(name) - 1;
  if (!dlen || !nlen || cdir[0] != '/' || memchr(cdir, '\0', dlen) || memchr(cname, '\0', nlen) ||
      memchr(cname, '/', nlen) || !strcmp(cname, ".") || !strcmp(cname, ".."))
    return io_err("unix socket: invalid socket path");
  size_t sep = (dlen == 1) ? 0 : 1;
  if (dlen + sep + nlen > 107) return io_err("unix socket: invalid socket path");

  int is_sym = 0;
  int dfd = open_dir_strict(cdir, &is_sym);
  if (dfd < 0) {
    int e = errno;
    if (is_sym) return io_err("unix socket: symlink refused");
    if (e == ENOTDIR) return io_err("unix socket: path is not a directory");
    if (e == EINVAL) return io_err("unix socket: invalid socket path");
    return io_errno("unix socket: open directory", e);
  }
  struct stat dst = {0}, est = {0};
  if (fstat(dfd, &dst) != 0) {
    int e = errno; close(dfd); return io_errno("unix socket: stat directory", e);
  }
  if (!S_ISDIR(dst.st_mode)) { close(dfd); return io_err("unix socket: path is not a directory"); }
  if (dst.st_uid != (uid_t)dir_uid) {
    char msg[128];
    snprintf(msg, sizeof msg, "unix socket: owned by uid %u, expected uid %u",
             (unsigned)dst.st_uid, (unsigned)dir_uid);
    close(dfd);
    return io_err(msg);
  }
  if (dst.st_gid != (gid_t)dir_gid) {
    char msg[128];
    snprintf(msg, sizeof msg, "unix socket: group gid %u, expected gid %u",
             (unsigned)dst.st_gid, (unsigned)dir_gid);
    close(dfd);
    return io_err(msg);
  }
  if ((dst.st_mode & 07027) != 0) {
    char msg[128];
    snprintf(msg, sizeof msg, "unix socket: directory mode %04o widens 0750",
             (unsigned)(dst.st_mode & 07777));
    close(dfd);
    return io_err(msg);
  }

  int sfd = openat(dfd, cname, O_PATH | O_NOFOLLOW | O_CLOEXEC);
  int se = errno;
  close(dfd);
  if (sfd < 0) {
    if (se == ELOOP) return io_err("unix socket: symlink refused");
    return io_errno("unix socket: open socket", se);
  }
  if (fstat(sfd, &est) != 0) {
    int e = errno; close(sfd); return io_errno("unix socket: stat socket", e);
  }
  if (S_ISLNK(est.st_mode)) { close(sfd); return io_err("unix socket: symlink refused"); }
  if (!S_ISSOCK(est.st_mode)) { close(sfd); return io_err("unix socket: path is not a Unix socket"); }
  if (est.st_uid != (uid_t)sock_uid) {
    char msg[128];
    snprintf(msg, sizeof msg, "unix socket: owned by uid %u, expected uid %u",
             (unsigned)est.st_uid, (unsigned)sock_uid);
    close(sfd);
    return io_err(msg);
  }
  if (est.st_gid != (gid_t)sock_gid) {
    char msg[128];
    snprintf(msg, sizeof msg, "unix socket: group gid %u, expected gid %u",
             (unsigned)est.st_gid, (unsigned)sock_gid);
    close(sfd);
    return io_err(msg);
  }
  if ((est.st_mode & 07117) != 0) {
    char msg[128];
    snprintf(msg, sizeof msg, "unix socket: socket mode %04o widens 0660",
             (unsigned)(est.st_mode & 07777));
    close(sfd);
    return io_err(msg);
  }

  char proc[64];
  int plen = snprintf(proc, sizeof proc, "/proc/self/fd/%d", sfd);
  if (plen <= 0 || (size_t)plen >= sizeof proc) {
    close(sfd);
    return io_err("unix socket: invalid socket path");
  }

  int fd = socket(AF_UNIX, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
  if (fd < 0) { int e = errno; close(sfd); return io_errno("unix socket: socket", e); }

  struct sockaddr_un addr = { .sun_family = AF_UNIX };
  memcpy(addr.sun_path, proc, (size_t)plen);
  socklen_t alen = (socklen_t)(offsetof(struct sockaddr_un, sun_path) + (size_t)plen + 1);

  int64_t deadline = mono_ms() + (int64_t)timeout_ms;
  int backoff_ms = 5;
  for (;;) {
    int rc = connect(fd, (const struct sockaddr *)&addr, alen);
    if (rc == 0) break;
    int e = errno;
    if (e == EISCONN) break;
    if (e == EINPROGRESS) {
      int pr = poll_wait(fd, POLLOUT, deadline);
      if (pr == 0) {
        close(fd); close(sfd);
        return io_err("unix socket: timed out connecting");
      }
      if (pr < 0) {
        int pe = errno; close(fd); close(sfd);
        return io_errno("unix socket: poll", pe);
      }
      int so_err = 0;
      socklen_t slen = sizeof so_err;
      if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &so_err, &slen) != 0) {
        int ge = errno; close(fd); close(sfd);
        return io_errno("unix socket: getsockopt", ge);
      }
      if (so_err != 0) {
        close(fd); close(sfd);
        return io_errno("unix socket: connect", so_err);
      }
      break;
    }
    if (e == EAGAIN || e == EINTR) {
      int64_t rem = deadline - mono_ms();
      if (rem <= 0) {
        close(fd); close(sfd);
        return io_err("unix socket: timed out connecting");
      }
      int wait_ms = rem < backoff_ms ? (int)rem : backoff_ms;
      (void)poll(NULL, 0, wait_ms);
      if (backoff_ms < 25) backoff_ms *= 2;
      continue;
    }
    close(fd); close(sfd);
    return io_errno("unix socket: connect", e);
  }

  close(sfd);
  return alloc_fd_obj(stream_class, fd);
}

static int bind_unix_path(int fd, const char *path, size_t len) {
  if (len < 2 || len > 107) { errno = EINVAL; return -1; }
  struct sockaddr_un addr = { .sun_family = AF_UNIX };
  memcpy(addr.sun_path, path, len);
  return bind(fd, (const struct sockaddr *)&addr,
              (socklen_t)(offsetof(struct sockaddr_un, sun_path) + len + 1));
}

LEAN_EXPORT lean_obj_res hub_unix_listen(b_lean_obj_arg dir, b_lean_obj_arg name,
                                         uint32_t mode, uint32_t gid, uint8_t has_gid) {
  pthread_once(&unix_classes_once, unix_classes_init);
  const char *cdir = lean_string_cstr(dir), *cname = lean_string_cstr(name);
  size_t dlen = lean_string_size(dir) - 1, nlen = lean_string_size(name) - 1;
  if (!dlen || !nlen || cdir[0] != '/' || memchr(cdir, '\0', dlen) || memchr(cname, '\0', nlen) ||
      memchr(cname, '/', nlen) || !strcmp(cname, ".") || !strcmp(cname, ".."))
    return io_err("unix socket: invalid path");
  size_t sep = (dlen == 1) ? 0 : 1;
  if (dlen + sep + nlen > 107) return io_err("unix socket: path exceeds 107 bytes");

  int dfd = open(cdir, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
  if (dfd < 0) {
    int e = errno;
    struct stat lst = {0};
    if (e == ELOOP || (e == ENOTDIR && !lstat(cdir, &lst) && S_ISLNK(lst.st_mode)))
      return io_err("unix socket: directory symlink refused");
    return io_errno("unix socket: open directory", e);
  }
  struct stat dst = {0}, est = {0};
  if (fstat(dfd, &dst) != 0) { int e = errno; close(dfd); return io_errno("unix socket: stat directory", e); }
  if (!S_ISDIR(dst.st_mode)) { close(dfd); return io_err("unix socket: path is not a directory"); }
  if (dst.st_uid != geteuid()) { close(dfd); return io_err("unix socket: directory not owned by caller"); }
  if ((dst.st_mode & 07027) != 0) { close(dfd); return io_err("unix socket: directory mode widens 0750"); }

  if (fstatat(dfd, cname, &est, AT_SYMLINK_NOFOLLOW) == 0) {
    if (!S_ISSOCK(est.st_mode)) {
      close(dfd);
      return io_err("unix socket: target path exists and is not a socket");
    }
    if (probe_socket_live(dfd, cname)) {
      close(dfd);
      return io_err("unix socket: address already in use");
    }
  } else if (errno != ENOENT) {
    int e = errno; close(dfd);
    return io_errno("unix socket: stat target", e);
  }

  int fd = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
  if (fd < 0) { int e = errno; close(dfd); return io_errno("unix socket: socket", e); }
  mode_t safe_mode = (mode_t)(mode & 0660u);
  char tmp_name[48];
  uint64_t seq = atomic_fetch_add(&tmp_seq, 1);
  int tn = snprintf(tmp_name, sizeof tmp_name, ".s.%u.%llu", (unsigned)getpid(), (unsigned long long)seq);
  char full[108];
  if (tn > 0 && dlen + sep + (size_t)tn <= 107) {
    int fn = snprintf(full, sizeof full, "%s%s%s", cdir, sep ? "/" : "", tmp_name);
    if (fn < 0 || bind_unix_path(fd, full, (size_t)fn) != 0) {
      int e = errno; close(fd); close(dfd); return io_errno("unix socket: bind", e);
    }
    if (has_gid && fchownat(dfd, tmp_name, (uid_t)-1, (gid_t)gid, AT_SYMLINK_NOFOLLOW) != 0) {
      int e = errno; unlinkat(dfd, tmp_name, 0); close(fd); close(dfd); return io_errno("unix socket: chgrp", e);
    }
    if (fchmodat(dfd, tmp_name, safe_mode, 0) != 0) {
      int e = errno; unlinkat(dfd, tmp_name, 0); close(fd); close(dfd); return io_errno("unix socket: chmod", e);
    }
    if (listen(fd, 128) != 0) {
      int e = errno; unlinkat(dfd, tmp_name, 0); close(fd); close(dfd); return io_errno("unix socket: listen", e);
    }
    if (renameat(dfd, tmp_name, dfd, cname) != 0) {
      int e = errno; unlinkat(dfd, tmp_name, 0); close(fd); close(dfd); return io_errno("unix socket: rename", e);
    }
  } else {
    unlinkat(dfd, cname, 0);
    int fn = snprintf(full, sizeof full, "%s%s%s", cdir, sep ? "/" : "", cname);
    if (fn < 0 || bind_unix_path(fd, full, (size_t)fn) != 0) {
      int e = errno; close(fd); close(dfd); return io_errno("unix socket: bind", e);
    }
    if (has_gid && fchownat(dfd, cname, (uid_t)-1, (gid_t)gid, AT_SYMLINK_NOFOLLOW) != 0) {
      int e = errno; unlinkat(dfd, cname, 0); close(fd); close(dfd); return io_errno("unix socket: chgrp", e);
    }
    if (fchmodat(dfd, cname, safe_mode, 0) != 0) {
      int e = errno; unlinkat(dfd, cname, 0); close(fd); close(dfd); return io_errno("unix socket: chmod", e);
    }
    if (listen(fd, 128) != 0) {
      int e = errno; unlinkat(dfd, cname, 0); close(fd); close(dfd); return io_errno("unix socket: listen", e);
    }
  }
  close(dfd);
  return alloc_fd_obj(listener_class, fd);
}

static int parse_u32_decimal(const char *s, size_t len, uint32_t *out) {
  if (len == 0 || len > 10) return 0;
  uint64_t v = 0;
  for (size_t i = 0; i < len; i++) {
    if (s[i] < '0' || s[i] > '9') return 0;
    v = v * 10 + (uint64_t)(s[i] - '0');
    if (v > UINT32_MAX) return 0;
  }
  *out = (uint32_t)v;
  return 1;
}

LEAN_EXPORT lean_obj_res hub_unix_listen_inherited(void) {
  pthread_once(&unix_classes_once, unix_classes_init);
  const char *pid_env = getenv("LISTEN_PID");
  if (pid_env == NULL || *pid_env == '\0') return lean_io_result_mk_ok(lean_box(0));
  uint32_t want_pid = 0;
  if (!parse_u32_decimal(pid_env, strlen(pid_env), &want_pid) || want_pid != (uint32_t)getpid())
    return lean_io_result_mk_ok(lean_box(0));
  const char *fds_env = getenv("LISTEN_FDS");
  uint32_t nfds = 0;
  if (fds_env == NULL || !parse_u32_decimal(fds_env, strlen(fds_env), &nfds) || nfds != 1)
    return io_err("unix socket: expected LISTEN_FDS=1");
  int fd = 3, dom = 0, stype = 0, acc = 0;
  socklen_t dlen = sizeof dom, tlen = sizeof stype, alen = sizeof acc;
  if (getsockopt(fd, SOL_SOCKET, SO_DOMAIN, &dom, &dlen) != 0 || dom != AF_UNIX ||
      getsockopt(fd, SOL_SOCKET, SO_TYPE, &stype, &tlen) != 0 || stype != SOCK_STREAM ||
      getsockopt(fd, SOL_SOCKET, SO_ACCEPTCONN, &acc, &alen) != 0 || acc == 0)
    return io_err("unix socket: inherited fd 3 is not a listening AF_UNIX stream socket");
  if (fcntl(fd, F_SETFD, FD_CLOEXEC) != 0)
    return io_errno("unix socket: fcntl", errno);
  unsetenv("LISTEN_PID");
  unsetenv("LISTEN_FDS");
  struct hub_unix_fd *h = malloc(sizeof *h);
  if (h == NULL) return io_err("unix socket: out of memory");
  atomic_init(&h->fd, fd);
  lean_object *ext = lean_alloc_external(listener_class, h);
  lean_object *some = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some, 0, ext);
  return lean_io_result_mk_ok(some);
}

LEAN_EXPORT lean_obj_res hub_unix_listener_close(b_lean_obj_arg l) {
  struct hub_unix_fd *h = (struct hub_unix_fd *)lean_get_external_data(l);
  int fd = atomic_exchange(&h->fd, -1);
  if (fd >= 0) close(fd);
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res hub_unix_accept(b_lean_obj_arg l) {
  pthread_once(&unix_classes_once, unix_classes_init);
  struct hub_unix_fd *h = (struct hub_unix_fd *)lean_get_external_data(l);
  for (;;) {
    int lfd = atomic_load(&h->fd);
    if (lfd < 0) return io_err("unix socket: listener closed");
    int cfd = accept4(lfd, NULL, NULL, SOCK_CLOEXEC);
    if (cfd >= 0) return alloc_fd_obj(stream_class, cfd);
    if (errno == EINTR || errno == ECONNABORTED) continue;
    return io_errno("unix socket: accept", errno);
  }
}

LEAN_EXPORT lean_obj_res hub_unix_stream_fd(b_lean_obj_arg s) {
  int fd = atomic_load(&((struct hub_unix_fd *)lean_get_external_data(s))->fd);
  return lean_io_result_mk_ok(lean_uint32_to_nat(fd < 0 ? 0u : (uint32_t)fd + 1u));
}

LEAN_EXPORT lean_obj_res hub_unix_stream_close(b_lean_obj_arg s) {
  struct hub_unix_fd *h = (struct hub_unix_fd *)lean_get_external_data(s);
  int fd = atomic_exchange(&h->fd, -1);
  if (fd >= 0) close(fd);
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res hub_unix_fd_read(uint32_t raw_fd, size_t max_bytes, uint32_t timeout_ms) {
  if (raw_fd > (uint32_t)INT_MAX) return io_err("unix socket: invalid fd");
  if (max_bytes == 0) max_bytes = 1;
  if (max_bytes > 1048576) max_bytes = 1048576;
  int64_t deadline = mono_ms() + (int64_t)timeout_ms;
  lean_object *buf = lean_alloc_sarray(1, 0, max_bytes);
  for (;;) {
    int pr = poll_wait((int)raw_fd, POLLIN, deadline);
    if (pr == 0) { lean_dec(buf); return io_err("timed out reading"); }
    if (pr < 0) { int e = errno; lean_dec(buf); return io_errno("unix socket: poll", e); }
    ssize_t n = recv((int)raw_fd, lean_sarray_cptr(buf), max_bytes, MSG_DONTWAIT);
    if (n < 0 && (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK)) continue;
    if (n < 0) {
      int e = errno;
      lean_dec(buf);
      return io_errno("unix socket: read", e);
    }
    lean_sarray_set_size(buf, (size_t)n);
    return lean_io_result_mk_ok(buf);
  }
}

LEAN_EXPORT lean_obj_res hub_unix_fd_write(uint32_t raw_fd, b_lean_obj_arg data, uint32_t timeout_ms) {
  if (raw_fd > (uint32_t)INT_MAX) return io_err("unix socket: invalid fd");
  const uint8_t *ptr = lean_sarray_cptr(data);
  size_t len = lean_sarray_size(data), off = 0;
  int64_t deadline = mono_ms() + (int64_t)timeout_ms;
  while (off < len) {
    int pr = poll_wait((int)raw_fd, POLLOUT, deadline);
    if (pr == 0) return io_err("timed out sending");
    if (pr < 0) return io_errno("unix socket: poll", errno);
    ssize_t n = send((int)raw_fd, ptr + off, len - off, MSG_NOSIGNAL | MSG_DONTWAIT);
    if (n < 0 && (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK)) continue;
    if (n <= 0) return io_errno("unix socket: write", n < 0 ? errno : EPIPE);
    off += (size_t)n;
  }
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res hub_unix_lookup_uid(b_lean_obj_arg spec) {
  const char *s = lean_string_cstr(spec);
  size_t len = lean_string_size(spec) - 1;
  if (!len || memchr(s, '\0', len)) return io_err("invalid user specification");
  uint32_t num = 0;
  if (parse_u32_decimal(s, len, &num)) return lean_io_result_mk_ok(lean_uint32_to_nat(num));
  size_t cap = 1024;
  while (cap <= 65536) {
    char *buf = malloc(cap);
    if (!buf) return io_err("out of memory");
    struct passwd pw, *res = NULL;
    int rc = getpwnam_r(s, &pw, buf, cap, &res);
    if (rc == 0 && res != NULL) {
      uint32_t uid = (uint32_t)res->pw_uid;
      free(buf);
      return lean_io_result_mk_ok(lean_uint32_to_nat(uid));
    }
    free(buf);
    if (rc == ERANGE) { cap *= 2; continue; }
    return io_err("unknown user");
  }
  return io_err("unknown user");
}

LEAN_EXPORT lean_obj_res hub_unix_lookup_gid(b_lean_obj_arg spec) {
  const char *s = lean_string_cstr(spec);
  size_t len = lean_string_size(spec) - 1;
  if (!len || memchr(s, '\0', len)) return io_err("invalid group specification");
  uint32_t num = 0;
  if (parse_u32_decimal(s, len, &num)) return lean_io_result_mk_ok(lean_uint32_to_nat(num));
  size_t cap = 1024;
  while (cap <= 65536) {
    char *buf = malloc(cap);
    if (!buf) return io_err("out of memory");
    struct group gr, *res = NULL;
    int rc = getgrnam_r(s, &gr, buf, cap, &res);
    if (rc == 0 && res != NULL) {
      uint32_t gid = (uint32_t)res->gr_gid;
      free(buf);
      return lean_io_result_mk_ok(lean_uint32_to_nat(gid));
    }
    free(buf);
    if (rc == ERANGE) { cap *= 2; continue; }
    return io_err("unknown group");
  }
  return io_err("unknown group");
}
