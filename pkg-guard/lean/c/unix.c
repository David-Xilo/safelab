/* Deadline-bounded AF_UNIX stream descriptor I/O for pkg-guard watch.
   Socket path pinning, directory/socket mode checks, and kernel SO_PEERCRED
   verification are owned by safehouse-core's Safehouse.UnixPeer. */
#define _GNU_SOURCE
#include <errno.h>
#include <lean/lean.h>
#include <limits.h>
#include <poll.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <time.h>

#include "common.h"

static lean_obj_res io_err_msg(const char *msg) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static lean_obj_res io_err_errno(const char *what, int err) {
    char buf[256];
    int n = snprintf(buf, sizeof buf, "%s: %s", what, strerror(err));
    if (n < 0 || (size_t)n >= sizeof buf || !is_valid_utf8((const uint8_t *)buf, (size_t)n)) {
        return io_err_msg(what);
    }
    return lean_io_result_mk_error(
        lean_mk_io_user_error(lean_mk_string_from_bytes(buf, (size_t)n)));
}

static int64_t mono_ms(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
    return (int64_t)ts.tv_sec * 1000 + (int64_t)(ts.tv_nsec / 1000000);
}

static int poll_wait(int fd, short events, int64_t deadline) {
    for (;;) {
        int64_t rem = deadline - mono_ms();
        if (rem <= 0) return 0;
        int wait_ms = rem > (int64_t)INT_MAX ? INT_MAX : (int)rem;
        struct pollfd pfd = { .fd = fd, .events = events, .revents = 0 };
        int rc = poll(&pfd, 1, wait_ms);
        if (rc < 0 && errno == EINTR) continue;
        return rc;
    }
}

LEAN_EXPORT lean_obj_res pkg_guard_fd_read(uint32_t raw_fd, size_t max_bytes, uint32_t timeout_ms) {
    if (raw_fd > (uint32_t)INT_MAX) return io_err_msg("unix socket: invalid fd");
    if (max_bytes == 0) max_bytes = 1;
    if (max_bytes > 1048576u) max_bytes = 1048576u;
    int64_t deadline = mono_ms() + (int64_t)timeout_ms;
    lean_object *buf = lean_alloc_sarray(1, 0, max_bytes);
    for (;;) {
        int pr = poll_wait((int)raw_fd, POLLIN, deadline);
        if (pr == 0) {
            lean_dec(buf);
            return io_err_msg("unix socket: timed out reading");
        }
        if (pr < 0) {
            int e = errno;
            lean_dec(buf);
            return io_err_errno("unix socket: poll", e);
        }
        ssize_t n = recv((int)raw_fd, lean_sarray_cptr(buf), max_bytes, MSG_DONTWAIT);
        if (n < 0 && (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK)) continue;
        if (n < 0) {
            int e = errno;
            lean_dec(buf);
            return io_err_errno("unix socket: read", e);
        }
        lean_sarray_set_size(buf, (size_t)n);
        return lean_io_result_mk_ok(buf);
    }
}

LEAN_EXPORT lean_obj_res pkg_guard_fd_write(uint32_t raw_fd, b_lean_obj_arg data,
                                            uint32_t timeout_ms) {
    if (raw_fd > (uint32_t)INT_MAX) return io_err_msg("unix socket: invalid fd");
    const uint8_t *ptr = lean_sarray_cptr(data);
    size_t len = lean_sarray_size(data);
    size_t off = 0;
    int64_t deadline = mono_ms() + (int64_t)timeout_ms;
    while (off < len) {
        int pr = poll_wait((int)raw_fd, POLLOUT, deadline);
        if (pr == 0) return io_err_msg("unix socket: timed out sending");
        if (pr < 0) return io_err_errno("unix socket: poll", errno);
        ssize_t n = send((int)raw_fd, ptr + off, len - off, MSG_NOSIGNAL | MSG_DONTWAIT);
        if (n < 0 && (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK)) continue;
        if (n <= 0) return io_err_errno("unix socket: write", n < 0 ? errno : EPIPE);
        off += (size_t)n;
    }
    return lean_io_result_mk_ok(lean_box(0));
}
