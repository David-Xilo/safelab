#define _GNU_SOURCE
#include <pthread.h>
#include <sys/socket.h>
#include <unistd.h>

#include "harness.h"

static void basic_io(void) {
    int sv[2] = {-1, -1};
    check(socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, sv) == 0, "socketpair");

    const char *msg = "GET /processes HTTP/1.1\r\nHost: localhost\r\n\r\n";
    lean_object *payload = bytes(msg, strlen(msg));
    check(is_ok(pkg_guard_fd_write((uint32_t)sv[0], payload, 2000)), "fd_write sends payload");
    lean_dec(payload);

    lean_object *r = pkg_guard_fd_read((uint32_t)sv[1], 1024, 2000);
    lean_object *got = ok_value(r, "fd_read receives payload");
    check(lean_sarray_size(got) == strlen(msg) &&
          memcmp(lean_sarray_cptr(got), msg, strlen(msg)) == 0,
          "fd_read matches sent bytes");
    lean_dec(r);

    /* Empty write succeeds without blocking. */
    lean_object *empty = bytes("", 0);
    check(is_ok(pkg_guard_fd_write((uint32_t)sv[0], empty, 500)), "fd_write empty succeeds");
    lean_dec(empty);

    /* Read times out cleanly when peer writes nothing. */
    check(fails_with(pkg_guard_fd_read((uint32_t)sv[1], 64, 30), "timed out reading"),
          "fd_read times out when idle");

    /* Closing peer produces clean EOF (empty ByteArray). */
    close(sv[0]);
    lean_object *eof_r = pkg_guard_fd_read((uint32_t)sv[1], 64, 2000);
    lean_object *eof_v = ok_value(eof_r, "fd_read returns ok on EOF");
    check(lean_sarray_size(eof_v) == 0, "fd_read EOF is empty");
    lean_dec(eof_r);

    /* Writing to closed peer fails with EPIPE / error (no SIGPIPE crash). */
    lean_object *more = bytes("x", 1);
    check(fails_with(pkg_guard_fd_write((uint32_t)sv[1], more, 500), "unix socket:"),
          "fd_write to closed peer fails cleanly");
    lean_dec(more);
    close(sv[1]);

    /* Invalid fd values refused before syscalls. */
    check(fails_with(pkg_guard_fd_read(0x80000000u, 16, 100), "invalid fd"),
          "fd_read rejects fd > INT_MAX");
    lean_object *one = bytes("a", 1);
    check(fails_with(pkg_guard_fd_write(0x80000000u, one, 100), "invalid fd"),
          "fd_write rejects fd > INT_MAX");
    lean_dec(one);

    /* Zero max_bytes clamps to 1 and reads a single byte cleanly. */
    int sv2[2] = {-1, -1};
    check(socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, sv2) == 0, "second socketpair");
    lean_object *ab = bytes("AB", 2);
    check(is_ok(pkg_guard_fd_write((uint32_t)sv2[0], ab, 1000)), "write AB");
    lean_dec(ab);
    lean_object *r1 = pkg_guard_fd_read((uint32_t)sv2[1], 0, 1000);
    lean_object *v1 = ok_value(r1, "fd_read max_bytes=0 clamps to 1");
    check(lean_sarray_size(v1) == 1 && lean_sarray_cptr(v1)[0] == 'A', "first byte A");
    lean_dec(r1);
    close(sv2[0]);
    close(sv2[1]);
}

#define THREADS 8
#define ROUNDS 50

static pthread_barrier_t barrier;

static void *worker(void *arg) {
    (void)arg;
    pthread_barrier_wait(&barrier);
    for (int i = 0; i < ROUNDS; i++) {
        int sv[2] = {-1, -1};
        if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, sv) != 0) return (void *)1;
        lean_object *p = bytes("ping", 4);
        int ok = is_ok(pkg_guard_fd_write((uint32_t)sv[0], p, 2000));
        lean_dec(p);
        if (!ok) {
            close(sv[0]);
            close(sv[1]);
            return (void *)2;
        }
        lean_object *r = pkg_guard_fd_read((uint32_t)sv[1], 16, 2000);
        int rok = lean_io_result_is_ok(r);
        if (rok) {
            lean_object *v = lean_io_result_get_value(r);
            rok = lean_sarray_size(v) == 4 && memcmp(lean_sarray_cptr(v), "ping", 4) == 0;
        }
        lean_dec(r);
        close(sv[0]);
        close(sv[1]);
        if (!rok) return (void *)3;
    }
    return NULL;
}

static void threads(void) {
    pthread_t t[THREADS];
    pthread_barrier_init(&barrier, NULL, THREADS);
    for (int i = 0; i < THREADS; i++)
        check(pthread_create(&t[i], NULL, worker, NULL) == 0, "create unix worker thread");
    for (int i = 0; i < THREADS; i++) {
        void *out = NULL;
        pthread_join(t[i], &out);
        check(out == NULL, "unix worker thread passed");
    }
    pthread_barrier_destroy(&barrier);
}

int main(int argc, char **argv) {
    int threaded = start(argc, argv, "unix_test");
    if (threaded) {
        threads();
    } else {
        basic_io();
    }
    return done();
}
