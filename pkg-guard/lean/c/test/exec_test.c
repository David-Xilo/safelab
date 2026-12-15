#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#include "harness.h"

typedef lean_object *(*test_fn)(lean_object *);

static int ask(test_fn f, const char *path) {
    lean_object *p = str(path);
    int out = answer(f(p));
    lean_dec(p);
    return out;
}

static void setup(void) {
    spit(at("tool"), "#!/bin/sh\nexit 7\n");
    check(chmod(at("tool"), 0700) == 0, "an executable");
    spit(at("envtool"),
         "#!/bin/sh\nprintf '%s|%s|%s\\n' \"$PKG_GUARD_TEST_ENV\" \"$PKG_GUARD_TEST_DUP\" \"$PKG_GUARD_TEST_KEEP\" > \"$1\"\n");
    check(chmod(at("envtool"), 0700) == 0, "an env reporting executable");
    spit(at("plain"), "x\n");
    check(chmod(at("plain"), 0600) == 0, "a plain file");
    check(symlink(at("tool"), at("link")) == 0, "a link");
    check(symlink(at("missing"), at("dangling")) == 0, "a dangling link");
    check(mkfifo(at("fifo"), 0700) == 0, "a 0700 FIFO");
}

static void tests(void) {
    check(ask(pkg_guard_executable, at("tool")) == 1, "executable: a 0700 file");
    check(ask(pkg_guard_executable, at("link")) == 1, "executable: a link to one");
    check(ask(pkg_guard_executable, at("plain")) == 0, "executable: a 0600 file is not");
    check(ask(pkg_guard_executable, dir) == 0, "executable: a folder is not");
    check(ask(pkg_guard_executable, at("fifo")) == 0, "executable: a 0700 FIFO is not");
    check(ask(pkg_guard_executable, at("missing")) == 0, "executable: a missing path is not");
    check(ask(pkg_guard_executable, at("dangling")) == 0, "executable: a dangling link is not");
    check(ask(pkg_guard_is_symlink, at("link")) == 1, "is_symlink: a link");
    check(ask(pkg_guard_is_symlink, at("dangling")) == 1, "is_symlink: a dangling link");
    check(ask(pkg_guard_is_symlink, at("tool")) == 0, "is_symlink: a file is not");
    check(ask(pkg_guard_is_symlink, at("missing")) == 0, "is_symlink: a missing path is not");
    check(ask(pkg_guard_lexists, at("dangling")) == 1, "lexists: a dangling link");
    check(ask(pkg_guard_lexists, at("tool")) == 1, "lexists: a file");
    check(ask(pkg_guard_lexists, at("missing")) == 0, "lexists: a missing path");
    lean_object *nul = lean_mk_string_from_bytes("a\0b", 3);
    check(answer(pkg_guard_executable(nul)) == 0 && answer(pkg_guard_is_symlink(nul)) == 0 &&
          answer(pkg_guard_lexists(nul)) == 0, "a NUL in a path is false");
    lean_object *target = str(at("tool")), *made = str(at("made"));
    check(is_ok(pkg_guard_symlink(target, made)), "symlink");
    check(ask(pkg_guard_is_symlink, at("made")) == 1, "symlink makes a link");
    check(fails_with(pkg_guard_symlink(target, made), "File exists"), "symlink over a path fails");
    check(fails_with(pkg_guard_symlink(nul, made), "Invalid argument"), "symlink refuses a NUL");
    lean_dec(made);
    lean_dec(target);
    lean_dec(nul);
}

static void commit(void) {
    lean_object *c = pkg_guard_build_commit(lean_box(0));
    check(strcmp(lean_string_cstr(c), "unknown") == 0,
          "build_commit is unknown when the build names no commit");
    lean_dec(c);
}

static lean_object *argv_of(const char *first, lean_object *second) {
    lean_object *a = lean_alloc_array(0, 2);
    a = lean_array_push(a, str(first));
    if (second != NULL) a = lean_array_push(a, second);
    return a;
}

static lean_object *env_empty(void) { return lean_alloc_array(0, 0); }

static lean_object *env_one(lean_object *first) {
    lean_object *a = lean_alloc_array(0, 1);
    return lean_array_push(a, first);
}

static void execs(void) {
    lean_object *empty = env_empty();
    lean_object *missing = str(at("missing"));
    lean_object *args = argv_of("missing", NULL);
    check(fails_with(pkg_guard_execv(missing, args, empty), "No such file"), "execv of a missing path");
    lean_object *nul = lean_mk_string_from_bytes("a\0b", 3);
    check(fails_with(pkg_guard_execv(nul, args, empty), "Invalid argument"), "execv refuses a NUL path");
    lean_object *tool = str(at("tool"));
    lean_object *bad = argv_of("tool", lean_mk_string_from_bytes("a\0b", 3));
    check(fails_with(pkg_guard_execv(tool, bad, empty), "Invalid argument"), "execv refuses a NUL arg");
    lean_object *env_nul = env_one(lean_mk_string_from_bytes("K=a\0b", 5));
    check(fails_with(pkg_guard_execv(tool, args, env_nul), "Invalid argument"), "execv refuses a NUL env");
    lean_object *env_noeq = env_one(str("NOEQ"));
    check(fails_with(pkg_guard_execv(tool, args, env_noeq), "Invalid argument"), "execv refuses env without =");
    lean_object *env_empty_key = env_one(str("=val"));
    check(fails_with(pkg_guard_execv(tool, args, env_empty_key), "Invalid argument"), "execv refuses empty env key");
    lean_object *good = argv_of("tool", str("arg"));
    fflush(NULL);
    pid_t child = fork();
    if (child == 0) {
        lean_dec(pkg_guard_execv(tool, good, empty));
        _exit(99);
    }
    check(child > 0, "fork");
    int status = 0;
    check(waitpid(child, &status, 0) == child && WIFEXITED(status) && WEXITSTATUS(status) == 7,
          "execv runs the tool in this process");

    lean_object *envtool = str(at("envtool"));
    lean_object *envout_path = str(at("env.out"));
    lean_object *envargs = argv_of("envtool", envout_path);
    lean_object *extra = lean_alloc_array(0, 3);
    extra = lean_array_push(extra, str("PKG_GUARD_TEST_ENV=hello-72h"));
    extra = lean_array_push(extra, str("PKG_GUARD_TEST_DUP=first"));
    extra = lean_array_push(extra, str("PKG_GUARD_TEST_DUP=second"));
    fflush(NULL);
    pid_t child2 = fork();
    if (child2 == 0) {
        setenv("PKG_GUARD_TEST_ENV", "old", 1);
        setenv("PKG_GUARD_TEST_KEEP", "kept", 1);
        lean_dec(pkg_guard_execv(envtool, envargs, extra));
        _exit(98);
    }
    check(child2 > 0, "fork for execve");
    int status2 = 0;
    check(waitpid(child2, &status2, 0) == child2 && WIFEXITED(status2) && WEXITSTATUS(status2) == 0,
          "execve runs the tool with extra env");
    char got[128];
    slurp(at("env.out"), got, sizeof got);
    check(strcmp(got, "hello-72h|second|kept\n") == 0, "execve replaces and adds env entries");

    lean_dec(extra);
    lean_dec(envargs);
    lean_dec(envtool);
    lean_dec(good);
    lean_dec(env_empty_key);
    lean_dec(env_noeq);
    lean_dec(env_nul);
    lean_dec(bad);
    lean_dec(tool);
    lean_dec(nul);
    lean_dec(args);
    lean_dec(missing);
    lean_dec(empty);
}

#define THREADS 16
#define ROUNDS 200

static char tool_path[PATH_MAX];
static char link_path[PATH_MAX];
static pthread_barrier_t barrier;

static void *worker(void *arg) {
    (void)arg;
    pthread_barrier_wait(&barrier);
    for (int i = 0; i < ROUNDS; i++) {
        if (ask(pkg_guard_executable, tool_path) != 1 || ask(pkg_guard_is_symlink, link_path) != 1 ||
            ask(pkg_guard_lexists, link_path) != 1)
            return (void *)1;
    }
    return NULL;
}

static void threads(void) {
    pthread_t t[THREADS];
    snprintf(tool_path, sizeof tool_path, "%s/tool", dir);
    snprintf(link_path, sizeof link_path, "%s/link", dir);
    pthread_barrier_init(&barrier, NULL, THREADS);
    for (int i = 0; i < THREADS; i++)
        check(pthread_create(&t[i], NULL, worker, NULL) == 0, "a thread");
    for (int i = 0; i < THREADS; i++) {
        void *out = NULL;
        pthread_join(t[i], &out);
        check(out == NULL, "every thread gets the same answers");
    }
    pthread_barrier_destroy(&barrier);
}

int main(int argc, char **argv) {
    int threaded = start(argc, argv, "exec_test");
    setup();
    if (threaded) {
        threads();
    } else {
        tests();
        execs();
        commit();
    }
    return done();
}
