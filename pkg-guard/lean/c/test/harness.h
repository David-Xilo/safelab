#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "ir-protos.h"

static _Atomic int checks = 0;
static const char *dir;
static const char *harness;

static inline void check(int ok, const char *what) {
    if (!ok) {
        fprintf(stderr, "%s: failed: %s\n", harness, what);
        exit(1);
    }
    checks++;
}

static inline char *path_in(char *buf, const char *name) {
    snprintf(buf, PATH_MAX, "%s/%s", dir, name);
    return buf;
}

#define at(name) path_in((char[PATH_MAX]){0}, (name))

static inline lean_object *str(const char *s) { return lean_mk_string(s); }

static inline lean_object *bytes(const char *s, size_t n) {
    lean_object *b = lean_alloc_sarray(1, n, n);
    memcpy(lean_sarray_cptr(b), s, n);
    return b;
}

static inline lean_object *ok_value(b_lean_obj_arg r, const char *what) {
    check(lean_io_result_is_ok(r), what);
    return lean_io_result_get_value(r);
}

static inline int is_ok(lean_obj_arg r) {
    int ok = lean_io_result_is_ok(r);
    lean_dec(r);
    return ok;
}

static inline int fails_with(lean_obj_arg r, const char *part) {
    int ok = lean_io_result_is_error(r) &&
             strstr(lean_string_cstr(lean_ctor_get(lean_io_result_get_error(r), 0)), part) != NULL;
    lean_dec(r);
    return ok;
}

static inline int answer(lean_obj_arg r) {
    int out = lean_io_result_is_ok(r) ? (int)lean_unbox(lean_io_result_get_value(r)) : -1;
    lean_dec(r);
    return out;
}

static inline size_t slurp(const char *path, char *buf, size_t cap) {
    FILE *f = fopen(path, "rb");
    if (f == NULL) {
        buf[0] = 0;
        return 0;
    }
    size_t n = fread(buf, 1, cap - 1, f);
    fclose(f);
    buf[n] = 0;
    return n;
}

static inline void spit(const char *path, const char *text) {
    FILE *f = fopen(path, "wb");
    check(f != NULL && fputs(text, f) >= 0 && fclose(f) == 0, "write a fixture file");
}

static inline int start(int argc, char **argv, const char *name) {
    harness = name;
    if (argc < 2) {
        fprintf(stderr, "usage: %s DIR [threads]\n", name);
        exit(2);
    }
    dir = argv[1];
    return argc > 2 && strcmp(argv[2], "threads") == 0;
}

static inline int done(void) {
    printf("%s: %d checks passed\n", harness, (int)checks);
    return 0;
}
