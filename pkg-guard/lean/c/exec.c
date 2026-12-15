#include <lean/lean.h>
#include <errno.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#include "common.h"

extern char **environ;

static lean_obj_res io_error(int e) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(strerror(e))));
}

static bool same_env_key(const char *a, const char *b) {
    const char *eq = strchr(b, '=');
    if (eq == NULL || eq == b) return false;
    size_t key_len = (size_t)(eq - b);
    return strncmp(a, b, key_len) == 0 && a[key_len] == '=';
}

static bool key_in_extra(const char *entry, b_lean_obj_arg extra_env, size_t from, size_t extra_n) {
    for (size_t j = from; j < extra_n; j++) {
        const char *kv = lean_string_cstr(lean_array_get_core(extra_env, j));
        if (same_env_key(entry, kv)) return true;
    }
    return false;
}

/* Replaces this process with `path`, given `args` as its argv and this environment plus
 * `extra_env` (`KEY=VALUE` overrides). Returns only when execv/execve fails. */
LEAN_EXPORT lean_obj_res pkg_guard_execv(b_lean_obj_arg path, b_lean_obj_arg args,
                                         b_lean_obj_arg extra_env) {
    if (has_nul(path)) return io_error(EINVAL);
    size_t n = lean_array_size(args);
    size_t extra_n = lean_array_size(extra_env);
    for (size_t j = 0; j < extra_n; j++) {
        b_lean_obj_arg entry = lean_array_get_core(extra_env, j);
        if (has_nul(entry)) return io_error(EINVAL);
        const char *kv = lean_string_cstr(entry);
        const char *eq = strchr(kv, '=');
        if (eq == NULL || eq == kv) return io_error(EINVAL);
    }
    if (n > SIZE_MAX - 1) return io_error(ENOMEM);
    char **argv = calloc(n + 1, sizeof(char *));
    if (argv == NULL) return io_error(ENOMEM);
    for (size_t i = 0; i < n; i++) {
        b_lean_obj_arg arg = lean_array_get_core(args, i);
        if (has_nul(arg)) {
            free(argv);
            return io_error(EINVAL);
        }
        argv[i] = (char *)lean_string_cstr(arg);
    }
    argv[n] = NULL;
    if (extra_n == 0) {
        execv(lean_string_cstr(path), argv);
        int e = errno;
        free(argv);
        return io_error(e);
    }
    size_t kept = 0;
    if (environ != NULL) {
        for (size_t i = 0; environ[i] != NULL; i++) {
            if (!key_in_extra(environ[i], extra_env, 0, extra_n)) kept++;
        }
    }
    size_t added = 0;
    for (size_t j = 0; j < extra_n; j++) {
        const char *kv = lean_string_cstr(lean_array_get_core(extra_env, j));
        if (!key_in_extra(kv, extra_env, j + 1, extra_n)) added++;
    }
    if (kept > SIZE_MAX - added - 1) {
        free(argv);
        return io_error(ENOMEM);
    }
    char **envp = calloc(kept + added + 1, sizeof(char *));
    if (envp == NULL) {
        free(argv);
        return io_error(ENOMEM);
    }
    size_t pos = 0;
    if (environ != NULL) {
        for (size_t i = 0; environ[i] != NULL; i++) {
            if (!key_in_extra(environ[i], extra_env, 0, extra_n)) envp[pos++] = environ[i];
        }
    }
    for (size_t j = 0; j < extra_n; j++) {
        const char *kv = lean_string_cstr(lean_array_get_core(extra_env, j));
        if (!key_in_extra(kv, extra_env, j + 1, extra_n)) envp[pos++] = (char *)kv;
    }
    envp[pos] = NULL;
    execve(lean_string_cstr(path), argv, envp);
    int e = errno;
    free(envp);
    free(argv);
    return io_error(e);
}

/* A tool on PATH: target exists (following symlinks), is a regular file, and is executable by
 * this user. */
LEAN_EXPORT lean_obj_res pkg_guard_executable(b_lean_obj_arg path) {
    if (has_nul(path)) return lean_io_result_mk_ok(lean_box(0));
    const char *p = lean_string_cstr(path);
    struct stat st;
    int ok = stat(p, &st) == 0 && S_ISREG(st.st_mode) && access(p, X_OK) == 0;
    return lean_io_result_mk_ok(lean_box(ok ? 1 : 0));
}

/* Whether the path itself is a symlink; a missing path is not. */
LEAN_EXPORT lean_obj_res pkg_guard_is_symlink(b_lean_obj_arg path) {
    if (has_nul(path)) return lean_io_result_mk_ok(lean_box(0));
    struct stat st;
    int ok = lstat(lean_string_cstr(path), &st) == 0 && S_ISLNK(st.st_mode);
    return lean_io_result_mk_ok(lean_box(ok ? 1 : 0));
}

/* Whether anything, a dangling symlink included, is at the path. */
LEAN_EXPORT lean_obj_res pkg_guard_lexists(b_lean_obj_arg path) {
    if (has_nul(path)) return lean_io_result_mk_ok(lean_box(0));
    struct stat st;
    return lean_io_result_mk_ok(lean_box(lstat(lean_string_cstr(path), &st) == 0 ? 1 : 0));
}

LEAN_EXPORT lean_obj_res pkg_guard_symlink(b_lean_obj_arg target, b_lean_obj_arg link) {
    if (has_nul(target) || has_nul(link)) return io_error(EINVAL);
    if (symlink(lean_string_cstr(target), lean_string_cstr(link)) != 0) return io_error(errno);
    return lean_io_result_mk_ok(lean_box(0));
}

#ifndef PKG_GUARD_BUILD_COMMIT
#define PKG_GUARD_BUILD_COMMIT "unknown"
#endif

LEAN_EXPORT lean_obj_res pkg_guard_build_commit(lean_object *unit) {
    (void)unit;
    return lean_mk_string(PKG_GUARD_BUILD_COMMIT);
}
