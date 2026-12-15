#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static _Noreturn void die(const char *what) {
    fprintf(stderr, "lean_stub: %s\n", what);
    abort();
}

void lean_notify_assert(const char *file_name, int line, const char *condition) {
    fprintf(stderr, "lean_stub: assertion %s at %s:%d\n", condition, file_name, line);
    abort();
}

void lean_internal_panic_overflow(void) { die("size overflow"); }

lean_object *lean_alloc_small_object_core(unsigned sz) {
    lean_object *o = calloc(1, sz);
    if (o == NULL) die("out of memory");
    o->m_cs_sz = sz;
    return o;
}

lean_object *lean_alloc_object(size_t sz) {
    lean_object *o = calloc(1, sz);
    if (o == NULL) die("out of memory");
    return o;
}

static void free_object(lean_object *o) {
    uint8_t tag = lean_ptr_tag(o);
    if (tag <= LeanMaxCtorTag) {
        for (unsigned i = 0; i < lean_ctor_num_objs(o); i++) lean_dec(lean_ctor_get(o, i));
    } else if (tag == LeanArray) {
        for (size_t i = 0; i < lean_array_size(o); i++) lean_dec(lean_array_get_core(o, i));
    } else if (tag == LeanExternal) {
        lean_external_object *e = lean_to_external(o);
        e->m_class->m_finalize(e->m_data);
    } else if (tag != LeanScalarArray && tag != LeanString && tag != LeanMPZ) {
        die("free of an object kind the stub never makes");
    }
    free(o);
}

void lean_dec_ref_cold(lean_object *o) {
    if (o->m_rc != 1) die("shared object freed");
    free_object(o);
}

lean_external_class *lean_register_external_class(lean_external_finalize_proc fin,
                                                  lean_external_foreach_proc each) {
    lean_external_class *c = malloc(sizeof *c);
    if (c == NULL) die("out of memory");
    c->m_finalize = fin;
    c->m_foreach = each;
    return c;
}

typedef struct {
    lean_object header;
    uint64_t value;
} big_nat;

lean_obj_res lean_big_uint64_to_nat(uint64_t n) {
    big_nat *o = (big_nat *)lean_alloc_object(sizeof(big_nat));
    lean_set_st_header(&o->header, LeanMPZ, 0);
    o->value = n;
    return &o->header;
}

static size_t utf8_length(const unsigned char *s, size_t n) {
    size_t i = 0, chars = 0;
    while (i < n) {
        unsigned char c = s[i];
        size_t len = c < 0x80 ? 1 : c >= 0xC2 && c <= 0xDF ? 2 : c >= 0xE0 && c <= 0xEF ? 3
                   : c >= 0xF0 && c <= 0xF4 ? 4 : 0;
        if (len == 0 || i + len > n) die("string is not UTF-8");
        for (size_t k = 1; k < len; k++)
            if ((s[i + k] & 0xC0) != 0x80) die("string is not UTF-8");
        if ((c == 0xE0 && s[i + 1] < 0xA0) || (c == 0xED && s[i + 1] > 0x9F) ||
            (c == 0xF0 && s[i + 1] < 0x90) || (c == 0xF4 && s[i + 1] > 0x8F))
            die("string is not UTF-8");
        i += len;
        chars++;
    }
    return chars;
}

lean_obj_res lean_mk_string_from_bytes(char const *s, size_t sz) {
    size_t length = utf8_length((const unsigned char *)s, sz);
    lean_object *o = lean_alloc_object(sizeof(lean_string_object) + sz + 1);
    lean_set_st_header(o, LeanString, 0);
    lean_string_object *str = (lean_string_object *)o;
    str->m_size = sz + 1;
    str->m_capacity = sz + 1;
    str->m_length = length;
    memcpy(str->m_data, s, sz);
    str->m_data[sz] = 0;
    return o;
}

lean_obj_res lean_mk_string(char const *s) { return lean_mk_string_from_bytes(s, strlen(s)); }

lean_obj_res lean_mk_io_user_error(lean_obj_arg str) {
    lean_object *e = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(e, 0, str);
    return e;
}

lean_object *lean_array_push(lean_object *a, lean_object *v) {
    size_t n = lean_array_size(a);
    if (lean_is_exclusive(a) && n < lean_array_capacity(a)) {
        lean_array_cptr(a)[n] = v;
        lean_to_array(a)->m_size = n + 1;
        return a;
    }
    lean_object *b = lean_alloc_array(n + 1, 2 * n + 1);
    for (size_t i = 0; i < n; i++) {
        lean_object *x = lean_array_get_core(a, i);
        lean_inc(x);
        lean_array_cptr(b)[i] = x;
    }
    lean_array_cptr(b)[n] = v;
    lean_dec(a);
    return b;
}
