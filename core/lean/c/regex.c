/* A compiled PCRE2 pattern as a Lean object, and one match. Patterns come from
   Safehouse.Regex, which has already put them in the RE2 meaning. */
#define PCRE2_CODE_UNIT_WIDTH 8
#include <lean/lean.h>
#include <pcre2.h>
#include <pthread.h>
#include <stdlib.h>

static lean_external_class *code_class;
static pthread_once_t code_class_once = PTHREAD_ONCE_INIT;

static void code_finalize(void *code) { pcre2_code_free(code); }
static void code_foreach(void *code, b_lean_obj_arg fn) { (void)code; (void)fn; }
static void code_class_init(void) {
    code_class = lean_register_external_class(code_finalize, code_foreach);
}

/* Per-thread reusable PCRE2 match context and match data.
   Worker threads unlink and free their slot on thread exit via `tls_key`.
   Remaining live slots (including the main thread's) stay linked from `tls_head`
   until OS process teardown rather than running an exit destructor that could
   race with worker threads still redacting during `exit()`. */
struct regex_tls {
    pcre2_match_context *ctx;
    pcre2_match_data *data;
    uint32_t ovecsize;
    struct regex_tls *prev;
    struct regex_tls *next;
};

static pthread_key_t tls_key;
static pthread_once_t tls_once = PTHREAD_ONCE_INIT;
static pthread_mutex_t tls_mu = PTHREAD_MUTEX_INITIALIZER;
static struct regex_tls *tls_head = NULL;

static void regex_tls_free_node(struct regex_tls *t) {
    if (t->data != NULL) pcre2_match_data_free(t->data);
    if (t->ctx != NULL) pcre2_match_context_free(t->ctx);
    free(t);
}

static void regex_tls_destroy(void *p) {
    struct regex_tls *t = p;
    if (t == NULL) return;
    pthread_mutex_lock(&tls_mu);
    if (t->prev != NULL) t->prev->next = t->next;
    else if (tls_head == t) tls_head = t->next;
    if (t->next != NULL) t->next->prev = t->prev;
    t->prev = NULL;
    t->next = NULL;
    pthread_mutex_unlock(&tls_mu);
    regex_tls_free_node(t);
}

static void tls_key_init(void) {
    (void)pthread_key_create(&tls_key, regex_tls_destroy);
}

static struct regex_tls *get_regex_tls(uint32_t need) {
    pthread_once(&tls_once, tls_key_init);
    struct regex_tls *t = pthread_getspecific(tls_key);
    if (t == NULL) {
        t = calloc(1, sizeof *t);
        if (t == NULL) return NULL;
        t->ctx = pcre2_match_context_create(NULL);
        if (t->ctx == NULL) {
            free(t);
            return NULL;
        }
        uint32_t cap = need < 32 ? 32 : need;
        t->data = pcre2_match_data_create(cap, NULL);
        if (t->data == NULL) {
            pcre2_match_context_free(t->ctx);
            free(t);
            return NULL;
        }
        t->ovecsize = cap;
        pthread_mutex_lock(&tls_mu);
        t->next = tls_head;
        if (tls_head != NULL) tls_head->prev = t;
        tls_head = t;
        pthread_mutex_unlock(&tls_mu);
        if (pthread_setspecific(tls_key, t) != 0) {
            regex_tls_destroy(t);
            return NULL;
        }
    } else if (t->ovecsize < need) {
        pcre2_match_data *grown = pcre2_match_data_create(need, NULL);
        if (grown == NULL) return NULL;
        pcre2_match_data_free(t->data);
        t->data = grown;
        t->ovecsize = need;
    }
    return t;
}

static lean_obj_res except(unsigned tag, lean_object *value) {
    lean_object *res = lean_alloc_ctor(tag, 1, 0);
    lean_ctor_set(res, 0, value);
    return res;
}

/* Except String Code. UTF mode without UCP keeps \w, \d and \b ASCII, as in RE2. */
LEAN_EXPORT lean_obj_res safehouse_regex_compile(b_lean_obj_arg pattern) {
    int error;
    PCRE2_SIZE offset;
    pcre2_compile_context *context = pcre2_compile_context_create(NULL);
    if (context == NULL) return except(0, lean_mk_string("out of memory"));
    pcre2_set_newline(context, PCRE2_NEWLINE_LF);
    pcre2_code *code = pcre2_compile(
        (PCRE2_SPTR)lean_string_cstr(pattern), lean_string_size(pattern) - 1,
        PCRE2_UTF | PCRE2_DOLLAR_ENDONLY | PCRE2_NEVER_BACKSLASH_C,
        &error, &offset, context);
    pcre2_compile_context_free(context);
    if (code == NULL) {
        PCRE2_UCHAR text[120];
        pcre2_get_error_message(error, text, sizeof text);
        return except(0, lean_mk_string((const char *)text));
    }
    pthread_once(&code_class_once, code_class_init);
    return except(1, lean_alloc_external(code_class, code));
}

/* Hard resource caps per match call so hostile patterns/inputs fail closed promptly
   while linear scans over a 1 MiB page and long quoted/unquoted values (non-JIT PCRE2
   pushes one backtracking frame per repetition of alternation groups) still match
   identically to Go and Rust. */
#define SAFEHOUSE_REGEX_MAX_MATCH_LIMIT 10000000u
#define SAFEHOUSE_REGEX_DEPTH_LIMIT     65536u
#define SAFEHOUSE_REGEX_HEAP_LIMIT_KIB  8192u

/* Found: 0 none, 1 limit, 2 some with [start, end] per group; an unset group is past the
   text's end. Every failure but "no match" is limit, so that the caller fails closed. */
LEAN_EXPORT lean_obj_res safehouse_regex_find(b_lean_obj_arg code_obj, b_lean_obj_arg text,
                                              size_t start, uint32_t limit) {
    const pcre2_code *code = lean_get_external_data(code_obj);
    size_t len = lean_string_size(text) - 1;
    const uint8_t *buf = (const uint8_t *)lean_string_cstr(text);
    /* Fail closed on a zero step limit, an out-of-bounds offset, or a UTF-8 continuation byte. */
    if (limit == 0 || start > len || (start < len && (buf[start] & 0xC0) == 0x80)) {
        return lean_box(1);
    }
    uint32_t captures = 0;
    if (pcre2_pattern_info(code, PCRE2_INFO_CAPTURECOUNT, &captures) != 0) {
        return lean_box(1);
    }
    uint32_t groups = captures + 1;
    struct regex_tls *tls = get_regex_tls(groups);
    if (tls == NULL) return lean_box(1);

    uint32_t eff_limit = limit > SAFEHOUSE_REGEX_MAX_MATCH_LIMIT
        ? SAFEHOUSE_REGEX_MAX_MATCH_LIMIT : limit;
    uint32_t eff_depth = eff_limit < SAFEHOUSE_REGEX_DEPTH_LIMIT
        ? eff_limit : SAFEHOUSE_REGEX_DEPTH_LIMIT;
    pcre2_set_match_limit(tls->ctx, eff_limit);
    pcre2_set_depth_limit(tls->ctx, eff_depth);
    pcre2_set_heap_limit(tls->ctx, SAFEHOUSE_REGEX_HEAP_LIMIT_KIB);
    int rc = pcre2_match(code, (PCRE2_SPTR)buf, len, start, PCRE2_NO_UTF_CHECK,
                         tls->data, tls->ctx);
    if (rc == PCRE2_ERROR_NOMATCH) {
        return lean_box(0);
    }
    if (rc > 0) {
        size_t *ovector = pcre2_get_ovector_pointer(tls->data);
        if (ovector[0] <= ovector[1]) {
            uint32_t filled = 2 * (uint32_t)rc;
            lean_object *offsets = lean_alloc_array(2 * groups, 2 * groups);
            for (uint32_t i = 0; i < 2 * groups; i++) {
                size_t at = (i < filled && ovector[i] != PCRE2_UNSET) ? ovector[i] : len + 1;
                lean_array_set_core(offsets, i, lean_usize_to_nat(at));
            }
            lean_object *res = lean_alloc_ctor(2, 1, 0);
            lean_ctor_set(res, 0, offsets);
            return res;
        }
    }
    return lean_box(1);
}

/* Fold one UTF-8 character at `buf[*pos..len)` into ASCII lowercase byte `0..127`, or `128`
   if it maps to no ASCII character (`İ` U+0130 -> `'i'`, `K` U+212A -> `'k'`). */
static inline unsigned ac_next_byte(const uint8_t *buf, size_t len, size_t *pos) {
    size_t i = *pos;
    uint8_t raw = buf[i];
    if (raw < 128) {
        *pos = i + 1;
        return (raw >= 65 && raw <= 90) ? (unsigned)(raw + 32) : (unsigned)raw;
    }
    if (raw == 0xC4 && i + 1 < len && buf[i + 1] == 0xB0) {
        *pos = i + 2;
        return 'i';
    }
    if (raw == 0xE2 && i + 2 < len && buf[i + 1] == 0x84 && buf[i + 2] == 0xAA) {
        *pos = i + 3;
        return 'k';
    }
    *pos = i + 1;
    return 128;
}

/* Pure single-pass ASCII Aho-Corasick DFA scan returning Option (Array Nat) of
   deduplicated accepting state IDs, or none on invalid table or allocation failure
   so callers fail closed to running all keyword rules. */
LEAN_EXPORT lean_obj_res safehouse_ac_scan(b_lean_obj_arg trans_obj, b_lean_obj_arg has_out_obj,
                                           b_lean_obj_arg text_obj) {
    size_t num_states = lean_sarray_size(has_out_obj);
    size_t trans_len = lean_sarray_size(trans_obj);
    if (num_states == 0 || trans_len / 256 < num_states) {
        return lean_box(0);
    }
    const uint8_t *trans = lean_sarray_cptr(trans_obj);
    const uint8_t *has_out = lean_sarray_cptr(has_out_obj);
    const uint8_t *buf = (const uint8_t *)lean_string_cstr(text_obj);
    size_t len = lean_string_size(text_obj) - 1;

    uint32_t stack_hits[64];
    uint32_t *hits = stack_hits;
    size_t cap = 64, count = 0;
    size_t state = 0, pos = 0;
    int oom = 0;

    while (pos < len) {
        unsigned b = ac_next_byte(buf, len, &pos);
        if (b < 128) {
            size_t off = ((state << 7) | (size_t)b) << 1;
            size_t next = (size_t)trans[off] | ((size_t)trans[off + 1] << 8);
            state = next < num_states ? next : 0;
            if (has_out[state]) {
                uint32_t s = (uint32_t)state;
                int dup = 0;
                for (size_t k = 0; k < count; k++) {
                    if (hits[k] == s) {
                        dup = 1;
                        break;
                    }
                }
                if (!dup) {
                    if (count == cap) {
                        size_t new_cap = cap * 2;
                        uint32_t *grown = malloc(new_cap * sizeof(uint32_t));
                        if (grown == NULL) {
                            oom = 1;
                            break;
                        }
                        for (size_t k = 0; k < count; k++) grown[k] = hits[k];
                        if (hits != stack_hits) free(hits);
                        hits = grown;
                        cap = new_cap;
                    }
                    hits[count++] = s;
                }
            }
        } else {
            state = 0;
        }
    }
    if (oom) {
        if (hits != stack_hits) free(hits);
        return lean_box(0);
    }
    lean_object *arr = lean_alloc_array(count, count);
    for (size_t k = 0; k < count; k++) {
        lean_array_set_core(arr, k, lean_usize_to_nat(hits[k]));
    }
    if (hits != stack_hits) free(hits);
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, arr);
    return some;
}

/* Pure single-pass ASCII Aho-Corasick DFA predicate (true on first accepting state). */
LEAN_EXPORT uint8_t safehouse_ac_any(b_lean_obj_arg trans_obj, b_lean_obj_arg has_out_obj,
                                     b_lean_obj_arg text_obj) {
    size_t num_states = lean_sarray_size(has_out_obj);
    size_t trans_len = lean_sarray_size(trans_obj);
    if (num_states == 0 || trans_len / 256 < num_states) {
        return 0;
    }
    const uint8_t *trans = lean_sarray_cptr(trans_obj);
    const uint8_t *has_out = lean_sarray_cptr(has_out_obj);
    const uint8_t *buf = (const uint8_t *)lean_string_cstr(text_obj);
    size_t len = lean_string_size(text_obj) - 1;
    size_t state = 0, pos = 0;
    while (pos < len) {
        unsigned b = ac_next_byte(buf, len, &pos);
        if (b < 128) {
            size_t off = ((state << 7) | (size_t)b) << 1;
            size_t next = (size_t)trans[off] | ((size_t)trans[off + 1] << 8);
            state = next < num_states ? next : 0;
            if (has_out[state]) return 1;
        } else {
            state = 0;
        }
    }
    return 0;
}
