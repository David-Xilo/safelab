/* SHA-1, SHA-256, HMAC-SHA-256 and a constant-time compare from the libcrypto the
   toolchain links into every executable. It ships no headers, so the prototypes are
   here: OpenSSL has kept these four stable across its major versions. */
#include <lean/lean.h>
#include <stddef.h>
#include <string.h>

typedef struct evp_md_st EVP_MD;
unsigned char *SHA1(const unsigned char *data, size_t len, unsigned char *out);
unsigned char *SHA256(const unsigned char *data, size_t len, unsigned char *out);
const EVP_MD *EVP_sha256(void);
unsigned char *HMAC(const EVP_MD *md, const void *key, int key_len, const unsigned char *data,
                    size_t len, unsigned char *out, unsigned int *out_len);
int CRYPTO_memcmp(const void *a, const void *b, size_t len);

static lean_obj_res digest_array(size_t len) {
    lean_object *out = lean_alloc_sarray(1, len, len);
    if (len > 0) memset(lean_sarray_cptr(out), 0, len);
    return out;
}

LEAN_EXPORT lean_obj_res safehouse_sha1(b_lean_obj_arg data) {
    lean_object *out = digest_array(20);
    if (SHA1(lean_sarray_cptr(data), lean_sarray_size(data), lean_sarray_cptr(out)) == NULL) {
        memset(lean_sarray_cptr(out), 0, 20);
        lean_sarray_set_size(out, 0);
    }
    return out;
}

LEAN_EXPORT lean_obj_res safehouse_sha256(b_lean_obj_arg data) {
    lean_object *out = digest_array(32);
    if (SHA256(lean_sarray_cptr(data), lean_sarray_size(data), lean_sarray_cptr(out)) == NULL) {
        memset(lean_sarray_cptr(out), 0, 32);
        lean_sarray_set_size(out, 0);
    }
    return out;
}

/* A key longer than an int holds never occurs: keys here are 32 bytes or a 256-byte token.
   It gives an empty result, which verifies nothing. */
LEAN_EXPORT lean_obj_res safehouse_hmac_sha256(b_lean_obj_arg key, b_lean_obj_arg data) {
    size_t key_len = lean_sarray_size(key);
    if (key_len > 0x7fffffff) return digest_array(0);
    const EVP_MD *md = EVP_sha256();
    if (md == NULL) return digest_array(0);
    lean_object *out = digest_array(32);
    unsigned int out_len = 32;
    if (HMAC(md, lean_sarray_cptr(key), (int)key_len, lean_sarray_cptr(data),
             lean_sarray_size(data), lean_sarray_cptr(out), &out_len) == NULL ||
        out_len != 32) {
        memset(lean_sarray_cptr(out), 0, 32);
        lean_sarray_set_size(out, 0);
    }
    return out;
}

/* Empty slices never match, so a failed (empty) digest cannot verify against another. */
LEAN_EXPORT uint8_t safehouse_ct_eq(b_lean_obj_arg a, b_lean_obj_arg b) {
    size_t len = lean_sarray_size(a);
    if (len == 0 || len != lean_sarray_size(b)) return 0;
    return CRYPTO_memcmp(lean_sarray_cptr(a), lean_sarray_cptr(b), len) == 0;
}
