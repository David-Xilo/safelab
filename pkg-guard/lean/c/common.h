#ifndef PKG_GUARD_COMMON_H
#define PKG_GUARD_COMMON_H

#include <lean/lean.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

static inline bool has_nul(b_lean_obj_arg s) {
    size_t sz = lean_string_size(s);
    if (sz == 0) return false;
    return strlen(lean_string_cstr(s)) + 1 != sz;
}

static inline bool is_valid_utf8(const uint8_t *s, size_t len) {
    size_t i = 0;
    while (i < len) {
        uint8_t c = s[i];
        if (c < 0x80) {
            i++;
        } else if (c >= 0xc2 && c <= 0xdf) {
            if (i + 1 >= len || (s[i + 1] & 0xc0) != 0x80) return false;
            i += 2;
        } else if (c >= 0xe0 && c <= 0xef) {
            if (i + 2 >= len) return false;
            uint8_t b1 = s[i + 1], b2 = s[i + 2];
            if ((b1 & 0xc0) != 0x80 || (b2 & 0xc0) != 0x80) return false;
            if (c == 0xe0 && b1 < 0xa0) return false;
            if (c == 0xed && b1 >= 0xa0) return false;
            i += 3;
        } else if (c >= 0xf0 && c <= 0xf4) {
            if (i + 3 >= len) return false;
            uint8_t b1 = s[i + 1], b2 = s[i + 2], b3 = s[i + 3];
            if ((b1 & 0xc0) != 0x80 || (b2 & 0xc0) != 0x80 || (b3 & 0xc0) != 0x80) return false;
            if (c == 0xf0 && b1 < 0x90) return false;
            if (c == 0xf4 && b1 > 0x8f) return false;
            i += 4;
        } else {
            return false;
        }
    }
    return true;
}

/* Internal test-visible helpers (not LEAN_EXPORT). */
uint64_t pkg_guard_tsv_siphash24(const uint8_t *p, size_t n, uint64_t k0, uint64_t k1);
void pkg_guard_tsv_hash_seed(uint64_t *k0, uint64_t *k1);
bool pkg_guard_curl_ipv6_disallowed(const uint8_t b[16]);

#endif
