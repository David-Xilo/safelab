#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <sys/stat.h>
#include <unistd.h>

#include "../common.h"
#include "harness.h"

#define BIG_LINES 5000
#define LONG_VALUE 10000

static char big_path[PATH_MAX];
static char small_path[PATH_MAX];
static char lock_path[PATH_MAX];

static mode_t mode_of(const char *path) {
    struct stat st;
    check(lstat(path, &st) == 0, "lstat");
    return st.st_mode & 07777;
}

static size_t lines_for(const char *path, const char *key, size_t *first_len) {
    lean_object *p = str(path), *k = str(key);
    lean_object *r = pkg_guard_tsv_lookup(p, k);
    lean_object *a = ok_value(r, "tsv_lookup answers");
    size_t n = lean_array_size(a);
    if (first_len != NULL)
        *first_len = n == 0 ? 0 : lean_string_size(lean_array_get_core(a, 0)) - 1;
    lean_dec(r);
    lean_dec(k);
    lean_dec(p);
    return n;
}

static int lookup_fails(const char *path, const char *key, const char *part) {
    lean_object *p = str(path), *k = str(key);
    int out = fails_with(pkg_guard_tsv_lookup(p, k), part);
    lean_dec(k);
    lean_dec(p);
    return out;
}

static void setup(void) {
    lean_object *p = str(at("index"));
    lean_object *text = bytes("a\t1\nb\t1\nb\t2\nc\t3\n", 16);
    check(is_ok(pkg_guard_write_atomic(p, text)), "write_atomic the index");
    lean_dec(text);
    lean_dec(p);
    check(symlink(at("index"), at("link")) == 0, "a link");
    check(mkfifo(at("fifo"), 0600) == 0, "a FIFO");
    spit(at("crlf"), "a\t1\r\nb\t2");
    spit(at("bad"), "j\t1\nk\t\xff\n");
    spit(at("empty"), "");
    FILE *f = fopen(big_path, "wb");
    check(f != NULL, "open the big index");
    for (int i = 0; i < BIG_LINES; i++) {
        fprintf(f, "k%05d\t", i);
        if (i == 2500)
            for (int j = 0; j < LONG_VALUE; j++) fputc('v', f);
        else
            fputs("v", f);
        fputc('\n', f);
    }
    check(fclose(f) == 0, "close the big index");
}

static void writes(void) {
    char buf[64];
    check(slurp(at("index"), buf, sizeof buf) == 16 && memcmp(buf, "a\t1\n", 4) == 0,
          "write_atomic writes the bytes");
    check(mode_of(at("index")) == 0600, "write_atomic leaves mode 0600");
    lean_object *x = bytes("x\n", 2);
    lean_object *missing = str(at("no-folder/index"));
    check(fails_with(pkg_guard_write_atomic(missing, x), "No such file"),
          "write_atomic into a missing folder fails");
    lean_object *nul = lean_mk_string_from_bytes("a\0b", 3);
    check(fails_with(pkg_guard_write_atomic(nul, x), "NUL"), "write_atomic refuses a NUL");
    check(fails_with(pkg_guard_append_sync(nul, x), "NUL"), "append_sync refuses a NUL");
    lean_object *log = str(at("log"));
    check(is_ok(pkg_guard_append_sync(log, x)), "append_sync creates");
    check(is_ok(pkg_guard_append_sync(log, x)), "append_sync appends");
    check(slurp(at("log"), buf, sizeof buf) == 4 && strcmp(buf, "x\nx\n") == 0,
          "append_sync keeps both writes");
    check(mode_of(at("log")) == 0600, "append_sync creates mode 0600");
    lean_object *link = str(at("link"));
    check(fails_with(pkg_guard_append_sync(link, x), "symbolic links"),
          "append_sync does not follow a link");
    check(slurp(at("index"), buf, sizeof buf) == 16, "the link's target is unchanged");
    lean_dec(link);
    lean_dec(log);
    lean_dec(nul);
    lean_dec(missing);
    lean_dec(x);
}

static void locks(void) {
    spit(at("lock"), "");
    check(chmod(at("lock"), 0644) == 0, "a 0644 lock file");
    lean_object *p = str(at("lock"));
    lean_object *r = pkg_guard_lock_open(p, 1);
    lean_object *h = ok_value(r, "lock_open exclusive");
    check(mode_of(at("lock")) == 0600, "lock_open sets mode 0600");
    check(is_ok(pkg_guard_lock_close(h)), "lock_close");
    check(is_ok(pkg_guard_lock_close(h)), "lock_close twice");
    lean_dec(r);
    lean_object *r1 = pkg_guard_lock_open(p, 0), *r2 = pkg_guard_lock_open(p, 0);
    check(lean_io_result_is_ok(r1) && lean_io_result_is_ok(r2), "two shared locks at once");
    lean_dec(r1);
    lean_dec(r2);
    lean_object *fresh = str(at("fresh-lock"));
    check(is_ok(pkg_guard_lock_open(fresh, 0)), "lock_open creates");
    check(mode_of(at("fresh-lock")) == 0600, "lock_open creates mode 0600");
    lean_object *link = str(at("link"));
    check(fails_with(pkg_guard_lock_open(link, 0), "symbolic links"),
          "lock_open does not follow a link");
    lean_object *nul = lean_mk_string_from_bytes("a\0b", 3);
    check(fails_with(pkg_guard_lock_open(nul, 1), "NUL"), "lock_open refuses a NUL");
    lean_dec(nul);
    lean_dec(link);
    lean_dec(fresh);
    lean_dec(p);
}

static void lookups(void) {
    size_t len = 0;
    check(lines_for(at("index"), "b", NULL) == 2, "tsv_lookup gives every line of a key");
    check(lines_for(at("index"), "a", &len) == 1 && len == 3, "tsv_lookup of the first key");
    check(lines_for(at("index"), "c", NULL) == 1, "tsv_lookup of the last key");
    check(lines_for(at("index"), "bb", NULL) == 0, "tsv_lookup of a longer key");
    check(lines_for(at("index"), "d", NULL) == 0, "tsv_lookup of a key past the end");
    check(lines_for(at("index"), "", NULL) == 0, "tsv_lookup of the empty key");
    check(lines_for(at("empty"), "a", NULL) == 0, "tsv_lookup of an empty index");
    check(lines_for(at("crlf"), "a", &len) == 1 && len == 3, "tsv_lookup drops a CR");
    check(lines_for(at("crlf"), "b", &len) == 1 && len == 3, "tsv_lookup of a last line with no LF");
    check(lines_for(big_path, "k00000", NULL) == 1, "tsv_lookup of a big index's first key");
    check(lines_for(big_path, "k04999", NULL) == 1, "tsv_lookup of a big index's last key");
    check(lines_for(big_path, "k02500", &len) == 1 && len == 7 + LONG_VALUE,
          "tsv_lookup of a line longer than its chunk");
    check(lines_for(big_path, "k02501", NULL) == 1, "tsv_lookup after the long line");
    check(lines_for(big_path, "k05000", NULL) == 0, "tsv_lookup of a big index's missing key");
    check(lookup_fails(at("bad"), "k", "UTF-8"), "tsv_lookup refuses a line that is not UTF-8");
    check(lines_for(at("bad"), "j", NULL) == 1, "tsv_lookup reads the good line beside it");
    check(lookup_fails(at("link"), "a", "symbolic links"), "tsv_lookup does not follow a link");
    check(lookup_fails(at("fifo"), "a", "Invalid argument"), "tsv_lookup refuses a FIFO");
    check(lookup_fails(at("missing"), "a", "No such file"), "tsv_lookup of a missing index");
    lean_object *p = str(at("index"));
    lean_object *nul = lean_mk_string_from_bytes("a\0b", 3);
    check(fails_with(pkg_guard_tsv_lookup(p, nul), "NUL"), "tsv_lookup refuses a NUL key");
    lean_dec(nul);
    lean_dec(p);
}

static size_t pread_size(const char *path, uint64_t offset, size_t max, const char **first) {
    lean_object *p = str(path);
    lean_object *r = pkg_guard_pread_regular(p, offset, max);
    lean_object *b = ok_value(r, "pread_regular answers");
    size_t n = lean_sarray_size(b);
    static char head[8];
    memset(head, 0, sizeof head);
    memcpy(head, lean_sarray_cptr(b), n < sizeof head - 1 ? n : sizeof head - 1);
    if (first != NULL) *first = head;
    lean_dec(r);
    lean_dec(p);
    return n;
}

static void preads(void) {
    const char *head = NULL;
    check(pread_size(at("index"), 0, 3, &head) == 3 && strcmp(head, "a\t1") == 0,
          "pread_regular reads from the start");
    check(pread_size(at("index"), 4, 100, &head) == 12 && strncmp(head, "b\t1", 3) == 0,
          "pread_regular reads from an offset to the end");
    check(pread_size(at("index"), 16, 10, NULL) == 0, "pread_regular at the end is empty");
    check(pread_size(at("index"), UINT64_MAX, 10, NULL) == 0, "pread_regular far past the end");
    check(pread_size(at("index"), 0, 0, NULL) == 0, "pread_regular of nothing");
    check(pread_size(at("index"), 0, SIZE_MAX, NULL) == 16, "pread_regular caps an unbounded read");
    check(pread_size(big_path, 0, SIZE_MAX, NULL) == (size_t)BIG_LINES * 9 + LONG_VALUE - 1,
          "pread_regular of a big file");
    const char *refused[][2] = {{"link", "symbolic links"}, {"fifo", "Invalid argument"},
                                {"missing", "No such file"}};
    for (size_t i = 0; i < 3; i++) {
        lean_object *p = str(at(refused[i][0]));
        check(fails_with(pkg_guard_pread_regular(p, 0, 10), refused[i][1]),
              "pread_regular refuses a link, a FIFO and a missing file");
        lean_dec(p);
    }
    lean_object *nul = lean_mk_string_from_bytes("a\0b", 3);
    check(fails_with(pkg_guard_pread_regular(nul, 0, 10), "NUL"), "pread_regular refuses a NUL");
    lean_dec(nul);
}

static size_t read_size(lean_object *file, uint64_t offset, size_t max, const char **first) {
    lean_object *r = pkg_guard_regular_read(file, offset, max);
    lean_object *b = ok_value(r, "regular_read answers");
    size_t n = lean_sarray_size(b);
    static char head[8];
    memset(head, 0, sizeof head);
    memcpy(head, lean_sarray_cptr(b), n < sizeof head - 1 ? n : sizeof head - 1);
    if (first != NULL) *first = head;
    lean_dec(r);
    return n;
}

static void regulars(void) {
    lean_object *p = str(at("snap"));
    lean_object *text = bytes("old\tline\n", 9);
    check(is_ok(pkg_guard_write_atomic(p, text)), "write_atomic the first version");
    lean_dec(text);
    lean_object *r = pkg_guard_regular_open(p);
    lean_object *file = ok_value(r, "regular_open a regular file");
    const char *head = NULL;
    check(read_size(file, 0, 3, &head) == 3 && strcmp(head, "old") == 0, "regular_read from the start");
    text = bytes("a newer and longer version\n", 27);
    check(is_ok(pkg_guard_write_atomic(p, text)), "write_atomic a second version over it");
    lean_dec(text);
    check(read_size(file, 4, 100, &head) == 5 && strncmp(head, "line", 4) == 0,
          "regular_read keeps reading the file opened after a rename over its path");
    check(read_size(file, 9, 10, NULL) == 0, "regular_read at the end is empty");
    check(read_size(file, UINT64_MAX, 10, NULL) == 0, "regular_read far past the end");
    check(read_size(file, 0, 0, NULL) == 0, "regular_read of nothing");
    lean_dec(r);
    r = pkg_guard_regular_open(p);
    file = ok_value(r, "regular_open the second version");
    check(read_size(file, 0, SIZE_MAX, NULL) == 27, "regular_open sees the new file");
    lean_dec(r);
    lean_dec(p);
    p = str(big_path);
    r = pkg_guard_regular_open(p);
    file = ok_value(r, "regular_open the big index");
    check(read_size(file, 0, SIZE_MAX, NULL) == (size_t)BIG_LINES * 9 + LONG_VALUE - 1,
          "regular_read of a big file");
    lean_dec(r);
    lean_dec(p);
    const char *refused[][2] = {{"link", "symbolic links"}, {"fifo", "Invalid argument"},
                                {"missing", "No such file"}};
    for (size_t i = 0; i < 3; i++) {
        p = str(at(refused[i][0]));
        check(fails_with(pkg_guard_regular_open(p), refused[i][1]),
              "regular_open refuses a link, a FIFO and a missing file");
        lean_dec(p);
    }
    lean_object *nul = lean_mk_string_from_bytes("a\0b", 3);
    check(fails_with(pkg_guard_regular_open(nul), "NUL"), "regular_open refuses a NUL");
    lean_dec(nul);
}

#define THREADS 16
#define ROUNDS 100

static pthread_barrier_t barrier;

static void lookups_many(void) {
    /* Build a large >256 KiB sorted file to exercise BOTH the page-cached binary search path
       (nkeys <= 64) and the streaming C hash-table scan path (nkeys > 64). */
    const char *many_path = at("many");
    FILE *f = fopen(many_path, "wb");
    check(f != NULL, "create many TSV");
    for (int i = 0; i < 6000; i++) {
        fprintf(f, "k%05d\tval-%05d-padding-padding-padding-padding-padding\n", i, i);
        if (i == 1234) {
            fprintf(f, "k%05d\tval-%05d-second-row\n", i, i);
            fprintf(f, "k%05d-x\tval-%05d-prefix-collision\n", i, i);
        }
    }
    fclose(f);

    /* Prefix-collision checks: looking up k01234 must not return k01234-x. */
    check(lines_for(many_path, "k01234", NULL) == 2,
          "tsv_lookup does not return longer prefix-matching key");
    check(lines_for(many_path, "k01234-x", NULL) == 1,
          "tsv_lookup finds longer prefix-matching key");
    check(lines_for(many_path, "k01234-nope", NULL) == 0,
          "tsv_lookup misses absent longer prefix-matching key");

    lean_object *p = str(many_path);
    /* Binary search path: unsorted keys with duplicates and misses (k01234 must not pull k01234-x). */
    lean_object *ks = lean_mk_empty_array();
    ks = lean_array_push(ks, str("k05999"));
    ks = lean_array_push(ks, str("k01234"));
    ks = lean_array_push(ks, str("k00000"));
    ks = lean_array_push(ks, str("k01234"));
    ks = lean_array_push(ks, str("missing"));
    lean_object *r = pkg_guard_tsv_lookup_many(p, ks);
    lean_object *a = ok_value(r, "tsv_lookup_many binary search");
    check(lean_array_size(a) == 4, "tsv_lookup_many returns 4 rows for 3 distinct hits (1 dup key)");
    lean_dec(r);
    lean_dec(ks);

    /* Unsorted prefix pair in cached binary search: exercises tsv_key_cmp and monotone prev_lo. */
    lean_object *pfx_ks = lean_mk_empty_array();
    pfx_ks = lean_array_push(pfx_ks, str("k01234-x"));
    pfx_ks = lean_array_push(pfx_ks, str("k01234"));
    r = pkg_guard_tsv_lookup_many(p, pfx_ks);
    a = ok_value(r, "tsv_lookup_many prefix pair");
    check(lean_array_size(a) == 3, "tsv_lookup_many returns both k01234 and k01234-x");
    lean_dec(r);
    lean_dec(pfx_ks);

    /* Known-answer check against the 17 reference SipHash-2-4 test vectors (key 00..0f,
       messages 00..n-1 for n = 0..16), plus verifying per-process seed initialization. */
    static const uint64_t sip_kat[17] = {
        0x726fdb47dd0e0e31ULL, 0x74f839c593dc67fdULL, 0x0d6c8009d9a94f5aULL, 0x85676696d7fb7e2dULL,
        0xcf2794e0277187b7ULL, 0x18765564cd99a68dULL, 0xcbc9466e58fee3ceULL, 0xab0200f58b01d137ULL,
        0x93f5f5799a932462ULL, 0x9e0082df0ba9e4b0ULL, 0x7a5dbbc594ddb9f3ULL, 0xf4b32f46226bada7ULL,
        0x751e8fbc860ee5fbULL, 0x14ea5627c0843d90ULL, 0xf723ca908e7af2eeULL, 0xa129ca6149be45e5ULL,
        0x3f2acc7f57c29bdbULL,
    };
    uint8_t msg[16];
    for (size_t i = 0; i < sizeof msg; i++) msg[i] = (uint8_t)i;
    uint64_t kat_k0 = 0x0706050403020100ULL;
    uint64_t kat_k1 = 0x0f0e0d0c0b0a0908ULL;
    for (size_t n = 0; n < sizeof sip_kat / sizeof sip_kat[0]; n++) {
        check(pkg_guard_tsv_siphash24(msg, n, kat_k0, kat_k1) == sip_kat[n],
              "SipHash-2-4 matches reference known-answer vector");
    }
    uint64_t seed0 = 0, seed1 = 0;
    pkg_guard_tsv_hash_seed(&seed0, &seed1);
    check(seed0 != 0 || seed1 != 0, "per-process SipHash seed is initialized");
    uint64_t seed0_again = 0, seed1_again = 0;
    pkg_guard_tsv_hash_seed(&seed0_again, &seed1_again);
    check(seed0 == seed0_again && seed1 == seed1_again, "per-process SipHash seed is stable within process");

    /* Scan path: >64 keys plus varied SipHash tail lengths (0..18 bytes). */
    const char *tail_path = at("tails");
    FILE *tf = fopen(tail_path, "wb");
    check(tf != NULL, "create tails TSV");
    const char *tail_keys[] = {
        "", "a", "ab", "abc", "abcd", "abcde", "abcdef", "abcdefg",
        "abcdefgh", "abcdefghi", "abcdefghij", "abcdefghijk", "abcdefghijkl",
        "abcdefghijklm", "abcdefghijklmn", "abcdefghijklmno", "abcdefghijklmnop",
        "abcdefghijklmnopq", "abcdefghijklmnopqr",
    };
    size_t ntails = sizeof tail_keys / sizeof tail_keys[0];
    for (size_t i = 0; i < ntails; i++) {
        fprintf(tf, "%s\tv%zu\n", tail_keys[i], i);
    }
    check(fclose(tf) == 0, "close tails TSV");
    lean_object *tp = str(tail_path);
    lean_object *tks = lean_mk_empty_array();
    for (size_t i = 0; i < ntails; i++) tks = lean_array_push(tks, str(tail_keys[i]));
    tks = lean_array_push(tks, str("absent-key"));
    r = pkg_guard_tsv_lookup_many(tp, tks);
    a = ok_value(r, "tsv_lookup_many SipHash tail lengths");
    check(lean_array_size(a) == ntails, "tsv_lookup_many matches all 19 SipHash tail lengths");
    lean_dec(r);
    lean_dec(tks);
    lean_dec(tp);

    lean_object *big_ks = lean_mk_empty_array();
    for (int i = 0; i < 80; i++) {
        char kbuf[32];
        snprintf(kbuf, sizeof kbuf, "k%05d", i * 70);
        big_ks = lean_array_push(big_ks, str(kbuf));
    }
    big_ks = lean_array_push(big_ks, str("k01234"));
    r = pkg_guard_tsv_lookup_many(p, big_ks);
    a = ok_value(r, "tsv_lookup_many scan path");
    check(lean_array_size(a) == 82, "tsv_lookup_many scan path finds all 82 lines");
    lean_dec(r);
    lean_dec(big_ks);

    /* Small-file scan path (<= 256 KiB) and empty keys array. */
    lean_object *small_p = str(at("index"));
    lean_object *small_ks = lean_mk_empty_array();
    small_ks = lean_array_push(small_ks, str("b"));
    small_ks = lean_array_push(small_ks, str("c"));
    small_ks = lean_array_push(small_ks, str("missing"));
    r = pkg_guard_tsv_lookup_many(small_p, small_ks);
    a = ok_value(r, "tsv_lookup_many small-file scan");
    check(lean_array_size(a) == 3, "tsv_lookup_many small-file scan returns 3 rows");
    lean_dec(r);
    lean_dec(small_ks);
    lean_dec(small_p);

    lean_object *empty_ks = lean_mk_empty_array();
    r = pkg_guard_tsv_lookup_many(p, empty_ks);
    check(lean_array_size(ok_value(r, "tsv_lookup_many empty keys")) == 0,
          "tsv_lookup_many empty keys returns empty");
    lean_dec(r);
    lean_dec(empty_ks);

    /* Symlink, FIFO, missing, invalid UTF-8, and NUL refusals. */
    lean_object *one_k = lean_array_push(lean_mk_empty_array(), str("k"));
    const char *refused[][2] = {{"link", "symbolic links"}, {"fifo", "Invalid argument"},
                                {"missing", "No such file"}, {"bad", "UTF-8"}};
    for (size_t i = 0; i < 4; i++) {
        lean_object *rp = str(at(refused[i][0]));
        check(fails_with(pkg_guard_tsv_lookup_many(rp, one_k), refused[i][1]),
              "tsv_lookup_many refuses link, FIFO, missing, and invalid UTF-8");
        lean_dec(rp);
    }
    lean_object *nul_p = lean_mk_string_from_bytes("a\0b", 3);
    check(fails_with(pkg_guard_tsv_lookup_many(nul_p, one_k), "NUL"), "tsv_lookup_many refuses NUL path");
    lean_dec(one_k);

    /* NUL in key is refused. */
    lean_object *bad_ks = lean_mk_empty_array();
    bad_ks = lean_array_push(bad_ks, lean_mk_string_from_bytes("a\0b", 3));
    check(fails_with(pkg_guard_tsv_lookup_many(p, bad_ks), "NUL"), "tsv_lookup_many refuses NUL key");
    lean_dec(bad_ks);
    lean_dec(p);

    /* install_atomic installs a regular file at mode 0600 and refuses link, FIFO, NUL. */
    spit(at("install-src"), "hello\n");
    check(chmod(at("install-src"), 0644) == 0, "chmod install-src");
    lean_object *s = str(at("install-src")), *d = str(at("install-dst"));
    lean_object *ir = pkg_guard_install_atomic(s, d);
    (void)ok_value(ir, "install_atomic succeeds");
    lean_dec(ir);
    check(mode_of(at("install-dst")) == 0600, "install_atomic sets mode 0600");
    lean_object *link_s = str(at("link")), *fifo_s = str(at("fifo"));
    check(fails_with(pkg_guard_install_atomic(link_s, d), "symbolic links"),
          "install_atomic refuses symlink");
    check(fails_with(pkg_guard_install_atomic(fifo_s, d), "Invalid argument"),
          "install_atomic refuses FIFO");
    check(fails_with(pkg_guard_install_atomic(nul_p, d), "NUL") &&
          fails_with(pkg_guard_install_atomic(s, nul_p), "NUL"),
          "install_atomic refuses NUL");
    lean_dec(fifo_s);
    lean_dec(link_s);
    lean_dec(nul_p);
    lean_dec(d);
    lean_dec(s);
}

static void *worker(void *arg) {
    (void)arg;
    pthread_barrier_wait(&barrier);
    for (int i = 0; i < ROUNDS; i++) {
        lean_object *p = str(big_path), *sp = str(small_path), *k = str("k02500"), *l = str(lock_path);
        lean_object *r = pkg_guard_tsv_lookup(p, k);
        int ok = lean_io_result_is_ok(r) && lean_array_size(lean_io_result_get_value(r)) == 1;
        lean_dec(r);
        lean_object *ks = lean_mk_empty_array();
        ks = lean_array_push(ks, str("k02500"));
        r = pkg_guard_tsv_lookup_many(p, ks);
        ok = ok && lean_io_result_is_ok(r) && lean_array_size(lean_io_result_get_value(r)) == 1;
        lean_dec(r);
        lean_dec(ks);
        lean_object *sks = lean_mk_empty_array();
        sks = lean_array_push(sks, str("b"));
        r = pkg_guard_tsv_lookup_many(sp, sks);
        ok = ok && lean_io_result_is_ok(r) && lean_array_size(lean_io_result_get_value(r)) == 2;
        lean_dec(r);
        lean_dec(sks);
        r = pkg_guard_pread_regular(p, 0, 16);
        ok = ok && lean_io_result_is_ok(r) && lean_sarray_size(lean_io_result_get_value(r)) == 16;
        lean_dec(r);
        r = pkg_guard_regular_open(p);
        ok = ok && lean_io_result_is_ok(r);
        if (lean_io_result_is_ok(r)) {
            lean_object *b = pkg_guard_regular_read(lean_io_result_get_value(r), 0, 16);
            ok = ok && lean_io_result_is_ok(b) && lean_sarray_size(lean_io_result_get_value(b)) == 16;
            lean_dec(b);
        }
        lean_dec(r);
        r = pkg_guard_lock_open(l, 0);
        ok = ok && lean_io_result_is_ok(r);
        if (lean_io_result_is_ok(r)) lean_dec(pkg_guard_lock_close(lean_io_result_get_value(r)));
        lean_dec(r);
        lean_dec(l);
        lean_dec(k);
        lean_dec(sp);
        lean_dec(p);
        if (!ok) return (void *)1;
    }
    return NULL;
}

static void threads(void) {
    pthread_t t[THREADS];
    pthread_barrier_init(&barrier, NULL, THREADS);
    for (int i = 0; i < THREADS; i++)
        check(pthread_create(&t[i], NULL, worker, NULL) == 0, "a thread");
    for (int i = 0; i < THREADS; i++) {
        void *out = NULL;
        pthread_join(t[i], &out);
        check(out == NULL, "every thread looks up, reads and locks");
    }
    pthread_barrier_destroy(&barrier);
}

int main(int argc, char **argv) {
    int threaded = start(argc, argv, "file_test");
    snprintf(big_path, sizeof big_path, "%s/big", dir);
    snprintf(small_path, sizeof small_path, "%s/index", dir);
    snprintf(lock_path, sizeof lock_path, "%s/shared-lock", dir);
    setup();
    if (threaded) {
        threads();
    } else {
        writes();
        locks();
        lookups();
        lookups_many();
        preads();
        regulars();
    }
    return done();
}
