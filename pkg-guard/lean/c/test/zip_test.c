#define _GNU_SOURCE
#include <pthread.h>
#include <stdint.h>
#include <zip.h>

#include "harness.h"

static const char hello[] = "hello\n";
static char xs[100];
static char zip_path[PATH_MAX];

static void make_zip(const char *path) {
    int err = 0;
    zip_t *z = zip_open(path, ZIP_CREATE | ZIP_TRUNCATE, &err);
    check(z != NULL, "zip_open to write");
    memset(xs, 'x', sizeof xs);
    zip_source_t *s = zip_source_buffer(z, hello, 6, 0);
    check(s != NULL && zip_file_add(z, "a.txt", s, ZIP_FL_ENC_UTF_8) == 0, "add a.txt");
    check(zip_set_file_compression(z, 0, ZIP_CM_STORE, 0) == 0, "store a.txt");
    s = zip_source_buffer(z, xs, sizeof xs, 0);
    check(s != NULL && zip_file_add(z, "dir/b.txt", s, ZIP_FL_ENC_UTF_8) == 1, "add dir/b.txt");
    check(zip_close(z) == 0, "zip_close");
}

static void corrupt(const char *from, const char *to) {
    static char buf[4096];
    FILE *f = fopen(from, "rb");
    check(f != NULL, "open the archive");
    size_t n = fread(buf, 1, sizeof buf, f);
    fclose(f);
    char *at_hello = memmem(buf, n, hello, 6);
    check(at_hello != NULL, "the stored member");
    at_hello[0] = 'j';
    f = fopen(to, "wb");
    check(f != NULL && fwrite(buf, 1, n, f) == n && fclose(f) == 0, "write the corrupt copy");
}

#define ZIP_TEST_ENTRIES 100ULL
#define ZIP_TEST_BYTES   1048576ULL

static lean_object *open_ok_caps(const char *path, uint64_t max_entries, uint64_t max_bytes) {
    lean_object *p = str(path);
    lean_object *r = pkg_guard_zip_open(p, max_entries, max_bytes);
    lean_dec(p);
    check(lean_io_result_is_ok(r), "zip_open answers");
    return r;
}

static lean_object *open_ok(const char *path) {
    return open_ok_caps(path, ZIP_TEST_ENTRIES, ZIP_TEST_BYTES);
}

static uint32_t crc32_bytes(const uint8_t *p, size_t n) {
    uint32_t c = 0xffffffffu;
    for (size_t i = 0; i < n; i++) {
        c ^= p[i];
        for (int b = 0; b < 8; b++) c = (c & 1u) ? ((c >> 1) ^ 0xedb88320u) : (c >> 1);
    }
    return c ^ 0xffffffffu;
}

static void put_le(uint8_t *dst, size_t *pos, uint32_t v, size_t n) {
    for (size_t i = 0; i < n; i++) dst[(*pos)++] = (uint8_t)((v >> (8 * i)) & 0xffu);
}

static void make_raw_zip(const char *path, uint16_t flag, uint32_t claimed_size,
                         const uint8_t *fname, size_t flen, const uint8_t *body, size_t blen) {
    uint8_t out[512];
    size_t pos = 0;
    uint32_t crc = crc32_bytes(body, blen);
    /* Local file header */
    put_le(out, &pos, 0x04034b50u, 4);
    put_le(out, &pos, 20, 2);
    put_le(out, &pos, flag, 2);
    put_le(out, &pos, 0, 2);
    put_le(out, &pos, 0, 2);
    put_le(out, &pos, 0x21, 2);
    put_le(out, &pos, crc, 4);
    put_le(out, &pos, (uint32_t)blen, 4);
    put_le(out, &pos, claimed_size, 4);
    put_le(out, &pos, (uint32_t)flen, 2);
    put_le(out, &pos, 0, 2);
    memcpy(out + pos, fname, flen);
    pos += flen;
    memcpy(out + pos, body, blen);
    pos += blen;
    /* Central directory header */
    size_t cd_off = pos;
    put_le(out, &pos, 0x02014b50u, 4);
    put_le(out, &pos, 20, 2);
    put_le(out, &pos, 20, 2);
    put_le(out, &pos, flag, 2);
    put_le(out, &pos, 0, 2);
    put_le(out, &pos, 0, 2);
    put_le(out, &pos, 0x21, 2);
    put_le(out, &pos, crc, 4);
    put_le(out, &pos, (uint32_t)blen, 4);
    put_le(out, &pos, claimed_size, 4);
    put_le(out, &pos, (uint32_t)flen, 2);
    put_le(out, &pos, 0, 2);
    put_le(out, &pos, 0, 2);
    put_le(out, &pos, 0, 2);
    put_le(out, &pos, 0, 2);
    put_le(out, &pos, 0, 4);
    put_le(out, &pos, 0, 4);
    memcpy(out + pos, fname, flen);
    pos += flen;
    size_t cd_sz = pos - cd_off;
    /* End of central directory */
    put_le(out, &pos, 0x06054b50u, 4);
    put_le(out, &pos, 0, 2);
    put_le(out, &pos, 0, 2);
    put_le(out, &pos, 1, 2);
    put_le(out, &pos, 1, 2);
    put_le(out, &pos, (uint32_t)cd_sz, 4);
    put_le(out, &pos, (uint32_t)cd_off, 4);
    put_le(out, &pos, 0, 2);
    FILE *f = fopen(path, "wb");
    check(f != NULL && fwrite(out, 1, pos, f) == pos && fclose(f) == 0, "write raw zip");
}

static void setup(void) {
    snprintf(zip_path, sizeof zip_path, "%s/a.zip", dir);
    make_zip(zip_path);
    corrupt(zip_path, at("corrupt.zip"));
    static const uint8_t bad_name[] = {0xed, 0xa0, 0x80, '.', 'j', 's', 'o', 'n'};
    static const uint8_t body[] = {'{', '}'};
    make_raw_zip(at("bad-name.zip"), 0x0800, sizeof body, bad_name, sizeof bad_name, body, sizeof body);
    make_raw_zip(at("understated.zip"), 0, 1, (const uint8_t *)"a.json", 6, body, sizeof body);
    spit(at("plain"), "not a zip\n");
}

static void tests(void) {
    lean_object *r = open_ok(zip_path);
    lean_object *z = lean_io_result_get_value(r);
    lean_object *c = pkg_guard_zip_count(z);
    check(lean_unbox(ok_value(c, "zip_count answers")) == 2, "zip_count");
    lean_dec(c);
    lean_object *n = pkg_guard_zip_name(z, 1);
    check(strcmp(lean_string_cstr(ok_value(n, "zip_name answers")), "dir/b.txt") == 0, "zip_name");
    lean_dec(n);
    check(fails_with(pkg_guard_zip_name(z, 5), "Invalid argument"), "zip_name past the end");
    lean_object *b = pkg_guard_zip_read(z, 0, 6);
    lean_object *got = ok_value(b, "zip_read answers");
    check(lean_sarray_size(got) == 6 && memcmp(lean_sarray_cptr(got), hello, 6) == 0, "zip_read");
    lean_dec(b);
    b = pkg_guard_zip_read(z, 1, 1000);
    check(lean_sarray_size(ok_value(b, "zip_read answers")) == sizeof xs, "zip_read a deflated member");
    lean_dec(b);
    check(fails_with(pkg_guard_zip_read(z, 0, 5), "too large"), "zip_read past its limit");
    check(fails_with(pkg_guard_zip_read(z, 7, 10), "Invalid argument"), "zip_read past the end");
    lean_dec(r);
    r = open_ok(at("corrupt.zip"));
    check(fails_with(pkg_guard_zip_read(lean_io_result_get_value(r), 0, 6), "does not read back"),
          "zip_read checks the CRC-32");
    lean_dec(r);
    r = open_ok(at("bad-name.zip"));
    check(fails_with(pkg_guard_zip_name(lean_io_result_get_value(r), 0), "UTF-8"),
          "zip_name rejects invalid UTF-8");
    lean_dec(r);
    r = open_ok(at("understated.zip"));
    check(fails_with(pkg_guard_zip_read(lean_io_result_get_value(r), 0, 1024), "does not read back"),
          "zip_read rejects understated st.size");
    lean_dec(r);
    const char *refused[][2] = {{"missing", "No such file"}, {"plain", "Not a zip archive"}};
    for (size_t i = 0; i < 2; i++) {
        lean_object *p = str(at(refused[i][0]));
        check(fails_with(pkg_guard_zip_open(p, ZIP_TEST_ENTRIES, ZIP_TEST_BYTES), refused[i][1]),
              "zip_open refuses a missing file and one that is not a zip");
        lean_dec(p);
    }
    lean_object *zp = str(zip_path);
    check(fails_with(pkg_guard_zip_open(zp, 1, ZIP_TEST_BYTES), "too many entries"),
          "zip_open enforces max archive entry count");
    check(fails_with(pkg_guard_zip_open(zp, ZIP_TEST_ENTRIES, 105), "uncompressed size"),
          "zip_open enforces declared cumulative uncompressed byte cap");
    check(fails_with(pkg_guard_zip_open(zp, 0, ZIP_TEST_BYTES), "limits out of range"),
          "zip_open refuses zero entry cap");
    check(fails_with(pkg_guard_zip_open(zp, ZIP_TEST_ENTRIES, 0), "limits out of range"),
          "zip_open refuses zero byte cap");
    check(fails_with(pkg_guard_zip_open(zp, 2000001ULL, ZIP_TEST_BYTES), "limits out of range"),
          "zip_open refuses entry cap above ceiling");
    check(fails_with(pkg_guard_zip_open(zp, ZIP_TEST_ENTRIES, (33ULL << 30)), "limits out of range"),
          "zip_open refuses byte cap above ceiling");
    lean_dec(zp);
    /* Exact entry/byte boundary succeeds, and cumulative read cap blocks reading past 106 bytes. */
    r = open_ok_caps(zip_path, 2, 106);
    z = lean_io_result_get_value(r);
    b = pkg_guard_zip_read(z, 0, 6);
    check(lean_sarray_size(ok_value(b, "zip_read 6 bytes within 106 cap")) == 6, "zip_read first 6");
    lean_dec(b);
    b = pkg_guard_zip_read(z, 1, 100);
    check(lean_sarray_size(ok_value(b, "zip_read 100 bytes reaching 106 cap")) == 100, "zip_read next 100");
    lean_dec(b);
    check(fails_with(pkg_guard_zip_read(z, 0, 6), "cumulative uncompressed size"),
          "zip_read enforces cumulative uncompressed byte cap");
    lean_dec(r);
    lean_object *nul = lean_mk_string_from_bytes("a\0b", 3);
    check(fails_with(pkg_guard_zip_open(nul, ZIP_TEST_ENTRIES, ZIP_TEST_BYTES), "NUL"),
          "zip_open refuses a NUL");
    lean_dec(nul);
}

#define THREADS 16
#define ROUNDS 50

static pthread_barrier_t barrier;

static void *worker(void *arg) {
    (void)arg;
    pthread_barrier_wait(&barrier);
    for (int i = 0; i < ROUNDS; i++) {
        lean_object *p = str(zip_path);
        lean_object *r = pkg_guard_zip_open(p, ZIP_TEST_ENTRIES, ZIP_TEST_BYTES);
        lean_dec(p);
        int ok = lean_io_result_is_ok(r);
        if (ok) {
            lean_object *z = lean_io_result_get_value(r);
            lean_object *b = pkg_guard_zip_read(z, 1, 1000);
            ok = lean_io_result_is_ok(b) && lean_sarray_size(lean_io_result_get_value(b)) == sizeof xs;
            lean_dec(b);
        }
        lean_dec(r);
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
        check(out == NULL, "every thread opens and reads the archive");
    }
    pthread_barrier_destroy(&barrier);
}

int main(int argc, char **argv) {
    int threaded = start(argc, argv, "zip_test");
    setup();
    if (threaded) {
        threads();
    } else {
        tests();
    }
    return done();
}
