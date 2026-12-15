#define _GNU_SOURCE
#include <stdint.h>
#include <sys/stat.h>
#include <unistd.h>

#include "../common.h"
#include "harness.h"

#define DEFAULT_CAP (1024ULL * 1024ULL)

static const char *base;

static lean_object *get_cap(const char *path, const char *etag, const char *last_modified,
                            const char *out, uint64_t cap) {
    char url[512];
    snprintf(url, sizeof url, "%s%s", base, path);
    lean_object *u = str(url), *ua = str("pkg-guard-check"), *e = str(etag);
    lean_object *lm = str(last_modified), *o = str(out);
    lean_object *r = pkg_guard_http_get(u, ua, e, lm, o, cap);
    lean_dec(o);
    lean_dec(lm);
    lean_dec(e);
    lean_dec(ua);
    lean_dec(u);
    return r;
}

static lean_object *get(const char *path, const char *etag, const char *last_modified,
                        const char *out) {
    return get_cap(path, etag, last_modified, out, DEFAULT_CAP);
}

static lean_object *get_url(const char *url, const char *out, uint64_t cap) {
    lean_object *u = str(url), *ua = str("pkg-guard-check"), *e = str(""), *o = str(out);
    lean_object *r = pkg_guard_http_get(u, ua, e, e, o, cap);
    lean_dec(o);
    lean_dec(e);
    lean_dec(ua);
    lean_dec(u);
    return r;
}

static size_t status_of(lean_object *res) { return lean_unbox(lean_ctor_get(res, 0)); }

static const char *field(lean_object *res, unsigned i) { return lean_string_cstr(lean_ctor_get(res, i)); }

static void fetches(void) {
    char buf[1200];
    lean_object *r = get_cap("/body", "", "", at("out"), 6);
    lean_object *res = ok_value(r, "http_get answers at exact cap");
    check(status_of(res) == 200, "http_get gives the status");
    check(strcmp(field(res, 1), "\"e2099\"") == 0, "http_get gives the ETag");
    check(strcmp(field(res, 2), "Thu, 01 Jan 2099 00:00:00 GMT") == 0, "http_get gives Last-Modified");
    lean_dec(r);
    check(slurp(at("out"), buf, sizeof buf) == 6 && strcmp(buf, "hello\n") == 0,
          "http_get writes the body");
    struct stat st;
    check(lstat(at("out"), &st) == 0 && (st.st_mode & 07777) == 0600, "the body is mode 0600");
    r = get("/body", "\"e2099\"", "", at("out"));
    check(status_of(ok_value(r, "http_get answers")) == 304, "http_get sends If-None-Match");
    lean_dec(r);
    r = get("/bad-etag", "", "", at("out"));
    res = ok_value(r, "http_get answers");
    check(status_of(res) == 200 && field(res, 1)[0] == 0, "http_get drops an ETag that is not UTF-8");
    lean_dec(r);
    r = get("/missing", "", "", at("out"));
    check(status_of(ok_value(r, "http_get answers")) == 404, "http_get gives a 404 as an answer");
    lean_dec(r);
    r = get_cap("/big", "", "", at("big"), 1024);
    check(status_of(ok_value(r, "http_get answers /big at exact cap")) == 200, "http_get /big status");
    lean_dec(r);
    check(slurp(at("big"), buf, sizeof buf) == 1024, "http_get writes /big at exact cap");
    r = get_cap("/chunked-big", "", "", at("chunked"), 1024);
    check(status_of(ok_value(r, "http_get answers /chunked-big at exact cap")) == 200,
          "http_get /chunked-big status");
    lean_dec(r);
    check(slurp(at("chunked"), buf, sizeof buf) == 1024, "http_get writes /chunked-big at exact cap");
}

static void refusals(void) {
    char buf[64];
    check(fails_with(get("/body", "a\r\nX-Injected: 1", "", at("out")), "If-None-Match"),
          "http_get refuses a CR LF in If-None-Match");
    check(fails_with(get("/body", "", "a\x01", at("out")), "If-Modified-Since"),
          "http_get refuses a control byte in If-Modified-Since");
    static char long_etag[3000];
    memset(long_etag, 'e', sizeof long_etag - 1);
    check(fails_with(get("/body", long_etag, "", at("out")), "If-None-Match"),
          "http_get refuses a header longer than its line");
    check(fails_with(get_cap("/body", "", "", at("out"), 5), "size limit"),
          "http_get refuses response exceeding per-endpoint Content-Length cap");
    check(fails_with(get_cap("/big", "", "", at("out"), 512), "size limit"),
          "http_get refuses /big exceeding per-endpoint cap");
    check(fails_with(get_cap("/chunked-big", "", "", at("out"), 512), "size limit"),
          "http_get refuses chunked response exceeding per-endpoint cap");
    check(fails_with(get_cap("/body", "", "", at("out"), 0), "invalid max download size"),
          "http_get refuses zero cap");
    check(fails_with(get_cap("/body", "", "", at("out"), (5ULL << 30)), "invalid max download size"),
          "http_get refuses cap above ceiling");
    check(fails_with(get("/redirect", "", "", at("out")), "Unsupported protocol"),
          "http_get follows no redirect to http");
    const char *redir_paths[] = {
        "/redirect-loopback", "/redirect-ipv6-loopback", "/redirect-private",
        "/redirect-linklocal", "/redirect-v4mapped", "/redirect-ula",
    };
    for (size_t i = 0; i < sizeof redir_paths / sizeof redir_paths[0]; i++) {
        check(fails_with(get(redir_paths[i], "", "", at("out")), "loopback or private"),
              "http_get refuses https redirect to loopback or private address");
    }
    check(fails_with(get_url("http://192.0.2.1/x", at("out"), DEFAULT_CAP), "Unsupported protocol"),
          "http_get refuses plain http to non-loopback IP with Unsupported protocol");
    char userinfo_url[512];
    snprintf(userinfo_url, sizeof userinfo_url, "http://u@%s/body", base + 7);
    check(fails_with(get_url(userinfo_url, at("out"), DEFAULT_CAP), "Unsupported protocol"),
          "http_get refuses plain http loopback URL with userinfo");
    check(fails_with(get_url("https://127.0.0.1:443/x", at("out"), DEFAULT_CAP), "loopback or private"),
          "http_get refuses direct https to loopback IP");
    check(fails_with(get_url("https://10.0.0.1/x", at("out"), DEFAULT_CAP), "loopback or private"),
          "http_get refuses direct https to private IP");
    check(fails_with(get_url("https://[64:ff9b::10.0.0.1]/x", at("out"), DEFAULT_CAP), "loopback or private"),
          "http_get refuses NAT64 embedding private IPv4");
    /* IPv6 classifier checks, including RFC 6052 well-known NAT64 (64:ff9b::/96). */
    const uint8_t nat64_pub[16]     = {0, 0x64, 0xff, 0x9b, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1};
    const uint8_t nat64_loop[16]    = {0, 0x64, 0xff, 0x9b, 0, 0, 0, 0, 0, 0, 0, 0, 127, 0, 0, 1};
    const uint8_t nat64_priv[16]    = {0, 0x64, 0xff, 0x9b, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 1};
    const uint8_t nat64_local[16]   = {0, 0x64, 0xff, 0x9b, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1};
    const uint8_t v4map_pub[16]     = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 1, 1, 1, 1};
    const uint8_t v4map_loop[16]    = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 127, 0, 0, 1};
    const uint8_t global_v6[16]     = {0x26, 0x06, 0x47, 0x00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1};
    const uint8_t doc_v6[16]        = {0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1};
    check(!pkg_guard_curl_ipv6_disallowed(nat64_pub), "NAT64 well-known prefix with public IPv4 is allowed");
    check(pkg_guard_curl_ipv6_disallowed(nat64_loop), "NAT64 well-known prefix with loopback IPv4 is refused");
    check(pkg_guard_curl_ipv6_disallowed(nat64_priv), "NAT64 well-known prefix with private IPv4 is refused");
    check(pkg_guard_curl_ipv6_disallowed(nat64_local), "RFC 8215 local-use NAT64 prefix is refused");
    check(!pkg_guard_curl_ipv6_disallowed(v4map_pub), "IPv4-mapped public address is allowed");
    check(pkg_guard_curl_ipv6_disallowed(v4map_loop), "IPv4-mapped loopback address is refused");
    check(!pkg_guard_curl_ipv6_disallowed(global_v6), "Global unicast IPv6 is allowed");
    check(pkg_guard_curl_ipv6_disallowed(doc_v6), "Documentation IPv6 prefix is refused");
    spit(at("target"), "keep\n");
    check(symlink(at("target"), at("link")) == 0, "a link");
    check(fails_with(get("/body", "", "", at("link")), "download file"),
          "http_get does not write through a link");
    check(slurp(at("target"), buf, sizeof buf) == 5 && strcmp(buf, "keep\n") == 0,
          "the link's target is unchanged");
    check(mkfifo(at("fifo"), 0600) == 0, "a FIFO");
    check(fails_with(get("/body", "", "", at("fifo")), "download file"),
          "http_get does not write to a FIFO");
    char file_url[PATH_MAX + 16];
    snprintf(file_url, sizeof file_url, "file://%s", at("target"));
    lean_object *u = str(file_url), *ua = str("pkg-guard-check"), *e = str(""), *o = str(at("out"));
    check(fails_with(pkg_guard_http_get(u, ua, e, e, o, DEFAULT_CAP), "Unsupported protocol"),
          "http_get refuses file://");
    lean_object *nul = lean_mk_string_from_bytes("a\0b", 3);
    check(fails_with(pkg_guard_http_get(nul, ua, e, e, o, DEFAULT_CAP), "NUL"),
          "http_get refuses a NUL in a URL");
    check(fails_with(pkg_guard_http_get(u, ua, e, e, nul, DEFAULT_CAP), "NUL"),
          "http_get refuses a NUL in a path");
    lean_dec(nul);
    lean_dec(o);
    lean_dec(e);
    lean_dec(ua);
    lean_dec(u);
}

int main(int argc, char **argv) {
    start(argc, argv, "curl_test");
    base = getenv("CHECK_C_URL");
    check(base != NULL && strncmp(base, "http://127.0.0.1:", 17) == 0,
          "CHECK_C_URL names the local server");
    fetches();
    refusals();
    return done();
}
