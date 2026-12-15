/* One HTTP GET with the conditional headers, the body to a file. The handle stays open between
   calls, so that a delta's many small GETs share a connection. */
#include <arpa/inet.h>
#include <curl/curl.h>
#include <fcntl.h>
#include <lean/lean.h>
#include <netinet/in.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <strings.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <unistd.h>

#include "common.h"

#define MAX_BODY_CEILING ((uint64_t)4 << 30)
#define MAX_REDIRECT_BODY ((uint64_t)1 << 20)

struct req_state {
    char etag[1024];
    char last_modified[256];
    FILE *body;
    uint64_t limit;
    uint64_t written;
    uint64_t redir_skipped;
    bool allow_initial_loopback;
    bool redirected;
    bool in_redirect_body;
    bool blocked_target;
    bool too_large;
    bool write_err;
};

static bool valid_header_value(const char *s, size_t len) {
    for (size_t i = 0; i < len; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < 0x20 || c == 0x7f) return false;
    }
    return is_valid_utf8((const uint8_t *)s, len);
}

static void copy_value(char *to, size_t cap, const char *from, size_t len) {
    while (len > 0 && (*from == ' ' || *from == '\t')) from++, len--;
    while (len > 0 && strchr(" \t\r\n", from[len - 1]) != NULL) len--;
    if (len >= cap || !valid_header_value(from, len)) len = 0;
    memcpy(to, from, len);
    to[len] = 0;
}

/* True only for plain http:// targeting a literal loopback host with no userinfo. */
static bool is_loopback_http_url(const char *url) {
    if (strncmp(url, "http://", 7) != 0) return false;
    const char *auth = url + 7;
    const char *end = auth;
    while (*end != '\0' && *end != '/' && *end != '?' && *end != '#') {
        if (*end == '@') return false;
        end++;
    }
    size_t auth_len = (size_t)(end - auth);
    if (auth_len == 0) return false;
    const char *port = NULL;
    if (auth[0] == '[') {
        if (auth_len < 5 || strncmp(auth, "[::1]", 5) != 0) return false;
        port = auth + 5;
    } else if (auth_len >= 9 && strncmp(auth, "127.0.0.1", 9) == 0 &&
               (auth_len == 9 || auth[9] == ':')) {
        port = auth + 9;
    } else if (auth_len >= 9 && strncmp(auth, "localhost", 9) == 0 &&
               (auth_len == 9 || auth[9] == ':')) {
        port = auth + 9;
    } else {
        return false;
    }
    if (port == end) return true;
    if (*port != ':') return false;
    port++;
    if (port == end) return false;
    uint32_t pval = 0;
    for (const char *p = port; p < end; p++) {
        if (*p < '0' || *p > '9') return false;
        pval = pval * 10u + (uint32_t)(*p - '0');
        if (pval > 65535u) return false;
    }
    return pval > 0u;
}

static bool is_ipv4_loopback(uint32_t ip) {
    return (ip >> 24) == 127u;
}

/* Rejects all non-global-unicast IPv4 ranges (RFC 6890). */
static bool is_ipv4_disallowed(uint32_t ip) {
    uint32_t first = ip >> 24;
    if (first == 0u) return true;                            /* 0.0.0.0/8 */
    if (first == 10u) return true;                           /* 10.0.0.0/8 */
    if ((ip & 0xffc00000u) == 0x64400000u) return true;      /* 100.64.0.0/10 */
    if (first == 127u) return true;                          /* 127.0.0.0/8 */
    if ((ip >> 16) == 0xa9feu) return true;                  /* 169.254.0.0/16 */
    if ((ip & 0xfff00000u) == 0xac100000u) return true;      /* 172.16.0.0/12 */
    if ((ip >> 8) == 0xc00000u) return true;                 /* 192.0.0.0/24 */
    if ((ip >> 8) == 0xc00002u) return true;                 /* 192.0.2.0/24 */
    if ((ip >> 16) == 0xc0a8u) return true;                  /* 192.168.0.0/16 */
    if ((ip & 0xfffe0000u) == 0xc6120000u) return true;      /* 198.18.0.0/15 */
    if ((ip >> 8) == 0xc63364u) return true;                 /* 198.51.100.0/24 */
    if ((ip >> 8) == 0xcb0071u) return true;                 /* 203.0.113.0/24 */
    if (first >= 224u) return true;                          /* multicast and reserved (first octet >= 224) */
    return false;
}

static uint32_t be32(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}

static bool is_v4_mapped_v6(const uint8_t b[16]) {
    for (int i = 0; i < 10; i++) {
        if (b[i] != 0) return false;
    }
    return b[10] == 0xffu && b[11] == 0xffu;
}

/* RFC 6052 Well-Known NAT64 prefix 64:ff9b::/96 (embedded IPv4 in bytes 12..15). */
static bool is_nat64_wk_v6(const uint8_t b[16]) {
    if (b[0] != 0x00u || b[1] != 0x64u || b[2] != 0xffu || b[3] != 0x9bu) return false;
    for (int i = 4; i < 12; i++) {
        if (b[i] != 0) return false;
    }
    return true;
}

static bool is_ipv6_loopback(const uint8_t b[16]) {
    if (is_v4_mapped_v6(b)) return is_ipv4_loopback(be32(b + 12));
    for (int i = 0; i < 15; i++) {
        if (b[i] != 0) return false;
    }
    return b[15] == 1u;
}

/* Rejects everything outside IANA Global Unicast (2000::/3) except public IPv4-mapped and
   RFC 6052 well-known NAT64 (64:ff9b::/96) addresses, plus special-purpose prefixes inside 2000::/3. */
static bool is_ipv6_disallowed(const uint8_t b[16]) {
    if (is_v4_mapped_v6(b) || is_nat64_wk_v6(b)) return is_ipv4_disallowed(be32(b + 12));
    if ((b[0] & 0xe0u) != 0x20u) return true;                /* outside 2000::/3: ::, ::1, fc00::/7, fe80::/10, ff00::/8, etc. */
    if (b[0] == 0x20u && b[1] == 0x01u) {
        if (b[2] == 0x00u && b[3] == 0x00u) return true;     /* 2001::/32 Teredo */
        if (b[2] == 0x00u && b[3] == 0x02u && b[4] == 0x00u && b[5] == 0x00u) return true; /* 2001:2::/48 benchmarking */
        if (b[2] == 0x00u && ((b[3] & 0xf0u) == 0x10u || (b[3] & 0xf0u) == 0x20u)) return true; /* 2001:10::/28, 2001:20::/28 ORCHID */
        if (b[2] == 0x0du && b[3] == 0xb8u) return true;     /* 2001:db8::/32 documentation */
    }
    if (b[0] == 0x20u && b[1] == 0x02u) {
        return is_ipv4_disallowed(be32(b + 2));              /* 2002::/16 6to4 */
    }
    return false;
}

bool pkg_guard_curl_ipv6_disallowed(const uint8_t b[16]) {
    return is_ipv6_disallowed(b);
}

static bool ipv4_allowed(const struct req_state *st, uint32_t ip) {
    if (st->allow_initial_loopback && !st->redirected) return is_ipv4_loopback(ip);
    return !is_ipv4_disallowed(ip);
}

static bool ipv6_allowed(const struct req_state *st, const uint8_t b[16]) {
    if (st->allow_initial_loopback && !st->redirected) return is_ipv6_loopback(b);
    return !is_ipv6_disallowed(b);
}

/* Refuse socket creation to disallowed IPs before any TCP SYN is sent. */
static curl_socket_t on_opensocket(void *clientp, curlsocktype purpose,
                                   struct curl_sockaddr *address) {
    struct req_state *st = clientp;
    if (purpose != CURLSOCKTYPE_IPCXN || address == NULL) {
        st->blocked_target = true;
        return CURL_SOCKET_BAD;
    }
    if (address->family == AF_INET) {
        if (address->addrlen < sizeof(struct sockaddr_in)) {
            st->blocked_target = true;
            return CURL_SOCKET_BAD;
        }
        struct sockaddr_in s4;
        memcpy(&s4, &address->addr, sizeof s4);
        if (!ipv4_allowed(st, ntohl(s4.sin_addr.s_addr))) {
            st->blocked_target = true;
            return CURL_SOCKET_BAD;
        }
    } else if (address->family == AF_INET6) {
        if (address->addrlen < sizeof(struct sockaddr_in6)) {
            st->blocked_target = true;
            return CURL_SOCKET_BAD;
        }
        struct sockaddr_in6 s6;
        memcpy(&s6, &address->addr, sizeof s6);
        if (!ipv6_allowed(st, s6.sin6_addr.s6_addr)) {
            st->blocked_target = true;
            return CURL_SOCKET_BAD;
        }
    } else {
        st->blocked_target = true;
        return CURL_SOCKET_BAD;
    }
    return socket(address->family, address->socktype | SOCK_CLOEXEC, address->protocol);
}

/* Defense-in-depth before every request, including pooled keep-alive connections and redirects. */
static int on_prereq(void *clientp, char *conn_primary_ip, char *conn_local_ip,
                     int conn_primary_port, int conn_local_port) {
    (void)conn_local_ip;
    (void)conn_primary_port;
    (void)conn_local_port;
    struct req_state *st = clientp;
    if (conn_primary_ip == NULL || conn_primary_ip[0] == '\0') {
        st->blocked_target = true;
        return CURL_PREREQFUNC_ABORT;
    }
    char ipbuf[INET6_ADDRSTRLEN + 16];
    const char *src = conn_primary_ip;
    size_t len = strlen(src);
    if (len >= 2 && src[0] == '[' && src[len - 1] == ']') {
        src++;
        len -= 2;
    }
    const char *pct = memchr(src, '%', len);
    if (pct != NULL) len = (size_t)(pct - src);
    if (len == 0 || len >= sizeof ipbuf) {
        st->blocked_target = true;
        return CURL_PREREQFUNC_ABORT;
    }
    memcpy(ipbuf, src, len);
    ipbuf[len] = '\0';
    struct in_addr a4;
    if (inet_pton(AF_INET, ipbuf, &a4) == 1) {
        if (!ipv4_allowed(st, ntohl(a4.s_addr))) {
            st->blocked_target = true;
            return CURL_PREREQFUNC_ABORT;
        }
        st->blocked_target = false;
        return CURL_PREREQFUNC_OK;
    }
    struct in6_addr a6;
    if (inet_pton(AF_INET6, ipbuf, &a6) == 1) {
        if (!ipv6_allowed(st, a6.s6_addr)) {
            st->blocked_target = true;
            return CURL_PREREQFUNC_ABORT;
        }
        st->blocked_target = false;
        return CURL_PREREQFUNC_OK;
    }
    st->blocked_target = true;
    return CURL_PREREQFUNC_ABORT;
}

/* A redirect's response comes first: each status line starts the headers again. */
static size_t on_header(char *line, size_t size, size_t n, void *user) {
    struct req_state *st = user;
    size_t len = size * n;
    if (len >= 5 && strncmp(line, "HTTP/", 5) == 0) {
        st->etag[0] = st->last_modified[0] = 0;
        st->in_redirect_body = false;
        const char *sp = memchr(line + 5, ' ', len - 5);
        if (sp != NULL && (size_t)(line + len - sp) >= 4 &&
            sp[1] == '3' && sp[2] >= '0' && sp[2] <= '9' && sp[3] >= '0' && sp[3] <= '9') {
            int code = (sp[1] - '0') * 100 + (sp[2] - '0') * 10 + (sp[3] - '0');
            if (code >= 300 && code <= 399 && code != 304) {
                st->redirected = true;
                st->in_redirect_body = true;
            }
        }
    } else if (len >= 5 && strncasecmp(line, "etag:", 5) == 0) {
        copy_value(st->etag, sizeof st->etag, line + 5, len - 5);
    } else if (len >= 14 && strncasecmp(line, "last-modified:", 14) == 0) {
        copy_value(st->last_modified, sizeof st->last_modified, line + 14, len - 14);
    }
    return len;
}

static size_t on_body(char *ptr, size_t size, size_t nmemb, void *user) {
    struct req_state *st = user;
    if (size != 0 && nmemb > SIZE_MAX / size) {
        st->too_large = true;
        return 0;
    }
    size_t len = size * nmemb;
    if (len == 0) return 0;
    if (st->in_redirect_body) {
        if ((uint64_t)len > MAX_REDIRECT_BODY - st->redir_skipped) {
            st->too_large = true;
            return 0;
        }
        st->redir_skipped += (uint64_t)len;
        return len;
    }
    if ((uint64_t)len > st->limit - st->written) {
        st->too_large = true;
        return 0;
    }
    if (fwrite(ptr, 1, len, st->body) != len) {
        st->write_err = true;
        return 0;
    }
    st->written += (uint64_t)len;
    return len;
}

static lean_obj_res io_error(const char *message) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}

/* Appends one conditional request header. Rejects CR/LF/controls/NUL and frees the list on OOM. */
static int add_header(struct curl_slist **list, const char *name, b_lean_obj_arg value_obj) {
    if (has_nul(value_obj)) return -1;
    const char *value = lean_string_cstr(value_obj);
    size_t vlen = strlen(value);
    if (vlen == 0) return 0;
    if (!valid_header_value(value, vlen)) return -1;
    char line[2048];
    int n = snprintf(line, sizeof line, "%s: %s", name, value);
    if (n < 0 || (size_t)n >= sizeof line) return -1;
    struct curl_slist *next = curl_slist_append(*list, line);
    if (next == NULL) {
        curl_slist_free_all(*list);
        *list = NULL;
        return -2;
    }
    *list = next;
    return 0;
}

static FILE *open_body(const char *path) {
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK, 0600);
    if (fd < 0) return NULL;
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
        close(fd);
        return NULL;
    }
    FILE *body = fdopen(fd, "wb");
    if (body == NULL) close(fd);
    return body;
}

/* PkgGuard.Net.Response: status, etag, lastModified. Any answer is a result; only a failure to
   get one is an error. */
LEAN_EXPORT lean_obj_res pkg_guard_http_get(b_lean_obj_arg url, b_lean_obj_arg user_agent,
                                            b_lean_obj_arg etag, b_lean_obj_arg last_modified,
                                            b_lean_obj_arg path, uint64_t max_bytes) {
    if (has_nul(url) || has_nul(user_agent) || has_nul(path))
        return io_error("curl: NUL byte in argument");
    if (max_bytes == 0 || max_bytes > MAX_BODY_CEILING)
        return io_error("curl: invalid max download size");
    const char *url_str = lean_string_cstr(url);
    bool loopback_http = is_loopback_http_url(url_str);
    static CURL *curl;
    if (curl == NULL) curl = curl_easy_init();
    if (curl == NULL) return io_error("curl: cannot start");
    struct curl_slist *headers = NULL;
    int h1 = add_header(&headers, "If-None-Match", etag);
    if (h1 != 0) {
        curl_slist_free_all(headers);
        return io_error(h1 == -2 ? "curl: out of memory" : "curl: invalid If-None-Match header");
    }
    int h2 = add_header(&headers, "If-Modified-Since", last_modified);
    if (h2 != 0) {
        curl_slist_free_all(headers);
        return io_error(h2 == -2 ? "curl: out of memory" : "curl: invalid If-Modified-Since header");
    }
    FILE *body = open_body(lean_string_cstr(path));
    if (body == NULL) {
        curl_slist_free_all(headers);
        return io_error("cannot create the download file");
    }
    struct req_state st;
    memset(&st, 0, sizeof st);
    st.body = body;
    st.limit = max_bytes;
    st.allow_initial_loopback = loopback_http;
    curl_easy_reset(curl);
    curl_easy_setopt(curl, CURLOPT_URL, url_str);
    curl_easy_setopt(curl, CURLOPT_USERAGENT, lean_string_cstr(user_agent));
    curl_easy_setopt(curl, CURLOPT_HTTPHEADER, headers);
    curl_easy_setopt(curl, CURLOPT_PROTOCOLS_STR, loopback_http ? "http,https" : "https");
    curl_easy_setopt(curl, CURLOPT_REDIR_PROTOCOLS_STR, "https");
    curl_easy_setopt(curl, CURLOPT_FOLLOWLOCATION, 1L);
    curl_easy_setopt(curl, CURLOPT_MAXREDIRS, 10L);
    curl_easy_setopt(curl, CURLOPT_NOSIGNAL, 1L);
    curl_easy_setopt(curl, CURLOPT_CONNECTTIMEOUT, 30L);
    curl_easy_setopt(curl, CURLOPT_TIMEOUT, 3600L);
    curl_easy_setopt(curl, CURLOPT_LOW_SPEED_LIMIT, 1024L);
    curl_easy_setopt(curl, CURLOPT_LOW_SPEED_TIME, 120L);
    curl_easy_setopt(curl, CURLOPT_MAXFILESIZE_LARGE, (curl_off_t)max_bytes);
    curl_easy_setopt(curl, CURLOPT_OPENSOCKETFUNCTION, on_opensocket);
    curl_easy_setopt(curl, CURLOPT_OPENSOCKETDATA, &st);
    curl_easy_setopt(curl, CURLOPT_PREREQFUNCTION, on_prereq);
    curl_easy_setopt(curl, CURLOPT_PREREQDATA, &st);
    curl_easy_setopt(curl, CURLOPT_WRITEFUNCTION, on_body);
    curl_easy_setopt(curl, CURLOPT_WRITEDATA, &st);
    curl_easy_setopt(curl, CURLOPT_HEADERFUNCTION, on_header);
    curl_easy_setopt(curl, CURLOPT_HEADERDATA, &st);
    CURLcode code = curl_easy_perform(curl);
    long status = 0;
    curl_easy_getinfo(curl, CURLINFO_RESPONSE_CODE, &status);
    curl_slist_free_all(headers);
    int closed = fclose(body);
    if (code != CURLE_OK) {
        if (st.blocked_target) return io_error("curl: refused connection to loopback or private address");
        if (st.too_large || code == CURLE_FILESIZE_EXCEEDED)
            return io_error("curl: download exceeds size limit");
        if (st.write_err) return io_error("cannot write the download file");
        return io_error(curl_easy_strerror(code));
    }
    if (closed != 0) return io_error("cannot write the download file");
    size_t etag_len = strlen(st.etag);
    size_t lm_len = strlen(st.last_modified);
    if (!is_valid_utf8((const uint8_t *)st.etag, etag_len)) etag_len = 0;
    if (!is_valid_utf8((const uint8_t *)st.last_modified, lm_len)) lm_len = 0;
    lean_object *res = lean_alloc_ctor(0, 3, 0);
    lean_ctor_set(res, 0, lean_box((size_t)(status < 0 ? 0 : status)));
    lean_ctor_set(res, 1, lean_mk_string_from_bytes(st.etag, etag_len));
    lean_ctor_set(res, 2, lean_mk_string_from_bytes(st.last_modified, lm_len));
    return lean_io_result_mk_ok(res);
}
