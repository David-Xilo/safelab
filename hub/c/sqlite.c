// The hub's SQLite C shim (plan D24, D25), with refcounted handles and per-connection prepared statement cache.
#include <lean/lean.h>
#include <pthread.h>
#include <sqlite3.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/random.h>
#include <errno.h>

/* Huge pages turn the allocator's small heap into 2 MB steps: 62 MB resident against 19 MB. */
__attribute__((constructor(101))) static void small_pages(void) { prctl(PR_SET_THP_DISABLE, 1, 0, 0, 0); }

/* The toolchain links a glibc older than fcntl64, the one symbol the system's static SQLite
   wants from a newer one; on x86-64 the two are the same call. */
extern int fcntl(int fd, int cmd, ...);
int fcntl64(int fd, int cmd, long arg) { return fcntl(fd, cmd, arg); }

static lean_obj_res ok(lean_obj_arg v) { return lean_io_result_mk_ok(v); }
static lean_obj_res unit(void) { return ok(lean_box(0)); }
static lean_obj_res io_error(const char *msg) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string_from_bytes(msg, strlen(msg))));
}
static lean_obj_res fail(sqlite3 *db, const char *what) {
  char msg[512];
  snprintf(msg, sizeof msg, "%s: %s", what, db ? sqlite3_errmsg(db) : "out of memory");
  return io_error(msg);
}

#define STMT_CACHE_CAP 64
#define STMT_CACHE_MAX_SQL 4096

typedef struct {
  char *sql;
  size_t sql_len;
  uint64_t hash;
  sqlite3_stmt *st;
  uint64_t last_used;
  uint8_t in_use;
} cached_stmt;

typedef struct {
  pthread_mutex_t mu;
  sqlite3 *db;
  size_t refs;
  size_t active_stmts;
  int closed;
  uint64_t tick;
  cached_stmt cache[STMT_CACHE_CAP];
} db_inner;

typedef struct { db_inner *inner; } db_handle;
typedef struct {
  sqlite3_stmt *st;
  db_inner *db;
  int cache_slot;
} st_handle;

static lean_external_class *db_class, *st_class;

static uint64_t fnv1a(const char *s, size_t n) {
  uint64_t h = 14695981039346656037ULL;
  for (size_t i = 0; i < n; i++) {
    h ^= (unsigned char)s[i];
    h *= 1099511628211ULL;
  }
  return h;
}

static void db_clear_cache_locked(db_inner *d) {
  for (int i = 0; i < STMT_CACHE_CAP; i++) {
    if (d->cache[i].st && !d->cache[i].in_use) {
      sqlite3_finalize(d->cache[i].st);
      free(d->cache[i].sql);
      memset(&d->cache[i], 0, sizeof d->cache[i]);
    }
  }
}

static void db_maybe_close_locked(db_inner *d) {
  if (d->closed && d->active_stmts == 0 && d->db) {
    db_clear_cache_locked(d);
    sqlite3_close_v2(d->db);
    d->db = NULL;
  }
}

static void db_ref(db_inner *d) {
  __atomic_fetch_add(&d->refs, 1, __ATOMIC_RELAXED);
}

static void db_unref(db_inner *d) {
  if (!d) return;
  if (__atomic_sub_fetch(&d->refs, 1, __ATOMIC_ACQ_REL) == 0) {
    for (int i = 0; i < STMT_CACHE_CAP; i++) {
      if (d->cache[i].st) sqlite3_finalize(d->cache[i].st);
      free(d->cache[i].sql);
    }
    if (d->db) sqlite3_close_v2(d->db);
    pthread_mutex_destroy(&d->mu);
    free(d);
  }
}

static void db_close_inner(db_handle *h) {
  db_inner *d = h->inner;
  if (!d) return;
  pthread_mutex_lock(&d->mu);
  d->closed = 1;
  db_clear_cache_locked(d);
  db_maybe_close_locked(d);
  pthread_mutex_unlock(&d->mu);
}

static void st_release(st_handle *sh) {
  db_inner *d = sh->db;
  if (!d) return;
  pthread_mutex_lock(&d->mu);
  sqlite3_stmt *st = sh->st;
  int slot = sh->cache_slot;
  if (st) {
    sh->st = NULL;
    sh->cache_slot = -1;
    if (slot >= 0 && !d->closed) {
      sqlite3_reset(st);
      sqlite3_clear_bindings(st);
      d->cache[slot].in_use = 0;
    } else {
      if (slot >= 0) {
        free(d->cache[slot].sql);
        memset(&d->cache[slot], 0, sizeof d->cache[slot]);
      }
      sqlite3_finalize(st);
    }
    if (d->active_stmts > 0) d->active_stmts--;
    db_maybe_close_locked(d);
  }
  pthread_mutex_unlock(&d->mu);
}

static void db_free(void *p) {
  db_handle *h = (db_handle *)p;
  db_close_inner(h);
  db_unref(h->inner);
  free(h);
}
static void st_free(void *p) {
  st_handle *sh = (st_handle *)p;
  st_release(sh);
  db_unref(sh->db);
  free(sh);
}
static void no_refs(void *h, b_lean_obj_arg f) { (void)h; (void)f; }
static pthread_once_t once = PTHREAD_ONCE_INIT;
static void classes(void) {
  db_class = lean_register_external_class(db_free, no_refs);
  st_class = lean_register_external_class(st_free, no_refs);
}

static lean_obj_res wrap_db(sqlite3 *db) {
  pthread_once(&once, classes);
  db_inner *d = calloc(1, sizeof *d);
  db_handle *h = malloc(sizeof *h);
  if (!d || !h) {
    free(d);
    free(h);
    sqlite3_close_v2(db);
    return io_error("out of memory");
  }
  if (pthread_mutex_init(&d->mu, NULL) != 0) {
    free(d);
    free(h);
    sqlite3_close_v2(db);
    return io_error("pthread_mutex_init failed");
  }
  d->db = db;
  d->refs = 1;
  h->inner = d;
  return ok(lean_alloc_external(db_class, h));
}

static lean_obj_res wrap_st_locked(sqlite3_stmt *st, db_inner *d, int slot) {
  pthread_once(&once, classes);
  st_handle *sh = malloc(sizeof *sh);
  if (!sh) {
    if (slot >= 0) {
      free(d->cache[slot].sql);
      memset(&d->cache[slot], 0, sizeof d->cache[slot]);
    }
    sqlite3_finalize(st);
    return io_error("out of memory");
  }
  db_ref(d);
  d->active_stmts++;
  sh->st = st;
  sh->db = d;
  sh->cache_slot = slot;
  return ok(lean_alloc_external(st_class, sh));
}

static db_handle *as_db(b_lean_obj_arg o) { return (db_handle *)lean_get_external_data(o); }
static st_handle *as_st(b_lean_obj_arg o) { return (st_handle *)lean_get_external_data(o); }

static const char *nul_free_cstr(b_lean_obj_arg s) {
  const char *c = lean_string_cstr(s);
  return strlen(c) == lean_string_size(s) - 1 ? c : NULL;
}

LEAN_EXPORT lean_obj_res hub_db_open(b_lean_obj_arg path, uint8_t write) {
  const char *p = nul_free_cstr(path);
  if (!p) return io_error("open the store: the path holds a NUL byte");
  sqlite3 *db = NULL;
  int flags = write ? SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE : SQLITE_OPEN_READONLY;
  if (sqlite3_open_v2(p, &db, flags, NULL) != SQLITE_OK) {
    lean_obj_res r = fail(db, "open the store");
    sqlite3_close_v2(db);
    return r;
  }
  sqlite3_busy_timeout(db, 5000);
  return wrap_db(db);
}
LEAN_EXPORT lean_obj_res hub_db_close(b_lean_obj_arg o) { db_close_inner(as_db(o)); return unit(); }
LEAN_EXPORT lean_obj_res hub_db_exec(b_lean_obj_arg o, b_lean_obj_arg sql) {
  db_inner *d = as_db(o)->inner;
  if (!d) return io_error("the store handle is closed");
  const char *s = nul_free_cstr(sql);
  if (!s) return io_error("exec: the SQL holds a NUL byte");
  pthread_mutex_lock(&d->mu);
  lean_obj_res res = (!d->db || d->closed)
    ? io_error("the store handle is closed")
    : (sqlite3_exec(d->db, s, NULL, NULL, NULL) == SQLITE_OK ? unit() : fail(d->db, "exec"));
  pthread_mutex_unlock(&d->mu);
  return res;
}
LEAN_EXPORT lean_obj_res hub_db_changes(b_lean_obj_arg o) {
  db_inner *d = as_db(o)->inner;
  if (!d) return io_error("the store handle is closed");
  pthread_mutex_lock(&d->mu);
  lean_obj_res res = (!d->db || d->closed)
    ? io_error("the store handle is closed")
    : ok(lean_box_uint64((uint64_t)sqlite3_changes64(d->db)));
  pthread_mutex_unlock(&d->mu);
  return res;
}
LEAN_EXPORT lean_obj_res hub_db_prepare(b_lean_obj_arg o, b_lean_obj_arg sql) {
  db_inner *d = as_db(o)->inner;
  if (!d) return io_error("the store handle is closed");
  const char *s = nul_free_cstr(sql);
  if (!s) return io_error("prepare: the SQL holds a NUL byte");
  size_t len = lean_string_size(sql) - 1;
  uint64_t h = fnv1a(s, len);

  pthread_mutex_lock(&d->mu);
  if (!d->db || d->closed) {
    pthread_mutex_unlock(&d->mu);
    return io_error("the store handle is closed");
  }
  int free_slot = -1;
  int evict_slot = -1;
  uint64_t oldest = UINT64_MAX;

  if (len <= STMT_CACHE_MAX_SQL) {
    for (int i = 0; i < STMT_CACHE_CAP; i++) {
      cached_stmt *c = &d->cache[i];
      if (!c->st) {
        if (free_slot < 0) free_slot = i;
        continue;
      }
      if (c->in_use) continue;
      if (c->hash == h && c->sql_len == len && memcmp(c->sql, s, len) == 0) {
        c->in_use = 1;
        c->last_used = ++d->tick;
        lean_obj_res res = wrap_st_locked(c->st, d, i);
        pthread_mutex_unlock(&d->mu);
        return res;
      }
      if (c->last_used < oldest) {
        oldest = c->last_used;
        evict_slot = i;
      }
    }
  }

  sqlite3_stmt *st = NULL;
  unsigned prep_flags = len <= STMT_CACHE_MAX_SQL ? SQLITE_PREPARE_PERSISTENT : 0;
  if (sqlite3_prepare_v3(d->db, s, -1, prep_flags, &st, NULL) != SQLITE_OK) {
    lean_obj_res res = fail(d->db, "prepare");
    pthread_mutex_unlock(&d->mu);
    return res;
  }
  if (!st) {
    pthread_mutex_unlock(&d->mu);
    return io_error("prepare: the SQL holds no statement");
  }

  int slot = -1;
  if (len <= STMT_CACHE_MAX_SQL) {
    int target = free_slot >= 0 ? free_slot : evict_slot;
    if (target >= 0) {
      char *copy = malloc(len + 1);
      if (copy) {
        memcpy(copy, s, len + 1);
        if (d->cache[target].st) {
          sqlite3_finalize(d->cache[target].st);
          free(d->cache[target].sql);
        }
        d->cache[target] = (cached_stmt){
          .sql = copy, .sql_len = len, .hash = h, .st = st, .last_used = ++d->tick, .in_use = 1
        };
        slot = target;
      }
    }
  }
  lean_obj_res res = wrap_st_locked(st, d, slot);
  pthread_mutex_unlock(&d->mu);
  return res;
}

LEAN_EXPORT lean_obj_res hub_st_finalize(b_lean_obj_arg o) { st_release(as_st(o)); return unit(); }
static lean_obj_res bound(sqlite3_stmt *st, int rc) { return rc == SQLITE_OK ? unit() : fail(sqlite3_db_handle(st), "bind"); }
LEAN_EXPORT lean_obj_res hub_st_bind_text(b_lean_obj_arg o, uint32_t i, b_lean_obj_arg v) {
  st_handle *sh = as_st(o);
  db_inner *d = sh->db;
  pthread_mutex_lock(&d->mu);
  lean_obj_res res = !sh->st
    ? io_error("the store handle is closed")
    : bound(sh->st, sqlite3_bind_text64(sh->st, (int)i, lean_string_cstr(v), lean_string_size(v) - 1, SQLITE_TRANSIENT, SQLITE_UTF8));
  pthread_mutex_unlock(&d->mu);
  return res;
}
/* Lean's IR passes an `Int64` as uint64_t; SQLite's 64-bit integer takes the same bits back. */
LEAN_EXPORT lean_obj_res hub_st_bind_int(b_lean_obj_arg o, uint32_t i, uint64_t v) {
  st_handle *sh = as_st(o);
  db_inner *d = sh->db;
  pthread_mutex_lock(&d->mu);
  lean_obj_res res = !sh->st
    ? io_error("the store handle is closed")
    : bound(sh->st, sqlite3_bind_int64(sh->st, (int)i, (sqlite3_int64)v));
  pthread_mutex_unlock(&d->mu);
  return res;
}
LEAN_EXPORT lean_obj_res hub_st_bind_null(b_lean_obj_arg o, uint32_t i) {
  st_handle *sh = as_st(o);
  db_inner *d = sh->db;
  pthread_mutex_lock(&d->mu);
  lean_obj_res res = !sh->st
    ? io_error("the store handle is closed")
    : bound(sh->st, sqlite3_bind_null(sh->st, (int)i));
  pthread_mutex_unlock(&d->mu);
  return res;
}

// true: a row; false: done.
LEAN_EXPORT lean_obj_res hub_st_step(b_lean_obj_arg o) {
  st_handle *sh = as_st(o);
  db_inner *d = sh->db;
  pthread_mutex_lock(&d->mu);
  lean_obj_res res;
  if (!sh->st) {
    res = io_error("the store handle is closed");
  } else {
    int rc = sqlite3_step(sh->st);
    res = rc == SQLITE_ROW || rc == SQLITE_DONE ? ok(lean_box(rc == SQLITE_ROW)) : fail(sqlite3_db_handle(sh->st), "step");
  }
  pthread_mutex_unlock(&d->mu);
  return res;
}
LEAN_EXPORT lean_obj_res hub_st_null(b_lean_obj_arg o, uint32_t i) {
  st_handle *sh = as_st(o);
  db_inner *d = sh->db;
  pthread_mutex_lock(&d->mu);
  lean_obj_res res = !sh->st
    ? io_error("the store handle is closed")
    : ok(lean_box(sqlite3_column_type(sh->st, (int)i) == SQLITE_NULL));
  pthread_mutex_unlock(&d->mu);
  return res;
}
LEAN_EXPORT lean_obj_res hub_st_int(b_lean_obj_arg o, uint32_t i) {
  st_handle *sh = as_st(o);
  db_inner *d = sh->db;
  pthread_mutex_lock(&d->mu);
  lean_obj_res res = !sh->st
    ? io_error("the store handle is closed")
    : ok(lean_box_uint64((uint64_t)sqlite3_column_int64(sh->st, (int)i)));
  pthread_mutex_unlock(&d->mu);
  return res;
}

// The column's bytes; Lean checks they are UTF-8, as rusqlite does. Reports OOM instead of empty bytes.
LEAN_EXPORT lean_obj_res hub_st_bytes(b_lean_obj_arg o, uint32_t i) {
  st_handle *sh = as_st(o);
  db_inner *d = sh->db;
  pthread_mutex_lock(&d->mu);
  lean_obj_res res;
  if (!sh->st) {
    res = io_error("the store handle is closed");
  } else {
    int col = (int)i;
    sqlite3 *db = sqlite3_db_handle(sh->st);
    if (sqlite3_column_type(sh->st, col) == SQLITE_NULL) {
      res = ok(lean_alloc_sarray(1, 0, 0));
    } else {
      const void *text = sqlite3_column_text(sh->st, col);
      if (!text) {
        res = sqlite3_errcode(db) == SQLITE_NOMEM ? fail(db, "column") : ok(lean_alloc_sarray(1, 0, 0));
      } else {
        int bytes = sqlite3_column_bytes(sh->st, col);
        if (bytes < 0) {
          res = fail(db, "column");
        } else {
          size_t n = (size_t)bytes;
          lean_object *out = lean_alloc_sarray(1, n, n);
          if (n) memcpy(lean_sarray_cptr(out), text, n);
          res = ok(out);
        }
      }
    }
  }
  pthread_mutex_unlock(&d->mu);
  return res;
}

LEAN_EXPORT lean_obj_res hub_random_bytes(uint32_t n) {
  lean_object *out = lean_alloc_sarray(1, n, n);
  uint8_t *p = lean_sarray_cptr(out);
  size_t off = 0;
  while (off < n) {
    ssize_t r = getrandom(p + off, n - off, 0);
    if (r < 0) {
      if (errno == EINTR) continue;
      lean_dec(out);
      return io_error("getrandom failed");
    }
    off += (size_t)r;
  }
  return ok(out);
}
