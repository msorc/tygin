/* The C side of std/sqlite.tgn, over the system's SQLite (3.14 or later).
 *
 * Every function here keeps the same few promises, which is all that the
 * extern fns of sqlite.tgn rely on (none of them has an 'ensures'):
 *
 * - any argument is fine: indices, lengths and the state of the handle are
 *   checked here, and what is wrong becomes an error in the handle;
 * - a handle (struct tgsql) is never NULL and is valid until tgsql_free;
 * - nothing that is borrowed is kept (SQLite copies what is bound), and a
 *   buffer named in 'writes' is written within its length only.
 *
 * A connection, its statements and its transactions are counted together in
 * tgsql_conn, so the connection is closed when the last of them is freed, in
 * any order. A statement can be in another task than its connection: the
 * connection is opened with SQLite's own mutex (SQLITE_OPEN_FULLMUTEX), the
 * count is atomic, and each handle has an error of its own (tgsql_lock).
 */
#include <sqlite3.h>
#include <limits.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* Codes of our own; SQLite's are positive. */
enum { TGSQL_MISUSE = -1, TGSQL_TYPE = -2, TGSQL_UNBOUND = -3, TGSQL_NO_ROW = -4 };

typedef struct {
	sqlite3 *db;
	int64_t id; /* a number that no other connection has */
	int refs;   /* handles that use db (atomic) */
	int waited; /* SQLite asked to wait for another connection's lock (atomic) */
} tgsql_conn;

/* A handle: a connection, a statement or a transaction (stmt is NULL in
 * the first and the last). */
typedef struct {
	tgsql_conn *conn;
	sqlite3_stmt *stmt;
	int tx;    /* a transaction that is still open */
	int code;  /* the error, 0 if there is none */
	char *msg; /* its text (sqlite3_malloc), or NULL */
	int row;   /* stmt stands on a row */
	int cols;
	int nparams;
	unsigned char *bound; /* per parameter: has it got a value? */
	int64_t tail;         /* where the next statement of the SQL starts */
} tgsql;

/* What tgsql_open and tgsql_prepare give when there is no memory. */
static tgsql tgsql_oom = {.code = SQLITE_NOMEM};

static int tgsql_fail(tgsql *h, int code, char *msg) { /* takes msg over */
	if (h == &tgsql_oom) {
		sqlite3_free(msg);
		return code;
	}
	sqlite3_free(h->msg);
	h->code = code;
	h->msg = msg;
	return code;
}

/* SQLite keeps the error of the last call in the connection, where a call on
 * another statement in another task could replace it: whoever reads it holds
 * the connection's (recursive) mutex from before the call that failed. */
static void tgsql_lock(const tgsql *h) { sqlite3_mutex_enter(sqlite3_db_mutex(h->conn->db)); }
static void tgsql_unlock(const tgsql *h) { sqlite3_mutex_leave(sqlite3_db_mutex(h->conn->db)); }

/* Takes the error of the last call from SQLite. */
static int tgsql_fail_db(tgsql *h, int rc) {
	int x = sqlite3_extended_errcode(h->conn->db);
	if ((x & 0xff) != (rc & 0xff)) return tgsql_fail(h, rc, sqlite3_mprintf("%s", sqlite3_errstr(rc)));
	return tgsql_fail(h, x, sqlite3_mprintf("%s", sqlite3_errmsg(h->conn->db)));
}

static void tgsql_clear(tgsql *h) {
	if (h != &tgsql_oom) tgsql_fail(h, 0, NULL);
}

/* SQLite calls this where waiting for a lock can help. It does not wait
 * here, which would hold up the worker thread and every task on it: the
 * step fails, and sqlite.tgn sleeps and steps again. */
static int tgsql_on_busy(void *p, int n) {
	(void)n;
	__atomic_store_n(&((tgsql_conn *)p)->waited, 1, __ATOMIC_RELAXED);
	return 0;
}

static tgsql *tgsql_new(tgsql_conn *c) {
	tgsql *h = calloc(1, sizeof *h);
	if (!h) return &tgsql_oom;
	h->conn = c;
	__atomic_add_fetch(&c->refs, 1, __ATOMIC_RELAXED);
	return h;
}

static void tgsql_unref(tgsql_conn *c) {
	if (__atomic_sub_fetch(&c->refs, 1, __ATOMIC_ACQ_REL) > 0) return;
	sqlite3_close(c->db);
	free(c);
}

/* drop of sqlite_handle */
void tgsql_free(void *p) {
	tgsql *h = p;
	if (h == &tgsql_oom) return;
	sqlite3_finalize(h->stmt);
	if (h->tx && !sqlite3_get_autocommit(h->conn->db)) sqlite3_exec(h->conn->db, "ROLLBACK", NULL, NULL, NULL);
	sqlite3_free(h->msg);
	free(h->bound);
	tgsql_unref(h->conn);
	free(h);
}

void *tgsql_open(const char *path, int64_t len, int read_only, int create) {
	tgsql_conn *c = calloc(1, sizeof *c);
	if (!c) return &tgsql_oom;
	tgsql *h = tgsql_new(c);
	if (h == &tgsql_oom) {
		free(c);
		return h;
	}
	static int64_t ids;
	c->id = __atomic_add_fetch(&ids, 1, __ATOMIC_RELAXED);
	if (!sqlite3_threadsafe()) {
		tgsql_fail(h, TGSQL_MISUSE, sqlite3_mprintf("this SQLite was built without threads"));
		return h;
	}
	if (memchr(path, 0, (size_t)len)) {
		tgsql_fail(h, SQLITE_CANTOPEN, sqlite3_mprintf("the path has a zero byte in it"));
		return h;
	}
	int flags = read_only ? SQLITE_OPEN_READONLY : SQLITE_OPEN_READWRITE | (create ? SQLITE_OPEN_CREATE : 0);
	int rc = sqlite3_open_v2(path, &c->db, flags | SQLITE_OPEN_FULLMUTEX, NULL);
	if (rc != SQLITE_OK) {
		if (c->db) tgsql_fail_db(h, rc);
		else tgsql_fail(h, rc, NULL);
		return h;
	}
	sqlite3_extended_result_codes(c->db, 1);
	sqlite3_busy_handler(c->db, tgsql_on_busy, c);
#ifdef SQLITE_DBCONFIG_DQS_DML
	/* "x" is a name and never a string, so a misspelled column is an error. */
	sqlite3_db_config(c->db, SQLITE_DBCONFIG_DQS_DML, 0, (int *)0);
	sqlite3_db_config(c->db, SQLITE_DBCONFIG_DQS_DDL, 0, (int *)0);
#endif
	return h;
}

int64_t tgsql_code(const void *p) { return ((const tgsql *)p)->code; }

static const char *tgsql_msg(const tgsql *h) {
	return h->msg ? h->msg : h->code > 0 ? sqlite3_errstr(h->code) : "";
}

int64_t tgsql_msg_len(const void *p) { return (int64_t)strlen(tgsql_msg(p)); }

void tgsql_msg_copy(const void *p, uint8_t *out, int64_t len) {
	const char *m = tgsql_msg(p);
	int64_t n = (int64_t)strlen(m);
	memcpy(out, m, (size_t)(n < len ? n : len));
}

int64_t tgsql_id(const void *p) {
	const tgsql *h = p;
	return h->conn ? h->conn->id : 0;
}

int64_t tgsql_last_id(const void *p) {
	const tgsql *h = p;
	return h->conn ? sqlite3_last_insert_rowid(h->conn->db) : 0;
}

int64_t tgsql_changes(const void *p) {
	const tgsql *h = p;
	return h->conn ? sqlite3_changes(h->conn->db) : 0;
}

/* The rows changed on the connection so far, less 'since'. */
int64_t tgsql_changed(const void *p, int64_t since) {
	const tgsql *h = p;
	return h->conn ? (int64_t)((uint64_t)sqlite3_total_changes(h->conn->db) - (uint64_t)since) : 0;
}

/* ---- Statements ---- */

/* Prepares the statement at sql[from..]. With 'only', it must be the only
 * one; without, tgsql_tail says where the next one starts, and a rest with no
 * statement in it (blanks, comments) gives a handle without a stmt. If
 * SQLite had to wait to read the schema, tgsql_waited says so. */
static void tgsql_prepare_in(tgsql *h, const char *sql, int64_t len, int64_t from, int only);

void *tgsql_prepare(const void *p, const char *sql, int64_t len, int64_t from, int only) {
	const tgsql *db = p;
	if (!db->conn) return &tgsql_oom;
	tgsql *h = tgsql_new(db->conn);
	if (h == &tgsql_oom) return h;
	tgsql_lock(h);
	tgsql_prepare_in(h, sql, len, from, only);
	tgsql_unlock(h);
	return h;
}

static void tgsql_prepare_in(tgsql *h, const char *sql, int64_t len, int64_t from, int only) {
	if (from < 0 || from > len || len - from > INT_MAX - 1) {
		tgsql_fail(h, SQLITE_TOOBIG, NULL);
		return;
	}
	if (memchr(sql + from, 0, (size_t)(len - from))) {
		tgsql_fail(h, TGSQL_MISUSE, sqlite3_mprintf("the SQL has a zero byte in it"));
		return;
	}
	sqlite3 *d = h->conn->db;
	const char *tail = NULL;
	__atomic_store_n(&h->conn->waited, 0, __ATOMIC_RELAXED);
	int rc = sqlite3_prepare_v2(d, sql + from, (int)(len - from) + 1, &h->stmt, &tail);
	if (rc != SQLITE_OK) {
		tgsql_fail_db(h, rc);
		return;
	}
	h->tail = tail ? tail - sql : len;
	if (only && !h->stmt) {
		tgsql_fail(h, TGSQL_MISUSE, sqlite3_mprintf("the SQL has no statement in it"));
		return;
	}
	if (only && h->tail < len) {
		sqlite3_stmt *next = NULL;
		rc = sqlite3_prepare_v2(d, tail, (int)(len - h->tail) + 1, &next, NULL);
		int more = rc != SQLITE_OK || next;
		sqlite3_finalize(next);
		if (more) {
			tgsql_fail(h, TGSQL_MISUSE, sqlite3_mprintf("the SQL has more than one statement: only sql_exec takes several"));
			return;
		}
	}
	h->cols = sqlite3_column_count(h->stmt);
	h->nparams = sqlite3_bind_parameter_count(h->stmt);
	if (h->nparams > 0 && !(h->bound = calloc((size_t)h->nparams, 1))) tgsql_fail(h, SQLITE_NOMEM, NULL);
}

int64_t tgsql_tail(const void *p) { return ((const tgsql *)p)->tail; }
int64_t tgsql_cols(const void *p) { return ((const tgsql *)p)->cols; }

int tgsql_waited(const void *p) {
	const tgsql *h = p;
	return (h->code & 0xff) == SQLITE_BUSY && h->conn && __atomic_load_n(&h->conn->waited, __ATOMIC_RELAXED);
}

static void tgsql_reset(tgsql *h) {
	sqlite3_reset(h->stmt); /* repeats the error of the last step */
	h->row = 0;
}

void tgsql_stmt_reset(void *p) { tgsql_reset(p); }

/* Steps to the next row: 1 there is one, 0 no more (the statement is ready
 * to run again), 2 another connection holds a lock and stepping again later
 * starts over, 3 an error. */
static int tgsql_step_in(tgsql *h);

int64_t tgsql_step(void *p) {
	if (p == &tgsql_oom) return 3;
	tgsql_lock(p);
	int r = tgsql_step_in(p);
	tgsql_unlock(p);
	return r;
}

static int tgsql_step_in(tgsql *h) {
	if (h->code) { /* of a bind since the last step */
		tgsql_reset(h);
		return 3;
	}
	if (!h->stmt) return 0;
	if (!h->row)
		for (int i = 0; i < h->nparams; i++)
			if (!h->bound[i]) {
				const char *name = sqlite3_bind_parameter_name(h->stmt, i + 1);
				tgsql_fail(h, TGSQL_UNBOUND, sqlite3_mprintf("parameter %d%s%s has no value: bind it first", i + 1, name ? " " : "", name ? name : ""));
				return 3;
			}
	sqlite3 *d = h->conn->db;
	int in_tx = !sqlite3_get_autocommit(d), had_row = h->row;
	__atomic_store_n(&h->conn->waited, 0, __ATOMIC_RELAXED);
	int rc = sqlite3_step(h->stmt);
	h->row = rc == SQLITE_ROW;
	if (rc == SQLITE_ROW) return 1;
	if (rc == SQLITE_DONE) {
		sqlite3_reset(h->stmt); /* lets its locks go */
		return 0;
	}
	tgsql_fail_db(h, rc);
	tgsql_reset(h);
	/* Start over only if nothing was seen of the statement and SQLite did
	 * not end the transaction it was in. */
	if ((rc & 0xff) == SQLITE_BUSY && __atomic_load_n(&h->conn->waited, __ATOMIC_RELAXED) && !had_row && in_tx == !sqlite3_get_autocommit(d)) return 2;
	return 3;
}

/* Forgets the error, once it was reported. */
void tgsql_clear_error(void *p) { tgsql_clear(p); }

/* ---- Parameters: from 1; a failure is kept for the next step ---- */

static int tgsql_can_bind(tgsql *h, int64_t i) {
	if (h == &tgsql_oom || h->code) return 0;
	tgsql_reset(h); /* SQLite binds only to a statement that is not running */
	if (i < 1 || i > h->nparams) {
		tgsql_fail(h, SQLITE_RANGE, sqlite3_mprintf("there is no parameter %lld: the statement has %d", (long long)i, h->nparams));
		return 0;
	}
	return 1;
}

static void tgsql_bound(tgsql *h, int64_t i, int rc) {
	h->bound[i - 1] = rc == SQLITE_OK;
	if (rc != SQLITE_OK) tgsql_fail_db(h, rc);
}

void tgsql_bind_null(void *p, int64_t i) {
	if (!tgsql_can_bind(p, i)) return;
	tgsql_lock(p);
	tgsql_bound(p, i, sqlite3_bind_null(((tgsql *)p)->stmt, (int)i));
	tgsql_unlock(p);
}

void tgsql_bind_int(void *p, int64_t i, int64_t v) {
	if (!tgsql_can_bind(p, i)) return;
	tgsql_lock(p);
	tgsql_bound(p, i, sqlite3_bind_int64(((tgsql *)p)->stmt, (int)i, v));
	tgsql_unlock(p);
}

void tgsql_bind_float(void *p, int64_t i, double v) {
	if (!tgsql_can_bind(p, i)) return;
	if (isnan(v)) { /* SQLite would store NULL */
		((tgsql *)p)->bound[i - 1] = 0;
		tgsql_fail(p, SQLITE_MISMATCH, sqlite3_mprintf("parameter %lld is NaN, which SQLite cannot store: bind NULL instead", (long long)i));
		return;
	}
	tgsql_lock(p);
	tgsql_bound(p, i, sqlite3_bind_double(((tgsql *)p)->stmt, (int)i, v));
	tgsql_unlock(p);
}

/* An empty value is not NULL: data is never a null pointer, len may be 0. */
void tgsql_bind_text(void *p, int64_t i, const char *data, int64_t len, int blob) {
	if (!tgsql_can_bind(p, i)) return;
	sqlite3_stmt *s = ((tgsql *)p)->stmt;
	if (!data) data = "";
	tgsql_lock(p);
	tgsql_bound(p, i, blob ? sqlite3_bind_blob64(s, (int)i, data, (sqlite3_uint64)len, SQLITE_TRANSIENT)
	                    : sqlite3_bind_text64(s, (int)i, data, (sqlite3_uint64)len, SQLITE_TRANSIENT, SQLITE_UTF8));
	tgsql_unlock(p);
}

int64_t tgsql_param(void *p, const char *name) {
	tgsql *h = p;
	if (h == &tgsql_oom || h->code) return 0;
	int i = sqlite3_bind_parameter_index(h->stmt, name);
	if (i == 0) tgsql_fail(h, SQLITE_RANGE, sqlite3_mprintf("there is no parameter %s", name));
	return i;
}

/* ---- Columns: from 0, of the current row ---- */

static int tgsql_has(const tgsql *h, int64_t i) { return h->row && i >= 0 && i < h->cols; }

/* SQLITE_INTEGER 1, SQLITE_FLOAT 2, SQLITE_TEXT 3, SQLITE_BLOB 4,
 * SQLITE_NULL 5; 0 when there is no row (or no such column). */
int64_t tgsql_kind(const void *p, int64_t i) {
	const tgsql *h = p;
	return tgsql_has(h, i) ? sqlite3_column_type(h->stmt, (int)i) : 0;
}

int64_t tgsql_int(const void *p, int64_t i) {
	const tgsql *h = p;
	return tgsql_has(h, i) ? sqlite3_column_int64(h->stmt, (int)i) : 0;
}

double tgsql_float(const void *p, int64_t i) {
	const tgsql *h = p;
	return tgsql_has(h, i) ? sqlite3_column_double(h->stmt, (int)i) : 0;
}

/* The bytes of a text or blob, and how many; NULL without memory. Called
 * twice in a row SQLite gives the same bytes: a text is converted (from a
 * UTF-16 database) by the first call only. */
static const void *tgsql_bytes(const tgsql *h, int64_t i, int64_t *n) {
	*n = 0;
	if (!tgsql_has(h, i)) return NULL;
	tgsql_lock(h);
	const void *d = sqlite3_column_type(h->stmt, (int)i) == SQLITE_TEXT ? (const void *)sqlite3_column_text(h->stmt, (int)i)
	                                                                    : sqlite3_column_blob(h->stmt, (int)i);
	*n = sqlite3_column_bytes(h->stmt, (int)i);
	if (!d && sqlite3_errcode(h->conn->db) != SQLITE_NOMEM) d = ""; /* an empty blob */
	tgsql_unlock(h);
	return d;
}

int64_t tgsql_len(const void *p, int64_t i) {
	int64_t n;
	return tgsql_bytes(p, i, &n) ? n : -1;
}

void tgsql_copy(const void *p, int64_t i, uint8_t *out, int64_t len) {
	int64_t n;
	const void *d = tgsql_bytes(p, i, &n);
	if (d) memcpy(out, d, (size_t)(n < len ? n : len));
}

/* Puts "column 2 (age) is NULL, not an int" in the handle. */
void tgsql_mistyped(void *p, int64_t i, const char *want) {
	static const char *const names[] = {"", "an integer", "a float", "text", "a blob", "NULL"};
	tgsql *h = p;
	if (h == &tgsql_oom) return;
	if (!tgsql_has(h, i)) {
		tgsql_fail(h, TGSQL_NO_ROW, sqlite3_mprintf("there is no row to read: sql_step gave false or was not called"));
		return;
	}
	const char *name = sqlite3_column_name(h->stmt, (int)i);
	int64_t k = tgsql_kind(h, i);
	if (k == SQLITE_TEXT || k == SQLITE_BLOB)
		if (tgsql_len(h, i) < 0) {
			tgsql_fail(h, SQLITE_NOMEM, NULL);
			return;
		}
	tgsql_fail(h, TGSQL_TYPE, sqlite3_mprintf("column %lld (%s) is %s, not %s", (long long)i, name ? name : "?", names[k], want));
}

/* ---- Transactions ---- */

/* Marks h, a statement that ran BEGIN, as the transaction it began. */
void tgsql_tx_begun(void *p) { ((tgsql *)p)->tx = 1; }

void tgsql_tx_done(void *p) { ((tgsql *)p)->tx = 0; }
