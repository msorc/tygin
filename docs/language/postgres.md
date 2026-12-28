# PostgreSQL: `std/postgres`

`import "std/postgres"` talks to a [PostgreSQL](https://www.postgresql.org)
server, version 10 or later, over TLS. It is written in Tygin and needs no
libpq. It is used as [`std/sqlite`](sqlite.md) is, with `pg_` in place of
`sql_`: linear connections, statements and transactions, values by binding
only, and every failure a `result`.

```tygin
import "std/postgres"

fn names(db: &pg_db(d), longer: int) -> result[int, pg_error] {
  let add = db.pg_prepare("INSERT INTO users (name) VALUES ($1)")?;
  defer free(add);
  for i in 0..3 {
    let name = f"user {i}";
    defer free(name);
    add.pg_bind_text(1, name);
    add.pg_run(db)?;
  }
  let q = db.pg_query("SELECT id, name FROM users WHERE id > $1", 2)?;
  defer free(q);
  q.pg_bind_int(1, longer);
  var last = 0;
  while q.pg_step(db)? {
    let name = q.pg_text(1)?;
    defer free(name);
    last = q.pg_int(0)?;
    println(f"{last} {name}");
  }
  Ok(last)
}

fn run(url: &text(n)) -> result[int, text] {
  let db = pg_open_url(url).pg_err_text("connecting")?;
  defer free(db);  // closes it, on every path
  db.pg_exec("CREATE TEMP TABLE users (id bigserial PRIMARY KEY, name text UNIQUE)")
    .pg_err_text("making the table")?;
  names(db, 1).pg_err_text("listing the names")
}

fn main() {
  match get_env("DATABASE_URL") {
    Unset => println("set DATABASE_URL"),
    Set(url) => {
      match run(url) {
        Ok(id) => println(id),  // 2 user 1, 3 user 2, 3
        Err(e) => {
          println(e);
          free(e);
        }
      }
      free(url);
    }
  }
}
```

[examples/postgres.tgn](../../examples/postgres.tgn) is a larger program:
rows read into records, errors told apart, and a transfer that runs again
when it loses against another one.

A program that imports `std/postgres` links OpenSSL, as every program with
[TLS](network.md#tls) does.

## What the compiler checks

- **Everything is freed.** Connections (`pg_db`), statements (`pg_stmt`) and
  transactions (`pg_tx`) are linear: forgetting one is an error, and so is a
  `?` that would skip its `free`. Write the `defer` right after each.
- **Nothing runs on a closed connection**, and **a statement stays with its
  connection**: what runs a statement takes the connection too, and in `fn
  f(db: &pg_db(d), st: &pg_stmt(d, 2))` the two `d`s say that they belong
  together.
- **Columns are in range.** `pg_query(db, sql, 2)` compares the number with
  the statement's once (`PG_COLUMNS` if they differ), and from there
  `pg_int(q, 2)` does not compile. A function that reads a row says how many
  it wants: `fn account_row(q: &pg_stmt(d, 4))`.
- **SQL is a literal of the program**, so an injection is a type error.
- **A transaction is committed once**: a second `pg_commit` does not compile.
- **The password cannot be printed.** `println(options)` is an error of the
  compiler, and the field is private. No error text holds it.

What the server sends is input like any other: a message that makes no
sense, is cut short or claims an absurd size is a `PG_PROTOCOL` error and
breaks the connection. It cannot crash the program.

## Connecting

| Function | |
|---|---|
| `pg_open_url(url)` | connects to `postgres://user:password@host:port/database` |
| `pg_options_new(host, user, password, database)` | the options, to change before `pg_open` |
| `pg_options_url(url)` | the options of a URL, `result[pg_options, pg_error]` |
| `pg_open(o)` | connects and logs in, `result[pg_db, pg_error]`; `o` can be used again |
| `pg_set_ca(o, path)` | trust the CAs of this PEM file instead of the system's |
| `pg_set_cert(o, cert, key)` | show a client certificate |
| `pg_set_app(o, name)` | the `application_name` in `pg_stat_activity` |
| `pg_is_broken(db)` | is the connection of no more use? |

| Field of `pg_options` | Default | |
|---|---|---|
| `host`, `port`, `user`, `database` | port 5432 | |
| `tls` | `true` | TLS, with the certificate and the host name checked |
| `connect_ms` | `10_000` | for all of connecting and logging in |
| `query_ms` | `30_000` | for each call that runs a statement |
| `max_result` | 64 MiB | the bytes that one result may have |
| `prepared` | `true` | keep statements at the server |

```tygin
import "std/postgres"

fn open_app(password: &text(n)) -> result[pg_db, pg_error] {
  let o = pg_options_new("db.example.org", "app", password, "shop");
  defer free(o);
  o.query_ms = 5000;
  pg_set_app(o, "shop");
  pg_open(o)
}
```

A URL takes these parameters after `?`, and refuses others: `sslmode`
(`verify-full`, the default, or `disable`), `sslrootcert`, `sslcert`,
`sslkey`, `application_name`, `connect_timeout` (seconds). A password with
special characters is percent-encoded (`url_encode`).

**TLS.** The connection asks for TLS and stops if the server has none. There
is no `sslmode=require` or `prefer`: those encrypt without knowing to whom.
For a server with a certificate of its own, name its CA (`sslrootcert`).
`sslmode=disable` sends everything in plain text; it is for a server on the
same machine.

**Passwords.** The login is SCRAM-SHA-256, which shows that the client knows
the password without sending it, and that the server knows it too. A server
that asks for the password itself, or for its MD5, gets none (`PG_AUTH`): set
`password_encryption = 'scram-sha-256'` there and the user's password again.
SCRAM itself is [`std/scram`](service-libraries.md#passwords-over-a-network-stdscram).

## SQL and values

`pg_exec`, `pg_prepare` and `pg_query` take the SQL as a `str`, which is a
literal (or a `const`) of the program and nothing else:

```
let sql = f"DELETE FROM users WHERE name = '{name}'";
db.pg_exec(sql)?;   // error: argument 'sql' should be str, found text
```

**Bind the value instead.** It travels apart from the SQL:

```
let del = db.pg_prepare("DELETE FROM users WHERE name = $1")?;
defer free(del);
del.pg_bind_text(1, name);
del.pg_run(db)?;
```

For SQL that the program puts together (a file of migrations, a column to
sort by) there are `pg_exec_dynamic(db, t)` and `pg_prepare_dynamic(db, t)`
with a `text`. Never put a value into it: whoever chose the value would
choose the SQL. A list of any length needs none of this: bind one array,
`WHERE id = ANY($1::bigint[])` with the text `{1,2,3}`.

`pg_exec` runs one or more statements without parameters, as one
transaction, drops their rows and gives the number of rows changed. A
`"""` literal holds a schema over several lines.

**Prepared statements.** The server parses each SQL text once per
connection: a second `pg_prepare` of the same `str` costs nothing, so make
the statement where you use it. `free(st)` frees only this side. (Behind a
pooler that gives each transaction another connection, such as PgBouncer
before 1.21, set `o.prepared = false`.)

## Binding

| Function | Binds |
|---|---|
| `pg_bind_int(st, i, v)`, `pg_bind_float`, `pg_bind_bool` | a number or a bool |
| `pg_bind_text(st, i, t)` | a text in UTF-8, or any other type as SQL writes it: a date, numeric, uuid, json, an array |
| `pg_bind_blob(st, i, t)` | the bytes of a text, for a `bytea` |
| `pg_bind_null(st, i)` | NULL |

Parameters count from 1, as `$1` does. Values are copied and stay for the
next run. A bind has no result of its own: if it fails (`PG_RANGE`, no such
parameter), the next `pg_step` or `pg_run` gives the error. A parameter
without a value is an error (`PG_UNBOUND`). A text with a zero byte is one
too, since PostgreSQL stores none.

## Running and reading

- `pg_run(st, db)` runs a statement and gives the number of rows it changed.
- `pg_step(st, db)` goes to the next row and says whether there is one:
  `while q.pg_step(db)? { .. }`. `pg_reset(st)` stops earlier.
- The new row's id comes from the statement: `INSERT .. RETURNING id`, read
  like any other row. There is no `sql_last_id`.

**The first `pg_step` fetches the whole result.** So other statements can
run on the connection while the rows are read, and a slow reader holds
nothing at the server. A result over `max_result` bytes is a `PG_TOO_BIG`
error: read a big table in pages (`WHERE id > $1 ORDER BY id LIMIT 1000`).

| Function | Gives | From |
|---|---|---|
| `pg_int(q, i)` | `int` | `smallint`, `integer`, `bigint` |
| `pg_bool(q, i)` | `bool` | `boolean` |
| `pg_float(q, i)` | `float` | `real`, `double precision`, or an integer or `numeric`, rounded |
| `pg_text(q, i)` | `text` | any type but `bytea`, as PostgreSQL writes it |
| `pg_blob(q, i)` | `text` of raw bytes | `bytea` |
| `pg_int_opt`, `pg_bool_opt`, `pg_float_opt`, `pg_text_opt`, `pg_blob_opt` | an `option` | the same, or `None` for NULL |
| `pg_is_null(q, i)` | `bool` | anything |
| `pg_column_type(q, i)` | `int` | the type's OID, as in `pg_type` |

Columns count from 0, and each but the last gives a `result`. Another type
than the one asked for, or NULL, is a `PG_TYPE` error that names the column.
`sum` of a `bigint` is a `numeric`: write `sum(cents)::int8`.

## Transactions

```tygin
import "std/postgres"

// Both rows or none.
fn add_pair(db: &pg_db(d), a: int, b: int) -> result[unit, pg_error] {
  let tx = db.pg_begin()?;
  defer pg_rollback(tx, db);  // unless it was committed
  let add = db.pg_prepare("INSERT INTO t (x) VALUES ($1)")?;
  defer free(add);
  add.pg_bind_int(1, a);
  add.pg_run(db)?;
  add.pg_bind_int(1, b);
  add.pg_run(db)?;  // an error here undoes the first insert
  tx.pg_commit(db)
}
```

- `pg_rollback(tx, db)` ends the transaction and undoes it, unless it was
  committed. `free(tx)` does so too, but a `free` cannot talk to the server:
  the `ROLLBACK` goes out before the next statement on the connection, and
  the locks stay until then. A transaction can never be left open by mistake.
- `pg_begin` is READ COMMITTED, PostgreSQL's default. `pg_begin_read` only
  reads and sees one state of the database. `pg_begin_serializable` behaves as
  if no other transaction ran at the same time, and in return any statement of
  it can fail with `pg_is_serialization(e)`: it did nothing, so run all of it
  again (`transfer` in the example).
- After a statement of a transaction failed, the server refuses the others
  (`PG_ABORTED`). `pg_commit` is then an error too, never a silent rollback.
- After `pg_commit` the transaction is over, whatever it gave. One code is
  special: `PG_UNKNOWN` says that the connection was lost before the answer
  came, so it may be committed or not. Look before you repeat it.

## Errors

A `pg_error` has the SQLSTATE `code` (a text of five characters), the
server's `message` and `detail`, and the name of the `constraint`, if any.

```tygin
import "std/postgres"

enum signup { Welcome(id: int), NameTaken, Broken }

fn sign_up(r: result[int, pg_error]) -> signup =
  match r {
    Ok(id) => Welcome(id),
    Err(e) => {
      let taken = pg_is_duplicate(e);
      free(e);
      if taken { NameTaken } else { Broken }
    }
  }
```

| Function | Is it ... |
|---|---|
| `pg_is_duplicate(e)` | a key or UNIQUE value that is there already? |
| `pg_is_constraint(e)` | any constraint? |
| `pg_is_serialization(e)` | a transaction that lost, or a deadlock? Run it again |
| `pg_is_busy(e)` | a lock not got (`lock_timeout`, `NOWAIT`)? |
| `pg_is_timeout(e)` | a time limit, ours or the server's? |
| `pg_is_lost(e)` | a connection that is of no more use, or was never there? Open another |

For the rest compare `text_eq(e.code, "42P01")` with
[PostgreSQL's codes](https://www.postgresql.org/docs/current/errcodes-appendix.html).
The library's own are `PG_CANNOT_CONNECT`, `PG_AUTH`, `PG_LOST`,
`PG_NOT_OPEN`, `PG_UNKNOWN`, `PG_PROTOCOL`, `PG_TIMEOUT`, `PG_IN_TX`,
`PG_ABORTED`, `PG_TYPE`, `PG_UNBOUND`, `PG_NO_ROW`, `PG_COLUMNS`,
`PG_RANGE`, `PG_TOO_BIG` and `PG_OPTIONS`.

`pg_error_text(e)` makes a text of the error (and uses it up), and
`r.pg_err_text("listing the users")?` does it on the way out of a function
that returns `result[T, text]`. The `detail` is not in it, since it often
quotes the values (`Key (email)=(..) already exists`).

**Broken connections.** After a time limit or a lost connection nobody knows
what the server sends next. Such a connection is never used again: each
later call gives `PG_NOT_OPEN`, and `pg_is_broken(db)` is true. Free it and
open another. To have the server stop a long statement and keep the
connection, set its own limit, below `query_ms`: `db.pg_exec("SET
statement_timeout = '5s'")`.

## Tasks

A connection is linear, so two [tasks](concurrency.md) cannot use one at the
same time. While one waits for the server, its worker thread runs others.
There is no pool. What works:

- **A connection for each task** that lives long, such as a worker. A server
  has 100 by default (`max_connections`).
- **A task that owns the connection**, or a few of them, and gets its work
  over a channel. This is a pool of that size, and the state of
  [`http_run_state`](http.md#the-server) can hold a connection the same way.

A task that keeps a connection should open a new one when `pg_is_broken(db)`.

## What is trusted

That `free(tx)` rolls back rests on a C file of a few lines,
[std/c/postgres.c](../../std/c/postgres.c): it leaves a mark that the
connection finds. The rest is Tygin, so that it stays in bounds is proved.
That it speaks the protocol right is tested, against a server in Tygin that
also sends nonsense ([tests/test/postgres.tgn](../../tests/test/postgres.tgn))
and against PostgreSQL 18.

One indexed `SELECT` after the other on one connection to the same machine
makes about 16,000 a second in plain text and 12,000 over TLS.

## Not covered

No `COPY`, `LISTEN`/`NOTIFY`, pool, cancelling of a running statement from
outside, reading of a result in parts, or sending of several statements
ahead. No Unix sockets, Kerberos, or channel binding. Rows are not derived
into records, and SQL is not parsed at compile time: cover each statement
with a [test](../tooling.md).
