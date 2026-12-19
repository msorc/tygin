# SQLite: `std/sqlite`

`import "std/sqlite"` reads and writes [SQLite](https://sqlite.org)
databases through the system's library. A connection, a statement and a
transaction are linear values, values go into SQL by binding only, and
every failure is a `result`.

```tygin
import "std/sqlite"

fn names(db: &sql_db(d), longer: int) -> result[int, sql_error] {
  let add = db.sql_prepare("INSERT INTO users (name) VALUES (?)")?;
  defer free(add);
  for i in 0..3 {
    let name = f"user {i}";
    defer free(name);
    add.sql_bind_text(1, name);
    add.sql_run(db)?;
  }
  let q = db.sql_query("SELECT id, name FROM users WHERE id > ?", 2)?;
  defer free(q);
  q.sql_bind_int(1, longer);
  while q.sql_step(db)? {
    let name = q.sql_text(1)?;
    defer free(name);
    println(f"{q.sql_int(0)?} {name}");
  }
  Ok(db.sql_last_id())
}

fn run() -> result[int, text] {
  let db = sql_memory().sql_err_text("opening")?;
  defer free(db);  // closes it, on every path
  db.sql_exec("CREATE TABLE users (id INTEGER PRIMARY KEY, name TEXT UNIQUE)")
    .sql_err_text("making the table")?;
  names(db, 1).sql_err_text("listing the names")
}

fn main() {
  match run() {
    Ok(id) => println(id),  // 2 user 1, 3 user 2, 3
    Err(e) => {
      println(e);
      free(e);
    }
  }
}
```

[examples/sqlite.tgn](../../examples/sqlite.tgn) is a larger program: rows
read into records, errors told apart, a transfer in a transaction.
[examples/sqlite_tasks.tgn](../../examples/sqlite_tasks.tgn) uses a
database from many tasks.

A program that imports `std/sqlite` links `-lsqlite3` and needs the header
`sqlite3.h` to be built (`libsqlite3-dev` on Debian and Ubuntu,
`sqlite-devel` on Fedora, `sqlite` on Arch; macOS has it). Checking needs
neither, and no other program does. SQLite 3.14 or later will do.

## What the compiler checks

- **Everything is freed.** Connections (`sql_db`), statements (`sql_stmt`)
  and transactions (`sql_tx`) are linear: forgetting one is an error
  (`sql_stmt 'st' is never used up`), and so is a `?` that would skip its
  `free`. Write `defer free(x);` right after each.
- **Nothing runs on a closed connection.** `sql_step`, `sql_run` and
  `sql_commit` take the connection beside the statement, so after
  `free(db)` they are errors (`'db' was already used up`).
- **A statement stays with its connection.** Both carry the connection's
  number in their type: in `fn f(db: &sql_db(d), st: &sql_stmt(d, 2))` the
  two `d`s say so. Running a statement with another connection is an
  error.
- **Columns are in range.** `sql_query(db, sql, 2)` compares the number of
  columns with the statement's once, when it is prepared (`SQL_COLUMNS` if
  they differ), and from there `sql_int(q, 2)` does not compile. The
  statement's type is `sql_stmt(d, 2)`, so a function that reads a row says
  how many columns it wants: `fn account_row(q: &sql_stmt(d, 4))`. With
  `sql_prepare` the number is unknown; test `sql_columns(st)`.
- **SQL is a literal of the program.** See [below](#sql-and-values).

`free` has no conditions in Tygin, so nothing stops a program from freeing
a connection *before* its statements (a `defer` for each, in the order
they are made, frees them in the right one). It is harmless: such a
statement can only be read, bound and freed, and the connection is
closed when the last of them is gone.

## Opening

| Function | Gives |
|---|---|
| `sql_open(path, options)` | the database in a file, `result[sql_db, sql_error]` |
| `sql_memory()` | a new one in memory, gone when it is closed: for tests |
| `sql_defaults()` | the usual `sql_options`, a plain value to change |

| Field of `sql_options` | Default | |
|---|---|---|
| `read_only` | `false` | only read; the file must exist |
| `create` | `true` | make the file if there is none |
| `busy_ms` | `5000` | how long to wait for another connection's lock |
| `foreign_keys` | `true` | check `REFERENCES` (SQLite's own default is not to) |
| `wal` | `false` | a write-ahead log: readers do not wait for the writer, nor it for them |

```tygin
import "std/sqlite"

fn open_app(path: &text(n)) -> result[sql_db, sql_error] {
  var o = sql_defaults();
  o.wal = true;
  sql_open(path, o)
}
```

`sql_open` also looks into the file, so a file that is no database is an
error here (`SQL_NOTADB`) and not at the first query. A name in double
quotes is always a name: SQLite would otherwise take a misspelled
`"colunm"` for a string.

## SQL and values

`sql_exec`, `sql_prepare` and `sql_query` take the SQL as a `str`, which
is a literal (or a `const`) of the program and nothing else: an f-text is
a `text`, so this does not compile:

```
let sql = f"DELETE FROM users WHERE name = '{name}'";
db.sql_exec(sql)?;   // error: argument 'sql' should be str, found text
```

**Bind the value instead**, whatever it is and wherever it comes from:

```
let del = db.sql_prepare("DELETE FROM users WHERE name = ?")?;
defer free(del);
del.sql_bind_text(1, name);
del.sql_run(db)?;
```

Some SQL is not known to the program: a file of migrations, a column to
sort by, as many `?`s as a list is long. `sql_exec_dynamic(db, t)` and
`sql_prepare_dynamic(db, t)` take a `text`. Put only SQL that the program
wrote into it (a name picked from a fixed list, a number of `?`s), never a
value: whoever chose the value would choose the SQL.

`sql_exec(db, sql)` runs one or more statements without parameters and
drops their rows. `sql_prepare` and `sql_query` take exactly one; a second
one, which SQLite itself would ignore, is an `SQL_MISUSE` error.

A `str` literal cannot go over several lines. Split a schema into several
`sql_exec` calls, or write `\n` where a line should end.

## Binding

| Function | Binds |
|---|---|
| `sql_bind_int(st, i, v)`, `sql_bind_float`, `sql_bind_bool` | a number; a bool is 1 or 0 |
| `sql_bind_text(st, i, t)` | a text, which should be UTF-8; zero bytes are kept |
| `sql_bind_blob(st, i, t)` | the bytes of a text as a blob |
| `sql_bind_null(st, i)` | NULL; an empty text or blob is not NULL |
| `sql_param(st, ":name")` | the number `i` of a named parameter |

Parameters count from 1, as in `?1`. Values are copied, and they stay for
the next run until others are bound. A bind has no result of its own: if
it fails (no such parameter, a value that is too big, NaN, which SQLite
would store as NULL), the next `sql_step` or `sql_run` gives the error. A
parameter that never got a value is an error too (`SQL_UNBOUND`), where
SQLite would take NULL.

## Running

- `sql_run(st, db)` runs a statement to its end and gives the number of
  rows it changed. The statement can be bound and run again: prepare once,
  run in a loop.
- `sql_step(st, db)` goes to the next row and says whether there is one:
  `while q.sql_step(db)? { .. }`. After the last row the statement is ready
  to start over. `sql_reset(st)` stops it earlier, so that it holds no
  lock; `free` does too.
- `sql_last_id(db)` is the id of the last row inserted, `sql_changes(db)`
  the number of rows the last statement changed.

## Reading columns

| Function | Gives | From |
|---|---|---|
| `sql_int(q, i)` | `int` | an INTEGER, all 64 bits |
| `sql_bool(q, i)` | `bool` | an INTEGER: is it not 0? |
| `sql_float(q, i)` | `float` | a REAL, or an INTEGER, rounded |
| `sql_text(q, i)` | `text` | a TEXT |
| `sql_blob(q, i)` | `text` of raw bytes | a BLOB |
| `sql_int_opt`, `sql_float_opt`, `sql_text_opt`, `sql_blob_opt` | an `option` | the same, or `None` for NULL |
| `sql_column_kind(q, i)` | `SqlNull`, `SqlInt`, `SqlFloat`, `SqlText` or `SqlBlob` | anything |
| `sql_is_null(q, i)` | `bool` | anything |

Columns count from 0, and each gives a `result`. SQLite would turn a text
into a number, and NULL into 0; here another type than the one asked for
is an error that names the column (`column 1 (age) is NULL, not an
integer`). Where a conversion is meant, ask SQLite for it:
`SELECT CAST(x AS INTEGER)`. Texts and blobs are copies of the whole value,
zero bytes included, that stay when the statement goes on.

## Transactions

```tygin
import "std/sqlite"

// Both rows or none.
fn add_pair(db: &sql_db(d), a: int, b: int) -> result[unit, sql_error] {
  let tx = db.sql_begin()?;
  defer free(tx);  // rolls back, unless it was committed
  let add = db.sql_prepare("INSERT INTO t (x) VALUES (?)")?;
  defer free(add);
  add.sql_bind_int(1, a);
  add.sql_run(db)?;
  add.sql_bind_int(1, b);
  add.sql_run(db)?;  // an error here undoes the first insert
  tx.sql_commit(db)
}
```

Freeing a transaction that was not committed rolls it back, so every early
`?` does. `sql_commit` borrows the transaction, for the `defer`;
committing twice does not compile. A commit that fails leaves it open, and
`free` rolls back. In a function that hands the transaction to its caller,
write `errdefer free(tx);`.

`sql_begin` takes the write lock at once (`BEGIN IMMEDIATE`), so that two
transactions which read and then write wait for each other at the start
and cannot end in a deadlock. `sql_begin_read` begins one that only reads,
and sees the database unchanged until its end. There is one transaction at
a time on a connection; savepoints are plain SQL (`sql_exec(db, "SAVEPOINT
a")`).

## Errors

An `sql_error` has SQLite's extended result `code` and a `message`, and is
freed like any record.

```tygin
import "std/sqlite"

enum signup { Welcome(id: int), NameTaken, Broken }

fn sign_up(db: &sql_db(d), r: result[int, sql_error]) -> signup =
  match r {
    Ok(_) => Welcome(db.sql_last_id()),
    Err(e) => {
      let taken = sql_is_duplicate(e);
      free(e);
      if taken { NameTaken } else { Broken }
    }
  }
```

- `sql_is_duplicate(e)`, `sql_is_constraint(e)` and `sql_is_busy(e)` cover
  the usual questions; `e.code` can be compared with `SQL_UNIQUE`,
  `SQL_PRIMARY_KEY`, `SQL_FOREIGN_KEY`, `SQL_NOT_NULL`, `SQL_CHECK`,
  `SQL_BUSY`, `SQL_READONLY`, `SQL_CANTOPEN`, `SQL_NOTADB`, `SQL_TOOBIG`,
  `SQL_RANGE`, or any other of
  [SQLite's](https://sqlite.org/rescode.html).
- The library's own codes are negative: `SQL_MISUSE`, `SQL_TYPE`,
  `SQL_UNBOUND`, `SQL_NO_ROW`, `SQL_COLUMNS`.
- `sql_error_text(e)` makes a text of the error (and uses it up);
  `r.sql_err_text("listing the users")?` does it on the way out of a
  function that returns `result[T, text]`, with what was being done in
  front.

## Tasks

A connection is linear, so two [tasks](concurrency.md) cannot use one at
the same time; nothing has to be locked. What works:

- **A connection for each task**, opened with the same path, in a file with
  `wal = true`. Readers do not wait at all. Writers wait for each other.
- **A task that owns the connection** and gets its work over a channel: the
  simplest way to have many tasks write, and the fastest, as it can put
  many small writes into one transaction.

An `sql_db` or `sql_stmt` can be moved into a task or sent over a channel.
An in-memory database belongs to its one connection.

**Waiting.** When another connection holds a lock, the statement is tried
again until `busy_ms` is over; meanwhile the task sleeps, and its worker
thread runs other tasks, also the one that holds the lock. After that the
error is `SQL_BUSY`. SQLite gives it at once where waiting cannot help: a
transaction begun with `sql_begin_read` that writes after someone else
did.

**Blocking.** The work itself, with its reads, writes and `fsync`s, runs on
the worker thread, as it does for [files](text-and-files.md): a query that
takes a second holds its worker for a second, and a running query cannot
be cancelled. Tasks on the other workers go on.

## What is trusted

The library calls SQLite through a small C file,
[std/c/sqlite.c](../../std/c/sqlite.c). Its `extern fn`s, which `tygin
audit` lists, have no `ensures`: no proof rests on what C returns.
Trusted is that the C code stays within the memory it is given and keeps
nothing it borrows; it checks every index, length and state again itself.
That a query does what its SQL says, and that the column types are those
the program expects, is found at run time.

## Not covered

No custom functions, collations, hooks, incremental blobs, backup,
extensions or encryption; no interrupt or time limit for a running query;
no pool of connections and no cache of statements. Rows are not derived
into records: write a function like `account_row` in the example. SQL is
not parsed at compile time, so a mistake in it is found when it is
prepared: cover each statement with a [test](../tooling.md).
