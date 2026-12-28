# PostgreSQL

`std/postgres`; signatures: `tygin doc std/postgres`. It is `std/sqlite` with
`pg_` for `sql_` ([sqlite.md](sqlite.md)) and `$1` for `?`. Each `pg_db`,
`pg_stmt`, `pg_tx`, `pg_options` and `pg_error` is freed once: write the
`defer` right after it is made.

```tygin
import "std/postgres"
import "std/vec"

type user {
  pub id: int,
  pub name: text,
  pub age: option[int],
}

impl user {
  fn user_row(q: &pg_stmt(d, 3)) -> result[user, pg_error] {
    let id = q.pg_int(0)?;
    let age = q.pg_int_opt(2)?;  // NULL is None
    Ok(user { id: id, name: q.pg_text(1)?, age: age })
  }
}

fn users(db: &pg_db(d), min_id: int) -> result[vec[user], pg_error] {
  var all = vec_empty[T = user]();
  errdefer free(all);
  let q = db.pg_query("SELECT id, name, age FROM users WHERE id >= $1", 3)?;
  defer free(q);
  q.pg_bind_int(1, min_id);
  while q.pg_step(db)? {
    all = vec_push(all, user_row(q)?);
  }
  Ok(all)
}

// All of the names, or none if one is there already.
fn add_users(db: &pg_db(d), names: &vec[text](n, c)) -> result[unit, pg_error] {
  let tx = db.pg_begin()?;
  defer pg_rollback(tx, db);  // unless committed
  let add = db.pg_prepare("INSERT INTO users (name) VALUES ($1)")?;
  defer free(add);
  for i in 0..vec_len(names) {
    add.pg_bind_text(1, names.data[i]);
    add.pg_run(db)?;
  }
  tx.pg_commit(db)
}
```

- Open: `pg_open_url(url)?` with `postgres://user:password@host/db`, or `let o =
  pg_options_new(host, user, password, db); defer free(o); o.query_ms = 5000;
  pg_open(o)?`. TLS with a checked certificate is the default
  (`?sslrootcert=ca.pem` for a CA of one's own, `?sslmode=disable` for plain
  text on the same machine).
- SQL is a str literal: **bind values, never build SQL from them**. A list:
  `id = ANY($1::bigint[])` with the text `{1,2,3}`. Dates, numeric, uuid, json:
  `pg_bind_text` and `pg_text`.
- New ids: `INSERT .. RETURNING id` with `pg_query(sql, 1)` and one `pg_step`.
- `sum(bigint)` is numeric: `sum(x)::int8` for `pg_int`.
- `pg_int`, `pg_text`, ... from column 0; parameters from 1. Binds have no `?`.
- Transactions: `defer pg_rollback(tx, db);`, then `tx.pg_commit(db)?`.
  `pg_begin_serializable`: run the whole function again if
  `pg_is_serialization(e)`.
- The error is linear: `pg_is_duplicate(e)`, `text_eq(e.code, "42P01")`,
  `e.constraint`, `free(e)`, or `r.pg_err_text("adding")?` in a function
  returning `result[T, text]`.
- After a time limit or a lost connection (`pg_is_lost(e)`,
  `pg_is_broken(db)`) free the connection and open another.
- One connection per task, or a task that owns it and a channel of work.
