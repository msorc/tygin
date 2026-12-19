# SQLite

`std/sqlite`; signatures: `tygin doc std/sqlite`. Each `sql_db`, `sql_stmt`,
`sql_tx` and `sql_error` is freed once: write `defer free(..)` right after it
is made. A function that reads a row takes `&sql_stmt(d, COLUMNS)`, one that
queries takes `db: &sql_db(d)`.

```tygin
import "std/sqlite"
import "std/vec"

type user {
  pub id: int,
  pub name: text,
  pub age: option[int],
}

impl user {
  fn user_row(q: &sql_stmt(d, 3)) -> result[user, sql_error] {
    let id = q.sql_int(0)?;
    let age = q.sql_int_opt(2)?;  // NULL is None
    Ok(user { id: id, name: q.sql_text(1)?, age: age })
  }
}

fn users(db: &sql_db(d), min_id: int) -> result[vec[user], sql_error] {
  var all = vec_empty[T = user]();
  errdefer free(all);
  let q = db.sql_query("SELECT id, name, age FROM users WHERE id >= ?", 3)?;
  defer free(q);
  q.sql_bind_int(1, min_id);
  while q.sql_step(db)? {
    all = vec_push(all, user_row(q)?);
  }
  Ok(all)
}

// All of the names, or none if one is there already.
fn add_users(db: &sql_db(d), names: &vec[text](n, c)) -> result[unit, sql_error] {
  let tx = db.sql_begin()?;
  defer free(tx);  // a rollback, unless committed
  let add = db.sql_prepare("INSERT INTO users (name) VALUES (:name)")?;
  defer free(add);
  for i in 0..vec_len(names) {
    add.sql_bind_text(add.sql_param(":name"), names.data[i]);
    add.sql_run(db)?;
  }
  tx.sql_commit(db)
}

fn run() -> result[int, text] {
  let db = sql_memory().sql_err_text("opening")?;
  defer free(db);
  db.sql_exec("CREATE TABLE users (id INTEGER PRIMARY KEY, name TEXT NOT NULL UNIQUE, age INT)")
    .sql_err_text("making the table")?;
  let names = vec_push(vec_push(vec_empty[T = text](), text_of("ann")), text_of("ann"));
  defer free(names);
  match add_users(db, names) {
    Ok(_) => println("added"),
    Err(e) => {
      println(if sql_is_duplicate(e) { "taken" } else { "failed" });  // taken
      free(e);
    }
  }
  let all = users(db, 0).sql_err_text("listing")?;
  defer free(all);
  Ok(vec_len(all))  // 0: the first ann was rolled back
}

fn main() {
  match run() {
    Ok(n) => println(n),
    Err(e) => {
      println(e);
      free(e);
    }
  }
}
```

- Open: `sql_open(path, sql_defaults())?`, or `sql_memory()?` in tests;
  options: `var o = sql_defaults(); o.wal = true;`. One connection per task.
- Run: `db.sql_exec("CREATE ..")?`; with values, `let st =
  db.sql_prepare("INSERT INTO t (a) VALUES (?)")?; defer free(st);
  st.sql_bind_text(1, name); st.sql_run(db)?`. Binds have no `?`: their errors
  come with the next step or run.
- Read: `db.sql_query(SQL, 2)?` (2 is the number of columns), `while
  q.sql_step(db)? { .. }`, `q.sql_int(0)?`, `q.sql_text(1)?` (an owned text to
  free); `sql_text_opt`, `sql_int_opt` etc. for columns that may be NULL.
- SQL is a str literal on one line: **bind values, never build SQL from them**.
- Transactions: `let tx = db.sql_begin()?; defer free(tx); ..;
  tx.sql_commit(db)?` rolls back unless committed.
- The error is linear: `e.code == SQL_UNIQUE`, `sql_is_duplicate(e)`,
  `free(e)`, or `r.sql_err_text("adding")?` in a function returning
  `result[T, text]`.
- In a service, one `convert fn` from `sql_error` to your own error type lets
  every `?` convert it.
