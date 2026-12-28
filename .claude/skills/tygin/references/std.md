# Library guide: texts, JSON, services, UTF-8, dates

## Text tools: words, lines, options

`std/text`, `std/path` and `std/args`. A
helper that checks the number of words says so in its `ensures`, and
after its `?` the indices prove themselves.

```tygin
import "std/args"
import "std/text"
import "std/vec"

enum bad { WrongArity(want: int), NotANumber }

fn arity(count: int, want: int) -> (r: result[int, bad])
  ensures r == Ok ==> count == want
= if count == want { Ok(want) } else { Err(WrongArity(want)) }

fn number(w: &text(n)) -> result[int, bad] =
  match parse_int(w) { IsInt(v) => Ok(v), NotInt => Err(NotANumber) }

// "move 3 4"
fn parse(line: &text(n)) -> result[(int, int), bad] {
  let words = text_words(line);
  defer free(words);
  arity(vec_len(words), 3)?;
  Ok((number(words.data[1])?, number(words.data[2])?))
}

fn main() {
  var a = args_new("moves [options] LINE", "Reads a move.");
  a = args_flag(a, "quiet", "q", "print nothing");
  match args_parse(a) {
    Err(e) => {
      println(args_error_text(e));
      free(e);
    }
    Ok(a) => {
      let line = if len(a.rest) > 0 {
        slice(a.rest[0], 0, len(a.rest[0]))
      } else {
        text_of("move 3 4")
      };
      let r = parse(line);
      if !args_has(a, "quiet") {
        println(r);  // Ok((3, 4))
      }
      free(line);
      free(a);
    }
  }
}
```

Edge cases: `text_split` keeps empty pieces (an empty text is one),
`text_words` has none; `text_lines` drops `\n` and `\r\n` and a newline
at the end starts no further line; an empty needle is found at once.

- `text_find(t, p)` gives `-1` or `r` with `0 <= r <= n - len(p)`: after `if r
  >= 0` both `slice(t, 0, r)` and `slice(t, r + len(p), len(t))` prove
  themselves. A needle may be a str: `text_find(t, ",")`.
- `text_words(t)`, `text_lines(t)` and `text_split(t, sep)` (needs `len(sep) >
  0`) give a `vec[text]` (`import "std/vec"` for `vec_len(v)`; read
  `v.data[i]`, one `free(v)`); `text_join(v, sep)` undoes a split. Also
  `text_find_from`, `text_contains`, `text_starts_with`, `text_ends_with`,
  `text_trim`, `text_replace`, `text_lower_ascii`, `text_upper_ascii`,
  `text_repeat`.
- `std/path`: `path_join(a, b)`, `path_clean`, `path_dir`, `path_base`,
  `path_ext` (Go's results).
- `std/args`: `args_option(a, "out", "o", "FILE", "where to write")`,
  `args_value(a, "out")` (`option[text]`), `args_value_or(a, "out", "-")`,
  `args_value_env(a, "port", "APP_PORT", "8080")` (option, else environment
  variable, else fallback),
  positionals `a.rest[i]` for `i < len(a.rest)`, `args_usage(a)`; tests use
  `args_parse_from(a, argv)`.

## Parsing and printing JSON

For a record or an enum, let the compiler write both directions. In the file
of the type:

```tygin
import "std/json"

enum State { Open, Paid }

type order
  requires qty >= 1
{
  id: int,
  qty: int,
  state: State,
  note: option[text],
}

derive Json for State { Open as "open", Paid as "paid" }

derive Json for order { qty as "quantity" }

fn main() {
  match json_decode[T = order]("""{"id": 1, "quantity": 0, "state": "paid"}""") {
    Ok(o) => {
      let out = json_encode(o);
      println(out);
      free(out);
      free(o);
    }
    Err(e) => {
      let msg = decode_error_text(e);
      println(msg);  // (top level): must satisfy qty >= 1
      free(msg);
      free(e);
    }
  }
}
```

A missing `option` is `None`; another missing field, a duplicate, a value
outside its type or a broken `requires` is an error. `strict` in the braces
rejects unknown members. Every type of yours inside needs its own `derive`;
a generic one says `derive[T: Json] Json for page[T];`. No `str` fields.


`std/json.tgn` has a linear `json` value
(`JNull`, `JBool`, `JInt`, `JBig` (digits past int64), `JNum`, `JStr`, `JArr(jlist)`, `JObj(jfields)`),
`json_parse(&text) -> result[json, json_error]`, `json_to_text`,
`json_to_pretty`, `json_get(v, "key")` (an `option[json]` **copy** to
free), `json_get_int(v, "key")` and friends, `json_error_text(e)`. Free a
parsed value with `json_free(v)` on every path; to read without copying,
write a function over `&json` / `&jlist(n)` and `match` on the borrowed
value (recursion `decreases n`).

```tygin
import "std/json"

fn main() {
  match json_parse("{\"items\": [1, 2, 3], \"ok\": true}") {
    Err(e) => {
      let msg = json_error_text(e);
      println(msg);
      free(msg);
    }
    Ok(doc) => {
      match json_get(doc, "items") {
        Some(items) => {
          println(json_len(items));  // 3
          json_free(items);
        }
        None => println("no items"),
      }
      json_free(doc);
    }
  }
}
```

To write a parser of your own over a text, use the library's shape: a
success variant that carries the next position and says in its `where`
clause that it is past the start and not past the end
(`POk(v, next: int(m)) where i < m && m <= n`), `decreases n - i`
(lexicographic `n - i, k` between mutually recursive functions), and
free what was built on every failure path.

## Services: signatures, URLs, tables, logs

`std/sha256`, `std/hex`, `std/url`, `std/csv`, `std/log` and `std/metrics`. Everything from outside is a
`result` to match; `r.width` makes the columns of a table proved.

```tygin
import "std/csv"
import "std/hex"
import "std/log"
import "std/sha256"
import "std/url"

// Is sig (64 hex digits) the HMAC of body? Never compare it with ==.
fn signed(key: &text(n), body: &text(m), sig: &text(k)) -> bool =
  match hex_decode(sig) {
    Err(_) => false,
    Ok(given) => {
      let want = sha256_hmac(key, body);
      let r = sha256_equal(given, want);
      free(want);
      free(given);
      r
    }
  }

// The parameter 'name' of a request target such as "/find?name=x".
fn param(target: &text(n), name: str) -> option[text] =
  match url_parse_ref(target) {
    Err(_) => None,
    Ok(u) => {
      let r: option[text] = match u.query {
        None => None,
        Some(q) => match url_query_parse(q) {
          Err(_) => None,
          Ok(v) => {
            let found = url_query_value(v, name);
            free(v);
            found
          }
        }
      };
      free(u);
      r
    }
  }

fn load(out: log_handle, table: &text(n)) {
  let r = csv_text(table);
  r.width = 2;
  var more = true;
  while more invariant r.width == 2 {
    match csv_next(r) {
      CsvEnd => {
        more = false;
      }
      CsvFailed(e) => {
        let why = csv_error_text(e);
        out.log_warn("bad row").log_text("why", why).log_end();
        free(why);
      }
      CsvRow(row) => {
        println(f"{row.data[0]} = {row.data[1]}");  // both proved to be there
        free(row);
      }
    }
  }
  free(r);
}

fn main() {
  let out = log_new(LogInfo);
  let target = "/find?q=a%20b";
  match param(target, "q") {
    Some(q) => {
      out.log_info("request").log_text("q", q).log_int("status", 200).log_end();
      println(signed(target, q, q));  // false
      free(q);
    }
    None => {}
  }
  load(out, "x,1\ny\nz,\"2, 3\"\n");
}
```

- Arguments are borrowed, results owned, errors are values with an
  `_error_text(e)`.
- `std/base64`: `base64_encode(t)`, `base64_decode(t)` (strict),
  `base64_url_encode`/`_decode` (`-_`, no padding). `std/hex`: `hex_encode(t)`,
  `hex_decode(t)`.
- `std/sha256`: `sha256(t)`, `sha256_hmac(key, t)` give a `text(32)` of raw
  bytes (`hex_encode` it); in pieces `let s = sha256_new(); sha256_update(s,
  part); let d = sha256_final(s);`. Check a signature with `sha256_equal(a, b)`,
  never `==`.
- `sha256_pbkdf2(password, salt, rounds)`: a key from a password. `std/scram`:
  the client of a SCRAM-SHA-256 login.
- `std/url`: `url_parse(t)` / `url_parse_ref(t)` (`/a?b` too) -> `u.scheme`,
  `u.host` (texts), `u.port` (`-1`: none), `u.path`, `u.query`
  (`option[text]`); `url_encode(t)`, `url_decode(t)`, `url_query_parse(q)` ->
  `vec[url_param]` (`v.data[i].name`, `.value`), `url_query_value(v, "q")`,
  `url_param_new(name, value)`, `url_query_text(v)`, `url_host_name(u)`,
  `url_text(u)`, `url_resolve(base, u)`.
- `std/csv`: `csv_file(f)` owns `f`, `csv_text(t)` borrows; `write_text(f,
  csv_row_text(row))` writes a row.
- `std/log`: the handle is copied, pass it to tasks and functions; lines go to
  stderr; `log_end` is required.
- `std/metrics`: `let m = metrics_new(); let c = m.counter_new("jobs_total",
  "Jobs done."); m.counter_inc(c); m.counter_add_with(c, 1, label("kind",
  "mail"));`, `gauge_new`/`gauge_set`/`gauge_add`, `histogram_new(m, name, help,
  METRICS_SECONDS)`/`histogram_observe`, `metrics_text(m)`, `free(m)`. One task
  owns `m`; others get a `sender[metric_event]` and `send(tell, event_count(c,
  1, no_labels()))`, the owner runs `metrics_collect(m, events)`. Labels need few
  possible values: never a path, a user or an id. In an HTTP service use
  `http_run_metrics` ([http.md](http.md)).

## UTF-8: code points of a text

`std/utf8.tgn` decodes and encodes UTF-8
over texts, with the Unicode well-formedness rules as per-position
specs. Walk a text with `utf8_decode` (works at any byte; `Invalid`
where no sequence starts) and `utf8_next` (the next boundary, one byte
past an invalid one), validate with `utf8_check`, build with
`utf8_append`, whose `ensures` keeps `utf8_valid` and adds one to
`utf8_length`, so a building loop carries both in its invariant.

```tygin
import "std/utf8"

// The code points of t, printed; a bad byte as '?'.
fn dump(t: &text(n)) {
  var i = 0;
  while i < n invariant 0 <= i && i <= n decreases n - i {
    match utf8_decode(t, i) {
      Char(c) => println(c),
      Invalid => println("?"),
    }
    i = utf8_next(t, i);
  }
}

// A valid text of k copies of code point c.
fn repeat(c: int, k: nat) -> (r: text(m))
  requires utf8_scalar(c)
  ensures utf8_valid(r, m) && utf8_length(r, m) == k
{
  var r = text_of("");
  utf8_valid_step(r, 0, 0);  // unfold the definitions at the empty text
  utf8_count_step(r, 0, 0);
  for j in 0..k invariant utf8_valid(r, len(r)) && utf8_length(r, len(r)) == j {
    r = utf8_append(r, c);
  }
  r
}

fn main() {
  let t = repeat(0x20AC, 3);  // "€€€": 9 bytes, 3 code points
  println(f"{t} {len(t)} {utf8_count(t)} {utf8_check(t)}");
  dump(t);
  free(t);
  match read_line() {
    Eof => {}
    Line(l) => {
      if utf8_check(l) {
        println(utf8_count(l));
      } else {
        println("not UTF-8");
      }
      free(l);
    }
  }
}
```

`utf8_char(t, i)` (the code point without the enum) needs
`utf8_width(t, n, i) > 0`: guard it with `if utf8_width_at(t, i) > 0`.
To make the solver look at known bytes (a literal), call
`utf8_width_def(t, n, i)` / `utf8_cp_def(t, n, i)` first.

`utf8_append(t, c)` needs `utf8_scalar(c)`: check input with
`utf8_is_scalar(c)`. `utf8_encode(c)` gives one character as a text. Literals
are UTF-8 already (`text_of("é")` is a `text(2)`).

## Dates

- **Dates**: `import "std/time"`: `date(y, mo, d, h, mi, s)` is a linear
  record that is always a real UTC moment (leap years proved).
  `date_from_unix(t)` needs `-62135596800 <= t < 253402300800` (check
  `wall_time_s()` or a file's `mtime_s` first; fixed UTC offsets:
  `date_from_unix_at(t, off)`, `date_format_at`, `time_parse_unix`; named zones: `import "std/tz"`, `tz_load(&name)` -> `result[zone, tz_error]`, `tz_offset(&z, t)` seconds (needs `tz_time_ok(t)`), `tz_abbrev(&z, t)` (owned text `CET`), `date_in_zone(&z, t)`, `instant_in_zone(&z, &date)` (`Unique(t)` | `Ambiguous(first, second)` | `Skipped(before, after)`; needs `tz_local_ok(unix_of(..))`: test `-62135435200 <= date_unix(d) < 253402135200` first), `free(z)`; read from `$TZDIR` or `/usr/share/zoneinfo`), `date_unix(&d)` is its
  inverse, `date_format(&d)` is `2026-12-11T10:00:00Z`, `date_parse(&t)`
  gives `result[date, time_error]`, `date_check(y, mo, ...)` validates
  parts, `date_add_days(d, n)` uses `d` up. `free(d)` when done.
  `file_info(path)` gives `Info(size, kind, mtime_s)` or `InfoFailed(code)`;
  `file_exists(path)` a bool.
