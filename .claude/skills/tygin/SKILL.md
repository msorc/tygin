---
name: tygin
description: Write, fix and verify programs in Tygin, the verified language with Z3-checked indexed types, linear (use-exactly-once) arrays, records and lists, erased proofs and compilation to C (.tgn files, the `tygin` compiler). Use it whenever a task involves a .tgn file, the tygin CLI (check, run, fmt), or a Tygin diagnostic such as "array index may be out of bounds", "the loop invariant may not hold" or "array 'a' is never freed", even for a one-line change. Tygin's syntax and proof rules differ from Rust, Dafny and every other language, so load this before writing the first line.
---

# Writing Tygin

Tygin looks like a small Rust, but every program is *proved* before it
compiles: array indices, pre- and postconditions, loop invariants, overflow
and termination go to the Z3 solver, and arrays, records, lists, texts, files
and channel endpoints are **linear** (each owned value is used up exactly
once). What the checker cannot prove is a compile error. Expect to iterate
with the checker: its notes usually name the fix.

## Workflow

1. **Look APIs up, do not guess them.** `tygin doc` lists the modules,
   `tygin doc std/vec` a module's signatures and contracts, `tygin doc std/vec
   vec_push` one of them, `tygin doc -search WORDS` searches all of std. Built-in
   functions are not in it: the [common ones](#built-ins-used-most) are below,
   all of them in `references/syntax.md` (grep it). For the language itself,
   read the file of the [table below](#references) that covers the feature, not
   all of them.
2. Write the program (start from a skeleton below) and run `tygin check
   prog.tgn`. A file without `fn main` is a library. `tygin check` without a
   file checks the whole package (`tygin.pkg`); `-json` gives one object per
   error. For a large function, write the contract and `todo("why")` as the
   body first.
3. Read each error fully: `cannot prove:` is the exact goal,
   `counterexample:` gives values that break it, the `=` notes name the rule
   and the fix. Independent errors are reported together; fix them in order.
4. Write a `test fn` for each thing the code must do and run `tygin test
   prog.tgn` (`-run RE`). `expect_eq(got, want)` and `expect(cond)` test at
   run time; `assert P` is proved and erased. To use `?` in it, write `test fn t()
   -> result[unit, E] { .. Ok(()) }`: an `Err` fails it and is printed.
5. `tygin run prog.tgn < input.txt`; `tygin run prog.tgn -- a b` passes
   arguments. `tygin fmt prog.tgn` formats in place.
6. `tygin audit prog.tgn` lists what the program relies on beyond proofs.
7. `tygin mutate prog.tgn` (with the test files, if there are any) makes small
   changes to the code and lists those that no contract or test notices, and
   results that the contract allows although none of its cases is about them.

Done means:

- **`ensures` states what a caller needs.** Callers, tests and later proofs
  see only the contract. A function that merely verifies may still promise
  nothing. Say when it succeeds in both directions: `ensures r == Ok <==> n <= free`.
  Split the cases on the inputs, `n > free ==> ..` and `n <= free ==> ..`, not on
  the result: `r == -1 ==> ..` and `r >= 0 ==> ..` say nothing of an `r` of -2. Do not
  weaken a contract, or add a `requires` the task does not allow, to make an error
  go away.
- `tygin check`, `tygin test` and `tygin fmt -check` pass.
- `tygin mutate` was run on what you wrote. For each line it prints, say it in
  the `ensures`, write a test, or tell the user that the contract leaves it open.
- `tygin audit` is clean, or the final report says what it lists and why.
- **Never silence errors with `overflow off`**: bound the arithmetic, or let a
  `checked fn` test it.

Commands in detail: [references/tools.md](references/tools.md).

## Mental model

- **Every int and bool has a static value.** `int(n + 1)` is an int equal to
  `n + 1`, `nat` an int proved `>= 0`. A parameter `x: int` names its value in
  contracts. Any other unbound name in a type (`n` in `a: &arr(int, n)`) is an
  implicit parameter; for an array or text parameter it is also usable in code
  and means the length.
- **Contracts are the only interface.** The caller proves `requires` and learns
  `ensures` and the result type, nothing about the body. `fn inc(x: int) -> int
  = x + 1` tells it nothing; write `-> int(x + 1)` or `ensures result == x + 1`.
- **A loop is checked once, for an arbitrary iteration.** Afterwards only the
  invariant and the exit condition (or the facts at a `break`) are known about
  what the loop wrote.
- **Linear values** must be freed, returned, stored or passed by value exactly
  once on every path: `free(x)`, `close_file(f)`, `close_conn(c)`,
  `close_listener(l)`, `close(tx)`. All branches of an `if`/`match` use up the
  same values. Take a tuple or a pair result apart at once, `let (x, rest) =
  vec_pop(v);`: its parts have no names outside the contract. A `&T` parameter
  *borrows*: the callee reads it (and may write arrays and record fields), the
  caller keeps it. **The call has no `&`**: `f(a)`, never `f(&a)`.
- **Proofs are erased**: `assert`, contracts, `invariant`, `decreases`, `spec
  fn`, `lemma`, `forall`, `old(a)`, ghosts. They cannot call runtime functions:
  bind the result with `let` first. An index of a collection (`v.n`, `m.n`)
  exists only in proofs; at run time call `vec_len(v)`, `map_size(m)`.
- **Input has no known value** (`read_int()`, `read_line()`, `parse_int`,
  files, `recv`). Test it with `if` and the branch knows the condition. For a
  whole array write a checking function with `ensures ok ==> P`.

## Program skeleton: n, then n ints on stdin

```tygin
// Reads n, then n ints from stdin; prints their sum and the index of the
// largest. Input is untrusted: check it, then let the checker carry the fact.

// Index of a largest element: the ensures says exactly what "largest" means.
fn argmax(a: &arr(int, n)) -> (r: int)
  requires n > 0
  ensures 0 <= r && r < n
  ensures forall k :: 0 <= k && k < n ==> a[k] <= a[r]
{
  var r = 0;
  for i in 1..n
    invariant 0 <= r && r < i && (forall k :: 0 <= k && k < i ==> a[k] <= a[r])
  {
    if a[i] > a[r] {
      r = i;
    }
  }
  r
}

// Bounded size and elements, so the sum is proved to fit in an int.
fn sum(a: &arr(int, n)) -> int
  requires n <= 1000
  requires forall k :: 0 <= k && k < n ==> 0 <= a[k] && a[k] <= 1_000_000
{
  var s = 0;
  for i in 0..n invariant 0 <= s && s <= 1_000_000 * i {
    s += a[i];
  }
  s
}

fn main() {
  let n = read_int();  // any int: may be negative
  if n <= 0 || n > 1000 {
    println("need a count in 1..1000");
  } else {
    let a = arr_new(n, 0);  // proved: n >= 0
    for i in 0..n
      invariant forall k :: 0 <= k && k < n ==> 0 <= a[k] && a[k] <= 1_000_000
    {
      let x = read_int();
      a[i] = if 0 <= x && x <= 1_000_000 { x } else { 0 };
    }
    println(f"sum {sum(a)}, largest {a[argmax(a)]}");  // in bounds by the ensures
    free(a);                                           // every array is used up exactly once
  }
}

test fn argmax_finds_the_largest() {
  let a = arr_new(4, 1);
  a[2] = 9;
  expect_eq(argmax(a), 2);
  expect_eq(sum(a), 12);
  free(a);
}
```

`read_int()` stops the program at the end of input or on a non-number. For
input of unknown length read lines, as here:

## Program skeleton: texts, a map, lines until the end of input

```tygin
// Counts the words of stdin that have at least two bytes, by word.
import "std/map"
import "std/text"
import "std/vec"

// The caller learns only what the result type and 'ensures' say.
pub fn lower(b: int) -> (r: int)
  requires 0 <= b && b <= 255
  ensures 0 <= r && r <= 255
= if 65 <= b && b <= 90 { b + 32 } else { b }

// Borrows t (&), gives a new text that the caller owns.
pub fn lower_text(t: &text(n)) -> text(n) {
  var r = text_of("");
  for i in 0..n invariant len(r) == i {
    r = append_byte(r, lower(t[i]));  // uses up the old r, stores the new one
  }
  r
}

// Takes the map and gives it back; 'm' is used up on every path.
fn add_line(m: map[text, int], line: &text) -> map[text, int] {
  var counts = m;
  let words = text_words(line);
  defer free(words);  // runs at every exit of this block
  for i in 0..vec_len(words) {
    if len(words.data[i]) >= 2 {
      let w = lower_text(words.data[i]);  // borrowed in place, not moved
      let c = map_get_or(counts, w, 0);
      let next = if 0 <= c && c < 1_000_000_000 { c + 1 } else { c };
      counts = map_insert(counts, w, next);  // moves w in
    }
  }
  counts
}

fn main() {
  var m = map_empty[K = text, V = int]();
  var going = true;
  while going {  // no 'decreases': the input may never end
    match read_line() {
      Eof => {
        going = false;
      }
      Line(t) => {
        m = add_line(m, t);
        free(t);
      }
    }
  }
  for i in 0..map_size(m) {
    println(f"{m.keys[i]} {m.vals[i]}");
  }
  free(m);  // frees its keys too
}

test fn lower_text_keeps_the_length() {
  let r = lower_text("Ab-Z");    // a str is lent as a text
  assert len(r) == len("Ab-Z");  // proved, then erased
  expect(text_eq(r, "ab-z"));    // checked when the test runs
  free(r);
}
```

- A `str` is a literal; everything built or read is an owned `text`. A str is
  lent where a `&text` is only read: `text_find(t, ",")`, `concat("/", t)`,
  `text_eq(t, "x")`. `text_of("x")` makes an owned text, for a field, a `text`
  parameter or a map key. `a == b` compares two texts. `print`, `println`,
  `write_text` take both. Bytes are ints: `t[i]`, 0..255, `65` for `A`.
- **Parameters of your own functions and test helpers are `&text`, not `str`**:
  `fn ask(path: &text, body: &text)` takes literals, `f"..."` and owned texts,
  a `str` parameter only literals.
- **A value made where it is only borrowed needs no name and no `free`**:
  `text_eq(int_to_text(n), "4")`, `println(f"{n} {x:.2}")`, `find(3) == None`,
  `len(get(k)?)`, `make().n`. It is freed after that call, comparison or read.
  Only values made of memory (texts, arrays, records and enums of these); one
  that holds a file, a connection, a task or an `own fn` needs a `let`.
- Quotes or several lines in a literal (SQL, JSON, usage text): write it
  between `"""`, with the opening `"""` ending its line and the closing one
  alone on its line. The whitespace before the closing quotes is removed from
  every line, the last line break is not part of the value, escapes still
  work (`\n`, `\\`), and `f"""` has holes. On one line,
  `"""{"a": 1}"""` needs no backslashes; with holes, double the literal
  braces: `f"""{{"id": {n}}}"""`. Never put text after the opening
  quotes or before the closing ones.
- Lend a part of an array or text without a copy: `text_find(t[c + 1..len(t)],
  ",")`, `sort(a[0..m])`, `println(t[i..j])`. Only as an argument of a `&`
  parameter, with `0 <= i <= j <= len` proved; two parts of one array in a call
  that writes must be proved apart. `let w = &words[i];` names a borrowed place,
  read-only, until the end of the block; meanwhile `words` cannot change.
- Keep a borrowed text by copying it: `slice(t, 0, len(t))`.
- `append_text(a, b)` and `append_byte(a, x)` use up `a` and give the new text;
  `concat(a, b)` borrows both.

### Built-ins used most

| Built-in | Notes |
|---|---|
| `read_line()`, `read_line_from(f)` | `Eof` or `Line(t)`, without the newline |
| `parse_int(t)`, `int_to_text(x)` | `IsInt(v)` or `NotInt`; an owned text |
| `arg_count()`, `arg(i)` | argument 0 is the program, so the first is `arg(1)` if `arg_count() > 1`; an owned text |
| `open_read(p)`, `open_write(p)` | `OpenFailed(code)` or `Opened(f)`; then `write_text(f, x)`, `close_file(f)` |
| `slice(a, i, j)`, `len(a)`, `free(x)` | an owned copy of `a[i..j)`, only for what must keep it; arrays and texts |
| `arr_new(n, v)`, `arr_empty[T = E](cap)`, `arr_push(a, x)`, `replace(a, i, v)` | arrays; `replace` gives the old element |
| `expect_eq`, `expect`, `abort(msg)`, `exit(code)` | tests; ending the program |

## Program skeleton: JSON in, JSON out

Do not write or take apart JSON by hand: declare records of the shape of the
document, and `derive Json` writes a parser that checks it and a printer that
escapes, in the order of the fields.

```tygin
import "std/json"
import "std/order"
import "std/vec"

enum Unit { Celsius, Kelvin }

type reading
  requires 0 <= hour && hour < 24  // tested when a document is read
{
  hour: int,
  value: i32,  // outside the range: an Err
  unit: Unit,
  comment: option[text],  // may be missing or null; printed as null
}

type station {
  name: text,
  readings: vec[reading],
}

type summary {
  name: text,
  count: int,
  warmest: option[int],
}

// A 'derive' stands in the file that declares the type.
derive Json for Unit { Celsius as "C", Kelvin as "K" }

derive Json for reading { hour as "atHour" }

derive Json for station;

derive Json for summary;

impl summary {
  fn summarize(s: &station) -> summary {
    var top: option[int] = None;
    for i in 0..vec_len(s.readings) {
      let v = s.readings.data[i].value;
      top = match top {
        Some(t) => Some(max(t, v)),
        None => Some(v),
      };
    }
    summary { name: slice(s.name, 0, len(s.name)), count: vec_len(s.readings), warmest: top }
  }
}

fn read_all() -> text {
  var t = text_of("");
  var b = read_byte();
  while b >= 0 invariant b <= 255 {
    t = append_byte(t, b);
    b = read_byte();
  }
  t
}

fn main() {
  let input = read_all();
  defer free(input);
  match json_decode[T = station](input) {
    Ok(s) => {
      let r = summarize(s);
      let out = json_encode(r);  // {"name":"Oslo","count":2,"warmest":7}
      println(out);
      free(out);
      free(r);
      free(s);
    }
    Err(e) => {
      let why = decode_error_text(e);  // .readings[1].atHour: expected an integer
      println(f"error: {why}");        // e.path, e.why: the place and the cause
      free(why);
      free(e);
    }
  }
}
```

Only documents without a fixed shape need `json_parse` and the `json` value.
More: [references/std.md](references/std.md#parsing-and-printing-json).

## Writing loops that verify

1. Prefer `for i in lo..hi invariant P { }` (also `for x in a`, `for i, x in
   a`, `rev`, `step k`). It knows `lo <= i < hi`, always ends and takes no
   `decreases`; after it `P` holds with `i == hi`.
2. Otherwise `while c invariant P decreases m { }`, for a counter `decreases n
   - i`. The measure must shrink on
   **every** path to the next iteration: leave with `break;`, not by setting a
   flag and keeping the counter. A loop over input (`while going`) has no
   measure; leave `decreases` out.
3. Write the invariant as the function's `ensures` with `n` replaced by `i`:
   "done for all `k < i`". **Leave out the bounds of counters and positions**
   (`0 <= i && i <= n`, `0 <= c && c <= i`): they are inferred. Write the bound
   of a sum, `0 <= s && s <= MAX * i`, with `requires` or an earlier test
   bounding the elements.
4. It must hold **before the first iteration**: put the start values in, with `n
   == 0` too. `0 <= lo && lo <= hi && hi < n` fails for `lo = 0, hi = n - 1`;
   half-open ranges (`lo <= hi && hi <= n`, start `hi = n`) avoid the trouble.
5. It must hold **after each path of the body**; the counterexample is the state
   at the start of one iteration. If that state cannot happen, the invariant is
   missing a fact.
6. A loop that writes an `arr(int)` or a record forgets its contents except
   what the invariant says: `forall k :: 0 <= k && k < i ==> a[k] == v`, and
   for the rest `forall k :: i <= k && k < n ==> a[k] == old(a)[k]`. In an
   array of records only the fields it writes are forgotten. In an array of
   records or rows the rest is kept by itself when `for i` writes `a[i]..`.
   Split a big invariant into several `invariant` clauses.

## Arithmetic

Every runtime `+ - * / % <<` must be proved to fit in int64, every divisor to
be nonzero ("this '+' may overflow int64"). In order of preference:

- a natural bound: `requires n <= 1_000_000`, a `const MAX`, an invariant;
- an `if` on input: `if v > 1_000_000_000 { .. }` before `v * 10 + d`;
- for counters over unbounded input: `if bad < 1_000_000_000 { bad += 1; }`;
- `checked fn`, which tests at run time what is not proved;
- `wrap_u32`/`wrap_u64` where wrapping is meant (hashes).

A length counts as unbounded too: write `i < n && a[i] == x`, or test `i < n -
1` instead of `i + 1 < n`. `u8`, `u16`, `i32`, ... are ints whose range is
proved where a value is stored (`append_byte` needs 0..255: give your helper
`ensures 0 <= r && r <= 255`). `u64` and `i128` are separate types:
[references/integers.md](references/integers.md).

## Top pitfalls and their fixes

| Symptom | Fix |
|---|---|
| `expected an expression, found '&'` | Pass `x`, not `&x`: borrowing is in the parameter's type |
| `this temporary session would be leaked` | It holds a file, a connection, ..., so it needs a name: `let s = open(p); f(s); free(s);` (the note gives the lines) |
| `cannot compare text with str` | `text_eq(t, "GET")` |
| `cannot move borrowed text 'line'` | Copy it, `slice(line, 0, len(line))`, or take it by value |
| `text 't' is never freed`, `'t' would leak if this '?' returns early` | Use it up on every path, or write `defer free(t);` right after it is made |
| `'a' was already used up` | It was moved (passed by value, sent, matched). Use what that call returned, or make the callee borrow `&T` |
| `'l' is used up in the 'then' branch but not in the 'else' branch` | Free, close or return it in the other branch too |
| `assigning to 'cur' would leak the text it holds` | `free(cur); cur = text_of("");`, or `cur = f(cur);` |
| `a '_' arm would drop this json` | An owned linear enum lists every variant; or match a `&` parameter |
| `'m.n' is an index of 'm': it exists only in proofs` | Call `map_size(m)` / `vec_len(v)`, or read a field |
| `array index may be out of bounds` after `map_index`, `text_find`, ... | They give -1 for "none": test `i >= 0` |
| `a byte must be in 0..255`, `a TCP port must be in 1..65535`, `... may not hold` after your own helper | The helper promises nothing: add `ensures`; or test with an `if` |
| `the loop invariant may not hold when the loop starts` | Put the start values in, with `n = 0` |
| `cannot show this loop terminates` | Change the counter on every path, or `break;`. A measure that a note suggests is proved: paste it |
| `assertion may not hold` after a loop | Put the fact in the `invariant` |
| `an array type needs a length here` in `-> (r: arr(int))` | Name it: `-> (r: arr(int, m)) ensures m <= n` |
| `'.0' names an index of an enum or record` in `ensures result.0 == ..` | Name the parts: `-> (a: int, b: int) ensures a == ..` |
| `'checked' applies only to 'fn', found 'pub'` | `pub checked fn f` |
| `expected a declaration at top level, found 'requires'` | Clauses go between the result type and the body: `fn f(..) -> (r: int) requires P ensures Q { .. }` |
| `only functions inside 'impl T' can create a T` | Build and take apart records in `impl T { }`; elsewhere read `r.f` |
| `cannot infer the index of this ring` | No field carries it: `ring[c = c] { .. }` |
| `cannot move an element out of the array 'words.data'`, `cannot move the field` | `let w = v.data[i];` does not work for texts and records: write `v.data[i]` each time, pass it to a `&` parameter, or copy a text with `slice` |
| `arr_new cannot fill an array with order` | `var a = arr_empty[T = order](8); a = arr_push(a, x);` or a `vec` |
| `unknown function 'min'` | The note names the import, else `tygin doc -search min` |

All messages: [references/diagnostics.md](references/diagnostics.md), with how
to debug a proof (`assert` to find the gap, lemmas, triggers, `-stability`).

## When a proof is out of reach: checked and trusted

- `try_get(a, i)` (`Just(v)` / `Nothing`), `try_set`, `try_div`: tested at run
  time, usable anywhere, no proof needed.
- **`checked fn`**: indices, divisors, overflow, `match` coverage, conversions
  and plain `requires` of callees that are not proved become run-time checks
  (exit status 4). Its `ensures`, invariants, termination and linearity are
  still proved. The default choice for sums of unbounded input and for code
  whose proof is not worth it. A line `checked` at the top of a file covers
  the whole file: a way to prototype.
- `trusted fn`: its own `ensures` is believed, not proved, and `assume` is
  allowed. Last resort; say so to the user.

Each remaining check shows in `tygin audit` as `runtime`. See
[references/gradual.md](references/gradual.md).

## The standard library: import, do not hand-roll

`import "std/vec"`, from any file. Imports are not transitive: import every
module whose names you write.

| Need | Modules |
|---|---|
| lists, dictionaries, sets, queues, handles | `vec`, `map` (ordered), `hashmap`, `set`, `deque`, `slotmap` |
| `min`, `max`, `sort`, `clamp` | `order`; permutation proofs: `mset`, `perm` |
| searching, splitting, joining texts | `text`, `utf8`, `path` |
| command line | `args` (flags, usage text); plain: `arg_count()`, `arg(i)` |
| data formats | `json` (a record or enum: write `derive Json for order;`, [references/std.md](references/std.md#parsing-and-printing-json)), `csv`, `hex`, `base64`, `bytes`, `url` |
| services | `log`, `metrics` (Prometheus), `sha256` (HMAC), `time`, `tz`, `errors` (context on `?`), `files` |
| HTTP services and clients | `http`, `http_server`, `http_client`: [references/http.md](references/http.md) |
| a whole service over SQLite | start from the one that `tygin init -service DIR` writes: [references/http.md](references/http.md#a-whole-service) |
| databases | `sqlite`: [references/sqlite.md](references/sqlite.md); `postgres`: [references/postgres.md](references/postgres.md) |
| iterators, defaults, hashing | `iter`, `default`, `hash` |
| numbers and geometry | `math`, `vec2`, `vec3`, `mat3`, `mat4`, `quat`, `geom`, `bvh`, `grid3`, `predicates` (f32: `mathf`, `vec3f`, ...) |

Collections are linear records in a `var`: `v = vec_push(v, x);`, at the end
`free(v)`. Elements are read in place (`v.data[i]`, `m.keys[i]`, `m.vals[i]`).
In invariants and contracts `v.n` is the size, `v.data[k]` an element.

## What Tygin does not have (do not fight it)

- No `return`, `loop`, exceptions, global variables (constants: `const MAX =
  64`, capital first letter) or method-name lookup by type: `v.vec_push(x)` is
  just `vec_push(v, x)`.
- Failure is a `result[T, E]` (`Ok`, `Err`) or `option[T]` (`Some`, `None`),
  passed on with `?`, tested with `r == Ok`. Without a value to give: `result[unit, E]`, `Ok(())`.
- The last expression without `;` is the value of a block; `x += 1` is a
  statement; `if` and `match` are expressions.
- A loop body cannot use up a linear value from outside, except a `var` that it
  refills in the same iteration.
- `print` shows ints, bools, floats, strs, texts, enums and records, not bare
  arrays. `==` compares ints, bools, enums, texts and records, not strs.
- Built-in names (`free`, `len`, `close`, `send`, `recv`, `slice`, `replace`,
  `print`, ...) cannot be redefined: `close_account`, not `close`.
- Everything is private to its file unless written `pub`: `pub fn`, `pub type`,
  a record field `pub id: int`, `impl T { pub fn f(..) }`. **The types in a
  `pub fn`'s signature must be `pub` too**.

## References

Each file stands alone, with programs that verify. Read the one you need.

| File | Read it for |
|---|---|
| [syntax.md](references/syntax.md) | every declaration, statement, expression and built-in in tables; basics by example. Read it before a first larger program |
| [types.md](references/types.md) | enums, indexed enums, records and their invariants, state machines, contracts about fields and payloads |
| [arrays.md](references/arrays.md) | arrays of records, texts and arrays; tuples |
| [integers.md](references/integers.md) | fixed widths, bit operators, `u64`, `i128`, the overflow header |
| [floats.md](references/floats.md) | `float`, `f32`, NaN and rounding in proofs, `std/math` |
| [proofs.md](references/proofs.md) | `spec fn`, quantifiers, lemmas, ghosts, slices `a[i..j]`, `old`, triggers, `opaque` |
| [patterns.md](references/patterns.md) | validated input, sorting and binary search, lists, a state machine in an array, input loops |
| [collections.md](references/collections.md) | `vec`, `map`, `set`, `deque`, `hashmap`, `slotmap`: what they prove; iterators |
| [std.md](references/std.md) | text tools, arguments, JSON, CSV, URLs, signatures, logs, UTF-8, dates |
| [geometry.md](references/geometry.md) | vectors, matrices, rotations, spatial search, exact predicates |
| [errors.md](references/errors.md) | `result`, `option`, `?`, `defer`, `errdefer`, `convert fn` |
| [functions.md](references/functions.md) | function values, closures, `own fn`, `once fn`, method calls |
| [traits.md](references/traits.md) | generics, bounds, traits, associated types, `dyn` |
| [concurrency.md](references/concurrency.md) | `spawn`, `join`, channels, counted channels, `select`, `parallel for` |
| [io.md](references/io.md) | files, locks, sockets, TLS, UDP, child processes, signals |
| [http.md](references/http.md) | an HTTP service with state, routes, JSON answers; a client |
| [sqlite.md](references/sqlite.md) | connections, statements, rows, transactions, errors |
| [postgres.md](references/postgres.md) | the same for a PostgreSQL server |
| [c.md](references/c.md) | `extern fn`, handles, C structs, callbacks, `link` |
| [modules.md](references/modules.md) | imports, `pub`, packages (`tygin.pkg`) |
| [gradual.md](references/gradual.md) | `checked`, `trusted`, `assume`, `try_get` |
| [tools.md](references/tools.md) | commands and flags, tests, benchmarks, audit, debugging |
| [diagnostics.md](references/diagnostics.md) | every common message, its meaning and its fix |
