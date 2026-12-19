# Tygin syntax by example

Every block here is a complete program that verifies and runs. Read the
section for the feature you need.

## Contents

1. [Quick reference](#quick-reference)
2. [Basics: functions, contracts, loops, tuples](#basics)
3. [Types: enums, indexed enums, generics, records, function values](#types)
   - [u64](#u64)
   - [i128](#i128)
   - [Errors: result, option and ?](#errors-result-option-and-)
4. [Proofs: spec fn, quantifiers, old, lemmas, axioms](#proofs)
5. [Tasks and channels](#tasks-and-channels)
6. [Texts and files](#texts-and-files)
   - [Sockets and directories](#sockets-and-directories)
   - [Processes and signals](#processes-and-signals)
7. [Floats](#floats)
8. [Imports](#imports)
9. [Calling C](#calling-c)
10. [Gradual verification](#gradual-verification)

## Quick reference

Declarations (top level, any order; lemmas may only call earlier lemmas):

| Form | Notes |
|---|---|
| `operator + = f` | `a + b` on extern structs is `f(a, b)` (see [Calling C](#calling-c)) |
| `const MAX = 64`, `const SEED: u64 = 7`, `const G = -9.81f32` | constant: int, fixed width, `u64`, `i128`, bool, float, f32 or str, from literals, operators and other constants; usable in types (`arr(int, MAX)`) |
| `fn f(x: int, a: &arr(int, n)) -> (r: int) requires P ensures Q decreases m { body }` | `= expr` instead of `{ body }`; no `->` means unit; `result` names an unnamed result |
| `test fn name() { expect_eq(f(1), 2); expect(ok); }` | a test, run by `tygin test`; no params or result; not called, not emitted by `run`; `expect_eq(got, want)` for int/bool/float/str/enum/record (records and payload enums compare field by field and are borrowed) |
| `fn f[T: type](x: T) -> T` | generic; `f[T = int](...)` to give `T` |
| `fn max[T: Ord + Copy](a: T, b: T) -> T` | bounded: `Eq` (`==`), `Ord` (`<`, implies Eq), `Show` (`print`), `Copy` (use twice or drop; the only bound that allows it); `T: Ord + Show`; a trait: `T: Hash + Eq` |
| `fn sort_by[T: Copy](a: &arr(T, n), before: fn(T, T) -> bool)` | function type; pass a top-level function by name: `sort_by(xs, less)`; a generic one as `max[T = int]` |
| `fn climb(step: fn(x: int) -> (r: int) ensures r > x, v: int) -> int` | contract in a function type: callers of `step` prove its `requires` and learn its `ensures`; each function passed is proved to fit |
| `fn three[k]() -> int(k) requires k == 3 = 3` | static parameter, given as `three[k = 3]()` |
| `enum State { Created, Paid }` | simple: indexed by variant; `==`, `print` work |
| `enum shape { Circle(r: nat), Rect(w: nat, h: nat) }` | payloads, named or positional |
| `enum reply(ok: bool) { Fail(code: int) where !ok, Done(value: int) where ok }` | indexed; `where` proved at construction |
| `enum list(n: nat) { Nil where n == 0, Cons(head: int, tail: list(m)) where n == m + 1 }` | recursive: linear, heap |
| `enum option[T: type] { None, Some(value: T) }` | generic enum; `None[T = int]` if the type is not clear |
| `result[T, E]` (`Ok(value)`, `Err(error)`), `option[T]` (`Some(value)`, `None`) | built in, no declaration needed; a program's own `option`/`result` replaces them |
| `x.f(a, b)` | method call: exactly `f(x, a, b)` (`x` borrowed/moved as `f`'s first parameter says); any fn, trait method, generic or built-in: `r.area()`, `a.len()`, `v = v.vec_push(1)`; a record field of function type is called instead (`b.on_click(x)`), a name that is both is an error |
| `convert fn up(e: low) -> high = Wrapped(e)` | the conversion `?` applies when an operand's error type is `low` and the function's is `high`; one per pair, by value, no `requires` |
| `let x = f(a)?;` | in a fn returning `result[U, E]` (same `E`, or a `convert fn` from the operand's) or `option[U]`: the Ok/Some value, else the function returns the Err/None at once (also from loop bodies and conditions, branches and the right side of `&&`/`\|\|`, where it runs only if they do); not in invariants or erased code; no owned linear value may be alive at the `?` |
| `type order(s: State, p) requires p >= 0 { state: State(s), price: int(p) }` | record: linear; built only in its impl |
| `impl order { fn ... }` | the only place to write `order { .. }` and `let order { .. } = o;` |
| `spec fn sorted(a: arr(int), n: int) -> bool = ...` | erased; without `= ...` it is uninterpreted |
| `spec fn count[T: type](a: arr(T), n: int, x: T) -> int` | generic, like `lemma l[T: type](..)` and `axiom a[T: type](..)`: for int types, bool, float, f32, simple enums, extern structs without a str; `T` comes from the arguments, no bounds, not `opaque`; compare with `same_value`; a lemma is proved only at types that use it |
| `lemma l(a: nat) requires P ensures Q decreases a { ... }` | proof by calls/induction; erased |
| `axiom ax(a: int) requires P ensures Q` | trusted fact |
| `import "lib/ints"` / `import "lib/stock" as stock` / `import "std/vec"` / `import "github.com/u/lib/file"` | at file start; path relative to this file; `std/...` is the built-in standard library; a host-name path is a versioned package (`tygin.pkg`, `tygin pkg get`) |
| `link "m"` / `link "glue.c"` | at file start, with imports: a C library (`-lm`) or a C file (relative to this file) for the build |
| `extern fn f(x: int) -> (r: int) requires P ensures Q = "c_f"` | a C function: no body, `requires` proved at calls, `ensures` trusted; `= "..."` names the C symbol (default: `f`) |
| `extern fn f(a: &arr(u8, n)) writes a ensures Q` | C may change `a`'s contents: only `Q` is known of them after the call; the length stays |
| `extern type session drop "session_close"` | opaque linear C handle (`void *`); `free(c)` calls `session_close` |
| `checked fn f(...) ...` | unproved indices, divisors, `match` coverage, overflow, built-in bounds and plain callee `requires` become runtime checks (exit status 4); everything else is proved |
| `checked` (a file's first lines) | every plain `fn` of the file is a `checked fn` |
| `trusted fn f(...) ensures Q { ... }` | a checked fn whose own `ensures` and result indices are not proved (callers trust them); all other obligations proved; `assume P;` allowed only here |

Types: `int`, `nat`, `u8`, `u16`, `u32`, `i8`, `i16`, `i32` (ints with a range), `u64` (unsigned 64-bit, its own arithmetic), `i128` (signed 128-bit, exact products of ints), `bool`, `float`, `f32` (C float; literals `1.5f32`), `str`, `unit`, `int(e)`, `bool(e)`,
`arr(T, n)`, `&arr(T, n)` (borrow), `text(n)`, `&text(n)`, `file`,
`sender[T]`, `receiver[T]`, `sender[T](k)` (counted), enum and record
names with or without indices (`order(Paid, p)`, `order` = some indices).
Lemma/spec-fn parameters: `int`, `bool`, `float`, `f32`, `real` (exact, proofs only: `real(x)`), `arr(int)`, `arr(bool)`, `arr(float)` (contents).

Statements: `let x = e;` `let x: T = e;` `let (a, b) = f();`
`var x = e;` `var k: nat = e;` `x = e;` `a[i] = e;` `r.f[i] = e;`
`assert P;` `assume P;` (trusted fns only) `ghost let s = a;` (erased name for an int, bool or array contents) `ghost var k = 0;` `ghost k = k + 1;` (an erased var and its assignment) `assert P by { lemma(x); }` (proof steps, dropped after) `reveal f;` (an `opaque spec fn`) `while c invariant P decreases m { }`
`for i in lo..hi invariant P { }` `for i in lo..hi rev step 2 { }` `for x in a { }` `for i, x in a { }` `for x in l { }` (lists) `break;` `continue;` `spawn f(args);`
an expression followed by `;`.

Expressions: blocks `{ s; s; e }` (last expression is the value),
`if c { a } else if d { b } else { c }`, `match e { V(x, _) => e, W => { ... } _ => e }`,
`select { ... }`, calls, `a[i]`, `r.f`, `len(a)`, `e?` (propagate Err/None),
`+ - * / %` (C truncation; divisor proved `!= 0`), `== != < <= > >=`,
`&& || !`, `==>`, bitwise on ints `& | ^ ~ << >> >>>` (Rust precedence:
tighter than comparisons, looser than `+`, so `x & 1 == 0` is `(x & 1)
== 0`; shift amounts proved in `0..63`; `>>` keeps the sign, `>>>` is
the logical shift of the 64 bits (`-1 >>> 60 == 15`; on u64 the same as
`>>`; not on i128); `x & 0xff` is exactly `x mod
256`, `0 <= x & m <= m` for `m >= 0`; identities between unknowns such as
`(x ^ y) ^ y == x` or bit `k` of `s | 1 << k` are proved for int64/u64
values, so a lemma needs `requires` bounds on its ints); erased only: `forall i, j :: P`, `exists i :: P`,
`old(a)`, `a[i := v]`, `cur.n` (an enum variable's index), `len(tx)`.
Literals: `42`, `1_000_000`, `0xff`, `0b1010`, `1.5`, `2.0e10`, `1e-3`, `true`, `"text\n"`, `()`. Comments `//`, `/* */`.

Built-ins:

| Built-in | Notes |
|---|---|
| `arr_new(n, v)` | needs `n >= 0`; for a linear enum, `v` must be a variant without fields |
| `len(a)`, `free(x)` | `free` takes arrays, records, linear enums, texts (with everything inside) and extern handles |
| `slice(a, i, j)` | owned copy of `a[i..j)`, needs `0 <= i <= j <= len(a)`; arrays and texts |
| `replace(a, i, v)` | arrays of linear enums, records and texts: puts `v` at `i`, returns the old element (owned) |
| `arr_empty[T = E](cap)`, `arr_push(a, x)`, `arr_pop(a)` | growable arrays of any element type: an empty `arr(E, 0)`; `arr(E, n + 1)` with `x` at `n`; `(last, arr(E, n - 1))`, needs `n > 0`. The only way to build `arr(order, n)` / `arr(text, n)` / `arr(arr(int), n)` |
| `try_get(a, i)`, `try_set(a, i, v)`, `try_div(a, b)` | no proof needed: `maybe[T]` (`Just(value)` / `Nothing`), `bool` (written iff in bounds), `maybe[int]` (`Nothing` for `b == 0`) |
| `print(x)`, `println(x)`, `println()` | int, bool, float, str, text, simple enum |
| `to_u8(x)`, `wrap_u8(x)` (also `_u16`, `_u32`, `_i8`, `_i16`, `_i32`) | `x` as a u8, proved `0 <= x <= 255`; `x` reduced modulo 2^8 on purpose (hashes, checksums); both also in specs (`ensures r == wrap_u8(x)`) |
| `text_to_bytes(t)`, `bytes_to_text(a)`, `bytes_to_ints(a)`, `ints_to_bytes(a)` | borrow and copy, same length and contents: `text(n)` <-> `arr(u8, n)` <-> `arr(int, n)`; `ints_to_bytes` proves every element in `0..255` (loop invariant or clamp first) |
| `arr_new[T = u8](n, v)` | a compact `arr(u8, n)` (or annotate: `let a: arr(u8, n) = arr_new(n, 0);`) |
| `to_u64(x)`, `wrap_u64(x)`, `to_int(u)` | int to `u64` (proved `>= 0`); an int's two's complement bits, or around u64 arithmetic its `+ - * <<` modulo 2^64 (unchecked); `u64` to int (proved `<= 2^63 - 1`) |
| `to_float(i)`, `to_int(x)`, `sqrt(x)`, `floor(x)`, `ceil(x)`, `fabs(x)` | floats; `to_int` truncates toward zero, saturates, NaN gives 0 (exact for the checker: a bounded float gives a bounded int); all usable in contracts |
| `is_nan(x)`, `is_finite(x)` | bools (NaN; neither NaN nor infinite), at run time and in contracts |
| `pow(x, y)`, `exp`, `log`, `sin`, `cos`, `tan`, `atan2(y, x)`, `round`, `pi()`, `inf()`, `nan()` | float math; `round`, `pi()`, `inf()` (+infinity), `nan()` are exact (both usable in contracts); `sin`, `cos` of a finite `x` are in -1..1 (else NaN), `atan2` of non-NaN arguments is in -pi()..pi() (f32: `to_f32(pi())`); the others give no facts; names reserved (an `extern fn` binds C `pow` as `c_pow`) |
| `f"a {x} b {y:5} {z:.2} {t:<8}"` | interpolated owned `text` (free it; escapes `\n \t \r \" \\` as in a str, no `\0`); holes: int, float, bool, str, borrowed text, simple enum; `{{`/`}}` braces; `:5` width, `:<5` left-aligned, `:.N` float precision; `print`/`println`/`write_text`/`send_to` take it, or any call that returns a text, as a temporary and free it, so `println(f"n = {n}")` needs no `let` (anywhere else a temporary is a leak) |
| `parse_float(t)`, `float_to_text(x)` | `IsFloat(v)` / `NotFloat` (whole text: decimal, C99 hex `0x1.8p3`, `inf`/`infinity`/`nan` any case, optional sign; overflow is `NotFloat`); owned text that reads back as the same value |
| `to_f32(x)`, `parse_f32(t)`, `f32_to_text(x)` | f32 (C float): from a float or int, rounded; `IsF32(v)` / `NotF32`; owned text. `to_float(x)` of an f32 is exact |
| `now_ms()`, `now_ns()`, `wall_time_s()` | monotonic ms / ns (`>= 0`), Unix seconds |
| `float_bits(x)`, `float_from_bits(b)`, `f32_bits(x)`, `f32_from_bits(b)` | the bits of a float as a `u64` / of an f32 as a `u32`, and back (binary files); known: the range, and that from_bits of the bits gives the float back |
| `abort(msg)`, `todo(why)`, `exit(code)` | stop the program (exit 4 with a message; `exit` with `0 <= code && code <= 255`, proved); the code after it is unreachable to the checker, and owned values alive there are no leak; each fits where any value is expected: `if ok { x } else { exit(2) }`, `fn f(..) -> arr(int, n) { todo("f") }`; with no type from the context write `let x: int = todo("x");` |
| `random_int(lo, hi)`, `random_float()`, `seed_random(s)` | needs `lo < hi`, result in `[lo, hi)`; float in `[0, 1)`; seed for repeatable runs |
| `read_int()` | any int, unknown; the program stops with an error at end of input or on a non-number |
| `read_byte()` | `-1..255`, `-1` at end of input |
| `read_line()`, `read_line_from(f)` | `Eof` or `Line(t)` (owned text) |
| `text_of(s)`, `concat(a, b)`, `append_text(a, b)`, `append_byte(t, b)`, `byte_at(t, i)`, `t[i]`, `text_eq`, `text_cmp`, `int_to_text(x)`, `parse_int(t)` | texts; `parse_int` gives `IsInt(value)` or `NotInt` |
| `open_read(p)`, `open_write(p)`, `open_append(p)`, `open_update(p)`, `open_new(p)` | `OpenFailed(code)` or `Opened(f)`; write truncates, append writes at the end, update reads and writes in place (no truncation), new is update for a file that must not exist (`OpenFailed(17)`) |
| `lock_file(f, exclusive)`, `try_lock_file(f, exclusive)`, `unlock_file(f)` | `bool`; whole-file `flock`, exclusive or shared; a waiting task sleeps and retries; unlock flushes first; `close_file` releases |
| `file_perms(p)`, `chmod(p, mode)` | `PermsFailed(code)` or `Perms(mode, uid, gid)` (mode: permission bits); `bool`, `0 <= mode <= 0o7777` proved (`0o644`, or mask: `m & 0o7777`) |
| `write_text(f, x)`, `write_bytes(f, a)`, `read_bytes(f, a, i, j)`, `seek_file(f, pos)`, `file_pos(f)`, `file_size(f)`, `close_file(f)`, `remove_file(p)`, `process_id()` | files |
| `arg_count()`, `arg(i)`, `get_env(name)` | `arg_count() >= 1` (argument 0 is the program name); `arg(i)` needs `0 <= i < arg_count()` and gives an owned `text` to free; `get_env` gives `Unset` or `Set(value)` (owned text). `tygin run f.tgn -- a b` |
| `channel[T = int](cap)`, `channel[T = int, n = k](cap)` | `(sender, receiver)`; `T = arr(int)`, `text`, a record or a linear enum also work |
| `send(tx, v)`, `recv(rx)`, `clone(tx)`, `clone[n = j](tx)`, `close(e)` | endpoints are linear |
| `sleep_ms(ms)` | `ms >= 0` |

## Basics

```tygin
overflow off
// Functions, contracts, var, loops, tuples.

// Expression body. 'nat' is an int proved >= 0 at every call.
fn twice(x: nat) -> int = 2 * x

// Named result, requires/ensures, recursion with a termination measure.
fn fact(n: nat) -> (r: int) ensures r >= 1 decreases n {
  if n == 0 { 1 } else { n * fact(n - 1) }
}

// A parameter named x: int is also a static name usable in contracts.
fn clamp(x: int, lo: int, hi: int) -> (r: int)
  requires lo <= hi
  ensures lo <= r && r <= hi
  ensures lo <= x && x <= hi ==> r == x
= if x < lo { lo } else if x > hi { hi } else { x }

// int(e) is "an int equal to e": the result type states the value.
fn succ(x: int) -> int(x + 1) = x + 1

// A constant is its value in code, contracts and types (capital first
// letter; no function calls in it; no global variables).
const LIMIT = 10 * 10

fn capped(x: int) -> (r: int) ensures r <= LIMIT =
  if x < LIMIT { x } else { LIMIT }

// Tuples: build with (a, b), take apart with let (a, b) (nested too).
fn divmod(a: nat, b: int) -> (q: int, r: int)
  requires b > 0
  ensures a == q * b + r && 0 <= r && r < b
= (a / b, a % b)

// A tuple parameter: each part has its own index.
fn span(r: (int(lo), int(hi))) -> int(hi - lo) requires lo <= hi {
  let (a, b) = r;
  b - a
}

// t.0, t.1 name a tuple's parts; a var may hold a tuple (reassigned whole).
fn fib(n: nat) -> (r: int) ensures r >= 0 {
  var st = (0, 1);
  for i in 0..n invariant st.0 >= 0 && st.1 >= 1 {
    st = (st.1, st.0 + st.1);
  }
  st.0
}

// A borrowed tuple, and an array of tuples whose parts are tracked.
fn bump(p: &(int, int))
  requires p.1 < 1000
  ensures p.0 == old(p.0) && p.1 == old(p.1) + 1
{
  p.1 = p.1 + 1;
}

fn orient(e: &arr((int, int), n))
  ensures forall k :: 0 <= k && k < n ==> e[k].0 <= e[k].1
{
  for i in 0..n
    invariant forall k :: 0 <= k && k < i ==> e[k].0 <= e[k].1
  {
    if e[i].0 > e[i].1 {
      e[i] = (e[i].1, e[i].0);
    }
  }
}

// Arrays of arrays: rows of any length; every len(g[i]) is tracked.
fn diag_sum(g: &arr(arr(int), n)) -> int
  requires forall i :: 0 <= i && i < n ==> len(g[i]) == n
{
  var s = 0;
  for i in 0..n {
    s = s + g[i][i];
  }
  s
}

// Rows of ints have tracked contents too: g[i][j] in contracts.
fn clear_diag(g: &arr(arr(int), n))
  requires forall i :: 0 <= i && i < n ==> len(g[i]) == n
  ensures forall i :: 0 <= i && i < n ==> g[i][i] == 0
{
  for i in 0..n invariant forall k :: 0 <= k && k < i ==> g[k][k] == 0 {
    g[i][i] = 0;
  }
}

// while: invariant + decreases. Anything needed after the loop must be
// in the invariant: the loop's vars are forgotten except for it.
fn triangle(n: nat) -> (r: int) ensures 2 * r == n * (n + 1) {
  var k = 0;
  var acc = 0;
  while k < n
    invariant 0 <= k && k <= n && 2 * acc == k * (k + 1)
    decreases n - k
  {
    k = k + 1;
    acc = acc + k;
  }
  acc
}

// for i in lo..hi: i = lo .. hi-1. Bounds and measure are automatic;
// after the loop the invariant holds with i == hi (when lo <= hi).
fn count_even(n: nat) -> (c: int) ensures 0 <= c && c <= n {
  var c = 0;
  for i in 0..n invariant 0 <= c && c <= i {
    if i % 2 != 0 {
      continue;  // steps i too
    }
    c = c + 1;
  }
  c
}

// for x in a: x is a copy of a[i]; 'for i, x in a' names the index.
// 'rev' runs from hi - 1 down; 'step k' (k > 0) skips.
fn last_neg(a: &arr(int, n)) -> int {
  var r = -1;
  for i, x in a rev {
    if x < 0 && r < 0 {
      r = i;
    }
  }
  r
}

fn main() {
  println(twice(21));
  println(fact(5));
  println(clamp(15, 0, 10));
  let y = succ(41);
  assert y == 42;  // asserts are proved, then erased
  let (q, r) = divmod(17, 5);
  print(q);
  print(" ");
  println(r);
  println(span((3, 10)));  // 7
  println(fib(10));        // 55
  var pt = (3, 4);
  bump(pt);  // pt.1 == 5, pt.0 == 3
  let edges = arr_new(2, (5, 1));
  orient(edges);
  assert edges[0].0 <= edges[0].1;
  println(edges[0]);  // (1, 5)
  free(edges);
  var g = arr_empty[T = arr(int)](2);
  for i in 0..2
    invariant len(g) == i && (forall k :: 0 <= k && k < i ==> len(g[k]) == 2)
  {
    g = arr_push(g, arr_new(2, i + 1));
  }
  g[0][1] = 5;           // writes into a row in place
  println(diag_sum(g));  // 3
  clear_diag(g);
  assert g[1][1] == 0;   // from clear_diag's ensures
  println(diag_sum(g));  // 0
  free(g);               // frees every row
  println(triangle(10));
  println(count_even(7));
  let neg = arr_new(3, -1);
  println(last_neg(neg));  // 2
  free(neg);
  let cap = LIMIT;
  assert cap == 100;  // known from the result type
  var k: nat = 3;     // an annotated var keeps nat on every assignment
  k = k - 1;
  println(k);
}
```

- `if` is an expression; without `else` it must produce unit.
- `let` cannot be reassigned (shadow it with another `let`); `var` can.
- A trailing `;` after the last expression makes the block unit: "the
  body produces unit, but 'f' returns int".
- `&&`/`||` short-circuit, and the right side is checked assuming the
  left (`i < n && a[i] > 0` is safe).
- Arguments and operands are evaluated left to right: `f(read_int(),
  read_int())` passes the first number read first; in `a[i] = v` the
  index comes before the value.

## Types

```tygin
overflow off
// Enums, indexed enums, generics and records that own arrays.

// A simple enum is indexed by its variant: Color(c) is "a Color that is c".
enum Color { Red, Green, Blue }

fn next(c: Color) -> Color requires c != Blue =
  match c { Red => Green, Green => Blue }  // Blue is unreachable: no arm needed

// Payloads: copyable unless they hold arrays, records or linear enums.
enum shape { Circle(r: nat), Rect(w: nat, h: nat), Dot }

fn area3(s: shape) -> (a: int) ensures a >= 0 =
  match s {
    Circle(r) => 3 * r * r,
    Rect(w, h) => w * h,
    Dot => 0,
  }

// An array in a payload keeps its contents (and a length left out of
// its type) from the constructor to the match; a borrowed match binds
// it read-only, an owned one moves it out.
enum parcel { NoParcel, Numbers(a: arr(int)) }

fn third() -> int {
  let p = Numbers(arr_new(3, 7));
  match p {
    Numbers(a) => {
      let x = a[2];  // in bounds, and x == 7: known from the constructor
      free(a);
      x
    }
    NoParcel => 0,
  }
}

// Contracts name a payload's array: 'c.a' (or 'c.Numbers.a'), meaningful
// when 'c' is that variant, so state the variant beside it.
fn first_of(c: &parcel) -> int
  requires c == Numbers && len(c.a) > 0
  ensures result == c.a[0]
{
  match c {
    Numbers(a) => a[0],
  }
}

// A scalar payload is part of the value too: 'r.at' in a contract.
enum found { At(at: int), Missing(code: u8) }

fn find(a: &arr(int, n), x: int) -> (r: found)
  ensures r == At ==> 0 <= r.at && r.at < n && a[r.at] == x
{
  var r = Missing(4);
  for i in 0..n rev invariant r == At ==> i < r.at && r.at < n && a[r.at] == x {
    if a[i] == x {
      r = At(i);
    }
  }
  r
}

// An indexed enum: each variant's 'where' is proved when it is built
// and known in its match arm.
enum reply(ok: bool) {
  Fail(code: int) where !ok,
  Done(value: int) where ok,
}

fn safe_div(a: int, b: int) -> reply(b != 0) =
  if b == 0 { Fail(1) } else { Done(a / b) }

fn div_nz(a: int, b: int) -> int requires b != 0 =
  match safe_div(a, b) { Done(v) => v }  // Fail is impossible here

// Generics: monomorphized; T is inferred from the arguments.
enum option[T: type] { None, Some(value: T) }

fn find_first[T: Eq](a: &arr(T, n), x: &T) -> option[int] {
  var r = -1;
  for i in 0..n {
    if a[i] == x {
      r = i;
      break;
    }
  }
  if r < 0 { None } else { Some(r) }  // None typed by the result type
}

fn unwrap_or[T: type](o: option[T], d: T) -> T =
  match o { Some(v) => v, None => d }

// Texts and records are type arguments too; the instance is linear.
fn prefix(t: &text(n), k: int) -> option[text] =
  if 0 < k && k <= n { Some(slice(t, 0, k)) } else { None }

// Bounds: what the body needs from T, checked in the declaration and
// at each call (max("a", "b") is rejected: str has no order). Only Copy
// lets a T be copied or dropped (texts and records are Ord too): add
// '+ Copy', or free what is not returned as here (works for texts too).
fn larger[T: Ord](a: T, b: T) -> T {
  if b < a {
    free(b);
    a
  } else {
    free(a);
    b
  }
}

// A record owning an array; its index is the array's length, and its
// invariant may talk about the array's contents by field name.
type scores(n)
  requires n > 0 && (forall i :: 0 <= i && i < n ==> items[i] >= 0)
{
  owner: str,
  items: arr(int, n),
}

impl scores {
  // Constructors must say what callers may know about the contents.
  fn open(owner: str, n: int) -> scores(n)
    requires n > 0
    ensures forall i :: 0 <= i && i < n ==> result.items[i] == 0
  = scores { owner: owner, items: arr_new(n, 0) }
}

// Field reads borrow (s.items[i]); writes through a field re-prove the
// invariant right there (here: v >= 0 keeps items non-negative).
fn set_score(s: &scores(n), i: int, v: nat)
  requires 0 <= i && i < n
  ensures s.items == old(s.items)[i := v]
{
  s.items[i] = v;
}

fn best(s: &scores(n)) -> (b: int) ensures b >= 0 {
  var b = 0;
  for i in 0..n invariant b >= 0 {
    if s.items[i] > b {
      b = s.items[i];
    }
  }
  b
}

fn main() {
  println(next(Red));  // prints the variant name: Green
  println(area3(Rect(2, 3)));
  println(div_nz(7, 2));
  let cs = arr_new(3, Red);
  cs[2] = Blue;
  println(unwrap_or(find_first(cs, Blue), -1));  // 2 (Eq: ints, bools, simple enums; not str)
  println(larger(Red, Blue));                    // Blue: simple enums are Ord by declaration order
  free(cs);
  let s = open("ann", 3);
  set_score(s, 1, 40);
  assert s.items[1] == 40 && s.items[0] == 0;
  println(best(s));
  println(s.owner);
  free(s);  // frees the record and its array
}
```

- Simple enums and enums with only copyable payloads are copied freely.
- `==`, `!=`, `print`, `println` and `f"{x}"` work on records and enums
  with payloads when all fields do (not `str` for `==`; not files, conns,
  functions): `order { id: 3, price: 10 }`, `Cons(1, Cons(2, Nil))`,
  arrays `[1, 2]`, texts quoted. Operands are borrowed, never moved, but
  a linear temporary (`l == make()`) is rejected as a leak: bind it.
  An enum that holds an array, record, text or linear enum, or is
  recursive, is linear.
- `match` must cover every variant that is not *proved* impossible; `_`
  is a catch-all (not allowed on owned linear enums, which must list
  every variant and use up the fields).
- Records: construction and `let T { f, g: x } = v;` only inside
  `impl T`. A destructuring must name every linear field; scalar fields
  may be left out. `v.f` reads (borrows) anywhere.
- Indices and lengths left out of a field's type (`words: vec[text]`,
  `opts: arr(opt)`) are fixed for each record value: `for i in
  0..vec_len(p.words)` proves `p.words.data[i]`, and contracts name
  `p.words.n` and `len(p.opts)` (of arrays of records too). Those of an
  indexed enum in a field (`r: reply`) are not recorded.
- Writes through fields (`s.items[i] = v`) are allowed outside the impl
  when the root is owned or a `&` parameter; the record invariant is
  re-proved at once.
- Copyable fields are assigned with `x.f = v`. In an element of an
  array of records (`a[i].price = v`, `v.data[i].price = v`,
  `m.vals[i].price = v`) any index only that field carries takes the
  new value, and the invariant is proved; `a[i].items[k] = v` writes an
  array inside an element, and a call may write one too
  (`fill(a[i].items, 0)`). On a local record the type follows the
  write: `o.price = 40` makes `o` an `order(40)`, `o.state = Paid` an
  `order(Paid, p)` (invariant proved; after a loop that assigns it,
  only the `invariant` is known). A `&` record parameter's own fields
  can be assigned too (the caller sees the write), but an indexed one
  keeps its value (the caller keeps the type); a linear field never.
- Generic records: `type pair[A: type, B: type] { first: A, second: B }`
  with constructors in `impl pair`.

### u64

```tygin
// u64 is 0..2^64 - 1 with C's unsigned arithmetic. It never mixes with
// int: convert with to_u64 / to_int / wrap_u64.
fn xorshift(x: u64) -> u64 {
  let a = x ^ wrap_u64(x << 13);  // << wraps on purpose
  let b = a ^ (a >> 7);           // >> is logical
  b ^ wrap_u64(b << 17)
}

// Unwrapped + - * are proved to stay in range (here by the requires).
fn mean(a: u64, b: u64) -> u64 requires a <= 1000 && b <= 1000 = (a + b) / 2

fn main() {
  var s: u64 = 0x9e37_79b9_7f4a_7c15;  // above 2^63 - 1: a u64 literal
  for i in 0..3 {
    s = xorshift(s);
  }
  println(s);
  println(to_int(s % 6) + 1);  // s % 6 < 2^63: to_int is proved
  println(mean(7, 8));         // literals take the parameter's type
  let xs = arr_new[T = u64](4, 0);
  xs[0] = 0xffff_ffff_ffff_ffff;
  println(xs[0]);
  free(xs);
}
```

- A `u64` with an `int` in one operation is an error; literals adapt.
- In `overflow off` mode u64 `+ - *` wrap (the checker knows it); in
  `check` (the default) and `warn` they are proved in range unless
  inside `wrap_u64(..)`.
- In contracts a u64 is a plain integer: `ensures r == wrap_u64(a + b)`,
  `carry == (a + b > 18446744073709551615)`.
- `vec[u64]`, `map[u64, V]`, `hashmap[u64, V]`, fields, payloads,
  channels, `extern fn` all take it. `to_float(u)`, `u64_to_text(u)`
  (owned text), `parse_u64(t)` (`IsU64(v)` | `NotU64`: digits only, no
  sign, at most 2^64 - 1) and `u64(e)` (a u64 whose value is `e`, like
  `int(e)`: `fn next(x: u64(k)) -> u64(k + 1) requires k < 18446744073709551615`).

### i128

```tygin
// i128 is -2^127..2^127 - 1: the exact product of any two ints.
const TWO_64: i128 = 4294967296 * 4294967296  // above 2^64 - 1: a product

fn mul(a: int, b: int) -> (r: i128)
  ensures r == a * b
= to_i128(a) * to_i128(b)

fn scale(x: int, percent: int) -> int
  requires 0 <= percent && percent <= 100
= to_int(mul(x, percent) / 100)  // proved to fit

fn main() {
  println(mul(9223372036854775807, -2));
  println(scale(9223372036854775807, 99));
  var sum: i128 = 0;
  sum = sum + TWO_64 - 1;
  println(f"{sum}");
}
```

- Widen the operands: `to_i128(a * b)` overflows as an int first.
- An `i128` with an `int` or `u64` in one operation is an error; literals
  adapt. `to_i128(x)` always fits; `to_int(w)`, `to_u64(w)` are proved.
- `+ - * / %` are proved in range (two products may be added: bound the
  ints, or `requires`); `overflow off` wraps. No bit operators, no
  parsing, not an index.
- Fields, arrays, `vec[i128]`, `hashmap[i128, V]`, channels, f-texts,
  `extern fn` (C `__int128`) take it.

### Function values

```tygin
overflow off

fn double(x: int) -> int = 2 * x
fn half(x: nat) -> int = x / 2
fn grow(x: int) -> (r: int) ensures r > x = x + 1

type button {
  label: str,
  on_click: fn(int) -> int,
}

impl button {
  fn new_button(label: str, f: fn(int) -> int) -> button =
    button { label: label, on_click: f }
}

fn map_arr[T: Copy](a: &arr(T, n), f: fn(T) -> T) {
  for i in 0..n invariant true {
    a[i] = f(a[i]);
  }
}

fn climb(step: fn(x: int) -> (r: int) ensures r > x, v: int) -> (r: int)
  ensures r > v + 1
= step(step(v))

fn main() {
  let a = arr_new(3, 4);
  map_arr(a, double);
  println(a[0]);  // 8
  free(a);
  let h: fn(nat) -> int = half;  // half needs x >= 0: fits fn(nat), not fn(int)
  println(h(9));
  println(climb(grow, 0));
  let b = new_button("ok", double);
  println(b.on_click(5));  // call through a field
  free(b);
}
```

- A function value is a top-level function or a closure, copied freely
  (a plain `fn`; linear `own fn`/`once fn` below), and may be stored in
  fields, payloads, `let`/`var`, arrays (`arr_new(3, double)`, `a[i] =
  triple`), channel messages, returned, or passed to a spawned task. Not
  a type argument.
- A function fits a type only if its `requires` follows from the type's
  (`nat` params count) and its `ensures` gives the type's. Without
  `ensures` in the type, a call's result is unknown.
- Values of two different function types never convert; annotate
  (`let f: fn(nat) -> int = if c { half } else { double };`).
- A call through a value may write every borrowed argument; lemmas,
  `assert` and contracts cannot use function values.

### Closures

```tygin
overflow off
import "std/vec"

fn climb(step: fn(x: int) -> (r: int) ensures r > x, v: int) -> (r: int)
  ensures r > v
= step(v)

fn adder(k: int) -> fn(int) -> int = |x| x + k

fn main() {
  let k = 10;
  let add = |x: int| x + k;      // fn(int) -> int; k copied in
  println(add(1));               // 11
  println(climb(|x| x + k, 0));  // proves x + k > x from k == 10
  let ratio = |d: int| -> int requires d != 0 { 100 / d };
  println(ratio(4));  // callers prove d != 0
  var v = vec_new(0);
  v = vec_push(v, 3);
  v = vec_push(v, 1);
  vec_map(v, |x| x * k);
  vec_sort_by(v, |a, b| a < b);
  println(vec_get(v, 0));  // 10
  free(v);
  let add5 = adder(5);
  println(add5(1));  // 6
}
```

- `|x: int| e`, `|x| e` (parameter types from the expected function
  type), `|x: int| -> R requires .. ensures .. { .. }` (a block body),
  `|| e`. The body runs to the end of the expression: parenthesize a
  closure inside a larger one.
- With an expected function type, the closure has that type and its body
  must prove the type's `ensures` under its `requires`. Without one,
  every parameter needs a type; the result type is inferred if not
  written. A closure's own clauses mention only its parameters.
- Captures: locals the body uses are copied when the closure is built
  (later assignments do not change the copy) and keep their facts in the
  body; callers see only the type. A plain `fn` closure holds at most
  four, each an int, nat, bool, float, str or payload-free enum; a
  captured local cannot be assigned in the body.
- Capturing more (arrays, texts, records, lists, function values,
  enums with payloads, a fifth value) makes the closure linear, below.
  Channel endpoints and borrowed values (`&` params) are never captured.
- `?` in a closure needs its result type written (`-> result[int, E]`);
  `break`/`continue` cannot leave it; a recursive call in it must shrink
  the enclosing function's `decreases` measure.

### Linear closures: own fn and once fn

```tygin
overflow off

fn total(f: &own fn(int) -> int, n: nat) -> int {
  var s = 0;
  for i in 0..n {
    s = s + f(i);
  }
  s
}

fn finish(job: once fn() -> int) -> int = job()

fn main() {
  let a = arr_new(3, 5);
  let get = |i: int| -> int {  // own fn(int) -> int: a moves in here
    if 0 <= i && i < len(a) {
      a[i]
    } else {
      0
    }
  };
  println(total(get, 3));  // 15: borrowed, called 3 times
  println(get(0));         // 5
  free(get);               // frees a too
  let b = arr_new(2, 4);
  println(finish(|| {  // once fn: the body owns b
    let n = len(b);
    free(b);
    n
  }));
  var hs = arr_empty[T = own fn(int) -> int](2);
  hs = arr_push(hs, |x| x + 1);  // the element type types the closure
  println(total(hs[0], 2));      // 3: hs[0] borrowed in place
  free(hs);
}
```

- `own fn(..) -> R`: linear, keeps its captures for every call; calls
  (`f(x)`, through `&own fn(..)`) borrow it; its body only *reads*
  linear captures (no writes, no free); `free(f)` frees it and them.
  A closure with no expected type that cannot be a plain `fn` is one.
- `once fn(..) -> R`: linear, used up by its call (a second call is
  "already used up"; not callable through `&`); its body owns what it
  captured and must use the linear ones up. Only where that type is
  expected (parameter, `let f: once fn() -> int = || ...`, field,
  message). `free(f)` drops an uncalled one.
- `fn`, `own fn` and `once fn` are different types: write the closure
  where the type is expected. A named function fits any kind. A `fn`
  value converts to `own fn`/`once fn`, and an `own fn` to `once fn`
  (it is moved; boxed at run time); never the other way.
- State between calls: an `own fn` (given that type: `let next: own
  fn() -> int = || { count = count + 1; count };`) may assign a captured
  scalar `var`. It changes its own copy (the outer var stays); the body
  knows nothing about the copy's value but its type, callers nothing.
  It may also change the linear values it captured (moved in): write
  `a[i] = v`, `r.f = v`, or replace a captured `var` (`v = vec_push(v,
  x);`, `free(b); b = arr_new(n, 0);`); they must be alive at every
  return, and each call knows only their types. A closure that keeps
  state cannot take `own fn`/`once fn`/`dyn` parameters (reentry).
- Function types are type arguments, plain or with a contract:
  `option[fn() -> int]`, `vec_empty[T = own fn(int) -> int]()`
  (`vec_push`, call `v.data[i]` through a `&own fn` parameter, free the
  vec), `option[fn(x: int) -> (r: int) requires x < 9 ensures r > x]`
  (its own instance; `Some(f) => f(v)` proves `v < 9`, knows `r > v`);
  a plain `fn` is `Copy`.
- A `&` parameter in a function type borrows (`fn(&text) -> bool` takes
  `fn short(t: &text) -> bool`); on a copied type it is a copy:
  `fn(&int) -> bool` is `fn(int) -> bool`, so a generic `fn(&T) ->
  bool` predicate takes `fn odd(x: int) -> bool` at `T = int` (a
  top-level fn still writes `x: int`).
- `?` in a closure (result type written) works in its loops too and
  returns from the closure.
- Both kinds go in `var`s, fields (`free(r)` frees them), payloads,
  arrays (`arr_empty`/`arr_push`, `replace`, read in place) and channels
  (`channel[T = once fn() -> int](4)` moves jobs to worker tasks).
- `main` always runs on the process's main thread, a spawned task on any:
  call thread-bound C (OpenGL, SDL, window events) from `main` only and
  send it the tasks' results.

## Errors: result, option and ?

```tygin
overflow off
// result[T, E] and option[T] are built in. 'e?' gives the Ok (Some)
// value; on Err (None) the whole function returns it at once.
enum bad { Empty, NotNumber, Negative(v: int) }

fn number(t: &text(n)) -> result[int, bad] {
  if n == 0 {
    Err(Empty)
  } else {
    match parse_int(t) {
      NotInt => Err(NotNumber),
      IsInt(v) => if v < 0 { Err(Negative(v)) } else { Ok(v) },
    }
  }
}

// Same error type E as the operands; Ok's type may differ.
fn sum(a: &text(i), b: &text(j)) -> result[int, bad] {
  let x = number(a)?;
  let y = number(b)?;
  Ok(x + y)
}

// '?' may nest inside an expression; operands run first, left to right.
fn digit(b: int) -> option[int] =
  if 48 <= b && b <= 57 { Some(b - 48) } else { None }

fn two_digits(t: &text(n)) -> option[int] {
  if n < 2 {
    None
  } else {
    Some(digit(byte_at(t, 0))? * 10 + digit(byte_at(t, 1))?)
  }
}

// Owned linear values must be used up before a '?' (else: "'buf' would
// leak if this '?' returns early"); borrowed ones are fine.
fn scaled(t: &text(n), k: int) -> result[int, bad] {
  let buf = arr_new(2, k);
  let f = buf[0];
  free(buf);
  let v = number(t)?;
  Ok(v * f)
}

// Or 'defer free(buf);' right after it: the checker puts the free at
// every exit of the block (its end, break/continue, each '?'). It must
// stay owned until then (borrow it, don't use it up). 'errdefer free(v);'
// frees only when a '?' returns early: for a value returned on success.
// The deferred expression must be unit: write 'defer if !close_file(f)
// { .. }', not 'defer close_file(f);' (a failed close would be lost).
fn scaled_defer(t: &text(n), k: int) -> result[int, bad] {
  let buf = arr_new(2, k);
  defer free(buf);
  let v = number(t)?;
  Ok(v * buf[0])
}

// In a loop a '?' returns from the whole function; nothing owned from
// before the loop may be alive there (borrow it, or 'defer' its free).
fn all_digits(t: &text(n)) -> option[int] {
  var v = 0;
  for b in t {
    v = v * 10 + digit(b)?;
  }
  Some(v)
}

fn main() {
  let a = text_of("12");
  let b = text_of("-3");
  match sum(a, a) {
    Ok(v) => println(v),  // 24
    Err(_) => println("error"),
  }
  match sum(a, b) {
    Ok(v) => println(v),
    Err(e) => match e {
      Negative(v) => println(v),  // -3
      _ => println("other"),
    }
  }
  match two_digits(a) {
    Some(v) => println(v),  // 12
    None => println("none"),
  }
  match scaled(a, 2) {
    Ok(v) => println(v),  // 24
    Err(_) => println("error"),
  }
  match all_digits(b) {
    Some(v) => println(v),
    None => println("none"),  // '-' is not a digit
  }
  free(a);
  free(b);
}
```

`?` also works where code may not run or runs often, with the facts of
the code written out: `let v = if i < n { f(i)? } else { 0 };`,
`while i < len(a) && check(a, i)? < 10 { .. }`. Not in a loop's
invariant or measure, or in `assert`/contracts/lemmas. `import
"std/errors"` adds context as a text:
`read_file(p, 1000).err_text("reading the config")?` (any copied error
to `text`), `.err_context("..")` and `.err_context_text(f"item {i}")` on
a `result[T, text]`; the caller frees the text. To change the error type, declare
`convert fn from_bad(e: bad) -> app_error = Parse(e)`: every `?` on a
`result[_, bad]` in a function returning `result[_, app_error]` then
returns `Err(from_bad(e))`. `maybe[T]`
from `try_get`/`try_div` is not an `option`: convert it with
`match try_get(a, i) { Just(v) => Ok(v), Nothing => Err(Missing) }`,
then use `?`. `?` works in `checked fn` and `trusted fn` too.

## Proofs

```tygin
// spec fns, quantifiers, old(a), a[i := v], lemmas and axioms.

// A defined spec fn is expanded where it is used (erased code only).
spec fn all_eq(a: arr(int), n: int, v: int) -> bool =
  forall k :: 0 <= k && k < n ==> a[k] == v

// An uninterpreted spec fn plus axioms: a recursive definition.
spec fn total(a: arr(int), n: int) -> int
axiom total0(a: arr(int)) ensures total(a, 0) == 0
axiom total_step(a: arr(int), n: int)
  requires n >= 0
  ensures total(a, n + 1) == total(a, n) + a[n]

// A lemma: the ensures is the theorem, the body (calls) is the proof.
lemma total_nonneg(a: arr(int), n: nat)
  requires forall k :: 0 <= k && k < n ==> a[k] >= 0
  ensures total(a, n) >= 0
  decreases n
{
  if n == 0 {
    total0(a);
  } else {
    total_step(a, n - 1);
    total_nonneg(a, n - 1);
  }
}

// Runtime code proved equal to the spec: call the axiom each step.
fn sum(a: &arr(int, n)) -> (s: int)
  requires n <= 1000
  requires forall k :: 0 <= k && k < n ==> 0 <= a[k] && a[k] <= 1000000
  ensures s == total(a, n)
{
  total0(a);
  var s = 0;
  for i in 0..n invariant s == total(a, i) && 0 <= s && s <= 1000000 * i {
    total_step(a, i);
    s = s + a[i];
  }
  s
}

// old(a) is the contents on entry; a[i := v] is an erased update.
fn fill(a: &arr(int, n), v: int) ensures all_eq(a, n, v) {
  for i in 0..n invariant all_eq(a, i, v) {
    a[i] = v;
  }
}

fn set_first(a: &arr(int, n), v: int)
  requires n > 0
  ensures a == old(a)[0 := v]
{
  a[0] = v;
}

fn main() {
  let a = arr_new(4, 0);
  fill(a, 3);
  ghost let filled = a;  // a snapshot of the contents, erased
  set_first(a, 5);
  assert a[0] == 5 && a[3] == 3;  // from the two ensures
  assert filled[0] == 3;          // the snapshot did not change
  total_nonneg(a, 4);             // facts about a's contents right now
  let s = sum(a);                 // sum only reads a: the fact survives
  assert s >= 0;
  println(s);  // 14
  free(a);
}
```

- `assert P;` proves `P` and then assumes it. A failed proof is reported
  and then assumed, so later errors are "assuming the earlier ones are
  fixed".
- Lemma facts are about the array contents *at the call*: call the
  lemma where the contents are the ones you mean, or name them first
  with a ghost and pass the ghost later.
- `ghost let x = e;` names an int, a bool or array contents at this
  point, for erased code only (asserts, invariants, `decreases`, lemma
  arguments). A ghost of an array is a snapshot: `ghost let s = a;
  a[0] = 9; assert s[0] == 0;` holds for a zeroed `a`. It cannot be
  assigned, read at runtime, or hold a list, record, file or
  str/payload-enum array.
- `ghost var x = e;` is a ghost that changes by `ghost x = e2;` (the
  `ghost` is required: plain `x = e2` is an error). Branches join it,
  loops keep only what their invariant says about it: `ghost var steps
  = 0; for i in 0..n invariant steps == i { ...; ghost steps = steps +
  1; }`. Contents change as a whole: `ghost s = s[i := v];`.
- `a[i..j]` in erased code is the slice `a[i]`, ..., `a[j - 1]` as
  contents from index 0 (element `k` is `a[i + k]`), proved `0 <= i <=
  j <= len(a)` where it is written. A spec fn/lemma/axiom parameter
  `s: seq(int)` takes it with its length (`len(s)`, `s[i..j]`):
  `sorted(a[lo..hi])`, `perm_seq(a[lo..hi], old(a)[lo..hi])` and
  `mset_swap_seq(a[lo..hi], i - lo, j - lo)` (std/mset); for
  `arr(int)` parameters pass the length: `perm(a[lo..hi],
  old(a)[lo..hi], hi - lo)`. Simple-enum arrays slice
  too. A failing goal about `mset`/`perm` of a slice gets a
  counterexample with short slices and a note that `mset` of a slice is
  known only through lemma calls (check them).
- Nonlinear arithmetic can make Z3 give up: split it with `assert`s or
  prove a lemma (`lemma mul_mono(a: nat, b: nat, c: nat) requires a <= b
  ensures a * c <= b * c decreases c { if c > 0 { mul_mono(a, b, c - 1) } }`).
- Mutual recursion: either every function in the cycle has `decreases`
  or none, all with tuples of the same length; offset measures
  (`2 * s`, `2 * s + 1`) or use a tuple (`decreases m, n`, compared
  lexicographically) to order calls.

### Proof hints

When a quantified proof is slow, flaky or times out, give the solver
less to search:

```tygin
// Triggers, opaque spec fns with reveal, and assert ... by.

// opaque: an unknown fact except after 'reveal sorted;'. The trigger
// {a[i], a[j]} says which terms instantiate the forall.
opaque spec fn sorted(a: arr(int), n: int) -> bool =
  forall i, j {a[i], a[j]} :: 0 <= i && i <= j && j < n ==> a[i] <= a[j]

lemma sorted_le(a: arr(int), n: int, i: int, j: int)
  requires sorted(a, n) && 0 <= i && i <= j && j < n
  ensures a[i] <= a[j]
{
  reveal sorted;  // the definition, from here to the end of the lemma
}

fn is_sorted(a: &arr(int, n)) -> bool ensures result ==> sorted(a, n) {
  reveal sorted;
  var ok = true;
  for i in 1..n invariant ok ==> sorted(a, i) {
    if a[i - 1] > a[i] {
      ok = false;
    }
  }
  ok
}

fn main() {
  let a = arr_new(4, 7);
  if is_sorted(a) {
    // The lemma's facts prove the assertion, then are dropped.
    assert a[0] <= a[3] by {
      sorted_le(a, 4, 0, 3);
    }
  }
  println(a[0]);
  free(a);
}
```

- `assert e by { ... }`: the block holds lemma/axiom calls, asserts,
  ghost lets and `reveal`s only; afterwards only `e` is known.
- Quantified variables are ints; also `x: bool`, `x: float`, `x: f32`,
  `x: real`, `v: some_extern_struct`, `x: T` in a generic (not `u8`, `nat`
  or an enum: write the range as a condition). Over floats, `x` is any real
  number: facts special to doubles need a lemma with a float parameter.
- A trigger `{...}` goes between the bound variables and `::`; its terms
  are array reads or calls of uninterpreted/opaque spec fns (`+ - *`
  inside are fine), and together they name every bound variable. A spec
  fn with a body cannot be a trigger (make it `opaque`), nor can a slice:
  pass whole sequences, `{text_at(t, p, k)}`, not `t[0..n]`.
- `reveal f;` holds to the end of the path, or of the `by` block it is
  in; only an `opaque spec fn` can be revealed.
- `tygin check -stability 5 prog.tgn` re-proves everything under 5
  solver seeds and lists brittle and slow obligations (and the errors of
  a plain check).

## Tasks and channels

```tygin
overflow off
// Tasks and uncounted channels: producers stop, the consumer drains
// until every sender is closed, and select waits on several things.

fn producer(from: int, count: nat, out: sender[int]) {
  for i in 0..count {
    send(out, from + i);
  }
  close(out);  // every endpoint is closed exactly once
}

// Borrowing an endpoint (&receiver) is fine in a normal call.
fn drain(rx: &receiver[int]) -> int {
  var s = 0;
  var going = true;
  while going {
    select {
      x = recv(rx) => {
        s = s + x;
      }
      closed(rx) => {
        going = false;  // no sender left and nothing buffered
      }
    }
  }
  s
}

// Arrays move through channels: the type leaves the length out.
fn squares(n: nat, out: sender[arr(int)]) {
  let a = arr_new(n, 0);
  for i in 0..n {
    a[i] = i * i;
  }
  send(out, a);
  close(out);
}

fn main() {
  let (tx, rx) = channel[T = int](4);  // capacity >= 1
  spawn producer(1, 10, clone(tx));
  spawn producer(100, 3, tx);  // the last sender is moved, not cloned
  println(drain(rx));          // 55 + 303
  close(rx);

  let (atx, arx) = channel[T = arr(int)](1);
  spawn squares(5, atx);
  let got = recv(arx);  // owned, some length: check before indexing
  if len(got) > 4 {
    println(got[4]);  // 16
  }
  free(got);
  let late = select {
    b = recv(arx) => {  // an array message must be named and used up
      let k = len(b);
      free(b);
      k
    }
    closed(arx) => -1,  // the sender closed: no more arrays
    after(1000) => -2,  // timeout in ms
  };
  println(late);
  close(arx);
}
```

- `spawn f(args);`: `f` returns unit and takes no `&` parameters; its
  arguments are moved into the task. The program ends when every task
  is done.
- Join handles: `let t = spawn f(args);` (any result type a channel can
  carry, or unit) is a linear `task[T]`; `join(t)` waits and gives the
  result (arrays and records move back), with what `f`'s `ensures` says
  for the spawned arguments while `t` is the handle `spawn` made in this
  function; through a `task[int]` parameter/result, a `var` after a loop
  or a join of branches only the type. Join every handle exactly once
  (`task 't' (task[int]) is never joined`); a handle cannot be borrowed,
  stored in a record/array/channel, captured or used in `select`.

```tygin
fn sum_to(n: int) -> (r: int)
  requires 0 <= n && n <= 1000
  ensures 2 * r == n * (n + 1)
{
  var s = 0;
  for i in 0..n invariant 2 * s == i * (i + 1) {
    s = s + i + 1;
  }
  s
}

fn main() {
  let t = spawn sum_to(100);
  let u = spawn sum_to(10);
  let a = join(t);
  let b = join(u);
  assert a == 5050 && b == 55;  // from sum_to's ensures
  println(a + b);
}
```

- `yield_now()`: lets the other tasks queued on this worker run first;
  tasks are never preempted, so call it every so many iterations of a
  long CPU loop.
- Cancellation is cooperative: the worker gets a `done:
  receiver[bool]` and checks `select { closed(done) => true, after(0)
  => false }` between steps (a helper `fn stopped(done:
  &receiver[bool]) -> bool`); the canceller `close`s the sender, then
  `join`s the worker. A worker in a plain `recv`/`send`/`join` does not
  see it: wait in a `select` with a `closed(done)` arm.
- Uncounted channels: a plain `recv` with no sender left and nothing
  buffered stops the program (status 3); use a `closed(rx)` arm or a
  counted channel. A `send` to a closed receiver drops the message.
- `select` arms: `x = recv(rx) => e`, `send(tx, v) => e`,
  `closed(rx) => e`, `closed(tx) => e`, `after(ms) => e`. It is an
  expression; all arms have one type and use up the same linear values.
- Counted channels: `channel[T = int, n = k](cap)`; parameters
  `out: sender[int](k)`; `send`/`recv` prove the count `> 0` and
  decrement it; `close(tx)` proves it is `0`; loop invariants must state
  `len(tx) == ...`. Counted endpoints cannot be borrowed or kept in a
  `var`. See patterns.md for a complete example.

## Texts and files

```tygin
// Texts (owned byte strings) and files (linear handles).

// The bytes of t, upper-cased; byte reads are proved in bounds.
fn upper(t: &text(n)) -> text(n) {
  var r = text_of("");
  for i in 0..n invariant len(r) == i {
    let b = byte_at(t, i);  // 0..255, known to the checker
    r = append_byte(r, if 97 <= b && b <= 122 { b - 32 } else { b });
  }
  r
}

fn main() {
  let base = text_of("/tmp/tygin_skill_");
  let id = int_to_text(process_id());
  let path = concat(base, id);  // borrows both
  match open_write(path) {
    OpenFailed(code) => println(code),  // a failed open must be handled
    Opened(f) => {
      write_text(f, "first line\nsecond\n");
      close_file(f);  // a file must be closed exactly once
    }
  }
  match open_read(path) {
    OpenFailed(code) => println(code),
    Opened(f) => {
      var going = true;
      while going {
        match read_line_from(f) {
          Eof => {
            going = false;
          }
          Line(t) => {
            let u = upper(t);
            println(u);
            free(u);
            free(t);
          }
        }
      }
      close_file(f);
    }
  }
  remove_file(path);
  let mid = slice(path, 5, 10);  // needs 0 <= 5 <= 10 <= len(path)
  println(mid);                  // tygin
  if !text_eq(mid, base) {       // or mid != base; mid < base orders by bytes
    println("different");
  }
  free(mid);
  free(path);
  free(id);
  free(base);
}
```

- `text(n)` is linear like an array; `&text(n)` borrows. Texts are
  immutable (`t[i] = v` is an error); build them with `append_byte` /
  `append_text`, which use up their first argument.
- `str` literals are not texts: `text_of("...")` makes one. Paths and
  `write_text`/`print` accept either.
- Arguments to borrowing parameters must be names, not temporaries
  (`concat(text_of("a"), t)` is an error).
- File writes are buffered: `flush(f)` writes them out early, and
  `close_file(f)` always does.

### Sockets and directories

```tygin
// A TCP echo: the server task owns the conn and closes it.
fn serve(c: conn) {
  match read_text(c, 64) {
    Closed => {}
    Data(t) => {
      assert len(t) <= 64;  // 1 <= len(t) <= max is known
      write_text(c, t);
      free(t);
    }
  }
  close_conn(c);
}

fn main() {
  match listen_tcp("127.0.0.1", 0) {  // port 0: the system picks one
    ListenFailed(code) => println(code),
    Listening(l) => {
      let port = local_port(l);  // 0..65535
      if port >= 1 {
        match connect_tcp("127.0.0.1", port) {  // port proved in 1..65535
          ConnectFailed(code) => println(code),
          Connected(c) => {
            match accept(l) {
              AcceptFailed(code) => println(code),
              Accepted(s) => {
                spawn serve(s);  // conns move into tasks; never over channels
              }
            }
            write_text(c, "hi\n");
            match read_line_from(c) {  // lines work on conns as on files
              Eof => println("closed"),
              Line(t) => {
                println(t);  // hi
                free(t);
              }
            }
            close_conn(c);
          }
        }
      }
      close_listener(l);
    }
  }
  match file_info("/") {  // InfoFailed(code) | Info(size, kind, mtime_s); kind: RegularFile | Directory | OtherFile
    InfoFailed(code) => println(code),
    Info(size, kind, mtime) => println(size),
  }
  println(file_exists("/tmp"));
  match list_dir("/") {  // sorted names, a linear list entries(n)
    ListFailed(code) => println(code),
    Listed(names) => free(names),  // frees every name too
  }
}
```

- `conn`/`listener` must be closed on every path (`conn 'c' is never
  closed`); `close_file` does not take them, and `flush` is for files
  (conn writes are not buffered).
- Timeouts: `match read_text_within(c, 64, 500) { TimedOut => .., TimedClosed => .., TimedData(t) => { ..; free(t); } }`
  (`ms >= 0` proved); `wait_readable(h, ms)` is a `bool` for a `conn`,
  `listener` or `udp`. In tasks the wait parks on the poller and a timer.
  `write_text_within(c, x, ms)` is `false` when the peer does not read in
  time (the conn then takes no more); `connect_tcp_within(host, port, ms)`.
- UDP: `match bind_udp("127.0.0.1", 0) { BindFailed(c) => .., Bound(u) => { send_to(u, "127.0.0.1", port, "hi"); if wait_readable(u, 1000) { match recv_from(u, 64) { RecvFailed(c) => .., Datagram(t, host, port) => { free(t); free(host); } } } close_udp(u); } }`;
  `send_to` needs `1 <= port <= 65535`; `Datagram` has `0 <= len(t) <= max`.
- TLS (system OpenSSL; linked automatically): a TLS conn is a `conn`, so
  every conn built-in works on it. `match connect_tls("example.com", 443)
  { ConnectFailed(code) => .., TlsFailed(why) => { println(why); free(why); }
  Connected(c) => { ..; close_conn(c); } }` verifies the certificate
  (system trust store) and host name; `connect_tls_ca(host, port,
  "ca.pem")` trusts that CA file instead. Server: `match listen_tls(host,
  port, "cert.pem", "key.pem") { ListenFailed(code) => .., CertFailed(why)
  => { free(why); } Listening(l) => .. }`; each `accept`ed conn
  handshakes at its first read or write, so a program that is both ends
  accepts in another task (`spawn accept_one(l);` before
  `connect_tls_ca`). `TlsFailed`/`CertFailed` exist only for the TLS
  built-ins: `connect_tcp`/`listen_tcp` matches need no arm for them.
- TLS options: `connect_tls_with(host, port, ca, cert, key, alpn, ms)`
  (`ca` `""` = system store; `cert`/`key` a client certificate, `""`
  for none; `alpn` like `"h2,http/1.1"`, `""` for none; `ms >= 0` bounds
  connect + handshake, then `ConnectFailed(110)`, 60 on macOS; 0 = no limit) and
  `listen_tls_with(host, port, cert, key, client_ca, require, alpn)`
  (`client_ca` `""` = no client certificates; `require` a bool; `alpn`
  server's preference order). After the handshake: `match tls_alpn(c) {
  NoProtocol => .., Protocol(name) => { ..; free(name); } }` and
  `tls_peer_verified(c)` (bool). A client the server refuses sees
  `Connected(c)` and then `Eof` (TLS 1.3).
- Unix domain sockets: `connect_unix(path)` / `listen_unix(path)` give
  the same `connected`/`listened` enums and `conn`/`listener`;
  `listen_unix` replaces a stale socket file, `close_listener` leaves
  the file (`remove_file(path)`). Options: `set_nodelay(c, on)`,
  `set_keepalive(c, on)` return `bool`; `listen_tcp` already sets
  `SO_REUSEADDR`.
- Walk `entries(n)` with `match` (`NoEntry`, `Entry(name, rest)`) and
  `decreases n`, freeing each `name`.
- `make_dir(path)`, `remove_dir(path)` return `bool`.
- Update a file under a lock (reads and writes may alternate; each
  happens where the last ended):

```tygin
fn bump(path: &text) -> bool {
  match open_update(path) {
    OpenFailed(code) => false,
    Opened(f) => {
      var ok = lock_file(f, true);  // waits; try_lock_file does not
      let b = arr_new[T = u8](1, 0);
      match read_bytes(f, b, 0, 1) {
        ReadSome(k) => {
          if b[0] < 255 {
            b[0] = b[0] + 1;
          }
        }
        ReadEnd => {}
        ReadFailed(code) => {
          ok = false;
        }
      }
      ok = seek_file(f, 0) && write_bytes(f, b) && ok;
      free(b);
      ok = unlock_file(f) && ok;  // writes the buffer out, then unlocks
      close_file(f) && ok
    }
  }
}

fn main() {
  let p = f"/tmp/tygin_skill_lock_{process_id()}";
  println(bump(p) && bump(p));  // true: open_update creates the file
  match file_perms(p) {
    PermsFailed(code) => println(code),
    Perms(mode, uid, gid) => println(chmod(p, mode & 0o7777)),
  }
  remove_file(p);
  free(p);
}
```

### Processes and signals

```tygin
// Runs a command, reads its stdout through a pipe, waits for it.
fn main() {
  let argv = arr_new(3, "sh");  // &arr(str, n) or &arr(text, n), n >= 1 proved
  argv[1] = "-c";
  argv[2] = "echo hi; exit 2";
  match spawn_process(argv, Discard, Piped, Inherit) {  // Inherit | Discard | Piped
    SpawnFailed(code) => println(code),                 // the errno: 2 = no such program
    Spawned(p, i, o, e) => {
      free(i);  // NoPipe: stdin was not piped
      free(e);
      match o {
        PipeEnd(f) => {              // the only arm: stdout was Piped
          match read_line_from(f) {  // a pipe end is a plain file
            Eof => {}
            Line(t) => {
              println(t);  // hi
              free(t);
            }
          }
          close_file(f);
        }
      }
      println(wait_process(p));  // 2; uses p up (-s if signal s killed it)
    }
  }
  free(argv);
}
```

- A `process` must be waited for on every path (`process 'p' is never
  waited for`); `kill_process(p, SigTerm)` borrows it. Pipe ends are
  `file`s: closed with `close_file`, writes unbuffered (close the
  child's stdin to end its input), a write to a gone reader is `false`.
- `spawn_process_with(argv, env, dir, stdin, stdout, stderr)`: `env` an
  array of `"NAME=value"` (empty: inherit), `dir` a str/text (`""`:
  inherit).
- A child that both reads a lot and writes a lot: give its stdin pipe
  end to a task (`spawn feed(w);`) and read stdout in this one.
- Signals: `let sigs = watch_signals(SigTerm, SigInt);` is a
  `receiver[signal]` (not `SigKill`); use it in `select` (`s = recv(sigs)
  => { going = false; }`) and `close(sigs)` at the end. Signals are
  `SigHup`, `SigInt`, `SigQuit`, `SigKill`, `SigTerm`, `SigUsr1`,
  `SigUsr2`; a child can signal this program with `sh -c "kill -TERM
  $PPID"`.

## Floats

```tygin
// float is a C double. The checker knows IEEE: NaN compares false,
// arithmetic is rounded (by a small error, never assumed zero).

fn clamp(x: float, lo: float, hi: float) -> (r: float)
  requires lo <= hi && !is_nan(x)  // a NaN x would come back unclamped
  ensures lo <= r && r <= hi
{
  if x < lo {
    lo
  } else if x > hi {
    hi
  } else {
    x
  }
}

// to_int of a bounded float is a proved index.
fn slot(x: float) -> (k: int)
  requires 0.0 <= x && x < 4.0
  ensures 0 <= k && k < 4
= to_int(x)

fn variance(a: &arr(float, n)) -> float requires n > 0 {
  var s = 0.0;
  for i in 0..n invariant true {
    s = s + a[i];
  }
  let m = s / to_float(n);  // no implicit int -> float
  var v = 0.0;
  for i in 0..n invariant true {
    let d = a[i] - m;
    v = v + d * d;
  }
  v / to_float(n)
}

// Ints around floats are still proved: best stays in bounds.
fn argmax(a: &arr(float, n)) -> (r: int)
  requires n > 0
  ensures 0 <= r && r < n
{
  var best = 0;
  for i in 1..n invariant 0 <= best && best < n {
    if a[i] > a[best] {
      best = i;
    }
  }
  best
}

fn main() {
  let xs = arr_new(4, 1.5);
  xs[3] = 3.5;
  println(variance(xs));  // 0.75
  println(argmax(xs));    // 3
  free(xs);
  println(sqrt(2.0));            // 1.4142135623730951
  println(to_int(floor(-2.5)));  // -3
  println(1.0 / 0.0);            // inf (no proof obligation)
  let counts = arr_new(4, 0);
  counts[slot(clamp(7.5, 0.0, 3.5))] = 1;
  println(counts[3]);  // 1
  free(counts);
}
```

- Floats may appear in `requires`, `ensures`, invariants and `assert`,
  with float literals (`x >= 0.0`; `x >= 0` mixes int and float). The
  checker knows: comparisons are IEEE (NaN: all false but `!=`;
  `-inf`/`inf` at the ends); `+ - * /` round with a small error, are
  monotone and exact on integers up to 2^53; `x / 0.0` written with
  the literal has the sign of `x` (`1.0 / 0.0` is +inf), but `1.0 / z`
  with `z == 0.0` is an infinity of unknown sign; `inf - inf`,
  `0.0 * inf`, `inf / inf` are NaN; `sqrt` of a negative is NaN, else `>= 0.0`; `floor`, `ceil`, `round`, `fabs`,
  `to_int` are exact; `pow`, `exp`, `log`, `tan` give no facts, `sin`,
  `cos`, `atan2` only their ranges (`let s = sin(x); assert fabs(s) <=
  1.0;` with `x` finite); for finite `a`, `b`, `a - b == 0.0` only when
  `a == b` (so `lo < hi` gives `hi - lo > 0.0`);
  `random_float()` is in `[0.0, 1.0)`. Float arrays are
  known like int arrays (`a[i] = v`, `old(a)[k]`, `a: arr(float)` in spec
  fns, record invariants). State moved values as `same_value(r[k],
  a[k])`: `==` is false for NaN, and the failure says so. A fact `forall k
  :: r[k] == a[k] + b[k]` gives no rounding facts at an index until you
  `assert r[3] == a[3] + b[3];`. A float is never an array length,
  index or measure (`'x' is a float: a float cannot be an index, a
  length or a measure`).
- Float (and f32) **fields and payloads carry their values**: `r.x` is
  what construction or the last `r.x = v` stored, the same at every
  read; contracts and invariants name it (`ensures r.x == a.x + b.x`,
  `old(p.x)`, `b.pos.x`, `type particle requires mass > 0.0 { mass:
  float }`, a payload `s == Circle ==> s.r >= 0.0`, `o.value` of an
  `option[float]`). Writes go through locals and `&` parameters; a
  function that writes a `&` record tells callers about its float fields
  only by `ensures` (`p.m == old(p.m)` for kept ones, which needs
  `!is_nan`), and a loop forgets the fields it writes except what the
  invariant says. NaN is not equal to itself: `ensures r.x == x` needs
  `requires !is_nan(x)` or `|| is_nan(x)`.
- Plain **int, nat, fixed-width, u64, i128 and bool fields** (no index
  in their type: `id: int`, `qty: u8`) carry their values the same way,
  without the NaN caveats: `o.id = 7; assert o.id == 7`, `ensures o.id
  == old(o.id) + 1`, `d.cur.tries`. So does an **enum in a field**: its
  variant and scalar/float payloads (`requires j.st == Failed &&
  j.st.code > 0`; after `j.st = Running(40)`, `match j.st { Running(p)
  => .. }` needs no other arm). A `&` callee states what it writes in
  `ensures` (the fields it never writes are kept); elements of arrays of
  records are read fresh. See `examples/plain_fields.tgn`.
- **`==` and `<` on whole records and enums** are known through these
  parts: `a == b` is `a.x == b.x && a.y == b.y` (floats IEEE, so a NaN
  field makes `a == a` false; arrays and texts by length and a `forall`
  over tracked contents; an enum by variant, then that variant's
  payloads), `a < b` compares field by field like the run time (`a.x <
  b.x || a.x == b.x && a.y < b.y`). Contracts compare named values:
  `ensures result == p`, `requires old(r) != r`, `same_value(r, old(r))`
  (NaN equal to itself). Indices no field carries are not compared. A
  part with no static value (an array of records, a text field's bytes,
  the tail of a list, an indexed enum like `reply(ok)`) makes the
  comparison an error in a contract or `assert` ("'r == a' has no
  static value: 'r.orders' is an array of order, whose contents are not
  tracked"); in code it only leaves the result partly unknown. See
  `examples/structural_eq.tgn`.

```tygin
type vec2 {
  x: float,
  y: float,
}

impl vec2 {
  fn v2(x: float, y: float) -> (r: vec2)
    requires is_finite(x) && is_finite(y)
    ensures r.x == x && r.y == y
  = vec2 { x: x, y: y }

  fn add(a: &vec2, b: &vec2) -> (r: vec2)
    requires is_finite(a.x) && is_finite(a.y) && is_finite(b.x) && is_finite(b.y)
    ensures r.x == a.x + b.x && r.y == a.y + b.y
  = vec2 { x: a.x + b.x, y: a.y + b.y }
}

fn len2(v: &vec2) -> (r: float)
  ensures r >= 0.0 || is_nan(r)
= v.x * v.x + v.y * v.y

fn main() {
  let a = v2(3.0, 4.0);
  let b = v2(0.5, 0.0);
  var c = add(a, b);
  assert c.x == 3.5 && c.y == 4.0;
  c.y = 0.0;
  assert c.y == 0.0;
  println(len2(c));  // 12.25
  free(a);
  free(b);
  free(c);
}
```

- A counterexample prints floats like `print` (`nan`, `inf`, `1.5`); a
  `~` marks a real the checker picked that is not a double (the goal may
  still hold: rounding is known only by bounds).
- `x % y` on floats (and f32s) is C's `fmod`: sign of `x`, NaN for an
  infinite `x` or a zero `y` (nothing to prove, like `/`); known:
  `fabs(x % y) < fabs(y)`, `<= fabs(x)`, `x >= 0.0 ==> x % y >= 0.0`,
  the NaN cases; the same in contracts (`same_value(r, x % y)`).
  Infinity and NaN are built-ins, not literals: `inf()`, `-inf()`,
  `nan()` (`inf_f32()`, `nan_f32()`), exact in code and contracts
  (`ensures n == 0 ==> r == inf()`; `nan() == nan()` is false,
  `same_value(nan(), nan())` true); not usable in a `const`.
- Floats go in `var`s, fields, payloads, `arr(float, n)`, `option[float]`
  and `sender[float]`. `println` prints the shortest round-trip decimal
  (`0.30000000000000004`, `100.0`, `1e-05`).

### f32

```tygin
// f32 is a C float (IEEE single). Literals need the suffix f32; f32 and
// float never mix: to_f32(x) rounds a float or int, to_float(x) widens
// an f32 exactly.
fn mean32(a: &arr(f32, n)) -> f32 requires n > 0 && n <= 1000000 {
  var s = 0.0f32;
  for i in 0..n {
    s = s + a[i];
  }
  s / to_f32(n)
}

fn unit_clamp(x: f32) -> (r: f32)
  requires !is_nan(x)
  ensures 0.0f32 <= r && r <= 1.0f32
{
  if x < 0.0f32 {
    0.0f32
  } else if x > 1.0f32 {
    1.0f32
  } else {
    x
  }
}

fn main() {
  let xs = arr_new(3, 0.1f32);
  println(mean32(xs));       // 0.1
  println(to_float(xs[0]));  // 0.10000000149011612
  free(xs);
  println(unit_clamp(sqrt(2.0f32)));  // 1.0
  println(to_f32(0.1) == 0.1f32);     // true
}
```

- `x * 2.0` with `x: f32` is an error ("write the literal as an f32:
  2.0f32"); so is `x >= 0.0` in a contract. `to_f32(i)` is exact up to
  `2^24`; f32 overflows above `3.4028235e38` (`is_finite(x * x)` fails
  for `x <= 1e20f32`). Math built-ins (`sqrt`, `floor`, `fabs`, `pow`,
  ...) take and return f32s; `pi()` is a float (`to_f32(pi())`).
  `f32_to_text(x)`, `parse_f32(t)` (`IsF32(v)` / `NotF32`); `print`,
  f-texts, `expect_eq` show the shortest decimal for the f32 (`0.1`).
  `arr(f32, n)` is a C `float *` buffer in `extern fn`s.

## Imports

```
import "lib/ints"            // the pub declarations of lib/ints.tgn, unqualified
import "lib/stock" as stock  // qualified: stock.item, stock.take(it, 3), stock.Low
pub import "lib/shapes"      // also passes lib/shapes' pub names on to importers
```

Paths are relative to the importing file, except `std/...`, the
standard library built into `tygin`. Imports come first. A top-level
declaration is private to its file unless written `pub` (`pub fn`,
`pub type`, `pub enum`, `pub trait`, `pub const`, `pub spec fn`; in
`impl T { pub fn f(..) }` per function; variants and trait methods
follow their enum or trait; trait impls, `main` and `test fn` take no
`pub`). A file sees its own names and the `pub` names of the files it
imports directly: imports are NOT transitive, so import every std
module whose names you write (`std/hash` for `Hash`, `std/vec` for
`vec_*`, even when another import uses them). A pub fn's signature may
name only pub types. Record fields are private to their record's file
and `impl` blocks unless written `pub` (`pub id: int`): other files read
and write only those, in contracts too. Private names of different files never clash; two
imports that both export a name make its use ambiguous (import one
`as`). `std/` has the collections (`vec`, `map`, `set`,
`deque`, `hashmap` with the trait `Hash` in `hash`; map and hash map
keys and set elements may be texts and records), `order` (generic
`max`, `min`, `sort`) and `mset` (multisets for permutation proofs).

A path starting with a host name is a file of a versioned package
(`import "github.com/you/geom/shapes" as geom`): it needs a `tygin.pkg`
manifest in the project (`tygin pkg init`), `tygin pkg get PATH[@vX.Y.Z]`
to fetch the git tag into the module cache and pin it in `tygin.lock`,
or a `replace PATH => ../dir` line for a local directory. Loading never
fetches: a missing package is an error telling to run `tygin pkg get`.
Diagnostics name package files `github.com/you/geom@v1.2.0/shapes.tgn`.
See docs/packages.md.

## Traits

```tygin
overflow off
// A trait: method signatures with contracts. Self is the type that
// implements it; a method takes a Self argument or makes a Self.
trait Shape {
  fn area(s: &Self) -> int ensures result >= 0
  fn sides(s: &Self) -> int
}

type rect(w, h) requires w >= 0 && h >= 0 {
  w: int(w),
  h: int(h),
}

enum Tile { Square, Triangle }

impl rect {
  fn rect_new(w: nat, h: nat) -> rect(w, h) = rect { w: w, h: h }
}

// One impl per (trait, type). Its methods may require less and must
// ensure at least what the trait says (proved). For copied types
// (int, simple enums) '&' means nothing: 'x: int' or 'x: &int'.
impl Shape for rect {
  fn area(r: &rect(w, h)) -> int ensures result == w * h = r.w * r.h
  fn sides(r: &Self) -> int = 4
}

impl Shape for Tile {
  fn area(t: &Tile) -> int ensures result > 0 =
    match t { Square => 4, Triangle => 2 }
  fn sides(t: &Tile) -> int = match t { Square => 4, Triangle => 3 }
}

// A bounded generic knows only the trait's contract. No bound but Copy
// lets a T be copied (records implement traits): borrow T or add Copy.
fn total[T: Shape](a: &T, b: &T) -> int ensures result >= 0 = area(a) + area(b)

// Generic types take bounds as well.
enum best[T: Ord] { NoBest, Best(v: T) }

fn main() {
  let r = rect_new(3, 4);
  let a = area(r);  // calls rect's impl: a == 12 is known
  assert a == 12;
  println(total(r, r));
  free(r);
  println(total(Square, Triangle));
  let b: best[int] = Best(3);
  match b {
    Best(v) => println(v),
    NoBest => println("none"),
  }
}
```

Calls resolve at compile time (no vtables). Method names are global
(like functions); with `import "f" as m` write `m.Shape`, `m.area(x)`,
and inside `impl m.Shape for T` keep the short `fn area`.

Default methods, supertraits and generic impls:

```tygin
overflow off

trait Measure {
  fn weight(x: &Self) -> int ensures result >= 0
  // A default body: used by impls that leave 'heavier' out. Proved once,
  // knowing only the trait's contracts.
  fn heavier(x: &Self, limit: int) -> bool ensures limit < 0 ==> result =
    limit < weight(x)
}

// Measure is a supertrait: every Counted type must also be a Measure,
// and T: Counted can call weight.
trait Counted: Measure {
  fn count(x: &Self) -> int ensures result >= 0
}

enum stack[T: type](n: nat) {
  Bottom where n == 0,
  Push(top: T, rest: stack[T](m)) where n == m + 1,
}

impl Measure for int {
  fn weight(x: int) -> int ensures result >= 0 = if x < 0 { 0 - x } else { x }
}

// A generic impl: every stack[T] whose T is Measure + Copy. Its type is
// a generic type applied to the impl's parameters (never a bare T), and
// two impls of a trait may not cover the same type.
impl[T: Measure + Copy] Measure for stack[T] {
  fn weight(s: &stack[T](n)) -> int ensures result >= 0 decreases n =
    match s { Bottom => 0, Push(t, r) => weight(t) + weight(r) }
}

impl[T: Measure + Copy] Counted for stack[T] {
  fn count(s: &stack[T](n)) -> int ensures result == n decreases n =
    match s { Bottom => 0, Push(_, r) => 1 + count(r) }
}

fn per_item[T: Counted](x: &T) -> int {
  let k = count(x);
  if k == 0 { 0 } else { weight(x) / k }
}

fn main() {
  let s: stack[int] = Push(-3, Push(5, Bottom));
  println(heavier(s, 7));  // true: the default body
  println(per_item(s));    // 4
  free(s);
}
```

Static methods take no `Self` and make one. A call names the type:
`zero[Self = int]()`, the expected type (`let z: int = zero();`, `var
s: T = zero();`, a result or parameter type), or `T.zero()` in a
generic (`T` a type parameter or `Self`; no local may be named `T`).
Contracts may speak about `Self` values: impls must refine them at
their type, a bounded generic's own check drops them, and each concrete
instance proves them through the impl's own contract (so an impl
restates a `requires` its body needs). Not object safe.

```tygin
trait Zero {
  fn zero() -> Self ensures result == 0
}

trait Add {
  fn add(a: Self, b: Self) -> Self
    requires 0 <= a && a <= 100 && 0 <= b && b <= 100
    ensures result == a + b
}

impl Zero for int {
  fn zero() -> int(0) = 0
}

impl Add for int {
  fn add(a: int, b: int) -> int
    requires 0 <= a && a <= 100 && 0 <= b && b <= 100
    ensures result == a + b
  = a + b
}

fn plus_zero[T: Zero + Add + Copy](x: T) -> T requires 0 <= x && x <= 100 =
  add(x, T.zero())

fn main() {
  let z: int = zero();  // Self = int from the annotation
  assert z == 0;
  println(plus_zero(7));  // the instance at int proves add's requires
  println(zero[Self = int]());
}
```

`import "std/default"`: `trait Default { fn default() -> Self }` for
int, bool, float, str, text, unit, `option[T]`, `vec[T]`, and
`arr_default[T = int](n)`.

Associated types: `type Item;` (or `type Key: Ord + Copy;`) in a trait,
`type Item = int;` in every impl (a generic impl binds its own
parameter, `type Item = T;`), and `T.Item` / `Self.Item` in types:
parameters, results, annotations, type arguments (`option[I.Item]`,
`arr_empty[T = I.Item](0)`). Bound it next to the parameter, `[I: Iter,
I.Item: Ord + Copy]`; without `Copy` its values are linear in the
generic (free what you drop). In each instance it is the impl's type
(`int`); `(T as Iter).Item` when two bounds declare `Item`. An iterator
owns its state and advances through `&Self`; loop `for k in
0..left(it)` so no `decreases` is needed.

Fixing it: `[I: Iter[Item = int]]` makes `I.Item` an `int` in the
generic's own check (arithmetic, `match`, no `Copy` bound needed) and
each call checks the impl's binding ("its 'Item' is text, not int");
`[T: type, I: Iter[Item = T]]` infers `T` from the impl. A function's
type parameters take this, and a generic impl's: `impl[A: Iter, B:
Iter[Item = A.Item]] Iter for chained[A, B]` sees `B.Item` as `A.Item`,
and `chained[X, Y]` has `Iter` only when their items agree (a generic
type's parameters take none). A trait object must fix every
associated type: `dyn Iter[Item = int]` (`dyn Iter` alone: "depends on
the packed type"); `dyn Iter(c)` takes `Item` from `c`'s impl, and a
written `dyn Iter[Item = int](c)` or an expected type must agree.

```tygin
overflow off

trait Iter {
  type Item;
  fn left(it: &Self) -> nat
  fn next(it: &Self) -> option[Self.Item]
}

type countdown {
  k: nat,
}

impl countdown {
  fn countdown_new(n: nat) -> countdown = countdown { k: n }
}

impl Iter for countdown {
  type Item = int;
  fn left(c: &countdown) -> nat = c.k
  fn next(c: &countdown) -> option[int] {
    let k = c.k;
    if k == 0 {
      None
    } else {
      c.k = k - 1;
      Some(k)
    }
  }
}

// Works for linear items too: each one is freed.
fn count[I: Iter](it: &I) -> (c: nat) {
  var c = 0;
  for k in 0..left(it) invariant 0 <= c && c <= k {
    match next(it) {
      Some(x) => {
        free(x);
        c = c + 1;
      }
      None => {
        break;
      }
    }
  }
  c
}

fn biggest[I: Iter, I.Item: Ord + Copy](it: &I, d: I.Item) -> I.Item {
  var best = d;
  for k in 0..left(it) {
    match next(it) {
      Some(x) => {
        if best < x {
          best = x;
        }
      }
      None => {
        break;
      }
    }
  }
  best
}

// Item fixed to int: '+' on items, no Add bound.
fn total[I: Iter[Item = int]](it: &I) -> int {
  var s = 0;
  for k in 0..left(it) {
    match next(it) {
      Some(x) => {
        s = s + x;
      }
      None => {
        break;
      }
    }
  }
  s
}

fn main() {
  let c = countdown_new(3);
  println(count(c));  // 3
  free(c);
  let d = countdown_new(5);
  println(biggest(d, 0));  // 5
  free(d);
  var its = arr_empty[T = dyn Iter[Item = int]](2);
  its = arr_push(its, dyn Iter(countdown_new(2)));
  its = arr_push(its, dyn Iter[Item = int](countdown_new(3)));
  println(total(its[0]) + total(its[1]));  // 3 + 6 = 9
  free(its);
}
```

Trait objects (`dyn Tr`): a value of some type with an impl, its
methods dispatched at run time. The checker knows only the trait's
contract at such a call (every impl refines it).

```tygin
overflow off

trait Shape {
  fn area(s: &Self) -> int ensures result >= 0
}

type rect(w, h) requires w >= 0 && h >= 0 {
  w: int(w),
  h: int(h),
}

impl rect {
  fn rect_new(w: nat, h: nat) -> rect(w, h) = rect { w: w, h: h }
}

impl Shape for rect {
  fn area(r: &rect(w, h)) -> int ensures result == w * h = r.w * r.h
}

impl Shape for int {
  fn area(x: int) -> int ensures result >= 0 = if x < 0 { 0 } else { x }
}

// '&dyn Shape' borrows a trait object; area(d) runs the packed type's impl.
fn twice(d: &dyn Shape) -> int ensures result >= 0 = area(d) * 2

// A mixed array: a[i] is read in place (area borrows it).
fn total(a: &arr(dyn Shape, n)) -> (r: int) ensures r >= 0 {
  var s = 0;
  for i in 0..n invariant s >= 0 {
    s = s + area(a[i]);
  }
  s
}

fn main() {
  // no value fills every slot: start empty and push
  var a = arr_empty[T = dyn Shape](2);
  // dyn Shape(x) packs (moves) x; trait objects are linear: free them
  a = arr_push(a, dyn Shape(rect_new(2, 3)));
  a = arr_push(a, dyn Shape(4));
  println(total(a));  // 10
  let d = dyn Shape(rect_new(1, 5));
  println(twice(d));  // 10
  free(d);
  free(a);
}
```

Only object-safe traits make trait objects: each method takes `Self`
once, as its first parameter (`s: &Self` borrows the object, `s: Self`
uses it up), with no other `Self` in parameters or result. A trait
object has its trait's (and supertraits') methods and nothing else: no
`==`, `print`, `match` or copying; it satisfies its trait as a bound
(`fn f[T: Shape](x: &T)` takes `&dyn Shape`) and can be a record field,
an enum payload, a type argument (`option[dyn Shape]`) or an array
element (`arr(dyn Shape, n)`, built with `arr_empty`/`arr_push`, changed
with `replace`), but not a channel message.

### Methods that share a name

Functions of different `impl T` blocks, and methods of different traits,
may have the same name. A call picks the one whose receiver fits the
first argument's type; `T.name(args)` or `Trait.name(args)` (every
argument written, the receiver too) names one. Only methods share: a
plain `fn` of the same name is an error.

```tygin
trait Weight {
  fn size(x: &Self) -> int
}

trait Length {
  fn size(x: &Self) -> int
}

impl Weight for bool {
  fn size(b: bool) -> int = if b { 1 } else { 0 }
}

impl Length for int {
  fn size(n: int) -> int = 64
}

impl Weight for int {
  fn size(n: int) -> int = 8
}

fn sizes(b: bool, n: int) -> int = size(b) + Length.size(n) + Weight.size(n)
```

## Calling C

```tygin
// labs comes from the C library; a glue file would add 'link "glue.c"'.
extern fn labs(x: int) -> (r: int)
  requires x > -9_223_372_036_854_775_807
  ensures r >= 0 && (r == x || r == -x)

fn main() {
  let d = labs(-7);           // requires proved here; ensures assumed
  let a = arr_new(d + 1, 0);  // d >= 0 from the ensures
  println(a[d]);
  free(a);
}
```

- C sees `int` as `int64_t`, `bool` as `bool`, `float` as `double`, `f32` as `float`,
  `str` as `const char *`, `&text(n)` / `&arr(int|bool|float, n)` as a
  `const` pointer plus an `int64_t` length (owned ones as a pointer C
  must `free`), an extern type as `void *`, `f32` as `float`, an extern
  struct as the struct. Results: int, nat, a fixed width, u64, i128, bool,
  float, f32, str, unit, an extern type or an extern struct. libm: `link "m"` and
  `extern fn c_gamma(x: float) -> float = "tgamma"`; a built-in name (`pow`, `sqrt`) needs
  another Tygin name: `extern fn c_pow(x: float, y: float) -> float = "pow"`.
- The `ensures` is trusted, like an axiom: state only what the C code
  guarantees. Extern fns need no `decreases`, cannot be generic, cannot
  be in `impl`, and cannot be called from asserts, lemmas or specs.
- C changes a borrowed array only if a `writes` clause names it; leaving
  it out is unsound. The pointer then has no `const`. Out-parameters are
  one-element arrays; C also gets the length (1), so a bare `int *` needs
  glue:

```
extern fn image_size(w: &arr(i32, 1), h: &arr(i32, 1)) writes w, h
  ensures w[0] > 0 && h[0] > 0 = "tg_image_size"   // (int32_t *, int64_t, int32_t *, int64_t)
extern fn image_read(px: &arr(u8, n), w: int, h: int)
  requires w > 0 && h > 0 && n == w * h * 4 writes px = "tg_image_read"
```

  Do not promise file contents in the `ensures`: test them in Tygin.
- `extern fn noise(x: float) -> float parallel = "tg_noise"`: trusted to be
  thread-safe, to depend on its arguments alone and never to wait; only
  such extern fns may be called in a `parallel for`.
- Extern handles are linear like files:

```
extern type counter drop "tg_counter_free"
extern fn counter_new(start: int) -> counter = "tg_counter_new"
extern fn counter_add(c: &counter, k: int) = "tg_counter_add"   // &: borrowed
extern fn counter_finish(c: counter) -> int = "tg_counter_finish"   // by value: C takes it over
type tally { name: str, hits: counter }   // records and payloads may hold handles; free(t) drops them
```

  Handles cannot be `var`s, messages or type arguments; arrays hold them
  through a slot enum.

- C structs by value: `extern struct vec2 { x: f32, y: f32 }` lists the
  members in C's order (int, nat, u8..i32, u64, i128, bool, float, `f32` = C
  float, str, other extern structs). Values are copyable, built and
  read anywhere (`vec2 { x: 1.0f32, y: 2.0f32 }`, `v.x`, `let vec2 { x, y } =
  v;`), held in arrays and `var`s; extern fns take them by value, as
  `&s` (const pointer) or `&arr(s, n)`, and return them. Int, bool and
  float/f32 fields carry their values, so contracts name fields
  (`s.a.x` in a nested struct too), and a Tygin fn may write them
  through `&s`. Elements of `arr(s, n)` too:
  `ensures forall k :: 0 <= k && k < n ==> p[k].x <= wall`, `old(p)[k].x`,
  `same_value(p[k], old(p)[k])` (whole elements; no `==` or `<` between
  whole elements in contracts, but between named structs yes: `ensures
  r == a`); `p[i].x = v` and `f(p[i])` change only element `i`. Not for
  structs with a `str`:

```
extern struct div_t { quot: i32, rem: i32 }
extern fn c_div(n: i32, d: i32) -> (q: div_t)
  requires d > 0 && n >= 0
  ensures q.quot * d + q.rem == n
  = "div"
fn area(s: size) -> int requires s.w >= 0 && s.w <= 1000 = s.w * s.w
```

- Generic extern structs: `extern struct point[T: type] { x: T, y: T }`,
  `extern struct id[T: type] { n: u32 }` (a typed handle; `T` may be the
  type that holds it). `T` comes from the fields or the expected type,
  else write `id[T = node] { n: 1 }`; bounded functions need `Copy`
  (`[T: Copy]`), ones that compute take `[T: type]`; contracts say
  `same_value(r.x, v.y)`. Extern fns take instances (`point[f32]`).
- Operators on extern structs: top-level lines in the file that declares
  the struct make `a + b` a call of the named function (its `requires`
  proved, its `ensures` known). `+ - * / %`, and unary `-` from a
  function of one parameter; by-value parameters, at least one extern
  struct; one function per operator and operand types (or a generic one
  for all `point[T]`); no conversions
  (`v * 2.0`, not `v * 2`). Code only: contracts name the fields. `==`
  needs no line, and after `if a == b` the fields are known equal:

```
operator + = vec2_add
operator * = vec2_scale       // vec2 * f32
operator * = vec2_scale_left  // f32 * vec2
operator - = vec2_neg         // -v
```

- Callbacks: an extern fn parameter `f: fn(int, int) -> int` is a C
  function pointer; pass the *name of a top-level fn* (no closures, no
  `requires` on it: test the arguments in its body). Callback params and
  results: ints, bool (C int), float (double), f32 (float), extern structs; a
  borrowed handle `&h` is C's `void *` user data:

```
extern fn run_events(s: &score, on_key: fn(&score, i32, bool)) = "tg_run_events"
fn on_key(s: &score, key: i32, down: bool) { if down { score_add(s, key); } }
// main: run_events(s, on_key);
```

  Trusted: C calls it with the declared types, during the extern call on
  the same thread (a callback from C's own thread must not wait:
  channels, spawn, I/O under tasks).

## Gradual verification

```tygin
overflow off

enum Shape { Dot, Square, Circle }

// Unproved a[i] and '/ n' are tested at run time; proved ones are not.
checked fn mean_first(a: &arr(int, n), k: int) -> int {
  var s = 0;
  var i = 0;
  while i < k {  // no invariant needed
    s = s + a[i];
    i = i + 1;
  }
  s / n
}

// A missing arm stops the program if it is ever reached.
checked fn corners(s: Shape) -> int = match s {
  Dot => 0,
  Square => 4,
}

// The ensures is not proved (only it); callers trust it.
trusted fn isqrt(x: nat) -> (r: int) ensures r >= 0 && r * r <= x {
  var r = 0;
  while (r + 1) * (r + 1) <= x {
    r = r + 1;
  }
  r
}

trusted fn at(a: &arr(int, n), i: int) -> int {
  assume 0 <= i && i < n;  // only in trusted fns; removes the check
  a[i]
}

fn main() {
  let a = arr_new(4, 3);
  println(mean_first(a, 4));
  println(corners(Square));
  println(isqrt(20));
  println(at(a, 3));
  match try_get(a, 9) {
    Just(v) => println(v),
    Nothing => println("out of range"),
  }
  if !try_set(a, 9, 1) {
    println("not written");
  }
  match try_div(7, 0) {
    Just(q) => println(q),
    Nothing => println("no quotient"),
  }
  free(a);
}
```

- A failed runtime check prints `tygin: runtime check failed at
  file:line:col: index 4 is out of bounds for length 4` (or `division by
  zero`, `no arm of this 'match' covers 'Circle'`, `this '+' overflows
  int64`, `precondition of 'f' does not hold: i < n (i = 5, n = 3)`, `to_u8(...):
  300 does not fit in u8`, `value 256 does not fit in u8`, `the array
  length is negative`, ...) and exits with status 4.
- In a `checked fn` these become runtime checks where unproved: indices,
  divisors, `match` coverage, overflow of `+ - * << / %` and unary `-`
  (int, u64, i128; only where overflow is an error, not under `overflow
  warn`/`off`), shift amounts, `slice`/`byte_at`/`arg`/`append_byte`
  bounds, `arr_new` lengths, `to_u8`/`to_u64`/`to_int` conversions that
  must fit, values stored in `u8`/`i32`/... elements, fields and vars, and each `&&`-part of a callee's `requires`
  (and a `u8`/`nat` parameter's range) that is a plain condition over
  the arguments: ints, bools, u64/i128, `len`, int/bool fields, simple
  enum variants, `+ - *`, comparisons, `&& || ! ==>`, `if`.
- Still proved in a `checked fn`: its `ensures`, written invariants,
  `assert`s (and any index inside them), `requires` parts over array
  contents, quantifiers, spec fns or division ("this part cannot become
  a runtime check: ..."), conversions (`to_u8`, `to_u64`, `to_int`),
  counted channels, termination, linearity; preconditions of calls
  through function values, trait objects and `spawn`.
- A line `checked` alone at the top of a file (with the imports) makes
  every plain `fn` of that file checked (`trusted fn` stays trusted;
  lemmas, spec fns, extern and convert fns unaffected); per file, like
  `overflow`. Prototype that way, then add `requires`/invariants until
  `tygin audit FILE` lists no `runtime` entries, then delete the line.
- `checked`/`trusted` go before `fn` only (also in `impl`), not on
  lemmas, axioms, spec fns or extern fns, and not both.
- `try_set` needs an array variable or a `&` param (not a field);
  `try_get`/`try_set` reject arrays of linear enums.
- `maybe`, `Nothing` and `Just` are reserved in programs that use these
  built-ins.
