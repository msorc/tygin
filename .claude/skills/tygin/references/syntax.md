# Tygin syntax

The quick reference has every form in tables; the basics follow as a complete
program. Each feature has a file of its own, listed in SKILL.md.

1. [Quick reference](#quick-reference): declarations, types, statements,
   expressions, built-ins
2. [Basics](#basics): functions, contracts, loops, tuples

## Quick reference

Declarations (top level, any order; lemmas may only call earlier lemmas):

| Form | Notes |
|---|---|
| `operator + = f` | `a + b` on extern structs is `f(a, b)` (see [c.md](c.md)) |
| `const MAX = 64`, `const SEED: u64 = 7`, `const G = -9.81f32` | constant: int, fixed width, `u64`, `i128`, bool, float, f32 or str, from literals, operators and other constants; usable in types (`arr(int, MAX)`) |
| `fn f(x: int, a: &arr(int, n)) -> (r: int) requires P ensures Q decreases m { body }` | `= expr` instead of `{ body }`; no `->` means unit; `result` names an unnamed result |
| `test fn name() { expect_eq(f(1), 2); expect(ok); }` | a test, run by `tygin test`; no params; `-> result[unit, E]` lets it use `?` (an `Err` fails it); not called, not emitted by `run`; `expect_eq(got, want)` for int/bool/float/str/enum/record (records and payload enums compare field by field and are borrowed) |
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
`x == V` (is `x` the variant `V`, with or without fields: `r == Ok`),
`&& || !`, `==>`, `P <==> Q` (both or none: binds loosest, conditions only, does not chain), bitwise on ints `& | ^ ~ << >> >>>` (Rust precedence:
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
| `f(a[i..j])` | lends elements `i..j-1` in place to a `&` parameter, no copy; arrays and texts |
| `let t = &v[i];` | names a borrowed place (variable, field, element, part), read-only, until the block ends |
| `slice(a, i, j)` | owned copy of `a[i..j)`, needs `0 <= i <= j <= len(a)`; arrays and texts |
| `replace(a, i, v)` | arrays of linear enums, records and texts: puts `v` at `i`, returns the old element (owned) |
| `arr_empty[T = E](cap)`, `arr_push(a, x)`, `arr_pop(a)` | growable arrays of any element type: an empty `arr(E, 0)`; `arr(E, n + 1)` with `x` at `n`; `(last, arr(E, n - 1))`, needs `n > 0`. The only way to build `arr(order, n)` / `arr(text, n)` / `arr(arr(int), n)` |
| `try_get(a, i)`, `try_set(a, i, v)`, `try_div(a, b)` | no proof needed: `maybe[T]` (`Just(value)` / `Nothing`), `bool` (written iff in bounds), `maybe[int]` (`Nothing` for `b == 0`) |
| `print(x)`, `println(x)`, `println()` | int, bool, float, str, text, enums and records whose fields can all be shown (not files, conns, functions or a bare array) |
| `to_u8(x)`, `wrap_u8(x)` (also `_u16`, `_u32`, `_i8`, `_i16`, `_i32`) | `x` as a u8, proved `0 <= x <= 255`; `x` reduced modulo 2^8 on purpose (hashes, checksums); both also in specs (`ensures r == wrap_u8(x)`) |
| `text_to_bytes(t)`, `bytes_to_text(a)`, `bytes_to_ints(a)`, `ints_to_bytes(a)` | borrow and copy, same length and contents: `text(n)` <-> `arr(u8, n)` <-> `arr(int, n)`; `ints_to_bytes` proves every element in `0..255` (loop invariant or clamp first) |
| `arr_new[T = u8](n, v)` | a compact `arr(u8, n)` (or annotate: `let a: arr(u8, n) = arr_new(n, 0);`) |
| `to_u64(x)`, `wrap_u64(x)`, `to_int(u)` | int to `u64` (proved `>= 0`); an int's two's complement bits, or around u64 arithmetic its `+ - * <<` modulo 2^64 (unchecked); `u64` to int (proved `<= 2^63 - 1`) |
| `to_float(i)`, `to_int(x)`, `sqrt(x)`, `floor(x)`, `ceil(x)`, `fabs(x)` | floats; `to_int` truncates toward zero, saturates, NaN gives 0 (exact for the checker: a bounded float gives a bounded int); all usable in contracts |
| `is_nan(x)`, `is_finite(x)` | bools (NaN; neither NaN nor infinite), at run time and in contracts |
| `pow(x, y)`, `exp`, `log`, `sin`, `cos`, `tan`, `atan2(y, x)`, `round`, `pi()`, `inf()`, `nan()` | float math; `round`, `pi()`, `inf()` (+infinity), `nan()` are exact (both usable in contracts); `sin`, `cos` of a finite `x` are in -1..1 (else NaN), `atan2` of non-NaN arguments is in -pi()..pi() (f32: `to_f32(pi())`); the others give no facts; names reserved (an `extern fn` binds C `pow` as `c_pow`) |
| `"""{"a": 1}"""`, or `"""` + line break + indented lines + `"""` alone on a line | `str` with quotes and line breaks: the whitespace before the closing quotes is removed from every line, the last line break is not in the value, escapes as in `"..."`, `\` at a line end joins lines; `f"""` has holes (one line each); `import`/`link`/`extern` names stay `"..."` |
| `f"a {x} b {y:5} {z:.2} {t:<8}"` | interpolated owned `text` (free it; escapes `\n \t \r \" \\` as in a str, no `\0`); holes: int, float, bool, str, borrowed text, enums and records as `print` shows them, not bare arrays; `{{`/`}}` braces; `:5` width, `:<5` left-aligned, `:.N` float precision; `print`/`println`/`write_text`/`send_to` take it, or any call that returns a text, as a temporary and free it, so `println(f"n = {n}")` needs no `let` (anywhere else a temporary is a leak) |
| `parse_float(t)`, `float_to_text(x)` | `IsFloat(v)` / `NotFloat` (whole text: decimal, C99 hex `0x1.8p3`, `inf`/`infinity`/`nan` any case, optional sign; overflow is `NotFloat`); owned text that reads back as the same value |
| `to_f32(x)`, `parse_f32(t)`, `f32_to_text(x)` | f32 (C float): from a float or int, rounded; `IsF32(v)` / `NotF32`; owned text. `to_float(x)` of an f32 is exact |
| `now_ms()`, `now_ns()`, `wall_time_s()` | monotonic ms / ns (`>= 0`), Unix seconds |
| `float_bits(x)`, `float_from_bits(b)`, `f32_bits(x)`, `f32_from_bits(b)` | the bits of a float as a `u64` / of an f32 as a `u32`, and back (binary files); known: the range, and that from_bits of the bits gives the float back |
| `abort(msg)`, `todo(why)`, `exit(code)` | stop the program (exit 4 with a message; `exit` with `0 <= code && code <= 255`, proved); the code after it is unreachable to the checker, and owned values alive there are no leak; each fits where any value is expected: `if ok { x } else { exit(2) }`, `fn f(..) -> arr(int, n) { todo("f") }`; with no type from the context write `let x: int = todo("x");` |
| `random_int(lo, hi)`, `random_float()`, `seed_random(s)` | needs `lo < hi`, result in `[lo, hi)`; float in `[0, 1)`; seed for repeatable runs |
| `random_bytes(n)` | owned `text(n)` of secure random bytes: tokens and keys (`hex_encode` or `base64_url_encode` them); never use `random_int` for secrets |
| `hash_seed()` | a `u64` that is the same all through a run: the only random number an `impl Hash` may use |
| `read_int()` | any int, unknown; the program stops with an error at end of input or on a non-number |
| `read_byte()` | `-1..255`, `-1` at end of input |
| `read_line()`, `read_line_from(f)` | `Eof` or `Line(t)` (owned text) |
| `text_of(s)`, `concat(a, b)`, `append_text(a, b)`, `append_byte(t, b)`, `byte_at(t, i)`, `t[i]`, `text_eq`, `text_cmp`, `int_to_text(x)`, `parse_int(t)` | texts, or a str where one is only borrowed; `parse_int` gives `IsInt(value)` or `NotInt` |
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
// Functions, contracts, var, loops, tuples.

// Expression body. 'nat' is an int proved >= 0 at every call.
fn twice(x: nat) -> int requires x <= 1_000_000 = 2 * x

// Named result, requires/ensures, recursion with a termination measure.
// 'checked': 21! does not fit in an int, so '*' is tested at run time.
checked fn fact(n: nat) -> (r: int) ensures r >= 1 decreases n {
  if n == 0 { 1 } else { n * fact(n - 1) }
}

// A parameter named x: int is also a static name usable in contracts.
fn clamp(x: int, lo: int, hi: int) -> (r: int)
  requires lo <= hi
  ensures lo <= r && r <= hi
  ensures lo <= x && x <= hi ==> r == x
= if x < lo { lo } else if x > hi { hi } else { x }

// int(e) is "an int equal to e": the result type states the value.
fn succ(x: int) -> int(x + 1) requires x < 1_000_000 = x + 1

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
fn span(r: (int(lo), int(hi))) -> int(hi - lo) requires 0 <= lo && lo <= hi {
  let (a, b) = r;
  b - a
}

// t.0, t.1 name a tuple's parts; a var may hold a tuple (reassigned whole).
checked fn fib(n: nat) -> (r: int) ensures r >= 0 {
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
checked fn diag_sum(g: &arr(arr(int), n)) -> int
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
fn triangle(n: nat) -> (r: int)
  requires n <= 1_000_000
  ensures 2 * r == n * (n + 1)
{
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
  for i in 0..n {  // 0 <= c && c <= i is inferred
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
- `x op= e;` (`+= -= *= /= %= &= |= ^= <<= >>= >>>=`) is sugar for `x = x op
  e;` on a var, `a[i]` or a field; the place may not contain a call.
- A constant's value comes from literals, operators, other constants, `pi()`,
  `to_float`/`to_f32`/`to_int`/`to_u64`/`to_i128`; its name starts with a
  capital letter and cannot be reused for a local, parameter or field, nor as a
  `match` pattern. `&arr(u8, CELLS)` may name one.
- A `var` holds ints, bools, strs, enums, arrays, texts, lists, records,
  function values, tuples and channel endpoints. A record `var` changes by `r =
  add(r, x);` (the call uses up the old one); `r.n` names its index `n` in
  invariants.

### Loops in detail

- `for i in lo..hi`: `i` cannot be assigned; a `continue` steps it too and must
  re-establish the invariant. `for x in a` / `for i, x in a` walk an array or
  text (`x` is a copy, `x == a[i]` known; the body may write `a` but not free
  or reassign it). `for x in l` walks a list (an enum like `Nil | Cons(head,
  tail)`), borrowing it. `for x in it` walks an iterator
  ([collections.md](collections.md#iterators-stditer-and-for-x-in-it)).
- `for i in lo..hi rev` runs `hi - 1` down to `lo`; the invariant is proved
  first at `i == hi - 1`, so write it as "all above `i` done". `step k` needs
  `k > 0`.
- `decreases a, b` is lexicographic: the first component that changes must
  shrink and be `>= 0`. A `while` without `decreases` is allowed but not proved
  to terminate (fine for input loops).
- After a `break` the code after the loop knows that break's facts, not the
  invariant plus `!cond`.
- Guard quantifiers with ranges (`0 <= k && k < i ==> ...`) so the solver
  instantiates them well.
