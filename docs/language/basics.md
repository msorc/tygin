# Basics

## Values and types

| Type | Values | Notes |
|---|---|---|
| `int` | 64-bit integers: `42`, `-7`, `1_000_000`, `0xff`, `0o644`, `0b1010` | Statically treated as mathematical integers; every runtime operation is proved to stay in int64 ([Overflow](overflow.md)) |
| `nat` | an `int` known to be `>= 0` | A parameter or field typed `nat` must be proved non-negative |
| `u8`, `u16`, `u32`, `i8`, `i16`, `i32` | an `int` in the type's range (`0..255` for `u8`) | Fixed-width: the range is proved where a value is stored as one and known where it is received; arrays and fields store them compactly; `to_u8(x)` checks, `wrap_u8(x)` wraps ([Integers](overflow.md#fixed-width-integers)) |
| `bool` | `true`, `false` | |
| `float` | 64-bit doubles: `1.5`, `2.0e10`, `1e-3` | IEEE values for the solver too (NaN, infinities, rounding), so contracts may compare them; never an index; no implicit mixing with `int` ([Floats](floats.md)) |
| `str` | `"text"`, with escapes `\n \t \r \" \\` (no `\0`: a `str` ends at its first zero byte, as in C); `"""..."""` for quotes and several lines ([Texts and files](text-and-files.md#strings-over-several-lines)) | An immutable literal; can be printed, stored and lent where a `&text` is read. For strings a program builds or reads, see `text(n)` ([Texts and files](text-and-files.md)) |
| `unit` | `()` | What a function returns when it has no result |

Every `int` and `bool` (not `float`) also carries a static *index* (see
[Indexed types](indexed-types.md)): `int(3)` is the type of the value 3.

## Constants

`const NAME = value` at the top level names a value known at compile
time. The name means exactly its value, everywhere: in code, in
contracts and in types.

```tygin
const WIDTH = 16
const HEIGHT = 8
const CELLS = WIDTH * HEIGHT
const SOLID: u8 = 1 << 0
const SEED: u64 = 0xcbf2_9ce4_8422_2325
const STEP = 1.0f32 / 60.0f32
const TITLE = "tiles"

fn cell(x: int, y: int) -> (i: int)
  requires 0 <= x && x < WIDTH && 0 <= y && y < HEIGHT
  ensures 0 <= i && i < CELLS
{
  y * WIDTH + x
}

fn put(tiles: &arr(u8, CELLS), x: int, y: int)
  requires 0 <= x && x < WIDTH && 0 <= y && y < HEIGHT
{
  tiles[cell(x, y)] = SOLID;
}

fn main() {
  let tiles = arr_new[T = u8](CELLS, 0);
  put(tiles, 3, 2);
  println(f"{TITLE}: {tiles[cell(3, 2)]} {STEP} {SEED}");
  free(tiles);
}
```

- **Types.** A constant is an `int`, a fixed-width int (`u8`, ...), a
  `nat`, a `u64`, an `i128`, a `bool`, a `float`, an `f32` or a `str`. Without
  `: T` it has the type of its value, and an int constant is used like a
  literal: where a `u64` or an `i128` is expected it is one. With `: u8` the range is
  checked. A value above `2^63 - 1` needs `: u64` or `: i128`.
- **Values** are made of literals, other constants (in any order, not in
  a cycle), the operators, `pi()`, `to_float`, `to_f32`, `to_int`,
  `to_u64` and `to_i128`. Ints are computed exactly, so only the constant itself has to
  fit its type; floats round as they do at run time, and an infinite or
  NaN result is an error. Function calls are not allowed.
- **Names** start with a capital letter. In a parameter type,
  `arr(int, n)` takes an array of any length while `arr(int, CELLS)`
  takes one of 128, and the capital letter tells them apart. Nothing else
  can have a constant's name: a parameter, `let`, field or `match`
  binding called `CELLS` is an error.
- **Imports.** `import "config"` brings in a file's constants with its
  other declarations, and with `import "config" as cfg` they are
  `cfg.CELLS`. A file sees the constants of the files it imports, never
  those of the files that import it.

A constant costs nothing at run time: the generated C has its value.

## Comments

`// to end of line` and `/* block */`.

## Functions

```tygin
// block body: the last expression is the result
fn add(a: int, b: int) -> int { a + b }
// expression body
fn twice(x: int) -> int = 2 * x
// no '->': returns unit
fn greet() {
  println("hi");
}
```

Every program has `fn main()` with no parameters and no result.

Functions may call each other in any order. Loop with recursion (tail
calls become loops in C at `-O2`) or with `while` ([Loops](loops.md)). See [Proofs](proofs.md) for
proving that recursion terminates.

A function's name without parentheses is a value of a function type
like `fn(int) -> int`, which can be passed, stored and called, and so is a closure `|x: int| x + k`: see
[Function values](functions.md).

## Method calls

`x.f(a, b)` is another way to write `f(x, a, b)`: the value before the
`.` becomes the first argument, passed exactly as `f`'s first parameter
says (borrowed by a `&` parameter, moved by an owned one, copied when it
is a scalar). It works for every function: your own, trait methods,
generics, library functions and built-ins, and calls chain left to
right.

```tygin
import "std/vec"

fn twice(x: int) -> int(2 * x) requires -1000000000 <= x && x <= 1000000000 =
  x + x

fn first(a: &arr(int, n)) -> int requires n > 0 = a[0]

fn main() {
  println(5.twice().twice());  // twice(twice(5)): 20
  let a = arr_new(3, 7);
  println(a.len());    // len(a): 3
  println(a.first());  // first(a): borrowed, a stays usable
  a.free();            // free(a)
  var v = vec_new(0);
  v = v.vec_push(4);  // vec_push(v, 4) uses v up and returns the new vec
  println(v.vec_len());
  free(v);
}
```

It is only syntax: proofs, error messages (`'first' takes 1
argument(s), got 2`, with a note that the value before the `.` counts)
and the C code are those of the plain call, and it works in contracts and
invariants too (`ensures result == a.all_below(n, m)`). `tygin fmt`
keeps the call as written.

Which call `x.f(args)` is depends on the names alone:

- when `x` is a type parameter of the enclosing function or impl, or
  `Self` in a trait or an impl of one, `T.f(args)` is the
  [static trait method](traits.md#static-methods) call `f[Self =
  T](args)` (`T.zero()`); no value may be named like a type parameter
  of its function, so this never means anything else;

- when some record declares a field `f` holding a
  [function value](functions.md#records-enums-and-vars), it calls that
  field;
- otherwise it is the method call `f(x, args)`, with `f` found like any
  call's name (a local function value, a function, a trait method, a
  built-in, a variant);
- when `f` is both such a field and a function, it is an error
  ("'b.on(...)' is ambiguous"), never a silent choice: write `on(b, x)`
  for the function, or `let g = b.on; g(x)` for the field.

Functions of a file imported with `as` are called the usual way,
`m.f(x)`: `x.f()` does not look inside `m`. Library functions keep
their full names (`v.vec_push(x)`, not `v.push(x)`): a call finds a
function by its name, never by the receiver's type alone.

### Methods that share a name

Functions of different `impl T { }` blocks may have the same name, and
so may methods of different [traits](traits.md). A call of such a name,
`get(x)` or `x.get()`, runs the one whose receiver fits the type of
its first argument: the function of `impl T` when the argument is a
`T`, a trait's method when the argument's type implements the trait.
`T.get(args)` (`Trait.get(args)`, `m.T.get(args)` through an `as`
import) names one directly; its arguments are written out in full, the
receiver too.

```tygin
type square requires 0 <= side && side <= 1000 {
  side: int,
}

type rect requires 0 <= w && w <= 1000 && 0 <= h && h <= 1000 {
  w: int,
  h: int,
}

impl square {
  fn square_new(s: int) -> square
    requires 0 <= s && s <= 1000
  = square { side: s }
  fn area(q: &square) -> int = q.side * q.side
}

impl rect {
  fn rect_new(w: int, h: int) -> rect
    requires 0 <= w && w <= 1000 && 0 <= h && h <= 1000
  = rect { w: w, h: h }
  fn area(r: &rect) -> int = r.w * r.h
}

fn main() {
  let q = square_new(3);
  let r = rect_new(2, 5);
  println(q.area());       // square's: 9
  println(area(r));        // rect's: 10
  println(rect.area(r));   // named by its type: 10
  free(q);
  free(r);
}
```

The type of the first argument is read without checking it: a local, a
field or element of one, a literal, a record or variant, or a call
whose declared result type is written out. Otherwise ("cannot tell
which 'area' to call") bind the argument with `let` first, or name the
method. When two traits the type implements both fit ("'size' is a
method of both 'A' and 'B'"), name the trait: `A.size(x)`. In a
bounded generic, a parameter of type `T` picks the method of `T`'s
bound. A function or any other name cannot share a name with methods,
and a name several methods share must be called, not passed as a
function value. Every method of every file counts: one `impl` with a
method `next` makes `next` such a name in the whole program, which
changes nothing for calls whose argument tells them apart.

## Blocks, `let` and `if`

```tygin
fn f(x: int) -> int {
  let y = x * 2;       // immutable binding
  let z: int = y + 1;  // optional type annotation, checked
  if z > 10 { z } else { 0 }
}
```

- A block `{ s1; s2; e }` runs statements and yields its final
  expression, or `()` when there is none. A trailing `;` turns the last
  expression into a statement.
- `if` is an expression. Without `else` it must produce unit.
- `let` cannot be reassigned; write `let x = ...` again to shadow it, or
  use a `var` ([Loops](loops.md)).
- Operators: `+ - * / %` (C semantics: division truncates toward zero, and
  the divisor must be proved non-zero), `== != < <= > >=`, `&& || !`,
  `==>` and `<==>` ([implication and equivalence](specs.md#quantifiers--and-)), and
  on ints the bitwise `& | ^ ~ << >> >>>` ([Bitwise operators](overflow.md#bitwise-operators)).
  Comparisons do not chain. Int literals may be hex or binary
  (`0xff`, `0o644`, `0b1010`). On floats, `+ - * /` and comparisons are IEEE and
  `%` is C's `fmod` ([Floats](floats.md)), with nothing to prove.
- Evaluation is left to right: the arguments of a call (also of
  built-ins, methods, function values, constructors, records and
  `spawn`), the operands of an operator, an array and its index, and in
  `a[i] = v` the index before the value. `f(read_int(), read_int())`
  passes the first number read as the first argument. The one
  exception is `?`: its operand runs before the rest of its statement
  (in `g(read_int(), f(x)?)`, `f(x)` runs first), and so does an `if`
  or `&&` with a `?` in a part that may not run
  ([Errors](errors.md#in-code-that-may-not-run)). `&&` and `||`
  evaluate their right side only when needed.

## Built-ins

| Built-in | Meaning |
|---|---|
| `print(x)`, `println(x)`, `println()` | Print an int, bool, float, str, text (borrowed) or simple enum. In a program with tasks, a task writing into a full pipe does not hold up a worker ([Concurrency](concurrency.md#input-and-output)) |
| `read_int()` | Read an integer from stdin (any value: nothing is known about it). At the end of the input, or when the next word is not an integer, the program stops with status 1 and `tygin: expected an integer on stdin`; to stop cleanly at the end, end the input with a sentinel (such as a `0` command), or read lines with `read_line()` and `parse_int` ([Texts](text-and-files.md#lines-read_line)). In a program with tasks, a task waiting for input does not hold up a worker ([Concurrency](concurrency.md#input-and-output)) |
| `read_byte()` | Read one byte of stdin: `0..255`, or `-1` at the end of the input (the checker knows this range) |
| `read_line()` | Read a line of stdin: `Line(t)` with an owned `text`, or `Eof` ([Texts and files](text-and-files.md)) |
| `text_of(s)`, `concat`, `append_text`, `append_byte`, `slice`, `byte_at`, `text_eq`, `text_cmp`, `int_to_text`, `parse_int` | Owned texts with proved bounds ([Texts and files](text-and-files.md)) |
| `open_read(path)`, `open_write(path)`, `read_line_from(f)`, `write_text(f, x)`, `close_file(f)`, `remove_file(path)`, `process_id()`, `arg_count()`, `arg(i)`, `get_env(name)` | Files and program arguments: linear handles, a failed open is `OpenFailed(code)` ([Texts and files](text-and-files.md)) |
| `to_float(i)`, `to_int(x)`, `sqrt(x)`, `floor(x)`, `ceil(x)`, `fabs(x)` | Float conversions (`to_int` truncates and saturates, NaN is 0) and math ([Floats](floats.md)) |
| `pow`, `exp`, `log`, `sin`, `cos`, `tan`, `atan2`, `round`, `pi()` | More float math ([Floats](floats.md)) |
| `parse_float(t)`, `float_to_text(x)` | Float parsing (`IsFloat(v)` / `NotFloat`) and formatting ([Floats](floats.md), [Texts](text-and-files.md)) |
| `now_ms()`, `now_ns()`, `wall_time_s()` | Monotonic milliseconds and nanoseconds (`>= 0`), Unix seconds |
| `random_int(lo, hi)`, `random_float()`, `seed_random(s)` | Uniform random numbers; `random_int` needs `lo < hi` and returns a value in `[lo, hi)` ([Floats](floats.md#time-and-randomness)) |
| `random_bytes(n)` | A `text(n)` of secure random bytes, for tokens and keys ([Floats](floats.md#time-and-randomness)) |
| `hash_seed()` | A random `u64` that stays the same until the program ends, for an `impl Hash` ([Collections](collections.md#keys-from-outside)) |
| `abort(msg)`, `todo(why)`, `exit(code)` | End the program ([below](#ending-the-program-abort-todo-exit)) |
| `sleep_ms(ms)` | Wait `ms >= 0` milliseconds (proved); in a task, other tasks run meanwhile |
| `text_to_bytes(t)`, `bytes_to_text(a)`, `bytes_to_ints(a)`, `ints_to_bytes(a)` | copies between `text(n)`, `arr(u8, n)` and `arr(int, n)` with equal contents; `ints_to_bytes` proves every element is in `0..255` ([Texts](text-and-files.md#converting-bytes)) |
| `arr_new(n, v)` | A new array of `n` copies of `v` ([Arrays](arrays.md)); `arr_new[T = u8](n, v)` makes a compact array of a fixed-width type |
| `to_u8(x)`, `wrap_u8(x)` (and `_u16`, `_u32`, `_i8`, `_i16`, `_i32`) | `x` as a `u8`, proved to fit; `x` reduced modulo 2^8 into the range ([Integers](overflow.md#fixed-width-integers)) |
| `replace(a, i, v)` | Put `v` into slot `i` of an array of a linear enum and return the old element ([Arrays of linear values](arrays.md#arrays-of-linear-values)) |
| `len(a)` | The length of an array |
| `free(a)` | Release an array (with its elements, if they are linear) |

### Ending the program: `abort`, `todo`, `exit`

| Call | Prints on stderr | Exit status |
|---|---|---|
| `abort(msg)` | `tygin: aborted at FILE:L:C: msg` | 4 |
| `todo(why)` | `tygin: todo at FILE:L:C: why` | 4 |
| `exit(code)` | nothing | `code`, proved to be in `0..255` |

All three first write what the program printed so far, and they may be
called from any function or task: other tasks stop where they are. A
`main` that returns gives status 0.

They give no value, so they fit where one of **any type** is expected,
also a linear or an indexed one. What follows never runs: the checker
knows `false` there, and a value still owned is not a leak. A `defer`
does not run: the process ends.

```tygin
// The contract is what callers verify against; the body is not finished.
fn discount(price: int, member: bool) -> (r: int)
  requires 0 <= price && price <= 1000
  ensures 0 <= r && r <= price
{
  if member { todo("ask for the member rate") } else { 0 }
}

fn main() {
  let n = read_int();
  let p = if 0 <= n && n <= 1000 { n } else { exit(2) };
  println(p - discount(p, false));
}
```

- The type comes from the context: a result, an argument, a field, an
  element, an assignment or the other branch. Where there is none, write
  it: `let x: int = todo("x");`.
- A `todo` does not excuse the rest of the function: the other branches
  must keep the contract. `tygin check` counts the `todo`s left, and
  [`tygin audit`](../tooling.md#audit) lists them (`-deny todo` fails
  while there are any). So you can write signatures and contracts first,
  check the callers, and fill in the bodies one by one
  ([examples/spec_first.tgn](../../examples/spec_first.tgn)).
- A lemma cannot use them: a proof has no holes (an `axiom` is trusted).
  A [parallel loop](parallel.md) takes `abort` and `todo`, not `exit`.
- In a `test fn`, `exit` fails the test, also `exit(0)`.

Built-in names (these and the others on the language pages: `send`,
`recv`, `close`, `clone`, `spawn`, ...) are reserved: a function named
like one is an error, so call a transition `close_account`, not
`close`.

Coming from other languages: there is no `return` (a function's result
is the last expression of its body, written without `;`), and `==` does not compare
`str` values (use `text_eq`). Each gets a diagnostic that
says so.
