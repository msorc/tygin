# Basics

## Values and types

| Type | Values | Notes |
|---|---|---|
| `int` | 64-bit integers: `42`, `-7`, `1_000_000`, `0xff`, `0b1010` | Statically treated as mathematical integers; `--check-overflow` proves int64 safety ([Overflow](overflow.md)) |
| `nat` | an `int` known to be `>= 0` | A parameter or field typed `nat` must be proved non-negative |
| `u8`, `u16`, `u32`, `i8`, `i16`, `i32` | an `int` in the type's range (`0..255` for `u8`) | Fixed-width: the range is proved where a value is stored as one and known where it is received; arrays and fields store them compactly; `to_u8(x)` checks, `wrap_u8(x)` wraps ([Integers](overflow.md#fixed-width-integers)) |
| `bool` | `true`, `false` | |
| `float` | 64-bit doubles: `1.5`, `2.0e10`, `1e-3` | Opaque to the solver: no facts, never an index; no implicit mixing with `int` ([Floats](floats.md)) |
| `str` | `"text"`, with escapes `\n \t \" \\` | An immutable literal; can be printed and stored. For strings a program builds or reads, see `text(n)` ([Texts and files](text-and-files.md)) |
| `unit` | `()` | What a function returns when it has no result |

Every `int` and `bool` (not `float`) also carries a static *index* (see
[Indexed types](indexed-types.md)): `int(3)` is the type of the value 3.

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
  the divisor must be proved non-zero), `== != < <= > >=`, `&& || !`, and
  on ints the bitwise `& | ^ ~ << >>` ([Bitwise operators](overflow.md#bitwise-operators)).
  Comparisons do not chain. Int literals may be hex or binary
  (`0xff`, `0b1010`). On floats, `+ - * /` and comparisons are IEEE
  ([Floats](floats.md)), with nothing to prove.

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
| `now_ms()`, `wall_time_s()` | Monotonic milliseconds (`>= 0`) and Unix seconds |
| `random_int(lo, hi)`, `random_float()`, `seed_random(s)` | Uniform random numbers; `random_int` needs `lo < hi` and returns a value in `[lo, hi)` ([Floats](floats.md#time-and-randomness)) |
| `sleep_ms(ms)` | Wait `ms >= 0` milliseconds (proved); in a task, other tasks run meanwhile |
| `arr_new(n, v)` | A new array of `n` copies of `v` ([Arrays](arrays.md)); `arr_new[T = u8](n, v)` makes a compact array of a fixed-width type |
| `to_u8(x)`, `wrap_u8(x)` (and `_u16`, `_u32`, `_i8`, `_i16`, `_i32`) | `x` as a `u8`, proved to fit; `x` reduced modulo 2^8 into the range ([Integers](overflow.md#fixed-width-integers)) |
| `replace(a, i, v)` | Put `v` into slot `i` of an array of a linear enum and return the old element ([Arrays of linear values](arrays.md#arrays-of-linear-values)) |
| `len(a)` | The length of an array |
| `free(a)` | Release an array (with its elements, if they are linear) |

Built-in names (these and the others on the language pages: `send`,
`recv`, `close`, `clone`, `spawn`, ...) are reserved: a function named
like one is an error, so call a transition `close_account`, not
`close`.

Coming from other languages: there is no `return` (a function's result
is the last expression of its body, written without `;`), no compound
assignment (`s = s + 1;`, not `s += 1;`), and `==` does not compare
`str` values (compare texts with `text_eq`). Each gets a diagnostic that
says so.
