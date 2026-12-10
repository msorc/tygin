# Basics

## Values and types

| Type | Values | Notes |
|---|---|---|
| `int` | 64-bit integers: `42`, `-7`, `1_000_000` | Statically treated as mathematical integers; `--check-overflow` proves int64 safety ([Overflow](overflow.md)) |
| `nat` | an `int` known to be `>= 0` | A parameter or field typed `nat` must be proved non-negative |
| `bool` | `true`, `false` | |
| `str` | `"text"`, with escapes `\n \t \" \\` | Immutable; can be printed and stored |
| `unit` | `()` | What a function returns when it has no result |

Every `int` and `bool` also carries a static *index* (see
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
  the divisor must be proved non-zero), `== != < <= > >=`, `&& || !`.
  Comparisons do not chain.

## Built-ins

| Built-in | Meaning |
|---|---|
| `print(x)`, `println(x)`, `println()` | Print an int, bool, str or simple enum. In a program with tasks, a task writing into a full pipe does not hold up a worker ([Concurrency](concurrency.md#input-and-output)) |
| `read_int()` | Read an integer from stdin (any value: nothing is known about it). In a program with tasks, a task waiting for input does not hold up a worker ([Concurrency](concurrency.md#input-and-output)) |
| `read_byte()` | Read one byte of stdin: `0..255`, or `-1` at the end of the input (the checker knows this range) |
| `sleep_ms(ms)` | Wait `ms >= 0` milliseconds (proved); in a task, other tasks run meanwhile |
| `arr_new(n, v)` | A new array of `n` copies of `v` ([Arrays](arrays.md)) |
| `len(a)` | The length of an array |
| `free(a)` | Release an array |
