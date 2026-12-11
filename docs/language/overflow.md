# Integers: fixed widths and overflow

By default the checker treats `int` as a mathematical integer while the
compiled program uses `int64_t`. Proofs about values that stay well inside
int64 are exact, but a program that overflows at runtime may still verify.
Fixed-width types (`u8`, `i32`, ...) bound values in the types; the
`--check-overflow` mode bounds every operation.

## Fixed-width integers

| Type | Range | Stored as (arrays, fields, FFI) |
|---|---|---|
| `u8` | `0..255` | `uint8_t` |
| `u16` | `0..65535` | `uint16_t` |
| `u32` | `0..4294967295` | `uint32_t` |
| `i8` | `-128..127` | `int8_t` |
| `i16` | `-32768..32767` | `int16_t` |
| `i32` | `-2147483648..2147483647` | `int32_t` |

A fixed-width value is an `int` whose range is known, like `nat` with
other bounds. It has an index like any int, and it mixes freely with
`int`: `b + 1` with `b: u8` is an int (it may be 256), arithmetic is
never done in the narrow width, and nothing wraps implicitly.

- **Receiving** a value of a fixed-width type gives its range as a fact:
  a parameter, a call's result, a field read, an array element, a
  message from a channel.
- **Storing** a value as one is an obligation, proved like a `requires`:
  an argument, a function's result, a field of a record or a variant,
  an annotated `let` or `var` (and every later assignment of the `var`),
  an array element write, `arr_new`'s value, a message sent.

```tygin
type rgb {
  r: u8,
  g: u8,
  b: u8,
}

impl rgb {
  fn grey(v: u8) -> rgb = rgb { r: v, g: v, b: v }

  // The average of three bytes is a byte: proved, no check at run time.
  fn luma(c: &rgb) -> u8 = (c.r + c.g + c.b) / 3
}

fn main() {
  let c = grey(200);
  println(luma(c));
  free(c);
}
```

`fn add(a: u8, b: u8) -> u8 = a + b` is rejected (`a + b` may be 510);
write `-> u16`, or decide what should happen above 255:

| Built-in | Meaning |
|---|---|
| `to_u8(x)` (`to_u16`, `to_u32`, `to_i8`, `to_i16`, `to_i32`) | `x` itself, after proving that it fits: for a value checked by an `if` first |
| `wrap_u8(x)` (`wrap_u16`, ..., `wrap_i32`) | `x` reduced modulo 2^8 (2^16, 2^32) into the type's range, on purpose: checksums, hashes, two's complement. The checker knows the exact value (`x - 256 * q` for some `q`, in range) |

```tygin
// djb2: h * 33 + c, wrapping at 2^32 like the C original.
fn djb2(d: &arr(u8, n)) -> u32 {
  var h: u32 = 5381;
  for i in 0..n invariant true {
    h = wrap_u32(h * 33 + d[i]);
  }
  h
}

fn main() {
  let d = arr_new[T = u8](3, 97);
  println(djb2(d));
  free(d);
  let n = 300;
  if n <= 255 {
    println(to_u8(n));
  } else {
    println(wrap_u8(n));  // 44
  }
}
```

**Arrays.** `arr(u8, n)` is a compact buffer of `uint8_t` (a different
array type from `arr(int, n)`); its contents are tracked like an int
array's, and every read knows the range. `arr_new` takes the element
type from the expected type (`let a: arr(u8, n) = arr_new(n, 0);`, a
parameter or result type) or from `arr_new[T = u8](n, 0)`, which also
works for a `var` (whose arrays have no annotation).

**Generics.** `T = u8` is a type argument like `int` (`f[T = u8](x)`,
or found from an `arr(u8, n)` argument), and fixed-width types satisfy
`Eq`, `Ord`, `Copy` and `Show`; a trait impl for `int` serves them too.
Inside a generic function a `var m: T = ...` keeps T's range across
loop iterations (a `var` without the annotation is a plain int).

**In C** a scalar of any of these types is an `int64_t` (so `a * b` on
two `u32`s computes the full product), and only stored values are
narrow: array elements, record and payload fields, and `extern fn`
parameters and results ([Calling C](ffi.md)). A read converts back to
`int64_t`. `wrap_u8(x)` is the C conversion `(uint8_t)x`.

`u64` and `i64` do not exist: `int` is the signed 64-bit type, and
values above `2^63 - 1` have no runtime representation in Tygin.

## `--check-overflow`

```sh
tygin check --check-overflow prog.tgn
tygin run --check-overflow prog.tgn
```

In this mode every runtime `+`, `-`, `*`, `/`, `%` and unary `-` must be
proved to produce a result in `[-2^63, 2^63 - 1]`. The proof may use the
facts that are always true at runtime:

- the operands are int64 values;
- every int bound to a name, every array length and every int field of a
  record in scope is an int64 value;
- a result already checked is an int64 value from then on.

```tygin
// Safe midpoint: 'lo + hi' could overflow, this cannot.
fn mid(lo: nat, hi: int) -> int requires lo <= hi = lo + (hi - lo) / 2

// A bound in the precondition makes the product safe.
fn square(x: int) -> int requires -3037000499 <= x && x <= 3037000499 = x * x

fn main() {
  println(mid(10, 20));
  println(square(5));
}
```

Code that is erased is not checked: asserts, lemma bodies and lemma
arguments. Float arithmetic is not checked either: it is IEEE and
overflows to infinity, which is defined ([Floats](floats.md)). A result
of `to_int(x)` is known to be in int64's range, since it saturates.

A failure looks like this:

```
error: this '*' may overflow int64
  = --check-overflow requires every runtime result to fit in [-2^63, 2^63 - 1]
  = cannot prove: n * r >= -9223372036854775808 && n * r <= 9223372036854775807
  = counterexample: n = 2, r = 4611686018427387904
```

Ways to fix it:

- bound the inputs with `requires`;
- test the bound at runtime and handle the big case separately (see
  `add_sat` in `examples/overflow.tgn`);
- carry a bound in a loop invariant or an `ensures`.

`INT64_MIN / -1` is the one quotient that overflows, and `x % -1` is also
undefined in C for `x = INT64_MIN`; both are caught.

A test file can ask for the mode with a second header line,
`// flags: --check-overflow`.

Fixed-width types help here: a value received as `u32` is below 2^32,
so sums and products of a few of them are proved to fit without any
`requires` (`examples/fixed_width.tgn` runs in this mode). The product
of two `u32`s does not fit in int64 and is reported.

## Why overflow checking is not on by default

The roadmap asked for overflow checking by default. Measured on this
repository: with `--check-overflow`, 55 of the 70 programs in
`examples/`, `apps/`, `tests/stdin/` and `tests/test/` fail, with well
over 260 reported operations (`hello.tgn`'s `n * fact(n - 1)`, sums of
arrays of unbounded ints, `n * n` lengths, counters of unbounded
loops). Most are real: a factorial of 30 does overflow. Fixing them
means bounding nearly every input of every program, so the mode stays
opt-in for now. The plan for turning it on:

1. a `--no-check-overflow` flag and a per-file header (`// flags:` in a
   file, or a `#![...]`-like attribute) so a program can keep the
   mathematical mode;
2. default-on for new code first: `tygin check` reports overflow
   failures as warnings for one release, then as errors;
3. fewer obligations to start with: fixed-width types for data (sums of
   `u8`/`u32` values are proved without bounds), and loop counters
   bounded by array lengths are already free.

