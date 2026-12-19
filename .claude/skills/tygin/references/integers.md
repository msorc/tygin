# Integers: indices, fixed widths, bits, u64, i128, overflow

- **Every int and bool has a static index** (a `float` has a static
  value too, but is never an index). `int(n + 1)` is an int equal
  to `n + 1`; `nat` is an int proved `>= 0`; `bool(x < y)` equals `x < y`.
  `u8`, `u16`, `u32`, `i8`, `i16`, `i32` are ints with a range in the
  same way: the range is proved where a value is stored as one
  (argument, result, field, annotated `let`/`var`, array write) and
  known where it is received; `a + b` on two `u8`s is an int that may be
  510, and nothing wraps unless you write `wrap_u8(x)`. A `var` set
  from a `u8` (`var m = px[0];`) is a `u8`: its assignments must fit
  (write `var m: int = ...` otherwise). Bitwise `& | ^ ~ << >> >>>` work on
  ints (`x & 0xff == wrap_u8(x)` is known exactly; `h & (n - 1)` is in
  `0..n-1` for `n >= 1`; identities between unknowns such as `(x ^ y)
  ^ y == x`, the xor swap or bit `k` of `s | 1 << k` are proved for
  int64/u64 values, so in a lemma bound its ints in `requires`;
  shift amounts must be proved in `0..63`; `x >> k` keeps the sign,
  `x >>> k` shifts the 64 bits as unsigned, `-1 >>> 60 == 15`;
  `x & 1 == 0` parses as `(x & 1) == 0`); literals `0xff`, `0o644`, `0b1010`.
  `u64` is different: unsigned 64-bit (`0..2^64 - 1`) with C's own
  arithmetic, never mixed with `int` (`to_u64(x)` proves `x >= 0`,
  `to_int(u)` proves `u <= 2^63 - 1`); `+ - * <<` are proved in range
  unless wrapped on purpose with `wrap_u64(a * b)` (hashes, PRNGs), `>>`
  is logical, and literals take the type from context (`let h: u64 =
  0xcbf2_9ce4_8422_2325`).
  `i128` (signed 128-bit) holds any product of two ints exactly:
  `to_i128(a) * to_i128(b)` needs no bounds (not `to_i128(a * b)`, whose
  int product overflows first). It never mixes with `int` either;
  `to_int(w)`/`to_u64(w)` are proved to fit; no bit operators; constants
  above 2^64 - 1 are products (`const TWO_64: i128 = 4294967296 *
  4294967296`).
  A parameter `x: int` names its value, so `requires 0 <= x` works, and
  any other unbound name in a parameter type (`n` in `a: &arr(int, n)`)
  is an implicit universal fixed by the caller. In code, `n` then means
  `len(a)`.

## Overflow

Every runtime `+ - * / % <<` is proved to stay in int64, or it is an error.
Bound the arithmetic with `requires` on sizes and inputs, element bounds and
running sums in loop invariants (`s <= 1000 * i`), guards on input (`if 0 <= x
&& x <= 1000000`), fixed-width types, `wrap_u32`/`wrap_u64` where wrapping is
meant, or a `checked fn`. A file header line `overflow check` is the default
and redundant; `overflow warn` makes failures warnings and `overflow off` turns
the check off for that file. Both are for experiments, not for real code, and
`tygin audit` lists them. Flags for every file: `--warn-overflow`,
`--no-check-overflow`, and `--check-overflow` (errors even in files that say
`off`/`warn`).

## u64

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

## i128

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
