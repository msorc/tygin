# Integers: fixed widths, bits and overflow

The checker treats `int` as a mathematical integer while the compiled
program uses `int64_t`. Proofs about values that stay well inside int64
are exact, but a program that overflows at runtime may still verify, so
every operation that may overflow is an error unless it is proved to
fit ([Overflow checking](#overflow-checking); a file can opt out).
Fixed-width types (`u8`, `i32`, ...) bound values in the types, and
[`u64`](#u64-unsigned-64-bit-integers) is unsigned 64-bit arithmetic of
its own; [`i128`](#i128-signed-128-bit-integers) holds exact products of
two ints. [Bitwise operators](#bitwise-operators) work on ints with an
exact meaning.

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
- A **`var` set from a fixed-width value** (`var m = px[0];` with `px:
  &arr(u8, n)`, a `u8` parameter, field or result, `to_u8(x)`,
  `wrap_u8(x)`) is a `u8` itself: every assignment must fit, and the
  range is known after a loop without an invariant. Write `var m: int =
  px[0];` for a `var` that may leave the range. Arithmetic gives a plain
  int (`var s = b + 1;` is an int), and an `if` whose branches are both
  `u8` is a `u8`.

```tygin
fn brightest(px: &arr(u8, n)) -> u8 requires n > 0 {
  var m = px[0];  // a u8
  for p in px {
    if p > m {
      m = p;
    }
  }
  m  // still a u8 after the loop
}

fn main() {
  let px = arr_new[T = u8](3, 7);
  px[1] = 250;
  println(brightest(px));
  free(px);
}
```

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
| `to_u8(x)` (`to_u16`, `to_u32`, `to_i8`, `to_i16`, `to_i32`) | `x` itself, after proving that it fits: for a value checked by an `if` first (in a [checked fn](gradual.md#conversions-and-fixed-width-stores) a failed proof is a runtime test instead) |
| `wrap_u8(x)` (`wrap_u16`, ..., `wrap_i32`) | `x` reduced modulo 2^8 (2^16, 2^32) into the type's range, on purpose: checksums, hashes, two's complement. The checker knows the exact value (`x mod 256` for `u8`, `(x + 128) mod 256 - 128` for `i8`) |

Both are also allowed in static expressions (`requires`, `ensures`,
invariants, `assert`, `spec fn` bodies and lemmas): `wrap_u8(x)` means
the same exact value there, and `to_u8(x)` means `x` (a specification
states the fact; it is proved where the program calls `to_u8`).

```tygin
spec fn low(x: int) -> int = wrap_u8(x)

fn last_byte(x: int) -> (r: u8) ensures r == low(x) && r == x & 0xff =
  wrap_u8(x)

fn main() {
  let b = last_byte(300);
  assert b == 44;
  println(b);
}
```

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
array's, also when a record or an enum payload holds it (so a record's
invariant can say that every `u32` index of a mesh names a vertex,
[`examples/mesh.tgn`](../../examples/mesh.tgn)), and every read knows
the range. `arr_new` takes the element
type from the expected type (`let a: arr(u8, n) = arr_new(n, 0);`, a
parameter or result type) or from `arr_new[T = u8](n, 0)`, which also
works for a `var` (whose arrays have no annotation).

**Generics.** `T = u8` is a type argument like `int` (`f[T = u8](x)`,
or found from an `arr(u8, n)` argument), and fixed-width types satisfy
`Eq`, `Ord`, `Copy` and `Show`; a trait impl for `int` serves them too.
A plain `u8` value makes `T = int` (so `max(px[0], x)` works with an int
`x`), unless the expected result says otherwise: in `fn f(x: u8) ->
option[u8] = some(x)` the call is `some[T = u8]`, and `x` is proved to
fit. The collections of the standard library hold keys and values of
any width ([`examples/fixed_keys.tgn`](../../examples/fixed_keys.tgn)).
Inside a generic function's `u8` instance a `var m = a[0]` with `a:
&arr(T, n)` keeps T's range across loop iterations, like `var m: T`.

**In C** a scalar of any of these types is an `int64_t` (so `a * b` on
two `u32`s computes the full product), and only stored values are
narrow: array elements, record and payload fields, and `extern fn`
parameters and results ([Calling C](ffi.md)). A read converts back to
`int64_t`. `wrap_u8(x)` is the C conversion `(uint8_t)x`.

For the full 64 unsigned bits there is [`u64`](#u64-unsigned-64-bit-integers),
a type with its own arithmetic, and for results beyond int64
[`i128`](#i128-signed-128-bit-integers); `i64` does not exist (`int` is
the signed 64-bit type).

## u64: unsigned 64-bit integers

`u64` holds `0 .. 2^64 - 1`, all of it, so it is not a range of `int`
(whose largest value is `2^63 - 1`) but a type of its own, with C's
unsigned 64-bit arithmetic. Hashes, random number generators, checksums
and C interfaces that use the full 64 bits need it.

```tygin
// FNV-1a: the multiplication wraps on purpose, and the contract says so.
fn fnv_step(h: u64, b: int) -> (r: u64)
  requires 0 <= b && b <= 255
  ensures r == wrap_u64((h ^ to_u64(b)) * 1099511628211)
= wrap_u64((h ^ to_u64(b)) * 1099511628211)

fn fnv1a(t: &text(n)) -> u64 {
  var h: u64 = 0xcbf2_9ce4_8422_2325;  // above the largest int: a u64 literal
  for b in t {
    h = fnv_step(h, b);
  }
  h
}

// Without wrap_u64, '+' must be proved to stay below 2^64.
fn add_carry(a: u64, b: u64) -> (sum: u64, carry: bool)
  ensures sum == wrap_u64(a + b)
  ensures carry == (a + b > 18446744073709551615)
{
  let s = wrap_u64(a + b);
  (s, s < a)
}

fn main() {
  println(fnv1a("hello"));  // 11831194018420276491
  let (s, c) = add_carry(0xffff_ffff_ffff_ffff, 2);
  println(f"{s} {c}");          // 1 true
  let die = to_int(s % 6) + 1;  // s % 6 < 2^63, so to_int is proved
  println(die);
}
```

**Never mixed with int.** `a + b` with a `u64` and an `int` is an error
("ints and u64 values do not mix implicitly"), and so is passing one
where the other is expected. Convert on purpose:

| Conversion | Meaning |
|---|---|
| `to_u64(x)` | an int as a u64; `x >= 0` is proved |
| `wrap_u64(x)` | an int's two's complement bits (`wrap_u64(-1)` is `2^64 - 1`) |
| `to_int(u)` | a u64 as an int; `u <= 2^63 - 1` is proved |
| `to_float(u)` | a u64 as a float, rounded to the nearest double (exact up to `2^53`, like `to_float` of an int) |
| `u64_to_text(u)` | an owned `text` of 1 to 20 decimal digits |
| `parse_u64(t)` | borrows a text; `maybe_u64`: `IsU64(value)` or `NotU64` |

`parse_u64` is strict: the whole text must be decimal digits (leading
zeros are fine, `007` is 7) and at most `18446744073709551615`. An empty
text, a sign (`-1` and `+1` are both `NotU64`), a space, a letter or
`18446744073709551616` is `NotU64`.

```tygin
fn read_u64(t: &text(n)) -> u64 = match parse_u64(t) {
  NotU64 => 0,
  IsU64(v) => v,
}

fn main() {
  let v = read_u64("18446744073709551615");
  let s = u64_to_text(v);
  println(s);            // 18446744073709551615
  println(to_float(v));  // 1.8446744073709552e+19
  free(s);
}
```

**Indexed type.** `u64(e)` is a u64 whose value is `e`, like `int(e)`:
`fn next(x: u64(k)) -> u64(k + 1) requires k < 18446744073709551615 { x
+ 1 }`. It works in parameters, results, tuple parts, annotations
(`let a: u64(7) = 7;`) and record fields (`id: u64(k)`); the value is
proved to be `e` where it is stored, and `0 <= e <= 2^64 - 1` is part of
the type. An unwritten index (`u64`) is a fresh one, as for `int`.

**Literals** take their type from where they are used: `let h: u64 = 5`,
`f(5)` for a `u64` parameter, `x + 1` with `x: u64` and `a[3] = 7` in an
`arr(u64, n)` all make `u64` constants (a negative literal is an error
there). A literal above `2^63 - 1` (`18446744073709551615`,
`0x8000_0000_0000_0000`) is always a `u64`; one above `2^64 - 1` is an
error.

**Arithmetic.** The checker sees a `u64` as an integer in `0 .. 2^64 -
1`. Then:

- `+`, `-`, `*` and `<<` are checked like int overflow, in the file's
  [overflow mode](#overflow-checking): proved to stay in range in the
  default `check` mode ("this '+' may overflow u64", "this '-' may go
  below 0: a u64 has no negative values"), a warning in `overflow warn`
  mode.
  In `overflow off` mode the value is what C computes: the result
  modulo `2^64` (so `ensures r == a + b` fails there, and
  `ensures r == wrap_u64(a + b)` holds).
- `wrap_u64(e)` wraps on purpose: every `+ - * <<` that `e` is built
  from (through other `+ - * <<`, not through `/`, `%` or bit
  operators) is unchecked, and the value is the mathematical result
  modulo `2^64`. The solver knows it exactly: `wrap_u64(x)` is `x mod
  2^64`, the same term in contracts and in code.
- `/` and `%` are unsigned (the divisor is proved non-zero), and so are
  the comparisons: `0xffff_ffff_ffff_ffff > 1`.
- `& | ^` and `~` work on the 64 bits (`~x` is `2^64 - 1 - x`), and
  `>>` is a *logical* shift (zeros come in from the left); `>>>` is
  allowed and means the same. A shift
  amount (an int or a u64) is proved in `0..63`.
- Unary `-` is an error: write `wrap_u64(0 - x)` for the two's
  complement, or `to_int` first.

In contracts, invariants and asserts a `u64` is a plain integer (`a + b
> 18446744073709551615` means what it says, and an int and a u64 may be
compared there).

**Where it goes.** `u64` works wherever `int` does: parameters, results,
`let`/`var`, record fields, enum payloads, tuples, closures, channel
messages, f-text holes and `print` (in decimal), `expect_eq`,
`black_box`. `arr(u64, n)` is an array of `uint64_t`; its contents are
tracked like an int array's (`arr_new[T = u64](n, 0)`, or from the
expected type), and a `u64` can index any array once it is proved in
bounds. `u64` is a type argument (`vec[u64]`, `map[u64, V]`,
`option[u64]`) and has `Eq`, `Ord`, `Copy` and `Show`; `std/hash`
implements `Hash` for it, so `hashmap[u64, V]` works and proves its
membership facts like for int keys. `extern fn` parameters and results
may be `u64` and `arr(u64, n)` (C `uint64_t`, [Calling C](ffi.md)).
Generated C keeps every `u64` in a `uint64_t`, so the arithmetic is C's
own.

Not there (yet): fixed-width conversions (`to_u8(u)`: go through
`to_int`).

## i128: signed 128-bit integers

`i128` holds `-2^127 .. 2^127 - 1`. A product of two ints always fits,
and so does the sum of an array of ints, so code that would
have to bound its inputs, round, or fail with an `int` can compute the
exact result: the sign of a determinant, `a * b / c`, two fractions
compared by cross-multiplying.

```tygin
const TWO_64: i128 = 4294967296 * 4294967296

// The exact product of any two ints: nothing to bound.
fn mul(a: int, b: int) -> (r: i128)
  ensures r == a * b
= to_i128(a) * to_i128(b)

// Is p/q below r/s?
fn less(p: int, q: int, r: int, s: int) -> (b: bool)
  requires q > 0 && s > 0
  ensures b == (p * s < r * q)
= mul(p, s) < mul(r, q)

fn main() {
  println(mul(9223372036854775807, 9223372036854775807));
  println(less(3037000499, 3037000500, 3037000500, 3037000501));
  let w = mul(3000000000, 4000000000) / 1000;
  println(to_int(w));  // proved to fit
  println(w * TWO_64);
}
```

**Never mixed with int.** `a * w` with an `int` and an `i128` is an
error, as for `u64`; convert where the code gets wider or narrower:

| Built-in | Result |
|---|---|
| `to_i128(x)` | an int or a `u64` as an i128; it always fits |
| `to_int(w)` | an i128 as an int; proved to be in `-2^63 .. 2^63 - 1` |
| `to_u64(w)` | an i128 as a `u64`; proved to be in `0 .. 2^64 - 1` |
| `to_float(w)`, `to_f32(w)` | rounded to the nearest float, f32 |

Widen the operands, not the result: in `to_i128(a * b)` the product is
computed as an int first, and its overflow is the usual error, whose
note gives the fix, `to_i128(a) * to_i128(b)`.

**Literals** take their type from where they are used (`w * 2`,
`let w: i128 = -1`, `f(5)` for an `i128` parameter). A literal ends at
`2^64 - 1`; write a larger constant as a product, like `TWO_64` above
(`const` computes exactly, and the result must fit its type).

**Arithmetic.** To the checker an `i128` is an integer in its range, and
specifications compute with it as with ints: `ensures r == a * b` above
is the mathematical product. At run time `+ - * / %` and unary `-`
follow the file's [overflow mode](#overflow-checking) like int's
("this '+' may overflow i128"); with `overflow off` the result wraps to
128 bits and the checker knows it does. `/` and `%` truncate toward
zero, the divisor is proved nonzero, and `-2^127 / -1` is the one
quotient out of range. `i128(e)` is an i128 whose value is `e`.

**Where it goes.** Everywhere a `u64` does: variables, parameters,
results, fields, payloads, tuples, channels, `print` and f-text, arrays
(`arr_new[T = i128](n, 0)`, 16 bytes an element, contents tracked), type
arguments (`vec[i128]`, `map[i128, V]`, `hashmap[i128, V]`, with `Eq`,
`Ord`, `Copy`, `Show`, `Hash`), `extern fn`s and extern structs (C's
`__int128`).

**Cost.** C keeps it in an `__int128`: two registers. `+`, `-` and
comparisons take two or three instructions and the product of two widened
ints is one multiplication; `/` and `%` call a library function,
and loops over i128s do not vectorize. The
C compiler must be gcc or clang for a 64-bit target.

Not there: bit operators and shifts, `>>>` too (multiply or divide by a
power of two), an `i128` as an index or a shift amount (`to_int`), reading one
from a text, and a copyable closure (`fn`) capturing one, since it takes
two words (an `own fn` can).

## Bitwise operators

| Operator | Meaning | Precedence |
|---|---|---|
| `~x` | complement, `-x - 1` | unary, like `-x` and `!b` |
| `x << k` | `x * 2^k`; `k` proved in `0..63` | below `+ -` |
| `x >> k` | `x / 2^k` rounded down (arithmetic shift: `-7 >> 1` is `-4`); `k` proved in `0..63` | below `+ -` |
| `x >>> k` | logical shift: the 64 bits shifted as unsigned, zeros in from the left (`-1 >>> 60` is `15`); `k` proved in `0..63` | like `>>` |
| `x & y` | and | below `<< >> >>>` |
| `x ^ y` | exclusive or | below `&` |
| `x \| y` | or | below `^`, above comparisons |

The order is Rust's: all of them bind tighter than comparisons, so `x &
1 == 0` is `(x & 1) == 0`, and looser than arithmetic, so `a + b << 2`
is `(a + b) << 2` and `set | 1 << k` is `set | (1 << k)`. They work on
ints (fixed-width ones included), not on bools (`&&`, `||`, `!=`, `!`)
or floats. `&` and `|` between two operands are these operators; a `&`
in a type is a borrow and a `|` where an expression starts opens a
closure (`|x| x | 1` is a closure returning `x | 1`). `x |= m;` is
`x = x | m;` ([compound assignment](loops.md#compound-assignment)).

Number literals may be written in hex and binary: `0xff`, `0x811c_9dc5`,
`0b1011_0110` (with `_` between digits). The formatter keeps the
spelling. The largest int is `0x7fff_ffff_ffff_ffff`; a literal above
it, up to `0xffff_ffff_ffff_ffff`, is a [`u64`](#u64-unsigned-64-bit-integers).
On u64 values `>>` is a logical shift (`>>>` is the same there) and `~x`
is `2^64 - 1 - x`.

**What the checker knows.** Ints are mathematical; the operators are
those of two's complement with infinitely many bits, which agree with
C's `int64_t` on int64 operands (and the result is one then too).

- `~x`, shifts and `&` with a literal mask are **exact**: `x & 0xff` is
  `x mod 256` (so it equals `wrap_u8(x)`), `x & -8` clears the low three
  bits, `x >> 4` is `x / 16` rounded down, `x >>> k` is `x` for `k == 0`
  and otherwise `(x mod 2^64) / 2^k` rounded down (C's
  `(int64_t)((uint64_t)x >> k)` for an int64 `x`, so never negative for
  `k >= 1`; in erased code an `x` outside int64 loses its bits above 64
  the same way). `|` and `^` with a literal are
  exact too (`x | y` is `x + y - (x & y)`, `x ^ y` is `x + y - 2 * (x & y)`).
- `x & y` with **neither operand a literal** is first known through
  facts: `0 <= x & y <= y` when `y >= 0` (and likewise for `x`),
  negative when both are, `x & x == x`, `x & 0 == 0`, `x & -1 == x`, the
  signs of `x | y` and `x ^ y`, and that int64 operands give int64
  results. That covers masks that are variables (`h & (n - 1)` is a valid
  index of an array of length `n >= 1`).
- **Identities** between unknowns (`(x ^ y) ^ y == x`, `x | (x & y) ==
  x`, `~(~x | ~y) == x & y`, the xor swap, bit `k` of `s | 1 << k` with
  a mask built at run time, `x + y == (x ^ y) + 2 * (x & y)`, xorshift
  keeping a u64 state nonzero) are proved by a second try over 64-bit
  vectors, for values in the int64 and u64 ranges. Every operand of a
  runtime bitwise operator is an int64 (unless `overflow off`), so in
  code these goals just verify; a wrong one gets a real counterexample
  (`(x ^ y) | y == x`: `x = 0, y = 1`). In a lemma or other erased code
  an int is any int, so state the range (`requires -9223372036854775808
  <= x && x <= 9223372036854775807`); without it the error says the
  goal holds for 64-bit values but the facts do not show the range.

```tygin
// Three xors swap two ints.
fn xor_swap(a: int, b: int) -> (p: int, q: int) ensures p == b && q == a {
  let a1 = a ^ b;
  let b1 = a1 ^ b;
  (a1 ^ b1, b1)
}

// Setting bit k with a mask built at run time.
fn add(s: int, k: int) -> (r: int)
  requires 0 <= k && k < 62
  ensures (r >> k) & 1 == 1
= s | 1 << k

fn main() {
  let (p, q) = xor_swap(3, -7);
  println(f"{p} {q}");  // -7 3
  println(add(0, 4));   // 16
}
```

```tygin
overflow off

// A literal mask: exact.
fn low_byte(x: int) -> u8 ensures result == wrap_u8(x) = x & 0xff

// A variable mask: 0 <= h & m <= m.
fn slot(t: &arr(int, n), h: int) -> int requires n > 0 = t[h & (n - 1) % n]

// x >> 1 shrinks a positive x, so it can be a loop's measure.
fn popcount(x: int) -> (r: int) requires x >= 0 ensures r >= 0 {
  var v = x;
  var r = 0;
  while v > 0 invariant v >= 0 && r >= 0 decreases v {
    r = r + (v & 1);
    v = v >> 1;
  }
  r
}

fn main() {
  println(low_byte(-1));           // 255
  println(popcount(0b1011_0110));  // 5
  let t = arr_new(8, 1);
  println(slot(t, 12345));
  free(t);
}
```

**Shifts.** A shift amount outside `0..63` is undefined in C, so it is
proved in range ("the shift amount k may be out of range (0..63)"):
test it first or mask it (`k & 63`). `x << k` is a multiplication, so
it is checked for overflow like `*`; the other operators cannot leave
int64. In C, `<<` and `>>>` are done on `uint64_t` and `>>` rounds down
for negative values without relying on the compiler, so none has
undefined behavior.

```tygin
// The top 32 bits of a 64-bit word, whatever its sign.
fn hi32(x: int) -> (r: int) ensures 0 <= r && r < 4294967296 = x >>> 32

fn main() {
  println(hi32(-1));   // 4294967295
  println(-1 >> 32);   // -1: '>>' keeps the sign
  println(-16 >>> 0);  // -16: a shift by 0 changes nothing
}
```

**Cost.** The main encoding uses no bit-vectors: Z3's bridge between
ints and 64-bit vectors times out even on small goals. It is linear for
literal masks and shift amounts (`mod` and `div` by a power of two), and
`x & y` is an uninterpreted function with its facts added to each query
that mentions it, so bit-twiddling code verifies about as fast as
ordinary arithmetic (`examples/bits.tgn`, `examples/logical_shift.tgn`: a few milliseconds per
obligation). Only a goal with `x & y` of two unknowns or a shift by a
variable that this does not prove is asked again over bit-vectors, with
the facts that share variables with it (no arrays, quantified facts or
spec fns); that costs tens of milliseconds per goal
(`examples/bit_identities.tgn` verifies in about a second).

## Overflow checking

Every runtime `+`, `-`, `*`, `/`, `%`, `<<` and unary `-` is checked to
produce a result in `[-2^63, 2^63 - 1]`, and every `u64` `+`, `-`, `*`
and `<<` one in `[0, 2^64 - 1]` (unless it is inside a `wrap_u64`; with
`overflow off` a u64 result wraps, and the checker knows it does). An
`i128` result must be in `[-2^127, 2^127 - 1]`. A
failed proof is an **error** by default. There are three modes:

| Mode | A failed proof is | How to ask |
|---|---|---|
| `check` (the default) | an error | nothing; `overflow check` in a file says it explicitly; `--check-overflow` for all files, whatever their headers say |
| `warn` | a **warning**: printed, never fails `check`, `run` or `test` | `overflow warn` (one file), `--warn-overflow` (all files) |
| `off` | not checked | `overflow off` (one file), `--no-check-overflow` (all files) |

```sh
tygin check prog.tgn                      # errors
tygin check --warn-overflow prog.tgn      # warnings
tygin run --no-check-overflow prog.tgn    # not checked
```

A file chooses for itself with one line in its header, next to `import`
and `link` (`overflow` is a word only there, before `off`, `warn` or
`check`):

```tygin
overflow off
// This file keeps the mathematical mode: no checks, no warnings.

fn fact(n: nat) -> int decreases n = if n == 0 { 1 } else { n * fact(n - 1) }

fn main() {
  println(fact(10));
}
```

The setting is per file: an operation is checked in the mode of the file
it is written in, so a library with `overflow off` stays quiet when
imported, a library without a header (or with `overflow check`) reports
its overflows as errors in every program that imports it, and a program
that says `overflow warn` gets warnings for its own code only. The
command-line flags win over every header: `--check-overflow` makes every
file's overflows errors, even in files that say `overflow off` or
`overflow warn` (so it shows what a quiet library would report);
`--warn-overflow` makes them warnings and `--no-check-overflow` turns
the checks off everywhere. At most one of the three may be given.

Warnings (in `warn` mode) are meant to be skimmed, not to fill the
screen: `tygin` prints the first three in full and then a count (`12
possible overflow(s) (3 shown)`), the language server shows all of them as
Warning diagnostics (and errors as Error diagnostics), and a warning is
dropped when it repeats (the same operation in several instances of a
generic). A failed obligation is assumed afterwards, as for any error,
so one overflow does not cascade.

The proof of an operation may use the facts that are always true at
runtime:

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

A failure looks like this (in `warn` mode the first word is `warning`
and the first note says that the file's `overflow warn` made it one):

```
error: this '*' may overflow int64
  = every runtime result must fit in [-2^63, 2^63 - 1]
  = bound the operands with 'requires', an 'if' or, for what a loop computes, an invariant (for a sum: s <= 1000 * i); or let a 'checked fn' test the result at run time
  = cannot prove: n * r >= -9223372036854775808 && n * r <= 9223372036854775807
  = counterexample: n = 2, r = 4611686018427387904
```

Ways to fix it:

- bound the inputs with `requires`;
- test the bound at runtime and handle the big case separately (see
  `add_sat` in `examples/overflow.tgn`);
- carry a bound in a loop invariant (`0 <= s && s <= 1000 * i` for a sum
  in a loop over `i`) or an `ensures`. The bounds of a counter are
  [inferred](loops.md#what-you-need-not-write);
- compute in [`i128`](#i128-signed-128-bit-integers), where a product of
  two ints always fits;
- wrap on purpose where the arithmetic is meant to wrap (`wrap_u32(h *
  33 + c)`, `wrap_u64(x * p)`);
- in code that is not proved yet, make the function a `checked fn` (or
  the file `checked`): an operation whose overflow proof fails is then
  tested at run time and stops the program (status 4) if it overflows,
  instead of being an error ([Gradual verification](gradual.md#overflow)).
  This holds where overflow is an error; with `overflow warn` or
  `overflow off` a checked fn behaves as any other.

`overflow off` is not a fix: the results it lets through are wrong at
run time and every proof about them is worthless. It is for a demo whose
arithmetic is unbounded on purpose (a factorial), so the message does
not suggest it.

`INT64_MIN / -1` is the one quotient that overflows, and `x % -1` is also
undefined in C for `x = INT64_MIN`; both are caught.

A test file in `tests/` can ask for a mode for all its files with a
second header line, `// flags: --check-overflow` (or `--warn-overflow`,
`--no-check-overflow`; `tests/run.sh` passes it on).

Fixed-width types help here: a value received as `u32` is below 2^32,
so sums and products of a few of them are proved to fit without any
`requires` (`examples/fixed_width.tgn`). The product of two `u32`s does
not fit in int64 and is reported.

## Migrating code written for the warning default

Before this release a file without an `overflow` line was in `warn`
mode: possible overflows were warnings that never failed a check. Now
such a file is in `check` mode, so the same program may fail with
"this '+' may overflow int64". To get the old behaviour back for one
file, put a line at its top (next to its `import`s):

- `overflow warn`: the old default, failures are warnings;
- `overflow off`: no overflow checks at all.

`--warn-overflow` does the same for a whole run without editing files.
The better fix is the one above: bound the arithmetic (`requires` on
sizes, element bounds in invariants, saturating counters, guards on
input), so that the program is proved free of overflow. An `overflow
check` line, which earlier releases needed to make overflows errors, is
now the default and may be deleted (it is still accepted).

How the default changed, in three steps:

1. The `--no-check-overflow` flag, the per-file `overflow off|warn|check`
   header line, and a `warn` default that reported failures as warnings.
   Measured then, with `--check-overflow`, 55 of the 70 programs in
   `examples/`, `apps/`, `tests/stdin/` and `tests/test/` failed, with
   well over 260 reported operations (`hello.tgn`'s `n * fact(n - 1)`,
   sums of arrays of unbounded ints, `n * n` lengths, counters of
   unbounded loops). Most were real: a factorial of 30 does overflow.
2. `std/`, `examples/`, `apps/`, `tests/stdin` and `tests/test` got real
   bounds (`requires` on sizes, element bounds carried by invariants,
   saturating counters, guards on `read_int` and received values,
   `u8`/`u16` fields), so a regression is an error. A few `examples/`
   files say `overflow off` (each has a comment under the header saying
   why): the arithmetic is unbounded on purpose or incidental
   (factorial and Ackermann demos, sums of received channel values or
   of parsed ints, closure and function-value demos). Of the complete
   programs in the docs and the skill, most were given bounds; the rest
   start with `overflow off` so that the example stays about its topic.
3. `check` became the default mode: a file without a header line is
   checked, failures are errors, and `overflow warn`/`--warn-overflow`
   and `overflow off`/`--no-check-overflow` are the opt-outs. The
   repository's `overflow check` lines were deleted, as redundant.
