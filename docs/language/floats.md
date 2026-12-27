# Floats

`float` is a 64-bit IEEE 754 double (C `double`); `f32` is a 32-bit
IEEE 754 single (C `float`, [below](#f32-32-bit-floats)). Floats are for
measurements, averages and geometry. The checker knows their values the
way the hardware computes them (IEEE comparisons, NaN and infinities,
rounding to nearest), so contracts may state signs and bounds of floats
and use `to_int(x)` of a bounded float as an index; it never assumes
rounding away.

```tygin
fn mean(a: &arr(float, n)) -> float requires n > 0 {
  var s = 0.0;
  for i in 0..n invariant true {
    s = s + a[i];  // i is proved in bounds as usual
  }
  s / to_float(n)
}

fn main() {
  let xs = arr_new(3, 0.0);
  xs[0] = 1.5;
  xs[1] = 2.5;
  xs[2] = 5.0;
  println(mean(xs));  // 3.0
  free(xs);
  println(sqrt(2.0));  // 1.4142135623730951
}
```

## Literals

A float literal has a fraction, an exponent or both: `1.5`, `0.25`,
`2.0e10`, `1e-3`, `6.022E23`, `1_000.5`. A digit is needed on both sides
of the `.`, so `0..n` is still a range and `1.` or `.5` are not floats.
`tygin fmt` keeps a literal as written.

Infinity and NaN are built-ins rather than literals: `inf()` is
+infinity, `-inf()` is -infinity and `nan()` is a NaN (`inf_f32()` and
`nan_f32()` for an f32). The checker knows them exactly, in code and in
contracts (`ensures n == 0 ==> r == inf()`, `assert is_nan(nan())`), so
`inf() > 1.0e308`, `is_nan(inf() - inf())` and `1.0 / inf() == 0.0` are
proved, and `nan() == nan()` is false (`same_value(nan(), nan())` is
true). They cannot define a `const`, which is always a finite number.
More in [examples/float_specials.tgn](../../examples/float_specials.tgn),
which also parses hex, `inf` and `nan` with `parse_float`.

```tygin
// The smallest element; inf() for an empty array.
fn min_of(a: &arr(float, n)) -> (r: float)
  ensures !is_nan(r) && (n == 0 ==> r == inf())
  ensures forall k :: 0 <= k && k < n && !is_nan(a[k]) ==> r <= a[k]
{
  var m = inf();
  for i in 0..n
    invariant !is_nan(m) && (i == 0 ==> m == inf())
    invariant forall k :: 0 <= k && k < i && !is_nan(a[k]) ==> m <= a[k]
  {
    if a[i] < m {
      m = a[i];
    }
  }
  m
}
```

## Operators

| Operator | On floats |
|---|---|
| `+ - * /`, unary `-` | IEEE arithmetic, rounded to nearest. Division by zero is allowed and gives an infinity or NaN, so there is nothing to prove |
| `< <= > >= == !=` | a `bool` (NaN compares unequal to everything, itself included) |
| `is_nan(x)`, `is_finite(x)` | a `bool`: NaN; neither NaN nor infinite |
| `%` | C's `fmod` (`fmodf` for f32): the remainder `x - n * y` for the `n` that `x / y` truncates to, exact, with the sign of `x` (`-7.5 % 2.0` is `-1.5`). NaN when `x` is infinite or NaN or `y` is 0 or NaN, so like `/` there is nothing to prove |

Ints and floats never mix implicitly: `1.5 * n` with `n: int` is an
error that says to write `1.5 * to_float(n)`.

## What the checker knows about floats

Every float value has a static value, like an int, so floats may appear
in `requires`, `ensures`, invariants, `assert` and `ghost let`:

```tygin
// NaN compares false with everything, so without !is_nan(x) the
// result could be NaN, which is not between lo and hi.
fn clamp(x: float, lo: float, hi: float) -> (r: float)
  requires lo <= hi && !is_nan(x)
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

// to_int of a bounded float is a safe index.
fn bucket(x: float, n: int) -> (k: int)
  requires 0.0 <= x && x < 1.0 && 0 < n && n <= 1000000
  ensures 0 <= k && k < n
{
  let k = to_int(x * to_float(n));
  if k < n {
    k
  } else {
    n - 1  // x * n may round up to n
  }
}

fn main() {
  let counts = arr_new(4, 0);
  let k = bucket(clamp(0.6, 0.0, 0.99), 4);
  counts[k] = 1;
  println(counts[2]);
  free(counts);
}
```

The model is IEEE 754 binary64 with round-to-nearest-even, which is what
the C code computes:

- **Comparisons** `< <= > >= == !=` are IEEE's: `-inf` is below every
  number and `inf` above, `0.0 == -0.0`, and every comparison with NaN
  is false except `!=` (so `x == x` fails for NaN). `is_nan(x)` and
  `is_finite(x)` (neither infinite nor NaN) test for the special values,
  at run time and in contracts.
- **Arithmetic** `+ - * /` is the exact result, rounded. NaN and the
  infinities propagate as IEEE says (`inf - inf`, `0.0 * inf`, `0.0 /
  0.0` and `inf / inf` are NaN; a nonzero number over a zero is an
  infinity). The sign of that infinity depends on the sign of the zero,
  which `==` does not show and the checker does not track. It is known
  only when the divisor is written as a zero in the division itself:
  `x / 0.0` has the sign of `x`, `x / -0.0` the opposite one. After
  `let z = 0.0;`, or for a parameter `z` with `z >= 0.0`, `1.0 / z` may
  be either infinity.
- **Rounding** is known only through facts that are true of it, never
  assumed away: the result is never NaN; it is infinite exactly when the
  exact value is beyond the largest double; it is within half a unit in
  the last place of the exact value; rounding is monotone (`a <= b`
  gives `round(a) <= round(b)`); a value that is already a double (a
  literal, a variable, another rounded result) stays put, so `a <= d`
  gives `round(a) <= d`; and integers up to 2^53 are exact. So `x >= 0.0
  && y >= 0.0` proves `x + y >= 0.0`, `0.0 <= x <= 1.0` proves `x * x <=
  1.0`, and `to_float(i) + 1.0 == to_float(i + 1)` for `0 <= i <= 1000`,
  but `x / 2.0 < x` is not proved for `x > 0.0` (it is false for `inf`).
  To state how large a rounding error is, see [exact
  values](#exact-values-real). With constant bounds on every input, a
  whole expression is known to be finite and within a range
  ([bounded inputs](#bounded-inputs)).
- **A difference of two different numbers is not 0**: for finite `a` and
  `b` of one width, `a - b == 0.0` exactly when `a == b` ([gradual
  underflow](https://en.wikipedia.org/wiki/Subnormal_number): the
  difference of two doubles is a multiple of the smallest one). So `a <
  b` proves `a - b < 0.0`, and `hi - lo` with `lo < hi` is a positive
  divisor. The fact is about a subtraction only: a product of two
  positive numbers, or half of a difference, may still round to 0.
- **Remainder** `x % y` is a function of `x` and `y` (so the same in
  code and in contracts: `ensures same_value(r, x % y)`) known by the
  facts that C's `fmod` guarantees: NaN exactly when `x` is not finite
  or `y` is NaN or zero; otherwise `fabs(x % y) < fabs(y)` and `fabs(x %
  y) <= fabs(x)`, the sign of `x` (`x >= 0.0` gives `x % y >= 0.0`), and
  `x` itself when `fabs(x) < fabs(y)`. Its exact value is not known
  beyond that (`7.5 % 2.0` folds to `1.5` only when both are literals).
  `std/math`'s `fmod` calls the same C function and states the same
  facts (each call a fresh value, where `x % y` is one term).

```tygin
// An angle in degrees brought into -360.0 .. 360.0, with the sign kept.
fn wrap_degrees(a: float) -> (r: float)
  requires is_finite(a)
  ensures -360.0 < r && r < 360.0
  ensures a >= 0.0 ==> r >= 0.0
= a % 360.0

fn main() {
  println(wrap_degrees(725.0));   // 5.0
  println(wrap_degrees(-725.0));  // -5.0
  println(5.5f32 % 2.0f32);       // 1.5
}
```

- **Functions**: `fabs`, `floor`, `ceil`, `round`, `to_int` and `pi()`
  are exact (`pi()` may be written in contracts). `sqrt(x)` is NaN below zero and otherwise a value that is
  at least 0, monotone, `sqrt(0.0) == 0.0`, `sqrt(1.0) == 1.0`, between
  1 and `x` above 1 and between `x` and 1 below. `to_float(i)` is `i`
  rounded. `random_float()` is known to be in `[0.0, 1.0)`.
- **libm's functions** are not correctly rounded, so their values are
  unknown; three have a known [range](#ranges-of-sin-cos-and-atan2).
  `pow`, `exp`, `log` and `tan` give a float about which nothing is
  known.
- **Fields and payloads** carry their values ([below](#float-fields-and-payloads)):
  `r.x` is what construction or the last write put there. So do
  [array elements](#float-arrays): `a[i]` is what the last write stored.

### Ranges of sin, cos and atan2

| Call | What is known of the result `r` |
|---|---|
| `sin(x)`, `cos(x)` | NaN exactly when `x` is infinite or NaN; else `-1.0 <= r && r <= 1.0` |
| `atan2(y, x)` | NaN exactly when `x` or `y` is NaN; else `-pi() <= r && r <= pi()` |
| `tan(x)` | nothing |

The values themselves stay unknown: `sin(0.0) == 0.0` is not proved,
two calls with the same argument are not known to agree, and `sin(x) *
sin(x) + cos(x) * cos(x)` is not related to 1. The calls are runtime
code, so state facts about a `let` bound to the result.

The bound of `atan2` is pi **rounded to the width**. For doubles that is
`pi()`. For f32s it is `to_f32(pi())` = `3.1415927f32`, which is above
pi, and `atan2f` returns it (for `atan2(0.0f32, -1.0f32)`): so
`to_float(r) <= pi()` is not true of an f32 angle.

```tygin
// The column of a needle on a 21-column dial.
fn needle(angle: float) -> (col: int)
  requires is_finite(angle)
  ensures 0 <= col && col <= 20
= to_int(10.0 + 10.0 * cos(angle))

fn heading(x: float, y: float) -> (a: float)
  requires !is_nan(x) && !is_nan(y)
  ensures -pi() <= a && a <= pi()
= atan2(y, x)

fn main() {
  println(needle(0.0));         // 20
  println(heading(-1.0, 0.0));  // 3.141592653589793
}
```

C and IEEE 754 do not require these functions to be correctly rounded,
and their documentation promises no bound that holds exactly (glibc's
says atan2 is in -pi..pi and lists errors in units in the last place).
So the generated C does not rely on libm for the ranges: its `sin`,
`cos` and `atan2` wrappers clamp the result to them (NaN stays NaN).
With glibc the clamp never changes a value. That NaN comes exactly for
the arguments above is what C's Annex F specifies.

A float stays a value, never an index, a length or a measure: `a[x]`,
`arr(int, x)` and `decreases x` are errors (`'x' is a float: a float
cannot be an index, a length or a measure`); convert with `to_int(x)`.
In a contract, a float compares only with floats: write `x >= 0.0`, not
`x >= 0`.

When a proof fails, the counterexample shows floats as Tygin prints
them (`x = nan`, `y = -inf`, `z = 1.5`). The checker reasons about
exact reals that it then rounds, so a value it picks need not be a
double: it is shown as the nearest double with a `~` in front (`x =
~0.3333333333333333`). Such a counterexample can come from rounding the
checker does not know (it knows the error bound, not the exact result):
the goal may still hold. Strengthen the contract (exclude NaN or
infinities with `is_nan`/`is_finite`, give bounds), or test the value at
run time with an `if`.

Overflow checking does not apply to floats (they overflow to infinity,
which is defined behaviour; a contract may exclude it with
`is_finite(x)`).

The C compiler must compute what the model says: one IEEE operation per
operator, rounded to nearest. `tygin build`/`run` pass
`-ffp-contract=off` (no fused multiply-add, which would round `a * b +
c` once instead of twice), and never `-ffast-math` (which lets the
compiler reorder and drop NaN handling); do not add either to
`--cflags`, nor when compiling the output of `tygin emit-c` yourself.
x86-64 computes doubles in SSE2 registers, which have no excess
precision; 32-bit x87 code (`-m32 -mfpmath=387`) does not match the
model. The model also assumes subnormal numbers are not flushed to zero
(the fact about differences needs them): that is the default, but a C
library built with `-ffast-math`, or a call that sets the FTZ/DAZ bits
(some audio and graphics code does), changes it for the whole thread,
and then `a != b` no longer means `a - b != 0.0`.

Proofs about the ints around the floats work as usual: in `argmax` below,
the index `best` is proved in bounds whatever the elements are.

```tygin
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
```

## Exact values: `real`

`real(x)` is the exact number that an int or a float stands for. Reals
have `+ - *`, unary `-` and the comparisons, and nothing about them is
rounded. So a contract can say how far a computed float is from the
exact result:

```tygin
spec fn abs_real(x: real) -> real = if x < 0.0 { -x } else { x }
spec fn near(r: real, x: real, e: real) -> bool = -e <= r - x && r - x <= e
spec fn small(x: float) -> bool = -1.0e6 <= x && x <= 1.0e6

fn product(a: float, b: float) -> (p: float)
  requires small(a) && small(b)
  ensures is_finite(p) && near(real(p), real(a) * real(b), 1.12e-16 * abs_real(real(p)) + 1.0e-300)
= a * b

// 1 or -1 only when that is the sign of the exact a * b - c * d.
fn side(a: float, b: float, c: float, d: float) -> (s: int)
  requires small(a) && small(b) && small(c) && small(d)
  ensures s == 1 ==> real(a) * real(b) > real(c) * real(d)
  ensures s == -1 ==> real(a) * real(b) < real(c) * real(d)
{
  let det = product(a, b) - product(c, d);
  if det > 0.001 {
    1
  } else if det < -0.001 {
    -1
  } else {
    0  // too close to say
  }
}

fn main() {
  println(side(3.0, 2.0, 1.0, 5.0));  // 1
}
```

- **Reals exist in proofs only**: in `requires`, `ensures`, `assert`,
  invariants and ghosts, and as the type `real` of parameters and results
  of `spec fn`s, lemmas and axioms. `let r = real(x);` and a run-time
  parameter `r: real` are errors. `forall x: real ::` is not supported:
  state a lemma with a `real` parameter instead.
- **They do not mix** with ints and floats implicitly: write `real(a) <
  real(b)`. A float literal (or constant) beside a real is a real, and
  means the number the float holds: `real(x) <= 0.1` says the same as `x
  <= 0.1`, and `real(0.1) * 10.0 != 1.0`, since no double is one tenth.
- **No division**: multiply the other side (`r * b == a`), or multiply by
  a literal (`0.5`).
- **NaN and infinities**: `real(x)` of one is a number about which nothing
  is known. Say `is_finite(x)`, or bound `x`, beside it.
- **What is known of a rounded result** when a goal mentions reals: for
  `+` and `-`, it is within `|exact| * 2^-53` of the exact sum (`2^-24`
  for f32); for `*` and `/`, within that plus `2^-1074` (`2^-149`), the
  step between the smallest floats. These hold whenever the operands and
  the result are finite.
- **Whole formulas over bounded inputs** get their error worked out:
  [below](#bounded-inputs).

### Bounded inputs

When every input of a float expression has a constant lower and upper
bound, the checker computes, in exact arithmetic, an interval for the
result and how far it can be from the exact value of the formula. A
polynomial, a determinant or a dot product then needs no step-by-step
proof:

```tygin
spec fn near(r: real, x: real, e: real) -> bool = -e <= r - x && r - x <= e
spec fn unit(x: float) -> bool = -1.0 <= x && x <= 1.0

fn orient(ax: float, ay: float, bx: float, by: float, cx: float, cy: float) -> (d: float)
  requires unit(ax) && unit(ay) && unit(bx) && unit(by) && unit(cx) && unit(cy)
  ensures is_finite(d) && near(real(d), (real(bx) - real(ax)) * (real(cy) - real(ay)) - (real(by) - real(ay)) * (real(cx) - real(ax)), 1.0e-14)
= (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)

// Not near 1/w as a real (reals have no '/'): m * w is near a + b.
fn mean2(a: float, b: float, w: float) -> (m: float)
  requires unit(a) && unit(b) && 1.0 <= w && w <= 4.0
  ensures is_finite(m) && near(real(m) * real(w), real(a) + real(b), 1.0e-14)
= (a + b) / w

fn main() {
  println(orient(0.0, 0.0, 1.0, 0.0, 0.0, 1.0));  // 1.0
  println(mean2(0.5, 0.25, 2.0));                 // 0.375
}
```

Without reals in the goal the same intervals still say that a result is
finite and within its range: `is_finite(a * b * c)` for factors in
`-100.0..100.0`, or `x * x <= 1.0` for `x` in `-1.0..1.0`.

- **Where the bounds come from**: `requires`, conditions of an enclosing
  `if`, earlier `assert`s, and the goal's own premises, for floats as
  `lo <= x && x <= hi` (also through a spec fn like `unit`) or `fabs(x)
  <= c`, as `abs(real(x)) <= c` with a spec fn `abs` spelled `if x < 0.0
  { -x } else { x }` beside `is_finite(x)` (the real of an infinity is
  any number), and for ints converted with `to_float(i)`. A `let` keeps what is known of its value. A bound that
  is not a constant, or is stated only inside a `forall` (`a[k]` of an
  array), does not count.
- **Every input needs both bounds**; a divisor's bounds must exclude 0.
- **The error is a constant**, from the worst case of the inputs. A bound
  relative to the result (`1.12e-16 * abs(real(p))`, as in
  `std/predicates_float`) still takes the advice below, and so does a
  goal tighter than the worst case: the checker then gives a
  counterexample or runs out of time.
- **A division** is stated multiplied out, `m * w` against the exact
  numerator; the error then grows with the largest divisor.

For other error bounds, which are nonlinear and can exhaust the solver:
put each rounded operation in a small function whose `ensures` states its
error (like `product`), so callers see one fact per operation; state
errors as a multiple of the *computed* value, which the program can use;
add errors up in lemmas over reals alone; and give a large formula a name
with an [`opaque spec fn`](specs.md#opaque-spec-fns).
`examples/reals.tgn` has more.

## Float fields and payloads

A float (or f32) field of a record has a value the checker tracks, like
the contents of an int array field: construction records it, every read
of `r.x` gives the same value, a write `r.x = v` changes it, and
contracts, invariants and asserts name it by its path: `r.x`, `old(p.x)`
for a `&` parameter on entry, `b.pos.x` through a record field. So
vector code can say what it computes:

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

// A write through a '&' parameter reaches the caller, with what the
// 'ensures' says about it.
fn push_right(v: &vec2, d: float)
  requires d >= 0.0 && is_finite(d) && is_finite(v.x)
  ensures v.x >= old(v.x)
{
  v.x = v.x + d;
}

fn main() {
  let a = v2(1.0, 2.0);
  let b = v2(0.5, 0.5);
  var c = add(a, b);
  assert c.x == 1.5;  // 1.0 + 0.5 is exact
  push_right(c, 1.0);
  assert c.x >= 1.5;
  c.y = 0.0;
  println(f"({c.x}, {c.y})");  // (2.5, 0.0)
  free(a);
  free(b);
  free(c);
}
```

Since `==` is IEEE's, a field equals what was stored only if that was
not NaN: `ensures r.x == x` needs `!is_nan(x)` (or write `r.x == x ||
is_nan(x)`).

The rules are those of the record's other tracked parts:

- **Calls**: callers know a function's results and `&` parameters only
  through its contracts. A function that may write a `&` record (any of
  its fields) leaves the caller knowing nothing about its float fields
  but what the `ensures` says: state `ensures p.m == old(p.m)` for a
  field it keeps (true only when `p.m` is not NaN).
- **Branches** join a field's values; **loops** forget the float fields
  they write (directly, or by passing the record to a function that may
  write it), except what the invariant says, and keep the others.
- **Invariants**: `type particle requires mass > 0.0 { mass: float, ..
  }` is proved at construction and after every write to `mass`, and
  known at every read.
- **Enum payloads**: a float payload is part of the value. In a
  contract `s.r` is a `Circle`'s radius (state the variant beside it:
  `s == Circle ==> s.r >= 0.0`), and a `match` hands the value back;
  `o.value` of an `option[float]` is the float inside a `Some`.
- **Not tracked**: an extern struct in an array, if it holds a `str` (`a[i].x`
  is then fresh at each read), and in a generic, a field of type `T` is named only at the instance
  (`pair[float, int]`'s `p.a`), never in the generic's own contracts.

The standard library's [`std/vec3` and `std/mat4`](geometry.md) are
vectors and matrices whose contracts are written this way.

`examples/float_fields.tgn` has a 3D vector type with exact sums,
scaling in place, a particle with an invariant on its mass, a loop over
a field, shapes with float payloads and an `option[float]`.

## Conversions and math

| Built-in | Meaning |
|---|---|
| `to_float(i)` | The int `i` as a float (rounded to the nearest double above 2^53) |
| `float_bits(x)`, `float_from_bits(b)` | The 64 bits that store `x`, as a `u64`, and back; `f32_bits`, `f32_from_bits` for an f32 ([below](#the-bits-of-a-float)) |
| `to_int(x)` | Truncates toward zero; saturates at the int64 range (`1e300` gives `9223372036854775807`, `-1.0 / 0.0` gives `-9223372036854775808`); NaN gives 0. Never undefined behaviour. Exact for the checker: `0.0 <= x < 10.0` gives `0 <= to_int(x) < 10` |
| `sqrt(x)` | Square root (NaN for a negative `x`) |
| `floor(x)`, `ceil(x)` | Round down, round up (still floats; `to_int(floor(x))` rounds toward minus infinity) |
| `fabs(x)` | Absolute value |
| `pow(x, y)`, `exp(x)`, `log(x)` | Power, `e^x`, natural logarithm (NaN or an infinity where C gives one) |
| `sin(x)`, `cos(x)`, `tan(x)`, `atan2(y, x)` | Trigonometry, in radians ([ranges](#ranges-of-sin-cos-and-atan2) of all but `tan`) |
| `round(x)` | Nearest integral value, halves away from zero (`round(2.5)` is `3.0`) |
| `pi()` | The constant 3.14159... |
| `inf()`, `nan()` | +infinity and NaN (`-inf()` is -infinity); exact for the checker |
| `float_to_text(x)` | An owned `text` with the digits `print` would write (shortest round-trip); free it |
| `parse_float(t)` | Borrows a text; `maybe_float`: `IsFloat(value)` or `NotFloat`. Strict: the whole text must be an optional sign and then a decimal (digits, an optional `.digits` and an optional exponent: `3.25`, `-1e3`, `.5`), a C99 hex float (`0x1.8p3` is 12.0, `-0X1P-2`, `0xff`; the `p` exponent is optional), or `inf`, `infinity` or `nan` in any case (`-Inf`, `NaN`). No spaces, no `nan(...)`, and a number that overflows to infinity (`1e400`, `0x1p1024`) is `NotFloat`; what `print` writes always reads back as the same value |

All math built-ins take and return floats (an int is an error: write
`to_float(i)`) and link the program with `-lm`. `sqrt`, `floor`, `ceil`,
`fabs`, `round` and `pi` have a static meaning (above) and may be written
in contracts; `pow`, `exp`, `log` and the trigonometric functions are
runtime calls, with a range for `sin`, `cos` and `atan2` only. The names are reserved, so to call another libm function
or your own wrapper, bind it under another name:
`extern fn c_gamma(x: float) -> float = "tgamma"` ([Calling C](ffi.md)).

```tygin
fn main() {
  println(pow(2.0, 10.0));
  match parse_float("2.5") {
    IsFloat(v) => {
      println(round(v));
    }
    NotFloat => {
      println(0.0);
    }
  }
}
```

### std/math: acos, asin, atan, hypot, cbrt, fmod, trunc

`import "std/math"` adds more of libm, with contracts that say when a
result is NaN and where it lies otherwise:

| Function | NaN exactly when | Otherwise |
|---|---|---|
| `acos(x)` | not `-1.0 <= x <= 1.0` | `0.0 <= r && r <= pi()` |
| `asin(x)` | not `-1.0 <= x <= 1.0` | `-pi() / 2.0 <= r && r <= pi() / 2.0` |
| `atan(x)` | `x` is NaN | the same as `asin` |
| `hypot(x, y)` | (only if `x` or `y` is NaN) | `r >= 0.0`, and at least `fabs(x)` and `fabs(y)`; no overflow on the way |
| `cbrt(x)` | `x` is NaN | the sign of `x`, and no further from 0 than `x` or 1 |
| `fmod(x, y)` | `x` is infinite, `y` is 0, or one is NaN | exact: `fabs(r) < fabs(y)`, `fabs(r) <= fabs(x)`, the sign of `x` |
| `trunc(x)` | `x` is NaN | `ceil(x)` below 0, else `floor(x)` |
| `math_clamp(x, lo, hi)` | `x` is NaN | `lo <= r && r <= hi`; needs `lo <= hi` |

```tygin
import "std/math"

// Rounding can push a cosine just above 1, where acos is NaN.
fn angle(cosine: float) -> (r: float)
  requires !is_nan(cosine)
  ensures 0.0 <= r && r <= pi()
= acos(math_clamp(cosine, -1.0, 1.0))

fn main() {
  println(angle(1.0000000000000002));  // 0.0
  println(hypot(3.0, 4.0));            // 5.0
  println(fmod(-725.0, 360.0));        // -5.0
}
```

The values stay unknown, and the last digit of a result may differ
between C libraries. Trusted are only when a result is NaN and the bounds
of `fmod`; the other ranges are proved, by a clamp in Tygin.
`std/mathf` has the same functions for `f32`: `acosf`, `hypotf`,
`fmodf`, ..., with `to_f32(pi())` for `pi()`. Other functions of libm are
an `extern fn` away ([Calling C](ffi.md)).

### The bits of a float

`float_bits(x)` is the `u64` that stores a float and `f32_bits(x)` the
`u32` that stores an f32; `float_from_bits(b)` and `f32_from_bits(b)` go
back (the latter's `b` is proved to fit in a `u32`). Every bit pattern
survives the round trip, NaNs included. Binary formats (STL, glTF,
network packets) store floats this way; `put_f32` in
[`examples/math.tgn`](../../examples/math.tgn) writes one as bytes.

Of the bits only the range and the way back are known:
`f32_from_bits(f32_bits(x)) == x` is proved for an `x` that is not NaN,
and equal bits give equal floats. `0.0 == -0.0` although their bits
differ, so equal floats do not mean equal bits. `float_from_bits` and
`f32_from_bits` may stand in contracts, `float_bits` and `f32_bits` may
not. [`std/bytes`](text-and-files.md#numbers-as-bytes-stdbytes) writes
and reads floats in files.

## Time and randomness

| Built-in | Meaning |
|---|---|
| `now_ms()` | Milliseconds on a monotonic clock, `>= 0` (proved). For measuring durations; the starting point is unspecified |
| `now_ns()` | The same clock in nanoseconds, `>= 0` (proved): frame times, benchmarks |
| `wall_time_s()` | Unix time in seconds |
| `random_int(lo, hi)` | Uniform int in `[lo, hi)`. Needs `lo < hi` (proved at the call); the result is known to satisfy `lo <= r < hi`, so `a[random_int(0, n)]` is a safe index when `n > 0` |
| `random_float()` | Uniform float in `[0, 1)` (known: `0.0 <= r && r < 1.0`) |
| `seed_random(s)` | Fixes the generator's state, so a sequence repeats |
| `random_bytes(n)` | An owned `text(n)` of bytes from the system's secure generator, for tokens and keys. Needs `n >= 0` (proved at the call) |

The generator is seeded from the operating system on first use, and is
safe to call from any task (one atomic state shared by all; with a
seed and several tasks the interleaving, so the split of numbers between
tasks, is not fixed). It is not suitable for secrets: who sees a few
numbers can compute the next ones.

`random_bytes` is. Every byte comes from `getrandom` (Linux), `arc4random_buf`
(macOS) or `rand_s` (Windows), `seed_random` has no effect on it, and a
program that gets no bytes stops with status 2 and never goes on with weak
ones. A session token of 128 bits:

```tygin
import "std/hex"

fn token() -> text(32) {
  let raw = random_bytes(16);
  let r = hex_encode(raw);
  free(raw);
  r
}

fn main() {
  let t = token();
  println(len(t));  // 32
  free(t);
}
```

All of these work with and without
tasks. Clock values are unknown to the solver apart from `now_ms() >= 0` and
`now_ns() >= 0`.

## Printing

`print(x)` and `println(x)` write the shortest decimal that reads back as
the same double: `0.1 + 0.2` prints `0.30000000000000004`. An integral
value gets `.0` (`100.0`, `-0.0`); exponents are used from `1e16` up and
below `0.0001` (`1e+16`, `1e-05`). Infinities print as `inf` and `-inf`,
NaN as `nan`, which `parse_float` reads back, so every printed float
reads back as the same value (a NaN as a NaN).

## Float arrays

The contents of an `arr(float, n)` or `arr(f32, n)` are tracked like an
int array's: after `a[2] = 0.25` the checker knows `a[2] == 0.25` and
that the other elements are as before, and contracts, invariants, spec
fns (`a: arr(float)`), slices, ghosts, `old(a)`, `a[i := v]` and record
invariants speak about elements. A range proved once for all elements
holds at every read:

```tygin
spec fn all_in(a: arr(float), n: int, lo: float, hi: float) -> bool =
  forall k :: 0 <= k && k < n ==> lo <= a[k] && a[k] <= hi

// Every element ends up in 0..1; NaN becomes 0.
fn clamp_all(a: &arr(float, n))
  ensures all_in(a, n, 0.0, 1.0)
{
  for i in 0..n
    invariant all_in(a, i, 0.0, 1.0)
  {
    let x = a[i];
    a[i] = if !(x >= 0.0) { 0.0 } else if x > 1.0 { 1.0 } else { x };
  }
}

// So a palette of 256 entries needs no test at the read.
fn shade(a: &arr(float, n), i: int) -> (r: u8)
  requires 0 <= i && i < n && all_in(a, n, 0.0, 1.0)
= to_int(a[i] * 255.0)

fn main() {
  let a = arr_new(4, 0.5);
  a[1] = 7.0;
  a[2] = 0.0 / 0.0;
  clamp_all(a);
  println(shade(a, 1));  // 255
  println(shade(a, 2));  // 0
  free(a);
}
```

**NaN and `same_value`.** An element may be NaN, and NaN is not `==` to
itself, so code that only moves values cannot promise `r[k] == a[k]`:

```text
  = cannot prove: forall k :: 0 <= k && k < i + 1 ==> a[k] == v
  = counterexample: a = [0: nan, others: 2.0], i = 0, v = nan
  = NaN is not == to itself: exclude it with !is_nan(x), or write same_value(a, b), which is true of two NaNs
```

`same_value(x, y)`, in proofs only, says that `x` and `y` are the same
value, NaN included; on ints, bools and simple enums it is `==`, so a
generic contract (`same_value(r, v.data[i])` in `std/vec`) works for all
of them. It is also the way to state a computed element without asking
whether it is NaN: `ensures forall k :: 0 <= k && k < n ==>
same_value(p[k], old(p)[k] + v[k] * dt)`. From `same_value(x, y)` and
`!is_nan(x)` follows `x == y`. The model has one zero, so it does not
tell `0.0` from `-0.0`, and it has one NaN: the bits of two NaNs may
differ.

**Rounding under a `forall`.** A `forall` that computes (`r[k] == a[k] +
b[k]`) is proved with all the rounding facts about the sum. Used as a
*fact* it only names the sum: to use what is known of one element's sum
(its sign, its error), write that element's instance first:

```tygin
fn third(r: &arr(float, n), a: &arr(float, n), b: &arr(float, n)) -> (s: float)
  requires n > 3 && a[3] >= 0.0 && b[3] >= 0.0
  requires forall k :: 0 <= k && k < n ==> r[k] == a[k] + b[k]
  ensures s >= 0.0
{
  assert r[3] == a[3] + b[3];  // the sum of two non-negative floats
  r[3]
}
```

Arrays of C structs (`arr(vec3f, n)`) are tracked field by field, in the
same way: `p[k].x` ([Arrays of extern
structs](ffi.md#arrays-of-extern-structs)), and `same_value(p[k], q[k])`
compares whole structs. Rows of floats (`arr(arr(float), n)`) are tracked
too, cell by cell (`g[i][j]`); multisets (`perm`) are of ints. `examples/float_arrays.tgn` has a
checked input, a largest element, a rotation that keeps NaN, an f32
integration step and a record of samples.

## Where floats go

Everywhere other scalars go: `let` and `var` (with `let x: float = ...`
annotations), function parameters and results, tuples, `if` and `match`
results, record fields and enum payloads (`enum shape { Circle(r:
float), Rect(w: float, h: float) }`; their values are tracked, see
above), arrays (`arr(float, n)`, `arr_new(n, 0.0)`; their
[contents](#float-arrays) are tracked like an int array's), generic type arguments (`option[float]`, `id[T =
float](x)`) and channels (`channel[T = float](4)`, `sender[float]`).

`f32` goes in all the same places (`arr(f32, n)`, `option[f32]`,
`channel[T = f32](4)`, `T = f32`).

`examples/floats.tgn` has Newton's method, mean and variance, `argmax`,
shapes and points; `examples/float_facts.tgn` has contracts over floats
(clamping, bucketing with `to_int`, a root mean square that is never
negative, exact float counting); `examples/float_fields.tgn` has
vectors, a particle and shapes whose float fields are stated in
contracts; `examples/float_remainder.tgn` wraps angles and phases with
`%`.

## f32: 32-bit floats

`f32` is an IEEE 754 binary32 value, a C `float`: half the memory of a
`float` (`arr(f32, n)` is a buffer of C floats, as graphics and audio
libraries and file formats expect) with about 7 significant digits.
It is a type of its own: f32s and floats never mix implicitly, in code
and in contracts, just as ints and floats do not.

```tygin
fn scale(xs: &arr(f32, n), k: f32) requires !is_nan(k) {
  for i in 0..n {
    xs[i] = xs[i] * k;
  }
}

fn main() {
  let xs = arr_new(3, 0.5f32);
  scale(xs, 3.0f32);
  println(xs[0]);                 // 1.5
  let d = to_float(xs[1]) / 3.0;  // to a float: exact
  println(to_f32(d));             // 0.5, rounded to the nearest f32
  free(xs);
  println(0.1f32 + 0.2f32);  // 0.3: the f32 sum, printed as an f32
}
```

**Literals** carry the suffix `f32`: `1.5f32`, `2f32`, `1e-3f32`,
`1_000.5f32`. The digits are read straight into the nearest f32 (one
rounding, like C's `1.5f`); a literal beyond the largest f32 (about
`3.4028235e38`) is an error. A literal without the suffix is a `float`,
also next to an f32: `x * 2.0` with `x: f32` is an error whose note says
to write `2.0f32`. `tygin fmt` keeps the literal as written.

**Conversions** are explicit and named after the type they produce:

| Built-in | Meaning |
|---|---|
| `to_f32(x)` | A `float` or an int (or a `u64`) as an f32, rounded to the nearest f32: exact for integers up to `2^24 = 16777216` in magnitude; a float beyond the f32 range becomes an infinity; NaN stays NaN |
| `to_float(x)` | An f32 as a `float`: exact (every f32 is a double) |
| `to_int(x)` | Truncates toward zero, saturates, NaN is 0, as for floats |
| `f32_to_text(x)` | The digits `print` writes for the f32 (shortest round trip for an f32); free the text |
| `parse_f32(t)` | Borrows a text; `maybe_f32`: `IsF32(value)` or `NotF32`, with `parse_float`'s syntax, read straight into the nearest f32 |

The operators, `is_nan`, `is_finite`, and the math built-ins `sqrt`,
`floor`, `ceil`, `fabs`, `round`, `pow`, `exp`, `log`, `sin`, `cos`,
`tan` and `atan2` take f32s too and then return an f32 (all arguments of
one call have the same width), computed by C's float functions (`sqrtf`,
...) in single precision. `pi()` is a float: `to_f32(pi())` is the f32
nearest to pi. `inf_f32()` and `nan_f32()` are the f32 infinity and NaN
(`-inf_f32()`; `to_float(inf_f32()) == inf()`). There is no f32 `random_float`: write
`to_f32(random_float())` (which may round up to `1.0f32`).

**What the checker knows.** The model is the one above with binary32's
rounding: the error of a finite result is within `|a| * 2^-24 + 2^-149`,
rounding is infinite exactly from `2^128 - 2^103` (just above the
largest f32, `3.4028235e38`) on, a value that is already an f32 (an f32
literal, variable or rounded result) is a fixed point, and integers up
to `2^24` are exact. The subtraction fact and the ranges of `sin`, `cos`
and `atan2` hold for f32s too. So `count == to_f32(i)` is an invariant of a loop
that adds `1.0f32` up to 1000 times, but not beyond 16777216; and
`is_finite(x * x)` for `x <= 1e20f32` fails, where it holds for floats.
Rounding to f32 and to double are different functions to the checker:
nothing f32-specific is assumed of float arithmetic and the other way
round. `to_float(x)` of an f32 is exact; `to_f32(to_float(x)) == x` is
proved for a finite `x`. Counterexamples show f32 values the way an f32
prints (`x = 0.1`; a value the checker picked between two f32s is
shown with a `~`, as for floats).

**The C side.** An f32 is a C `float` and its arithmetic is single
precision: the generated C never mixes floats and doubles (the checker
rejects it), literals are C float literals (`0.1f`), the math built-ins
call libm's float functions, and printing widens exactly before calling
`snprintf`. On x86-64 (SSE) and arm64, `float` arithmetic has no excess
precision; with `-ffp-contract=off` (always passed) nothing is fused.
The tests in `examples/f32.tgn` check this at run time: ten additions of
`0.1f32` give `1.0000001`, where computing in double and rounding once
would give `1.0`.

At the [C boundary](ffi.md) an f32 is a C `float` everywhere: an extern
fn's parameter or result, an `arr(f32, n)` buffer (`const float *`), an
[extern struct](ffi.md#extern-struct) member (`extern struct vec2 { x:
f32, y: f32 }` is C's `{ float x, y; }`; its reads carry no static
value) and a [callback](ffi.md#callbacks-c-calling-tygin)'s parameter or
result. Prototypes are always declared, so nothing is promoted to
`double`.

**Printing** an f32 writes the shortest decimal that reads back as the
same f32 (`0.1f32` prints `0.1`, `to_float(0.1f32)` prints
`0.10000000149011612`), with the same rules as for floats otherwise
(`.0` on integral values, exponents from `1e16` and below `0.0001`,
`inf`, `nan`). f-text holes take f32s (`{x:.2}` too), and so do
`expect_eq` (both sides f32) and `black_box`.

`examples/f32.tgn` has a clamp, a histogram indexed by `to_int`, exact
counting, a record and an enum with f32 fields, and test fns that check
the C arithmetic.
