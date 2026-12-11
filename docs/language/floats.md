# Floats

`float` is a 64-bit IEEE 754 double (C `double`). Floats are for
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
There is no literal for infinity or NaN; write `1.0 / 0.0` and
`0.0 / 0.0`. `tygin fmt` keeps a literal as written.

## Operators

| Operator | On floats |
|---|---|
| `+ - * /`, unary `-` | IEEE arithmetic, rounded to nearest. Division by zero is allowed and gives an infinity or NaN, so there is nothing to prove |
| `< <= > >= == !=` | a `bool` (NaN compares unequal to everything, itself included) |
| `is_nan(x)`, `is_finite(x)` | a `bool`: NaN; neither NaN nor infinite |
| `%` | not for floats: write `x - y * floor(x / y)` |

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
  0.0` and `inf / inf` are NaN; `x / 0.0` is an infinity whose sign the
  checker does not know, since it depends on the sign of the zero).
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
- **Functions**: `fabs`, `floor`, `ceil`, `round`, `to_int` and `pi()`
  are exact. `sqrt(x)` is NaN below zero and otherwise a value that is
  at least 0, monotone, `sqrt(0.0) == 0.0`, `sqrt(1.0) == 1.0`, between
  1 and `x` above 1 and between `x` and 1 below. `to_float(i)` is `i`
  rounded. `pow`, `exp`, `log`, `sin`, `cos`, `tan` and `atan2` give a
  float about which nothing is known (C's results for them are not
  correctly rounded). `random_float()` is known to be in `[0.0, 1.0)`.
- Float fields of records, payloads and array elements carry no facts:
  each read is some float, as with untracked `int` fields.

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

`--check-overflow` does not apply to floats (they overflow to infinity,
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
model.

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

## Conversions and math

| Built-in | Meaning |
|---|---|
| `to_float(i)` | The int `i` as a float (rounded to the nearest double above 2^53) |
| `to_int(x)` | Truncates toward zero; saturates at the int64 range (`1e300` gives `9223372036854775807`, `-1.0 / 0.0` gives `-9223372036854775808`); NaN gives 0. Never undefined behaviour. Exact for the checker: `0.0 <= x < 10.0` gives `0 <= to_int(x) < 10` |
| `sqrt(x)` | Square root (NaN for a negative `x`) |
| `floor(x)`, `ceil(x)` | Round down, round up (still floats; `to_int(floor(x))` rounds toward minus infinity) |
| `fabs(x)` | Absolute value |
| `pow(x, y)`, `exp(x)`, `log(x)` | Power, `e^x`, natural logarithm (NaN or an infinity where C gives one) |
| `sin(x)`, `cos(x)`, `tan(x)`, `atan2(y, x)` | Trigonometry, in radians |
| `round(x)` | Nearest integral value, halves away from zero (`round(2.5)` is `3.0`) |
| `pi()` | The constant 3.14159... |
| `float_to_text(x)` | An owned `text` with the digits `print` would write (shortest round-trip); free it |
| `parse_float(t)` | Borrows a text; `maybe_float`: `IsFloat(value)` or `NotFloat`. Strict: the whole text must be an optional sign, digits, an optional `.digits` and an optional exponent (`3.25`, `-1e3`); no spaces, hex, `inf`/`nan`, or values that overflow |

All math built-ins take and return floats (an int is an error: write
`to_float(i)`) and link the program with `-lm`. `sqrt`, `floor`, `ceil`,
`fabs` and `round` have a static meaning (above); `pow`, `exp`, `log`
and the trigonometric functions give no facts about their results. The names are reserved, so to call another libm function
or your own wrapper, bind it under another name:
`extern fn c_gamma(x: float) -> float = "tgamma"` ([Calling C](ffi.md)).

```tygin
fn main() {
  println(pow(2.0, 10.0));
  let t = text_of("2.5");
  match parse_float(t) {
    IsFloat(v) => { println(round(v)); }
    NotFloat => { println(0.0); }
  }
  free(t);
}
```

## Time and randomness

| Built-in | Meaning |
|---|---|
| `now_ms()` | Milliseconds on a monotonic clock, `>= 0` (proved). For measuring durations; the starting point is unspecified |
| `wall_time_s()` | Unix time in seconds |
| `random_int(lo, hi)` | Uniform int in `[lo, hi)`. Needs `lo < hi` (proved at the call); the result is known to satisfy `lo <= r < hi`, so `a[random_int(0, n)]` is a safe index when `n > 0` |
| `random_float()` | Uniform float in `[0, 1)` (known: `0.0 <= r && r < 1.0`) |
| `seed_random(s)` | Fixes the generator's state, so a sequence repeats |

The generator is seeded from the operating system on first use, and is
safe to call from any task (one atomic state shared by all; with a
seed and several tasks the interleaving, so the split of numbers between
tasks, is not fixed). It is not suitable for cryptography. These work with and without
tasks. Clock values are unknown to the solver apart from `now_ms() >= 0`.

## Printing

`print(x)` and `println(x)` write the shortest decimal that reads back as
the same double: `0.1 + 0.2` prints `0.30000000000000004`. An integral
value gets `.0` (`100.0`, `-0.0`); exponents are used from `1e16` up and
below `0.0001` (`1e+16`, `1e-05`). Infinities print as `inf` and `-inf`,
NaN as `nan`.

## Where floats go

Everywhere other scalars go: `let` and `var` (with `let x: float = ...`
annotations), function parameters and results, tuples, `if` and `match`
results, record fields and enum payloads (`enum shape { Circle(r:
float), Rect(w: float, h: float) }`), arrays (`arr(float, n)`,
`arr_new(n, 0.0)`; element values are not tracked, like `str`
elements), generic type arguments (`option[float]`, `id[T =
float](x)`) and channels (`channel[T = float](4)`, `sender[float]`).

`examples/floats.tgn` has Newton's method, mean and variance, `argmax`,
shapes and points; `examples/float_facts.tgn` has contracts over floats
(clamping, bucketing with `to_int`, a root mean square that is never
negative, exact float counting).
