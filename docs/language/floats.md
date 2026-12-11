# Floats

`float` is a 64-bit IEEE 754 double (C `double`). Floats are for
measurements, averages and geometry: values the program computes with,
not values it proves things about.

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
| `+ - * /`, unary `-` | IEEE arithmetic. Division by zero is allowed and gives an infinity or NaN, so there is nothing to prove |
| `< <= > >= == !=` | a `bool` (NaN compares unequal to everything, itself included) |
| `%` | not for floats: write `x - y * floor(x / y)` |

Ints and floats never mix implicitly: `1.5 * n` with `n: int` is an
error that says to write `1.5 * to_float(n)`.

## Opaque to the solver

The checker tracks a static index for every `int` and `bool`; a float
has none. So:

- A float carries no facts, and a float comparison gives a `bool` the
  solver knows nothing about: after `let b = x < 2.0;`, `assert b;`
  fails even when `x` is `1.0`. An `if` on a float comparison still
  works as code; its branches just learn nothing.
- Floats cannot appear in static expressions: `requires`, `ensures`,
  `invariant`, `assert`, array lengths and indices are over ints and
  bools only (`'x' is a float: floats are opaque to the solver`).
- Floats are never indices: `a[x]` and `arr_new(x, 0)` with a float `x`
  are errors; convert with `to_int(x)` first.
- `--check-overflow` does not apply to floats (they overflow to
  infinity, which is defined behaviour).

Proofs about the ints around the floats work as usual: in `argmax` below,
the comparison is opaque, but `best` is still proved in bounds.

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
| `to_int(x)` | Truncates toward zero; saturates at the int64 range (`1e300` gives `9223372036854775807`, `-1.0 / 0.0` gives `-9223372036854775808`); NaN gives 0. Never undefined behaviour. The checker knows only that the result is in the int64 range |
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
`to_float(i)`), give no facts about their results, and link the program
with `-lm`. The names are reserved, so to call another libm function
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
| `random_float()` | Uniform float in `[0, 1)` |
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
shapes and points.
