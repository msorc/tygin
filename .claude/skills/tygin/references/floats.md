# Floats

```tygin
// float is a C double. The checker knows IEEE: NaN compares false,
// arithmetic is rounded (by a small error, never assumed zero).

fn clamp(x: float, lo: float, hi: float) -> (r: float)
  requires lo <= hi && !is_nan(x)  // a NaN x would come back unclamped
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

// to_int of a bounded float is a proved index.
fn slot(x: float) -> (k: int)
  requires 0.0 <= x && x < 4.0
  ensures 0 <= k && k < 4
= to_int(x)

fn variance(a: &arr(float, n)) -> float requires n > 0 {
  var s = 0.0;
  for i in 0..n invariant true {
    s = s + a[i];
  }
  let m = s / to_float(n);  // no implicit int -> float
  var v = 0.0;
  for i in 0..n invariant true {
    let d = a[i] - m;
    v = v + d * d;
  }
  v / to_float(n)
}

// Ints around floats are still proved: best stays in bounds.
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

fn main() {
  let xs = arr_new(4, 1.5);
  xs[3] = 3.5;
  println(variance(xs));  // 0.75
  println(argmax(xs));    // 3
  free(xs);
  println(sqrt(2.0));            // 1.4142135623730951
  println(to_int(floor(-2.5)));  // -3
  println(1.0 / 0.0);            // inf (no proof obligation)
  let counts = arr_new(4, 0);
  counts[slot(clamp(7.5, 0.0, 3.5))] = 1;
  println(counts[3]);  // 1
  free(counts);
}
```

- Floats may appear in `requires`, `ensures`, invariants and `assert`,
  with float literals (`x >= 0.0`; `x >= 0` mixes int and float). The
  checker knows: comparisons are IEEE (NaN: all false but `!=`;
  `-inf`/`inf` at the ends); `+ - * /` round with a small error, are
  monotone and exact on integers up to 2^53; `x / 0.0` written with
  the literal has the sign of `x` (`1.0 / 0.0` is +inf), but `1.0 / z`
  with `z == 0.0` is an infinity of unknown sign; `inf - inf`,
  `0.0 * inf`, `inf / inf` are NaN; `sqrt` of a negative is NaN, else `>= 0.0`; `floor`, `ceil`, `round`, `fabs`,
  `to_int` are exact; `pow`, `exp`, `log`, `tan` give no facts, `sin`,
  `cos`, `atan2` only their ranges (`let s = sin(x); assert fabs(s) <=
  1.0;` with `x` finite); for finite `a`, `b`, `a - b == 0.0` only when
  `a == b` (so `lo < hi` gives `hi - lo > 0.0`);
  `random_float()` is in `[0.0, 1.0)`. Float arrays are
  known like int arrays (`a[i] = v`, `old(a)[k]`, `a: arr(float)` in spec
  fns, record invariants). State moved values as `same_value(r[k],
  a[k])`: `==` is false for NaN, and the failure says so. A fact `forall k
  :: r[k] == a[k] + b[k]` gives no rounding facts at an index until you
  `assert r[3] == a[3] + b[3];`. A float is never an array length,
  index or measure (`'x' is a float: a float cannot be an index, a
  length or a measure`).
- Float (and f32) **fields and payloads carry their values**: `r.x` is
  what construction or the last `r.x = v` stored, the same at every
  read; contracts and invariants name it (`ensures r.x == a.x + b.x`,
  `old(p.x)`, `b.pos.x`, `type particle requires mass > 0.0 { mass:
  float }`, a payload `s == Circle ==> s.r >= 0.0`, `o.value` of an
  `option[float]`). Writes go through locals and `&` parameters; a
  function that writes a `&` record tells callers about its float fields
  only by `ensures` (`p.m == old(p.m)` for kept ones, which needs
  `!is_nan`), and a loop forgets the fields it writes except what the
  invariant says. NaN is not equal to itself: `ensures r.x == x` needs
  `requires !is_nan(x)` or `|| is_nan(x)`.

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

fn len2(v: &vec2) -> (r: float)
  ensures r >= 0.0 || is_nan(r)
= v.x * v.x + v.y * v.y

fn main() {
  let a = v2(3.0, 4.0);
  let b = v2(0.5, 0.0);
  var c = add(a, b);
  assert c.x == 3.5 && c.y == 4.0;
  c.y = 0.0;
  assert c.y == 0.0;
  println(len2(c));  // 12.25
  free(a);
  free(b);
  free(c);
}
```

- A counterexample prints floats like `print` (`nan`, `inf`, `1.5`); a
  `~` marks a real the checker picked that is not a double (the goal may
  still hold: rounding is known only by bounds).
- `x % y` on floats (and f32s) is C's `fmod`: sign of `x`, NaN for an
  infinite `x` or a zero `y` (nothing to prove, like `/`); known:
  `fabs(x % y) < fabs(y)`, `<= fabs(x)`, `x >= 0.0 ==> x % y >= 0.0`,
  the NaN cases; the same in contracts (`same_value(r, x % y)`).
  Infinity and NaN are built-ins, not literals: `inf()`, `-inf()`,
  `nan()` (`inf_f32()`, `nan_f32()`), exact in code and contracts
  (`ensures n == 0 ==> r == inf()`; `nan() == nan()` is false,
  `same_value(nan(), nan())` true); not usable in a `const`.
- Floats go in `var`s, fields, payloads, `arr(float, n)`, `option[float]`
  and `sender[float]`. `println` prints the shortest round-trip decimal
  (`0.30000000000000004`, `100.0`, `1e-05`).

### f32

```tygin
// f32 is a C float (IEEE single). Literals need the suffix f32; f32 and
// float never mix: to_f32(x) rounds a float or int, to_float(x) widens
// an f32 exactly.
fn mean32(a: &arr(f32, n)) -> f32 requires n > 0 && n <= 1000000 {
  var s = 0.0f32;
  for i in 0..n {
    s = s + a[i];
  }
  s / to_f32(n)
}

fn unit_clamp(x: f32) -> (r: f32)
  requires !is_nan(x)
  ensures 0.0f32 <= r && r <= 1.0f32
{
  if x < 0.0f32 {
    0.0f32
  } else if x > 1.0f32 {
    1.0f32
  } else {
    x
  }
}

fn main() {
  let xs = arr_new(3, 0.1f32);
  println(mean32(xs));       // 0.1
  println(to_float(xs[0]));  // 0.10000000149011612
  free(xs);
  println(unit_clamp(sqrt(2.0f32)));  // 1.0
  println(to_f32(0.1) == 0.1f32);     // true
}
```

- `x * 2.0` with `x: f32` is an error ("write the literal as an f32:
  2.0f32"); so is `x >= 0.0` in a contract. `to_f32(i)` is exact up to
  `2^24`; f32 overflows above `3.4028235e38` (`is_finite(x * x)` fails
  for `x <= 1e20f32`). Math built-ins (`sqrt`, `floor`, `fabs`, `pow`,
  ...) take and return f32s; `pi()` is a float (`to_f32(pi())`).
  `f32_to_text(x)`, `parse_f32(t)` (`IsF32(v)` / `NotF32`); `print`,
  f-texts, `expect_eq` show the shortest decimal for the f32 (`0.1`).
  `arr(f32, n)` is a C `float *` buffer in `extern fn`s.

- **`real(x)`** (proofs only) is the exact value of a float: `+ - *`, no `/`,
  never rounded. `real(a * b) - real(a) * real(b)` is a rounding error to
  bound. With constant bounds on every input (`-1.0 <= x && x <= 1.0`) the
  checker proves a whole formula's finiteness, range and error itself:
  `ensures near(real(r), real(a) * real(b) * real(c), 1.0e-12)`; state a
  quotient multiplied out, `real(m) * real(w)` near the numerator. Spec fns and
  lemmas take `float`, `f32` and `real` parameters.
- `x - 1.0 >= 0.0` does not follow from `x >= 0.0`; `x + y >= 0.0` does from
  both non-negative; a clamp needs `!is_nan(x)`.
- An `arr(vec3f, n)` (extern structs) is known field by field: `p[k].x`,
  `old(p)[k].pos.x`, `same_value(p[k], old(p)[k])`, also `same_value(o.value,
  s)`, `same_value(r.at, old(r.at))`.
- `parse_float(t)` reads decimal, hex (`0x1.8p3`), `inf` and `nan`;
  `random_int(lo, hi)` needs `lo < hi` proved.

- **Math**: `import "std/math"` (f32: `std/mathf`, names `acosf`, ...):
  `acos`, `asin`, `atan`, `hypot`, `cbrt`, `fmod`, `trunc`,
  `math_clamp(x, lo, hi)`; ensures give ranges and when a result is NaN
  (`acos(math_clamp(c, -1.0, 1.0))` is in `0.0..pi()` for a non-NaN `c`).
