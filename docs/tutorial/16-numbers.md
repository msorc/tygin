# 16. Numbers: floats, fixed widths, overflow, randomness and time

**Goal:** compute with floating-point numbers, store compact integers
whose ranges are proved, decide when to prove that arithmetic never
overflows, and use random numbers and clocks.

Until now every number was an `int`: a value the checker knows
symbolically, as a mathematical integer, compiled to a C `int64_t`. This
chapter covers the rest of the number story, and where proofs stop.

## Floats

`float` is a 64-bit IEEE double. Literals need a digit on both sides of
the point (`1.5`, `0.25`, `2.0e10`), arithmetic is the usual IEEE
arithmetic, and the math functions you expect are built in (`sqrt`,
`pow`, `exp`, `log`, `sin`, `cos`, `atan2`, `floor`, `round`, `pi()`,
...). The checker knows float values the way the hardware computes
them, which is not the way algebra does:

> **Floats are IEEE doubles, also for the checker.** Comparisons with
> NaN are false, `inf` is above every number, and every `+ - * /` is
> rounded; the checker knows bounds of the rounding error but never
> assumes it away. Floats may appear in `requires`, `ensures`,
> invariants and `assert` (`requires x >= 0.0`), never as an array
> length, an index or a measure (convert with `to_int(x)`).

The ints around the floats are proved as usual:

```tygin
// Mean and standard deviation of some measurements.
fn mean(a: &arr(float, n)) -> float requires n > 0 {
  var s = 0.0;
  for x in a {
    s = s + x;
  }
  s / to_float(n)
}

fn stddev(a: &arr(float, n)) -> float requires n > 0 {
  let m = mean(a);
  var s = 0.0;
  for x in a {
    s = s + (x - m) * (x - m);
  }
  sqrt(s / to_float(n))
}

// The index of the largest value: whatever the comparisons give (NaN
// makes them all false), the index is proved in bounds.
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
  let temps = arr_new(5, 0.0);
  temps[0] = 21.5;
  temps[1] = 23.0;
  temps[2] = 19.25;
  temps[3] = 24.75;
  temps[4] = 22.0;
  let m = mean(temps);
  println(f"mean {m:.2}, stddev {stddev(temps):.3}");
  let hot = argmax(temps);
  println(f"warmest: day {hot} at {temps[hot]}");
  println(f"rounded: {to_int(round(m))}, as printed: {m}");
  println(0.1 + 0.2);
  free(temps);
}
```

```text
mean 22.10, stddev 1.807
warmest: day 3 at 24.75
rounded: 22, as printed: 22.1
0.30000000000000004
```

Things to notice:

- `s / to_float(n)`: ints and floats never mix implicitly. `to_float(i)`
  converts an int; `to_int(x)` truncates toward zero and *saturates*
  (a huge value gives the largest int64, NaN gives 0), so it is never
  undefined behaviour. The checker knows `to_int` exactly: from `0.0 <=
  x && x < 10.0` it knows `0 <= to_int(x) && to_int(x) < 10`, so a
  bounded float can pick an array slot.
- Division by `0.0` is allowed: IEEE gives an infinity or NaN, so there
  is nothing to prove. `inf()` and `nan()` name those values (`-inf()`
  for -infinity); the checker knows them exactly, so `inf() > 1.0e308`
  and `is_nan(inf() - inf())` are proved
  ([examples/float_specials.tgn](../../examples/float_specials.tgn)). `mean` still `requires n > 0`, because an
  average of nothing is a bug, not a NaN we want to print.
- In `argmax`, nothing is known about the elements, so nothing is known
  about `a[i] > a[best]`. That does not matter: whichever branch runs,
  `best` stays in `0..n`, and that is what the invariant and the
  `ensures` say.
- Printing: `print` writes the shortest decimal that reads back as the
  same double (hence `0.30000000000000004`), and integral values get a
  `.0`. In an f-string, `{m:.2}` fixes the number of decimals and
  `{x:8}` pads to a width.
- `parse_float(t)` reads a float from a text (also hex such as
  `0x1.8p1`, `inf` and `nan`) and gives `IsFloat(v)` or `NotFloat`;
  `float_to_text(x)` is the reverse.

`x % y` on floats is C's `fmod`: the remainder with the sign of `x`
(`-7.5 % 2.0` is `-1.5`), NaN for an infinite `x` or a zero `y`, so
there is nothing to prove; the checker knows it is smaller than `y` in
magnitude. Overflow checking does not apply to floats: float overflow
is a defined infinity.

## Fixed-width integers

Six integer types carry a range: `u8` (`0..255`), `u16`, `u32`, `i8`,
`i16` and `i32`. A `u8` is an `int` whose range is known, the way `nat`
is an `int` known to be `>= 0`:

- **Receiving** one (a parameter, a call result, a field, an array
  element) gives its range as a fact.
- **Storing** one (an argument, a result, a field, an annotated `let` or
  `var`, an array write) is an obligation: the value must be *proved*
  to fit.
- Arithmetic is ordinary int arithmetic: `a + b` on two `u8`s is an
  `int` that may be 510. Nothing wraps unless you ask.

Arrays of them are compact (`arr(u8, n)` is a `uint8_t` buffer), which
makes them the natural type for bytes, pixels and wire formats:

```tygin
// Fletcher-16: two running sums modulo 255, packed into 16 bits.
// Every range below is proved; nothing is tested at run time.
fn fletcher16(d: &arr(u8, n)) -> u16 {
  var s1: u8 = 0;
  var s2: u8 = 0;
  for x in d {
    s1 = (s1 + x) % 255;
    s2 = (s2 + s1) % 255;
  }
  s2 * 256 + s1
}

// Brighten a pixel value, saturating at the ends of the range.
fn brighten(v: u8, k: int) -> u8 requires -1000000 <= k && k <= 1000000 =
  if v + k > 255 { 255 } else if v + k < 0 { 0 } else { v + k }

fn main() {
  let msg = text_of("abcde");
  let d: arr(u8, 5) = arr_new(5, 0);
  for i in 0..5 {
    d[i] = byte_at(msg, i);  // a byte is known to be in 0..255
  }
  println(fletcher16(d));
  println(brighten(200, 100));
  println(brighten(200, -50));
  let n = 1000;
  println(wrap_u8(n));  // 1000 mod 256 = 232, on purpose
  if n <= 255 {
    println(to_u8(n));
  } else {
    println("too big for a byte");
  }
  free(d);
  free(msg);
}
```

```text
51440
255
150
232
too big for a byte
```

`var s1: u8` keeps its range across the loop: every assignment must fit,
and `(s1 + x) % 255` does (it is in `0..254`). The result `s2 * 256 +
s1` is at most `254 * 256 + 254`, which fits a `u16`; the checker does
that arithmetic for you. `brighten` needs no conversion either: in the
last branch `0 <= v + k <= 255` is a path fact.

Two built-ins per type make intent explicit:

| Built-in | Meaning |
|---|---|
| `to_u8(x)` | `x` itself, after proving it fits (use it after an `if`) |
| `wrap_u8(x)` | `x` modulo 256, on purpose: checksums, hashes, two's complement |

(and `to_u16`, `wrap_i32`, ... for the others). `arr_new` takes its
element type from the annotation (`let d: arr(u8, 5) = ...`) or from
`arr_new[T = u8](5, 0)`. For all 64
unsigned bits there is [`u64`](../language/overflow.md#u64-unsigned-64-bit-integers),
and for products too large for an int
[`i128`](../language/overflow.md#i128-signed-128-bit-integers).

A plain `var` set from a `u8` is a `u8` too: `var m = d[0];` keeps its
range through a loop without an invariant (each assignment must fit),
and `var m: int = d[0];` makes it an ordinary int.

## Bits

`& | ^ ~ << >> >>>` work on ints, with hex and binary literals for
masks, and each has a compound form (`flags |= 1 << k;`).
They bind tighter than comparisons and looser than arithmetic, so
`x & 1 == 0` means `(x & 1) == 0`:

```tygin
// Bit k of 'flags' says whether option k is on.
fn set(flags: int, k: int) -> int requires 0 <= k && k < 8 = flags | 1 << k
fn is_set(flags: int, k: int) -> bool requires 0 <= k && k < 8 =
  flags >> k & 1 == 1

// The checker knows x & 0xff exactly: it is wrap_u8(x).
fn low(x: int) -> u8 = x & 0xff

fn main() {
  var f = 0b0000_0001;
  f = set(f, 3);
  println(f);             // 9
  println(is_set(f, 3));  // true
  println(low(0x1234));   // 52
}
```

```text
9
true
52
```

A shift amount must be proved to be in `0..63` (C leaves other shifts
undefined), `x >> k` rounds down (`-7 >> 1` is `-4`), and `x & m` with a
mask `m` that is a variable is known to be in `0..m` when `m >= 0`,
which is what indexing a table with `h & (n - 1)` needs. `x >>> k` is a
logical shift: zeros come in from the left, so `-1 >>> 60` is 15 (on a
`u64` it is the same as `>>`).

## Overflow checking

The checker treats `int` as a mathematical integer while the program
computes in int64. A program that overflows at run time could still
verify, so every runtime `+ - * / %` is also checked to stay in int64,
and a failure is an error like any other. A file can opt out with a
header line: `overflow off` turns the check off, `overflow warn` makes
failures warnings that never fail the check. The flags
`--no-check-overflow` and `--warn-overflow` do the same for a whole run:

```sh
tygin check prog.tgn                    # possible overflows are errors
tygin check --warn-overflow prog.tgn    # ... warnings
```

Our `brighten` above takes `k: int`, so `v + k` can overflow when `k` is
near the int64 maximum:

```text
error: this '+' may overflow int64
  --> pixels.tgn:15:6
   |
15 |   if v + k > 255 { 255 } else if v + k < 0 { 0 } else { v + k }
   |      ^
  = every runtime result must fit in [-2^63, 2^63 - 1]
  = bound the operands with 'requires', an 'if' or, for what a loop computes, an invariant (for a counter: 0 <= c && c <= i); or let a 'checked fn' test the result at run time
  = cannot prove: v + k >= -9223372036854775808 && v + k <= 9223372036854775807
  = counterexample: k = 9223372036854775807, v = 1
```

The fixes are always one of: bound the inputs (a `requires`, or a
narrower type), test at run time and handle the big case, or carry a
bound through a loop invariant. This program verifies with every
overflow proved:

```tygin
// A sum of u32s fits as long as there are not too many of them.
fn total(a: &arr(u32, n)) -> (s: int)
  requires n <= 1_000_000
  ensures 0 <= s && s <= n * 4294967295
{
  var s = 0;
  for i, x in a invariant 0 <= s && s <= i * 4294967295 {
    s = s + x;
  }
  s
}

// The midpoint without computing lo + hi.
fn mid(lo: nat, hi: int) -> int requires lo <= hi = lo + (hi - lo) / 2

// A step of at most 32767 either way: every sum is small.
fn brighten(v: u8, k: i16) -> u8 =
  if v + k > 255 { 255 } else if v + k < 0 { 0 } else { v + k }

fn main() {
  let a: arr(u32, 3) = arr_new(3, 4_000_000_000);
  println(total(a));
  free(a);
  println(mid(9_000_000_000_000_000_000, 9_200_000_000_000_000_000));
  println(brighten(200, 100));
}
```

```text
12000000000
9100000000000000000
255
```

- `total`: each element is below 2^32 (it is a `u32`), and the invariant
  bounds the running sum by the number of elements seen. A million
  `u32`s fit easily; an unbounded number would not.
- `mid`: `lo + hi` could overflow for large inputs; `lo + (hi - lo) / 2`
  cannot, and the checker sees why.
- `brighten`: an `i16` step makes `v + k` small, with no `requires`.

Some programs are about something else and compute with unbounded ints
on purpose (a factorial demo: a factorial of 30 really does overflow).
Such a file starts with `overflow off`; code that handles untrusted
sizes, money or hashes should bound its arithmetic instead. Code written
when overflows were only warnings gets the old behaviour back with an
`overflow warn` line; the
[overflow page](../language/overflow.md#migrating-code-written-for-the-warning-default)
has the details.

## Randomness and time

| Built-in | Meaning |
|---|---|
| `random_int(lo, hi)` | uniform in `[lo, hi)`; needs `lo < hi` proved, and the result is known to be in range |
| `random_float()` | uniform in `[0, 1)` |
| `seed_random(s)` | makes the sequence repeatable |
| `now_ms()`, `now_ns()` | milliseconds, nanoseconds on a monotonic clock, known `>= 0` |
| `wall_time_s()` | Unix time in seconds |

Because `random_int`'s result is known to be in range, a random number
can index an array with no check:

```tygin
// Roll two dice many times and count the sums; estimate pi by throwing
// points at a square. seed_random makes the run repeatable.
fn main() {
  seed_random(42);
  let start = now_ms();
  let counts = arr_new(13, 0);
  for t in 0..6000
    invariant forall k :: 0 <= k && k < 13 ==> 0 <= counts[k] && counts[k] <= t
  {
    let s = random_int(1, 7) + random_int(1, 7);  // each in 1..6, proved
    counts[s] = counts[s] + 1;                    // so 2 <= s <= 12
  }
  for s in 2..13 {
    println(f"{s:2}: {counts[s]}");
  }
  free(counts);
  var inside = 0;
  let throws = 100_000;
  for t in 0..throws invariant 0 <= inside && inside <= t {
    let x = random_float();
    let y = random_float();
    if x * x + y * y < 1.0 {
      inside = inside + 1;
    }
  }
  let pi_est = 4.0 * to_float(inside) / to_float(throws);
  println(f"pi is about {pi_est:.2} (really {pi():.5})");
  let took = now_ms() - start;
  if took > 10_000 {
    println("that was slow");
  }
}
```

```text
 2: 145
 3: 327
 4: 525
 5: 679
 6: 860
 7: 991
 8: 833
 9: 659
10: 497
11: 316
12: 168
pi is about 3.14 (really 3.14159)
```

Without `seed_random` the generator is seeded from the operating system,
so each run differs. It is safe to call from any task, and not meant for
cryptography.

## When it goes wrong

Adding two bytes into a byte:

```
fn add(a: u8, b: u8) -> u8 = a + b
```

```text
error: postcondition may not hold
  --> bytes.tgn:1:30
  |
1 | fn add(a: u8, b: u8) -> u8 = a + b
  |                              ^
  = postcondition must hold for every value the function returns
  = cannot prove: a + b >= 0 && a + b <= 255
  = counterexample: a = 1, b = 255
```

The result type `u8` is a promise, proved like an `ensures`. Decide what
should happen above 255: return a `u16`, saturate (`brighten`), or wrap
on purpose (`wrap_u8(a + b)`).

Promising something about a float that IEEE does not give:

```
fn root(x: float) -> float ensures result >= 0.0 = sqrt(x)
```

```text
error: postcondition may not hold
  --> roots.tgn:1:36
  |
1 | fn root(x: float) -> float ensures result >= 0.0 = sqrt(x)
  |                                    ^
  = the 'ensures' clause must hold for every value the function returns
  = cannot prove: sqrt(x) >= 0.0
  = counterexample: x = -0.5
```

`sqrt` of a negative number is NaN, and NaN is not `>= 0.0`: add
`requires x >= 0.0` (written with a float literal; `x >= 0` is "'>=' on
float and int: ints and floats do not mix implicitly", with the note
"write the literal as a float: 0.0"). Counterexamples show floats as
`print` does, plus `nan`, `inf` and `-inf`; a value with a `~` in front
is not a double but an exact real the checker picked, so the
counterexample may come from rounding it does not know.

and mixing an int into float arithmetic (`0.5 * n` with `n: int`) says:

```text
error: '*' on float and int: ints and floats do not mix implicitly
  = convert the int with to_float(n), or the float with to_int(x) (truncates toward zero)
```

Forgetting the size bound in `total` shows up at the `+`:

```text
error: this '+' may overflow int64
  --> sums.tgn:7:9
  |
7 |     s = s + x;
  |         ^
  = every runtime result must fit in [-2^63, 2^63 - 1]
  = bound the operands with 'requires', an 'if' or, for what a loop computes, an invariant (for a counter: 0 <= c && c <= i); or let a 'checked fn' test the result at run time
  = cannot prove: s + x >= -9223372036854775808 && s + x <= 9223372036854775807
  = counterexample: s = 9223372032559808513, x = 4294967295
```

## Exercises

1. Print a Celsius-to-Fahrenheit table for 0, 10, ..., 40 degrees with
   one decimal, right-aligned.
2. Write `to_byte(x: int) -> u8` that saturates below 0 and above 255,
   without `to_u8` or `wrap_u8`.
3. Write `avg(a: u32, b: u32) -> u32`. Does it need a `requires` for
   its result to fit, and for `a + b` to fit in int64?
4. Write a Fisher-Yates `shuffle(a: &arr(int, n))` with `random_int` and
   prove (with `std/mset`, [chapter 15](15-specifications.md)) that it
   returns a permutation of its input.

<details><summary>Solution</summary>

```tygin
import "std/mset"

fn to_byte(x: int) -> u8 = if x < 0 { 0 } else if x > 255 { 255 } else { x }

fn avg(a: u32, b: u32) -> u32 = (a + b) / 2

// Fisher-Yates: every step swaps, so the result is a permutation.
fn shuffle(a: &arr(int, n)) ensures perm(a, old(a), n) {
  for i in 0..n invariant perm(a, old(a), n) {
    let j = random_int(i, n);  // i <= j < n
    swap(a, i, j);
  }
}

fn main() {
  for c in 0..5 {
    let f = to_float(c * 10) * 9.0 / 5.0 + 32.0;
    println(f"{c * 10:3} C = {f:5.1} F");
  }
  println(to_byte(-4));
  println(to_byte(300));
  println(avg(4_000_000_000, 4_294_967_295));
  seed_random(7);
  let a = arr_new(5, 0);
  for i in 0..5 {
    a[i] = i;
  }
  ghost let before = a;
  shuffle(a);
  assert perm(a, before, 5);
  for x in a {
    print(f"{x} ");
  }
  println();
  free(a);
}
```

```text
  0 C =  32.0 F
 10 C =  50.0 F
 20 C =  68.0 F
 30 C =  86.0 F
 40 C = 104.0 F
0
255
4147483647
2 1 0 4 3
```

`avg` needs no `requires`: `a + b` is computed as an int (up to about
2^33, far inside int64), and half of it fits a `u32`, so every overflow
proof of the program goes through.

</details>

## What's next

[Chapter 17](17-gradual-verification.md) is about code that is not
proved yet: runtime-checked operations, `checked fn`, `trusted fn`, and
a path from one to the other. Reference: [Floats](../language/floats.md),
[Integers: fixed widths and overflow](../language/overflow.md).
