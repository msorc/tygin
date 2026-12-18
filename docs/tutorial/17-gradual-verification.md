# 17. Gradual verification: from unproved to proved

**Goal:** run code before it is fully proved without giving up memory
safety, and then turn it into verified code one step at a time.

Every program so far was proved before it compiled. That is the goal,
but it is a lot to ask of code you are porting, prototyping or still
designing. Tygin gives such code three ways in, from the safest to the
loudest:

| Tool | What is not proved | What keeps it safe |
|---|---|---|
| `try_get`, `try_set`, `try_div` | the index or divisor | the operation tests it and tells you |
| `checked fn` (or a `checked` file) | array indices, divisors, `match` coverage, overflow, shift amounts, conversions and fixed-width stores, built-in bounds, plain callee `requires` | a runtime check wherever the proof failed |
| `trusted fn` (+ `assume`) | its own `ensures` and result type | **you** vouch for them |

## Checked operations

Three built-ins test their own precondition at run time, so they need
no proof and work in any function:

```tygin
// Prices by product id; requests may name ids that do not exist.
fn price_or(prices: &arr(int, n), id: int, d: int) -> int = match try_get(prices, id) {
  Just(p) => p,
  Nothing => d,
}

fn main() {
  let prices = arr_new(4, 100);
  prices[2] = 250;
  let wanted = arr_new(3, 2);
  wanted[1] = 7;
  wanted[2] = -1;
  for id in wanted {
    println(f"product {id}: {price_or(prices, id, -1)}");
  }
  if !try_set(prices, 9, 1) {
    println("no product 9: nothing written");
  }
  match try_div(price_or(prices, 2, 0), 0) {
    Just(q) => println(q),
    Nothing => println("cannot split among 0 buyers"),
  }
  free(wanted);
  free(prices);
}
```

```text
product 2: 250
product 7: -1
product -1: -1
no product 9: nothing written
cannot split among 0 buyers
```

- `try_get(a, i)` gives `maybe[T]`: `Just(a[i])` when `i` is in bounds,
  else `Nothing`.
- `try_set(a, i, v)` writes when `i` is in bounds and returns whether it
  did.
- `try_div(a, b)` is `Just(a / b)`, or `Nothing` for `b == 0` (and for
  the one overflowing quotient, `INT64_MIN / -1`).

These are not "unsafe" in any sense: the program decides what happens
in the bad case. They also carry facts: under `Just(v)` the checker
knows `v == a[i]`, and where the index *is* proved the `Nothing` arm
can be left out. `maybe` is a separate enum from `option`; one `match`
turns it into a `result` so `?` can take over ([chapter 10](10-errors.md)).

## A migration story

Here is a function as you might port it from another language: count
exam scores into buckets of ten, and average them.

```
// Bucket b counts the scores from 10 * b to 10 * b + 9.
fn histogram(scores: &arr(int, n), buckets: &arr(int, m)) {
  var i = 0;
  while i < n {
    let b = scores[i] / 10;
    buckets[b] = buckets[b] + 1;
    i = i + 1;
  }
}

fn average(scores: &arr(int, n)) -> int {
  var s = 0;
  var i = 0;
  while i < n {
    s = s + scores[i];
    i = i + 1;
  }
  s / n
}
```

As a plain `fn` it does not compile; there are six proof failures
(the notes of the two overflow errors are shortened here):

```text
error: array index may be out of bounds
  --> scores.tgn:5:20
  |
5 |     let b = scores[i] / 10;
  |                    ^
  = 'scores' has length n
  = cannot prove: 0 <= i && i < n
  = counterexample: i = -1, n = 0

error: array index may be out of bounds
  --> scores.tgn:6:13
  |
6 |     buckets[b] = buckets[b] + 1;
  |             ^
  = 'buckets' has length m
  = cannot prove: 0 <= b && b < m
  = counterexample: b = -1, m = 0

error: this '+' may overflow int64
  --> scores.tgn:6:25
  |
6 |     buckets[b] = buckets[b] + 1;
  |                         ^
  = counterexample: b = 0, buckets = [others: 9223372036854775807]

error: this '+' may overflow int64
  --> scores.tgn:15:9
   |
15 |     s = s + scores[i];
   |         ^
  = counterexample: i = 0, s = 9223372036854775807, scores = [others: 1]

error: array index may be out of bounds
  --> scores.tgn:15:20
   |
15 |     s = s + scores[i];
   |                    ^
  = 'scores' has length n
  = cannot prove: 0 <= i && i < n
  = counterexample: i = -1, n = 0

error: possible division by zero
  --> scores.tgn:18:7
   |
18 |   s / n
   |       ^
  = cannot prove: n != 0
  = counterexample: n = 0

6 error(s)
```

### Step 1: `checked fn`

Put `checked` before each `fn` (or a line `checked` alone at the top of
the file, which makes every `fn` in it checked). In a checked fn the
checker still tries every proof; when the proof of an **index**, a
**divisor**, a **`match`'s coverage**, an **overflow**, a **shift
amount**, a **conversion** (`to_u8(x)`, `to_int` of a `u64`, ...), a
value **stored** into a fixed-width element, field or var, a built-in's
bounds (`slice`, `arr_new`, ...) or a callee's plain **`requires`**
fails, that one operation gets a runtime check instead of an error.
Proved operations cost nothing.

```tygin
// Bucket b counts the scores from 10 * b to 10 * b + 9.
checked fn histogram(scores: &arr(int, n), buckets: &arr(int, m)) {
  var i = 0;
  while i < n {
    let b = scores[i] / 10;
    buckets[b] = buckets[b] + 1;
    i = i + 1;
  }
}

checked fn average(scores: &arr(int, n)) -> int {
  var s = 0;
  var i = 0;
  while i < n {
    s = s + scores[i];
    i = i + 1;
  }
  s / n
}

fn main() {
  let scores = arr_new(5, 0);
  scores[0] = 72;
  scores[1] = 95;
  scores[2] = 38;
  scores[3] = 100;
  scores[4] = 64;
  let buckets = arr_new(11, 0);
  histogram(scores, buckets);
  for b in 0..11 {
    print(f"{buckets[b]} ");
  }
  println();
  println(average(scores));
  free(buckets);
  free(scores);
}
```

```text
0 0 0 1 0 0 1 1 0 1 1
73
```

`tygin audit` lists where the checks went:

```text
$ tygin audit scores.tgn
scores.tgn:5:20: runtime: histogram: bounds of scores[i]
scores.tgn:6:13: runtime: histogram: bounds of buckets[b]
scores.tgn:6:25: runtime: histogram: overflow of buckets[b] + 1
scores.tgn:15:9: runtime: average: overflow of s + scores[i]
scores.tgn:15:20: runtime: average: bounds of scores[i]
scores.tgn:18:7: runtime: average: divisor n
6 entries: 6 runtime
```

Exactly the six failures from before. The program is memory-safe: change
`scores[1]` to `150` and it stops cleanly instead of writing past
`buckets`:

```text
tygin: runtime check failed at scores.tgn:6:13: index 15 is out of bounds for length 11
```

with **exit status 4** (output printed so far is flushed first). An
overflow of one of the sums would stop the program the same way.
Everything that is not an operation's own precondition is still proved in
a checked fn and is an error if it fails: its own `ensures`, written
invariants, the parts of a callee's `requires` that do not exist at run
time (array contents, quantifiers), termination with `decreases`,
linearity.

### Step 2: let loops carry their bounds

Replace the `while` loops with `for i in 0..n`. A `for` loop knows `0 <=
i < n` in its body, so two checks disappear; the audit now lists only:

```text
scores.tgn:5:13: runtime: histogram: bounds of buckets[b]
scores.tgn:5:25: runtime: histogram: overflow of buckets[b] + 1
scores.tgn:12:9: runtime: average: overflow of s + scores[i]
scores.tgn:14:7: runtime: average: divisor n
```

### Step 3: say what the inputs must be

The checks on `buckets[b]` and `n` are real questions about the inputs:
is every score in `0..100`, so its bucket exists? Is the array non-empty?
The answer belongs in the contract, and one runtime test at the edge of
the program establishes it, as in [chapter 15](15-specifications.md). The
two overflow checks go away with a loop invariant each: after `i` scores
the sum is at most `100 * i` (and `n` has a limit), and no counter that
started at 0 is above `i`:

```tygin
// A score is valid when it is between 0 and 100.
spec fn valid(a: arr(int), n: int) -> bool =
  forall k :: 0 <= k && k < n ==> 0 <= a[k] && a[k] <= 100

// The one runtime test, at the edge: its answer carries the fact.
fn all_valid(scores: &arr(int, n)) -> (ok: bool)
  ensures ok ==> valid(scores, n)
{
  var ok = true;
  for i in 0..n invariant ok ==> valid(scores, i) {
    if scores[i] < 0 || scores[i] > 100 {
      ok = false;
    }
  }
  ok
}

// Bucket b counts the scores from 10 * b to 10 * b + 9. After i scores no
// counter is above i, so the '+ 1' cannot overflow.
fn histogram(scores: &arr(int, n), buckets: &arr(int, 11))
  requires valid(scores, n)
  requires forall b :: 0 <= b && b < 11 ==> buckets[b] == 0
{
  for i in 0..n
    invariant forall b :: 0 <= b && b < 11 ==> 0 <= buckets[b] && buckets[b] <= i
  {
    let b = scores[i] / 10;
    buckets[b] = buckets[b] + 1;
  }
}

fn average(scores: &arr(int, n)) -> int
  requires n > 0 && n <= 1000000 && valid(scores, n)
{
  var s = 0;
  for i in 0..n invariant 0 <= s && s <= 100 * i {
    s = s + scores[i];
  }
  s / n
}

fn main() {
  let scores = arr_new(5, 0);
  scores[0] = 72;
  scores[1] = 95;
  scores[2] = 38;
  scores[3] = 100;
  scores[4] = 64;
  if all_valid(scores) {
    let buckets = arr_new(11, 0);
    histogram(scores, buckets);
    for b in 0..11 {
      print(f"{buckets[b]} ");
    }
    println();
    println(average(scores));
    free(buckets);
  } else {
    println("a score is out of range");
  }
  free(scores);
}
```

With these in place, the audit shows no `runtime` entries in the two
functions, so `checked` is dropped: they are now ordinary, fully
verified functions. The bucket array's length became part of the type
(`&arr(int, 11)`), and a caller that passes the wrong size, or
unvalidated scores, is rejected at compile time instead of stopping at
run time.

That is the whole method: **checked first, then invariants and
`requires` until `tygin audit` shows no checks, then drop `checked`.** Each
step is a working program.

## `trusted fn`: a contract you vouch for

Sometimes the code is right, the contract is right, and the proof is
just out of reach for now (nonlinear arithmetic is the usual case). A
`trusted fn` is a checked fn whose **own contract is not proved**:

```tygin
// The integer square root. The loop invariant only bounds r, so the
// 'ensures' is not proved: callers take it on trust.
trusted fn isqrt(x: nat) -> (r: int)
  requires x <= 1000000000000
  ensures r >= 0 && r * r <= x && x < (r + 1) * (r + 1)
{
  var r = 0;
  while (r + 1) * (r + 1) <= x
    invariant 0 <= r && r <= 1000000
    decreases x - r
  {
    r = r + 1;
  }
  r
}

// Lay out n cells on a square grid just big enough to hold them.
fn grid_side(n: nat) -> (s: int)
  requires n <= 1000000000000
  ensures s >= 0 && s * s >= n
{
  let r = isqrt(n);
  if r * r == n { r } else { r + 1 }
}

fn main() {
  println(isqrt(17));
  println(grid_side(17));
  println(grid_side(16));
}
```

```text
4
5
4
```

Exactly what is trusted, and nothing more:

1. its `ensures` clauses, and
2. the indices of its result type (`-> int(x + 1)`, `-> arr(int, k)`),
   which are a contract in the same way.

Everything else in the body is treated as in a checked fn: indices,
divisors, `match` coverage, overflow, shift amounts, conversions,
fixed-width stores, `slice` bounds and the plain `requires` of callees
get runtime checks where unproved, and **every
other obligation is still proved**: the rest of the `requires` of
functions it calls, record invariants, enum `where` clauses, loop
invariants you write, termination, linearity. A trusted fn cannot break
memory safety inside itself or inside the functions it calls.

What it *can* break is its callers. They rely on its `ensures` as an
axiom: if `isqrt` claimed `r < 10` and returned 10, a caller indexing a
table of length 10 with it would compile without a check and read out
of bounds. So keep trusted fns small, state only what you are sure of,
and grep for them in review (`grep -n 'trusted fn\|assume'`).

### `assume`

Inside a trusted fn, `assume e;` adds a fact without proof. It removes
the runtime checks that fact would have needed:

```
trusted fn at(a: &arr(int, n), i: int) -> int {
  assume 0 <= i && i < n;
  a[i]  // no runtime check: the fact was assumed
}
```

`assume` is allowed nowhere else, so every unproved fact in a program
sits in a function marked `trusted`. A lemma cannot use it (an `axiom`
states a fact openly instead).

### The last step: proving the trusted fn

Trust is a debt. Revisit it: often the proof is one invariant away. For
`isqrt`, the loop keeps `r * r <= x`, and the exit condition gives the
other half:

```tygin
fn isqrt(x: nat) -> (r: int)
  requires x <= 1000000000000
  ensures r >= 0 && r * r <= x && x < (r + 1) * (r + 1)
{
  var r = 0;
  while (r + 1) * (r + 1) <= x
    invariant 0 <= r && r <= 1000000 && r * r <= x
    decreases x - r
  {
    r = r + 1;
  }
  r
}

fn main() {
  println(isqrt(17));
}
```

With `trusted` gone, the program has no unproved facts left.

## A checklist for migrating code

1. Make it compile: `checked fn` on what does not verify (or a
   `checked` line for the whole file); `try_get` and friends where bad
   input is expected and has a sensible answer.
2. Test it ([chapter 19](19-testing-and-tooling.md)): runtime checks
   that fire in tests show where your assumptions are wrong.
3. Use `for` loops and add invariants; `tygin audit` tracks
   progress.
4. Move validation to the edges (`fn valid(...) -> (ok: bool) ensures ok
   ==> P`), and add `requires P` inside.
5. Drop `checked` once a function has no checks left.
6. Use `trusted` only for contracts you are sure of and cannot prove
   yet, and come back to them.

## When it goes wrong

A trusted fn still has to respect the contracts of what it calls. This
one takes the middle of an array and averages it; `average` needs a
non-empty array of valid scores:

```
spec fn scores(a: arr(int), n: int) -> bool =
  forall k :: 0 <= k && k < n ==> 0 <= a[k] && a[k] <= 100

fn average(a: &arr(int, n)) -> int
  requires n > 0 && n <= 1000000 && scores(a, n)
{ ... }

trusted fn middle_average(a: &arr(int, n)) -> (r: int) ensures r >= 0 {
  let m = slice(a, 1, n - 1);
  let r = average(m);
  free(m);
  r
}
```

The `slice` bounds and `n > 0` are not proved, but they are plain
conditions on values the program has: they become runtime checks. The
third part is about the contents of `m`, which exist only in the proof,
so it stays an error, and the message says why:

```text
error: precondition of 'average' may not hold
  --> middle.tgn:13:11
   |
13 |   let r = average(m);
   |           ^
  = 'average' (line 3) requires forall k :: 0 <= k && k < n ==> 0 <= a[k] && a[k] <= 100 (part of n > 0 && n <= 1000000 && (forall k :: 0 <= k && k < n ==> 0 <= a[k] && a[k] <= 100))
  = this part cannot become a runtime check: it has a quantifier ('forall' or 'exists')
  = cannot prove: forall k :: 0 <= k && k < n - 1 - 1 ==> 0 <= m[k] && m[k] <= 100
  = counterexample: n = 3, m = [others: -1]
  = 'middle_average' is a trusted fn: only its own 'ensures' and result type are trusted, and indices, divisors, 'match' coverage, overflow, shift amounts, conversions, fixed-width stores, built-in bounds and callee 'requires' over plain argument values become runtime checks; this must still be proved (or stated with 'assume')
```

`requires n >= 3 && scores(a, n)` fixes it (the scores of `m` follow
from those of `a`) and removes the runtime checks of `slice` and `n >
0`; `n <= 1000000` is still tested, until `requires n <= 1000002` says
so too. Note
also what is *not* reported: `ensures r >= 0` is never proved, and
nothing would say so if it were false. That is the trust, and why the
example is wrong to use it: a plain `fn` would have proved the
`ensures` or rejected it with a counterexample.

## Exercises

1. Write `safe_mean(a: &arr(int, n)) -> maybe[int]` with `try_div`, so
   an empty array gives `Nothing`.
2. This checked fn still has runtime checks. Find them with `tygin audit`, then
   make a verified `fn` with a `requires` instead:

   ```
   checked fn largest_first(a: &arr(int, n), k: int) -> int {
     var best = a[0];
     for i in 1..k {
       if a[i] > best {
         best = a[i];
       }
     }
     best
   }
   ```

3. A colleague marked ceiling division as trusted:
   `trusted fn div_up(a: nat, b: int) -> (r: int) requires b > 0 &&
   a + b <= 1000000 ensures r * b >= a && r * b < a + b = (a + b - 1) / b`.
   Is the trust needed?

<details><summary>Solution</summary>

`for i in 1..k` gives `1 <= i < k`, but nothing relates `k` to `n`, and
`a[0]` needs `n > 0`: the audit shows checks for `a[0]` and `a[i]`, and
`requires 0 < k && k <= n` removes both. For exercise 3, just remove
`trusted`: the solver proves the contract on its own. Always try that
first.

```tygin
fn div_up(a: nat, b: int) -> (r: int)
  requires b > 0 && a + b <= 1000000
  ensures r * b >= a && r * b < a + b
= (a + b - 1) / b

// 'checked': the sum may overflow, so it is tested at run time.
checked fn safe_mean(a: &arr(int, n)) -> maybe[int] {
  var s = 0;
  for x in a {
    s = s + x;
  }
  try_div(s, n)
}

fn largest_first(a: &arr(int, n), k: int) -> int requires 0 < k && k <= n {
  var best = a[0];
  for i in 1..k {
    if a[i] > best {
      best = a[i];
    }
  }
  best
}

fn main() {
  println(div_up(10, 3));
  let a = arr_new(4, 6);
  a[2] = 9;
  match safe_mean(a) {
    Just(m) => println(m),
    Nothing => println("empty"),
  }
  println(largest_first(a, 3));
  let none = arr_new(0, 0);
  match safe_mean(none) {
    Just(m) => println(m),
    Nothing => println("empty"),
  }
  free(none);
  free(a);
}
```

```text
4
6
9
empty
```

</details>

## What's next

[Chapter 18](18-ffi.md) crosses the other trust boundary: calling C,
where contracts are trusted the same way as a trusted fn's. Reference:
[Gradual verification](../language/gradual.md).
