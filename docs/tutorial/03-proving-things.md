# 3. Proving things

**Goal:** understand how the checker reasons, so that you can predict
what it can prove, read its counterexamples, and help it with
`assert`, lemmas and termination measures when it cannot.

## The checker's notebook

Picture the checker walking through a function body with a notebook of
*facts*. At the start, the notebook holds the `requires` clauses and
what the parameter types say (`x: nat` gives `x >= 0`). Every `let`
adds a fact (`let y = x + 1;` gives `y == x + 1`). Every call adds the
callee's `ensures`. Whenever something must be true (an array index,
a divisor, a callee's `requires`, an `assert`, the function's own
`ensures`), the checker asks Z3: *do the facts in the notebook imply
this goal?*

- If yes, the goal is proved, and it costs nothing at run time.
- If no, Z3 finds values that satisfy every fact but break the goal:
  the **counterexample**. Tygin reports it, then assumes the goal
  anyway and keeps going, so one run shows you every independent
  problem.

Most of the skill in writing Tygin is making sure the right facts are
in the notebook at the right place.

## Path facts: `if`, `&&` and `||`

Conditions put facts into the notebook *for the code they guard*:

- In `if c { A } else { B }`, `A` is checked with `c` as a fact and `B`
  with `!c`. After the `if`, facts learned in each branch survive as
  "if `c` then ...".
- In `p && q`, `q` is checked knowing `p`. In `p || q`, `q` is checked
  knowing `!p`. That is why `months > 0 && monthly(principal, months) >= 100`
  is fine even though `monthly` requires `months > 0`.
- An `else if` chain accumulates: in the third branch, both earlier
  tests failed.

Here is an instalment checker that uses all three:

```tygin
// Instalment plans: path facts at work.
fn monthly(principal: nat, months: int) -> (m: int)
  requires months > 0
  ensures m * months <= principal
= principal / months

fn describe(principal: nat, months: int) {
  if months > 0 && monthly(principal, months) >= 100 {
    // here: months > 0, and the instalment is at least 100
    println("instalments allowed");
  } else if months <= 0 || principal == 0 {
    println("nothing to split");
  } else {
    assert months > 0;  // the first two tests failed, so this follows
    println("instalments too small");
  }
}

fn main() {
  describe(120_000, 12);
  describe(0, 12);
  describe(500, 12);
}
```

```text
instalments allowed
nothing to split
instalments too small
```

Notice that the third branch knows `months > 0` without ever having
tested it alone: the second test, `months <= 0 || principal == 0`, was
false, so `months > 0` follows. Z3 does this kind of reasoning for you.

## `assert`: asking the checker a question

`assert P;` proves `P` from the notebook and then adds it as a fact. It
is erased from the compiled program, so it costs nothing. Use it for
two things:

1. **Documenting** a fact a reader might not see, as in `describe`.
2. **Debugging** a failed proof. When a goal fails and you do not see
   why, add `assert`s for the facts you think hold, one step at a time,
   just before it. The first `assert` that fails is where your belief
   and the checker's notebook part ways.

An `assert` cannot call runtime functions (`assert f(x) > 0;` is an
error): bind the result with `let` first.

## Reading counterexamples

A counterexample is a story: "if the inputs were these, your goal would
be false". Take a retry policy that doubles a delay until it reaches a
limit:

```text
fn backoff(delay: nat, limit: nat) -> int decreases limit - delay {
  if delay >= limit { delay } else { backoff(2 * delay, limit) }
}
```

(`decreases` is explained below; it asks the checker to prove the
recursion ends.) The checker says:

```text
error: cannot show this recursive call terminates
  --> backoff.tgn:2:38
  |
2 |   if delay >= limit { delay } else { backoff(2 * delay, limit) }
  |                                      ^
  = at each recursive call the 'decreases' measure must be >= 0 and shrink: its value for the call, limit - 2 * delay, must be less than its value on entry, limit - delay
  = cannot prove: limit - delay >= 0 on entry, and limit - 2 * delay for this call < limit - delay on entry
  = counterexample: delay = 0, limit = 1
  = the measure limit - delay is 1 on entry and still 1 for this call (limit - 2 * delay)
  = each recursive call must pass arguments that make the measure smaller, or the call must be on a path that stops recursing
```

The counterexample `delay = 0` is a real bug: doubling 0 gives 0, and
the retry loop would spin forever. The fix is a precondition,
`requires delay >= 1`. A good habit: before changing anything, plug the
counterexample into your code by hand and see what happens.

## Termination: `decreases`

A recursive function may loop forever unless you say why it does not.
`decreases e` gives a *measure*, an int expression over the
parameters. At every recursive call the checker proves that the measure
is `>= 0` on entry and strictly smaller for the call. Since a
non-negative int cannot shrink forever, the recursion ends.

```tygin
// Number of decimal digits.
fn digits(n: nat) -> (d: int) ensures d >= 1 && d <= n + 1 decreases n {
  if n < 10 { 1 } else { 1 + digits(n / 10) }
}

// Greatest common divisor, by Euclid.
fn gcd(a: nat, b: nat) -> int decreases b {
  if b == 0 { a } else { gcd(b, a % b) }
}

// Exponential backoff, fixed: the delay starts at 1 or more. The bound on
// 'limit' keeps '2 * delay' from overflowing.
fn backoff(delay: nat, limit: nat) -> int
  requires delay >= 1 && limit <= 1000000000
  decreases limit - delay
{
  if delay >= limit { delay } else { backoff(2 * delay, limit) }
}

fn main() {
  println(digits(2026));
  println(gcd(84, 36));
  println(backoff(100, 5000));
}
```

```text
4
12
6400
```

Termination matters for more than avoiding hangs: a function's
`ensures` is assumed at every call, including the recursive ones, and
that reasoning (induction) is only sound if the recursion ends. A
function without `decreases` is allowed, but Tygin proves only that
*if* it returns, its `ensures` holds.

### Lexicographic measures

Sometimes no single number shrinks. A kitchen timer counts down
minutes, and when the minutes reach 0 it takes an hour and resets the
minutes to 59. The minutes grow at that step, but the hours shrink.
`decreases h, m` compares the pair like words in a dictionary: the
first component that changes must shrink (and be `>= 0`), and later
ones may then do anything.

```tygin
// Counts the minute ticks of a timer set to h hours and m minutes.
// 'checked': h has no bound, so each '1 +' is tested for overflow at run
// time. Termination is still proved.
checked fn ticks(h: nat, m: nat) -> int decreases h, m {
  if m > 0 {
    1 + ticks(h, m - 1)
  } else if h > 0 {
    1 + ticks(h - 1, 59)
  } else {
    0
  }
}

fn main() {
  println(ticks(1, 30));
}
```

```text
90
```

The order matters. With `decreases m, h` the second call fails, and
the message shows the pair on both sides:

```text
  = the measure (m, h) is (0, 1) on entry and (59, 0) for this call ((59, h - 1))
```

### Mutual recursion

Functions that call each other in a cycle form a *recursive group*.
Either all of them have `decreases` or none does, and every call inside
the group must shrink the measure:

```tygin
fn is_even(n: nat) -> bool decreases n {
  if n == 0 { true } else { is_odd(n - 1) }
}

fn is_odd(n: nat) -> bool decreases n {
  if n == 0 { false } else { is_even(n - 1) }
}

fn main() {
  println(is_even(10));
}
```

[Chapter 8](08-lists-and-recursion.md) uses this for trees whose nodes
hold lists of trees.

## Lemmas: proofs you write as code

Z3 is very good at linear arithmetic (sums, comparisons, constants
times variables) and reasonable at simple products. With *nonlinear*
arithmetic (variables times variables) mixed with `%` or `/`, it may
give up:

```text
error: assertion may not hold
  --> pack.tgn:2:11
  |
2 |   assert (n * n * n - n) % 3 == 0;
  |           ^
  = 'assert' is checked at compile time and erased from the program
  = cannot prove: (n * n * n - n) % 3 == 0
  = the solver ran out of time (5s) without an answer: the goal may hold, but it is too hard as stated
  = break it into steps the solver can take one at a time: 'assert' the intermediate facts, call a lemma for the hard part, or state a 'forall' only over the range you use
```

The fact is true for every `n >= 0` (it is the product
`(n - 1) * n * (n + 1)` of three consecutive numbers), but proving it
needs induction, which Z3 does not do by itself. A **lemma** is a
function whose `ensures` is the theorem and whose body is the proof:

```tygin
lemma cube_minus(n: nat)
  ensures (n * n * n - n) % 3 == 0
  decreases n
{
  if n > 0 {
    cube_minus(n - 1);  // the fact for n - 1: the induction hypothesis
  }
}

// Items are packed three to a box; a cube of n * n * n items, minus one
// row of n, always fills whole boxes.
fn boxes(n: nat) -> int requires n <= 1000000 {
  cube_minus(n);  // now (n * n * n - n) % 3 == 0 is a fact
  assert (n * n * n - n) % 3 == 0;
  (n * n * n - n) / 3
}

fn main() {
  println(boxes(4));
}
```

```text
20
```

How the proof works: for `n == 0` the fact is immediate. For `n > 0`,
calling `cube_minus(n - 1)` puts the fact for `n - 1` into the
notebook, and from it Z3 can do the remaining step (the difference
between the two is `3 * n * (n - 1)`, a multiple of 3). The `decreases
n` makes this a valid induction: lemmas *must* terminate, otherwise a
lemma could "prove" anything by calling itself.

Rules for lemmas:

- A lemma is erased: it produces no code, and calling it only adds its
  `ensures` to the facts at that point.
- It may call only earlier lemmas and itself (or lemmas it is mutually
  recursive with, all with `decreases`), so proofs cannot go in
  circles.
- It cannot call runtime functions, allocate or print.

When a step is simply hard for Z3 rather than needing induction, an
`assert` of an intermediate equation often suffices; lemmas are for
facts you want to reuse or that need induction.

### Axioms

`axiom name(params) requires P ensures Q` states a fact *without* a
proof. The checker trusts it, so a wrong axiom makes the checker accept
wrong programs. Keep axioms few, small and obviously true, and prefer a
lemma whenever you can prove the fact.

```tygin
axiom mul_nonneg(a: int, b: int) requires a >= 0 && b >= 0 ensures a * b >= 0
```

## Division and overflow at a glance

Two kinds of obligation come from arithmetic:

- **Division by zero.** Every `/` and `%` needs its divisor proved
  `!= 0` ("possible division by zero"). Division truncates toward zero,
  as in C, and the checker uses exactly that rule (`-7 / 2 == -3`).
- **Overflow.** The checker treats ints as mathematical integers, and
  at run time they are 64-bit, so it also proves that no runtime
  arithmetic leaves the int64 range:

  ```text
  error: this '*' may overflow int64
    --> cart.tgn:1:46
    |
  1 | fn cart_total(price: int, qty: int) -> int = price * qty
    |                                              ^
    = every runtime result must fit in [-2^63, 2^63 - 1]
    = bound the operands with 'requires', an 'if' or, for what a loop computes, an invariant (for a counter: 0 <= c && c <= i); or let a 'checked fn' test the result at run time
    = cannot prove: price * qty >= -9223372036854775808 && price * qty <= 9223372036854775807
    = counterexample: price = -9223372036854775807, qty = 2
  ```

  Bounding the inputs (`requires 0 <= price && price <= 1_000_000_000`
  and the same for `qty`) fixes it. Where there is no natural bound, a
  `checked fn`, like `ticks` above, tests the result at run time and
  stops the program if it does not fit ([Gradual
  verification](../language/gradual.md#overflow)). A file that starts
  with `overflow off` skips these proofs (`overflow warn` makes them
  warnings).
  [Chapter 16](16-numbers.md) covers overflow checking and fixed-width
  integers in depth.

## When it goes wrong

| Message | Usual cause and fix |
|---|---|
| `assertion may not hold` with a counterexample | A fact is missing from the notebook: a caller's `ensures`, a branch condition, or a precondition. Add `assert`s step by step to find the gap |
| `the solver gave up` / `ran out of time` | Nonlinear arithmetic or quantifiers. Split the step with an `assert` of an intermediate equation, or call a lemma |
| `cannot show this recursive call terminates` | The measure does not shrink on some path. The counterexample is the path's inputs; either fix the call or add a `requires` ruling the case out |
| A recursive group where only some functions have `decreases` | Give every member a measure, or none |

A goal that is shown to be *false* everywhere (say `assert v == 6;` when
`v` is 5) is reported and **not** assumed afterwards, since assuming it
would make everything after it trivially true.

## Exercises

1. Write `fn power_of_two_at_least(n: nat) -> (p: int) ensures p >= n
   && p >= 1` that doubles 1 until it reaches `n`, using a helper with
   `decreases`.
2. Without running it: does `fn half_down(n: nat) -> int decreases n {
   if n == 0 { 0 } else { half_down(n / 2) } }` verify? Check your
   answer with `tygin check`.
3. Write a lemma `lemma sq_mono(a: nat, b: nat) requires a <= b ensures
   a * a <= b * b` and use it in `main` with `assert`. (Z3 may prove the
   `assert` without the lemma; the exercise is to write a lemma that
   verifies.)
4. A conference is `d` days of `s` sessions. Write `fn sessions(d: nat,
   s: nat) -> int` with `decreases d, s` that counts sessions by
   recursion on days and sessions, like `ticks`.

<details><summary>Solution</summary>

1. The helper's measure is `n - p`, which shrinks because `p >= 1`
   doubles to something bigger.

```tygin
fn grow(p: int, n: nat) -> (r: int)
  requires 1 <= p && p <= 1000000000 && n <= 500000000
  ensures r >= n && r >= 1
  decreases n - p
{
  if p >= n { p } else { grow(2 * p, n) }
}

fn power_of_two_at_least(n: nat) -> (p: int)
  requires n <= 500000000
  ensures p >= n && p >= 1
= grow(1, n)

fn main() {
  println(power_of_two_at_least(1000));
}
```

```text
1024
```

2. It verifies: for `n > 0`, `n / 2 < n` and `n >= 0`.

3. and 4.:

```tygin
lemma sq_mono(a: nat, b: nat)
  requires a <= b
  ensures a * a <= b * b
{
  assert a * a <= a * b;
  assert a * b <= b * b;
}

// 'checked': the count has no bound, so '1 +' is tested at run time.
checked fn sessions(d: nat, s: nat, per_day: nat) -> int decreases d, s {
  if s > 0 {
    1 + sessions(d, s - 1, per_day)
  } else if d > 0 {
    sessions(d - 1, per_day, per_day)
  } else {
    0
  }
}

fn main() {
  sq_mono(3, 7);
  assert 3 * 3 <= 7 * 7;
  println(sessions(2, 0, 4));  // two days of four sessions
}
```

```text
8
```

</details>

## What's next

[Chapter 4](04-arrays-and-loops.md) brings arrays, where every index is
proved in bounds, and loops, where the facts you need afterwards go
into an `invariant`.

Reference: [Proofs](../language/proofs.md),
[Indexed types: path facts](../language/indexed-types.md#path-facts),
[Integers and overflow](../language/overflow.md),
[Diagnostics](../diagnostics.md).
