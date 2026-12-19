# 4. Arrays and loops

**Goal:** work with arrays whose every index is proved in bounds, write
loops the checker can follow (`while` with `invariant` and `decreases`,
counted `for`), and state facts about array contents with `forall` and
`old(a)`.

## Arrays

`arr(T, n)` is an array of `n` elements of type `T` on the heap. The
length `n` is an index, like the `n` in `int(n)`: it is part of the
type, so the checker always knows how long an array is.

```tygin
fn main() {
  let week = arr_new(7, 0);  // arr(int, 7): seven zeros
  week[2] = 310;             // proved: 0 <= 2 < 7
  println(week[2] + len(week));
  free(week);  // every array is freed exactly once
}
```

```text
317
```

- `arr_new(n, v)` makes `n` copies of `v` and needs `n >= 0` proved.
- `a[i]` reads and `a[i] = v` writes. **Every index is proved** to be
  in `0 <= i < n`; the compiled C has no bounds checks at all.
- `len(a)` is the length.
- `free(a)` releases the array. An array is a *linear* value: it must
  be used up exactly once, and forgetting `free` is a compile error.
  [Chapter 5](05-ownership.md) is all about that; for now, free what
  you allocate.

Elements are ints, bools, strs, enums and a few more (see the
reference). For int, bool and simple-enum arrays the checker also tracks the
*contents*: after `week[2] = 310;` it knows `week[2] == 310`.

## Borrowing: `&arr`

A function that only works *on* an array, without taking it over,
borrows it with `&`:

```tygin
fn total(sales: &arr(int, n)) -> int
```

`n` is not declared anywhere: as in chapter 2, it is a universal index,
"whatever the length of the argument is". Inside the body `n` can be
used in code too, and means `len(sales)`. The caller keeps ownership,
so it still has to free the array afterwards. A borrowed array can be
read and written, but not freed.

## Loops

### `for i in lo..hi`

The counted loop runs `i = lo, lo + 1, ..., hi - 1`. Inside the body
the checker knows `lo <= i && i < hi`, which is exactly what array
indexing needs:

```tygin
fn total(sales: &arr(int, n)) -> int {
  var s = 0;
  for i in 0..n {
    s += sales[i];  // in bounds: 0 <= i < n
  }
  s
}
```

`i` is immutable (the loop steps it), the bounds are computed once,
and the loop always terminates, so there is nothing else to prove.

### `while` with an invariant

For loops that do not count from `lo` to `hi`, there is `while`. Here
the checker needs your help, and the reason is worth understanding.

A loop may run any number of times, so the checker cannot simply
follow it like straight-line code. Instead it checks the body **once,
for an arbitrary iteration**:

1. It proves each `invariant` when the loop is reached.
2. It *forgets* everything about the vars the body assigns, and
   assumes only the invariant (and the loop condition, inside the
   body).
3. It checks the body, then proves the invariant again at its end, and
   that the `decreases` measure shrank and is `>= 0`.
4. After the loop it knows the invariant and the negated condition,
   **and nothing else** about the vars the loop changed.

So the invariant is the loop's only memory. Whatever you need inside
the body or after the loop must be in it. Here is the index of the best
sales day, where the `ensures` says exactly what "best" means:

```tygin
// A week of sales, in euros.
fn total(sales: &arr(int, n)) -> int
  requires n <= 1000
  requires forall k :: 0 <= k && k < n ==> 0 <= sales[k] && sales[k] <= 1000000
{
  var s = 0;
  for i in 0..n invariant 0 <= s && s <= 1000000 * i {
    s += sales[i];
  }
  s
}

// Index of the best day: the ensures says exactly what "best" means.
fn best_day(sales: &arr(int, n)) -> (b: int)
  requires n > 0
  ensures 0 <= b && b < n
  ensures forall k :: 0 <= k && k < n ==> sales[k] <= sales[b]
{
  var b = 0;
  var i = 1;
  while i < n
    invariant forall k :: 0 <= k && k < i ==> sales[k] <= sales[b]
    decreases n - i
  {
    if sales[i] > sales[b] {
      b = i;
    }
    i += 1;
  }
  b
}

fn main() {
  let week = arr_new(7, 0);
  week[0] = 120;
  week[1] = 90;
  week[2] = 310;
  week[3] = 150;
  week[4] = 280;
  week[5] = 400;
  week[6] = 60;
  println(total(week));
  let b = best_day(week);
  println(b);
  println(week[b]);  // in bounds: best_day's ensures
  free(week);
}
```

```text
1410
5
400
```

Read the invariant as a description of the loop's progress: no day seen
so far beats day `b`. After the loop, `i == n`, so it becomes the
`ensures`.

That `i` stays in range (`1 <= i && i <= n`) and that `b` is one of the
days already seen (`0 <= b && b < i`) are invariants too, and the proof
needs them. But such bookkeeping the checker [finds
itself](../language/loops.md#what-you-need-not-write): you may write it,
and need not. What the loop *computes* is yours to say.

`forall k :: P ==> Q` is a quantifier: "for every int `k`, if `P` then
`Q`". It lives only in proofs. Always guard it with a range, as here;
Z3 handles guarded quantifiers well.

`decreases n - i` proves termination, as for recursion in chapter 3:
the distance left must shrink on every iteration. Count *up* with
`decreases n - i`, not `decreases i`.

### `for` with invariants

A `for` loop takes `invariant` clauses too, and they work the same way
with one convenience: after the loop they hold **at `i == hi`**. (The
checker proves them on entry with `i == lo` and at the end of the body
for `i + 1`.)

```tygin
// Caps every day at 'limit' (a refund policy, say).
fn cap(sales: &arr(int, n), limit: int)
  ensures forall k :: 0 <= k && k < n ==> sales[k] <= limit
{
  for i in 0..n invariant forall k :: 0 <= k && k < i ==> sales[k] <= limit {
    if sales[i] > limit {
      sales[i] = limit;
    }
  }
}
```

The invariant says "the days before `i` are capped". At `i == n` it is
the `ensures`.

### Variants of `for`

| Loop | Runs |
|---|---|
| `for i in lo..hi` | `lo, lo+1, ..., hi-1` |
| `for i in lo..hi rev` | `hi-1, hi-2, ..., lo` |
| `for i in lo..hi step k` | `lo, lo+k, ...` while `i < hi` (`k > 0` proved) |
| `for x in a` | every element of `a`, `x` a copy |
| `for i, x in a` | the same, with the index `i` |
| `for x in l` | every element of a list ([chapter 8](08-lists-and-recursion.md)) |
| `for x in it` | every item of an iterator ([chapter 12](12-collections-and-std.md#walking-with-iterators)) |

`rev` and `step` combine (`for i in 0..7 rev step 2` gives 6, 4, 2, 0).
`for x in a` hides the index, so invariants cannot mention it; use
`for i, x in a` when they need to. The body may write into `a` (`x` was
read before), but not free it.

### `break` and `continue`

`break;` leaves the innermost loop and `continue;` goes on to the next
iteration. After a loop with `break`s the checker knows: *either* the
loop ended normally (invariant plus negated condition), *or* it left at
one of the breaks (with whatever was known there). So a `break` does
not need to re-establish the invariant; a `continue` does, and must
shrink the measure.

## Array contents and `old(a)`

Contracts can talk about contents. In a function that borrows an array
and writes it, `old(a)` is the contents **on entry**, so an `ensures`
can relate the new contents to the old:

```tygin
// First day whose sales reach the target, or -1.
fn first_hit(sales: &arr(int, n), target: int) -> (d: int)
  ensures d == -1 || (0 <= d && d < n && sales[d] >= target)
{
  var d = -1;
  for i, x in sales invariant d == -1 {
    if x >= target {
      d = i;
      break;  // here sales[i] >= target, and d == i
    }
  }
  d
}

// Caps every day at 'limit'.
fn cap(sales: &arr(int, n), limit: int)
  ensures forall k :: 0 <= k && k < n ==> sales[k] <= limit
{
  for i in 0..n invariant forall k :: 0 <= k && k < i ==> sales[k] <= limit {
    if sales[i] > limit {
      sales[i] = limit;
    }
  }
}

// Adds a bonus to every day; old(sales) is the contents on entry.
// 'checked': x + bonus may overflow, so it is tested at run time.
checked fn add_bonus(sales: &arr(int, n), bonus: int)
  ensures forall k :: 0 <= k && k < n ==> sales[k] == old(sales)[k] + bonus
{
  for i, x in sales
    invariant forall k :: 0 <= k && k < i ==> sales[k] == old(sales)[k] + bonus
    invariant forall k :: i <= k && k < n ==> sales[k] == old(sales)[k]
  {
    sales[i] = x + bonus;
  }
}

fn main() {
  let week = arr_new(7, 100);
  week[2] = 310;
  week[5] = 400;
  println(first_hit(week, 300));
  println(first_hit(week, 1000));
  cap(week, 350);
  assert week[5] <= 350;  // from cap's ensures
  add_bonus(week, 10);
  for x in week {
    print(x);
    print(" ");
  }
  println();
  for i in 0..7 rev step 2 {
    print(i);
  }
  println();
  free(week);
}
```

```text
2
-1
110 110 320 110 110 360 110 
6420
```

Things to notice:

- `add_bonus` needs **two** invariants: one for the part already done,
  and one saying the rest is untouched. Without the second, the checker
  would forget what `sales[i]` was when the loop writes it, because a
  loop forgets everything about an array it writes except what the
  invariant says.
- A function that writes a borrowed array tells its callers what it
  did only through its `ensures`. After `cap(week, 350)`, `main` knows
  `week[5] <= 350` and nothing else about the contents.
- `first_hit` uses `break` to stop early: on the break path `d == i`
  and `sales[i] >= target`; on the normal exit the invariant gives
  `d == -1`.

## When it goes wrong

This file has three classic loop mistakes (the errors below leave out
the sums that may overflow):

```text
fn growth(sales: &arr(int, n)) -> int {
  var g = 0;
  for i in 0..n {
    g = g + sales[i + 1] - sales[i];
  }
  g
}

fn best_day(sales: &arr(int, n)) -> (b: int)
  requires n > 0
  ensures forall k :: 0 <= k && k < n ==> sales[k] <= sales[b]
{
  var b = 0;
  var i = 1;
  while i < n decreases n - i {
    if sales[i] > sales[b] {
      b = i;
    }
    i = i + 1;
  }
  b
}

fn count_zero_days(sales: &arr(int, n)) -> int {
  var i = 0;
  var c = 0;
  while i < n decreases n - i {
    if sales[i] == 0 {
      c = c + 1;
      continue;
    }
    i = i + 1;
  }
  c
}
```

```text
error: array index may be out of bounds
  --> loops.tgn:4:19
  |
4 |     g = g + sales[i + 1] - sales[i];
  |                   ^
  = 'sales' has length n
  = cannot prove: 0 <= i + 1 && i + 1 < n
  = counterexample: i = 0, n = 1

error: postcondition may not hold
  --> loops.tgn:11:11
   |
11 |   ensures forall k :: 0 <= k && k < n ==> sales[k] <= sales[b]
   |           ^
  = the 'ensures' clause must hold for every value the function returns
  = cannot prove: forall k :: 0 <= k && k < n ==> sales[k] <= sales[b]
  = counterexample: b = 1, n = 2, sales = [0: 2438, others: 2437]
  = the checker found these invariants itself: 0 <= b, 1 <= i, i <= n, b <= i, b < i

error: cannot show this loop terminates
  --> loops.tgn:27:25
   |
27 |   while i < n decreases n - i {
   |                         ^
  = each iteration must keep the 'decreases' measure >= 0 and make it smaller (here: at the 'continue' on line 30)
  = cannot prove: n - i >= 0 at the start of the iteration, and n - i smaller at its end than at its start
  = counterexample: i = 2437, n = 2438
  = the measure n - i is 1 at the start of the iteration and still 1 at the 'continue' on line 30
  = 'i' is not changed before the 'continue' on line 30
  = change 'i' on every path that goes on to the next iteration, or leave the loop on that path with 'break'
  = the checker found these invariants itself: 0 <= i, 0 <= c, i <= n

```

1. `growth` reads one past the end on the last day (`i = 0, n = 1`).
   Loop to `n - 1` instead: `for i in 0..n - 1`.
2. `best_day` without an invariant about the sales: the checker found the
   ranges of `i` and `b`, but not what the loop does with them. So a `b`
   that is not the best day is possible as far as it knows. The
   counterexample is not something the program can do, it is something
   the *invariant* does not rule out. Add `invariant forall k ::
   0 <= k && k < i ==> sales[k] <= sales[b]`.
3. `count_zero_days` never moves on from a zero day: the `continue`
   path does not change `i`, and the program would hang. Step `i` before
   `continue` (or drop the `continue`).

A counterexample in a loop is often "impossible" at first sight, like
`b = 1` here. That is the sign of a missing invariant: the checker only
knows what the invariant says.

Two more messages you will meet:

- `array length may be negative` for `arr_new(n, 0)` with an `n` read
  from input: check `n >= 0` first.
- `the loop invariant may not hold when the loop starts` when the
  invariant is false before the first iteration (for example
  `k <= i` instead of `k < i` in `cap`: at `i == 0` it claims day 0 is
  already capped).

## Exercises

1. Write `fn count_above(sales: &arr(int, n), t: int) -> (c: int)
   ensures 0 <= c && c <= n` using `for i, x in sales`. (Which
   invariant does it need, and do you have to write it?)
2. Write `fn fill_ramp(a: &arr(int, n)) ensures forall k :: 0 <= k && k
   < n ==> a[k] == k`.
3. Write `fn all_positive(a: &arr(int, n)) -> (ok: bool) ensures ok ==>
   (forall k :: 0 <= k && k < n ==> a[k] > 0)` using `break`.
4. Write `fn last_zero(a: &arr(int, n)) -> (r: int)` that returns the
   index of the last `0`, or `-1`, using `for i in 0..n rev`, with an
   `ensures` that `r == -1 || (0 <= r && r < n && a[r] == 0)`.

<details><summary>Solution</summary>

```tygin
fn count_above(sales: &arr(int, n), t: int) -> (c: int)
  ensures 0 <= c && c <= n
{
  var c = 0;
  for i, x in sales {  // c <= i is needed, and inferred
    if x > t {
      c = c + 1;
    }
  }
  c
}

fn fill_ramp(a: &arr(int, n))
  ensures forall k :: 0 <= k && k < n ==> a[k] == k
{
  for i in 0..n invariant forall k :: 0 <= k && k < i ==> a[k] == k {
    a[i] = i;
  }
}

fn all_positive(a: &arr(int, n)) -> (ok: bool)
  ensures ok ==> (forall k :: 0 <= k && k < n ==> a[k] > 0)
{
  var ok = true;
  for i in 0..n invariant ok && (forall k :: 0 <= k && k < i ==> a[k] > 0) {
    if a[i] <= 0 {
      ok = false;
      break;
    }
  }
  ok
}

fn last_zero(a: &arr(int, n)) -> (r: int)
  ensures r == -1 || (0 <= r && r < n && a[r] == 0)
{
  var r = -1;
  for i in 0..n rev invariant r == -1 {
    if a[i] == 0 {
      r = i;
      break;
    }
  }
  r
}

fn main() {
  let a = arr_new(5, 0);
  fill_ramp(a);
  println(count_above(a, 2));
  println(all_positive(a));
  println(last_zero(a));
  free(a);
}
```

```text
2
false
0
```

</details>

## What's next

Arrays had to be freed, and borrowed with `&`. [Chapter 5](05-ownership.md)
explains the rules behind that: linear values, moves, borrows and
leaks.

Reference: [Arrays](../language/arrays.md), [Loops](../language/loops.md),
[Specifications](../language/specs.md) (contents, `old`, `forall`,
`spec fn`).
