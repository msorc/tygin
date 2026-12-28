# Loops and mutable locals

## What you need not write

Where a counter or a position can be is for the checker to find. These
loops need no `invariant`:

```tygin
fn count_over(a: &arr(int, n), lim: int) -> int {
  var c = 0;
  for x in a {
    if x > lim {
      c = c + 1;  // cannot overflow: c is at most the number of iterations
    }
  }
  c
}

fn last_slash(p: &arr(int, n)) -> (r: int)
  requires n > 0
  ensures 0 <= r && r < n
{
  var r = n - 1;
  while r > 0 && p[r] != 47
    decreases r
  {
    r = r - 1;
  }
  r
}

fn main() {
  let a = arr_new(5, 47);
  println(count_over(a, 3));
  println(last_slash(a));
  free(a);
}
```

When a proof in a function with loops fails, the checker tries simple
invariants at all of its loops, keeps those that it can prove, and checks
the function again. It tries, for each `int` var the loop assigns:

| What | When |
|---|---|
| `v` never goes below, or above, its value before the loop | always |
| `v` has moved by at most `K` per iteration so far (by exactly `K` if every iteration adds the same) | the body only adds constants to `v`, at most `K` on any path, and not in a nested loop |
| the bound that the condition implies: `x <= e` from `while x < e { x = x + 1; }` | the condition compares a var that moves by constants |
| `r <= i`, `r < i` | the body stores the counter: `r = i` |
| each invariant written on a loop around this one | it names something that this loop changes |

What is left to you is **what the loop computes**: the bound of a sum
(`0 <= s && s <= 1000 * i`), facts about the contents of an array
(`forall k :: ..`), how long a growing array is (`len(t) == i`), relations
between vars (`2 * s == i * (i - 1)`). `decreases` is not inferred either.

- Invariants that you write are checked as always, and the inferred ones are
  added to them. A function that verifies without help is checked once, with
  no extra work.
- An error says what was found, so that nobody writes it again: `the checker
  found these invariants itself: 0 <= i, i <= n`. `tygin check -v` prints it
  for every loop, and an editor shows it on `for` and `while`.
- In a [`checked fn`](gradual.md) the checker infers first, and puts in only
  the run-time checks that are then still needed.
- The counter of an endless loop (`while true { n = n + 1; }`) can overflow
  in theory and stays an error: test it (`if n < MAX`), count in a `checked
  fn` or wrap.
- At most 64 invariants and 8 rounds are tried for one function; an error then
  says that the checker gave up.

More in [examples/loop_inference.tgn](../../examples/loop_inference.tgn).

## `var`

```tygin
fn count_down(n: nat) -> int {
  var k = n;  // a mutable local
  var steps = 0;
  while k > 0 invariant k >= 0 && steps >= 0 && steps + k == n decreases k {
    k = k - 1;  // assignment
    steps = steps + 1;
  }
  steps
}

fn main() {
  println(count_down(5));
}
```

- `var x = e;` declares a mutable local holding an `int`, `bool`, `str`,
  `float`, enum, array, list (a linear enum), record, tuple, channel
  endpoint or function value. A `var` array, list, record, linear tuple
  or endpoint stays linear:
  it gets a new value only after the old one was used up (see [Arrays in
  `var`](arrays.md#arrays-in-var), [Lists in `var`](#lists-in-var),
  [Records in `var`](#records-in-var) and [Counted
  channels](concurrency.md#counted-channels) for endpoints, whose count
  a loop invariant states as `len(tx)`). A tuple `var` changes as a whole
  and invariants name its parts `t.0`, `t.1` ([Tuples](records.md#tuples)).
- `x = e;` assigns. Assigning to a `let` binding is an error.
- `var k: nat = 0;` keeps `nat` on every assignment: each new value is
  proved `>= 0`, and loops may assume it.
- The checker tracks a `var` in SSA style: each assignment gives it a new
  index, so `x = x + 1` is understood exactly.
- After `if` or `match`, a var holds whichever value the path that ran
  gave it (an `ite` over the conditions).
- The right side of `&&` and `||` may not assign.

### Compound assignment

`x op= e;` with `op` one of `+ - * / % & | ^ << >> >>>` is sugar for
`x = x op e;`, on a `var`, an array element or a field:

```tygin
fn main() {
  var s = 0;
  let a = arr_new(4, 1);
  for i in 0..4
    invariant s == 2 * i
    invariant forall k :: i <= k && k < 4 ==> a[k] == 1
  {
    s += 2;
    a[i] += i;
  }
  s -= 1;
  var m = 0xf0;
  m &= 0x3c;
  m <<= 1;
  println(s);
  println(a[3]);
  println(m);
  free(a);
}
```

The same proofs and overflow checks apply as for `x op e` (a divisor is
proved `!= 0`, a shift amount in `0..63`). The place is read twice, so
an index or field path with a call in it (`a[f(i)] += 1;`) is an error:
bind `let k = f(i);` first. More in
[examples/compound_assign.tgn](../../examples/compound_assign.tgn).

## `while`

```tygin
fn sum(a: &arr(int, n)) -> int
  requires n <= 1000
  requires forall k :: 0 <= k && k < n ==> 0 <= a[k] && a[k] <= 1000000
{
  var i = 0;
  var s = 0;
  while i < n
    invariant 0 <= i && i <= n  // may be given several times
    invariant 0 <= s && s <= 1000000 * i
    decreases n - i  // optional: proves termination
  {
    s = s + a[i];  // in bounds: from the invariant and i < n
    i = i + 1;
  }
  s
}

fn main() {
  let a = arr_new(4, 2);
  println(sum(a));
  free(a);
}
```

Only the bounds of `s` have to be written here: see [What you need not
write](#what-you-need-not-write).

A loop is checked once, for an arbitrary iteration:

1. Every `invariant` is proved when the loop is reached.
2. Every var assigned anywhere in the body is *forgotten*: it gets an
   arbitrary value, and only the invariant is assumed about it.
3. The body is checked assuming the condition. At its end the invariant
   is proved again, and the `decreases` measure is proved `>= 0` and
   smaller than at the start of the iteration.
4. After the loop the checker knows the invariant and the negated
   condition, and nothing else about the assigned vars.

So **what the loop computes must be in the invariant**:

```tygin
fn triangle(n: nat) -> (r: int)
  requires n <= 1000000
  ensures 2 * r == n * (n + 1)
{
  var k = 0;
  var acc = 0;
  while k < n
    invariant 0 <= k && k <= n && 2 * acc == k * (k + 1)
    decreases n - k
  {
    k = k + 1;
    acc = acc + k;
  }
  acc  // k == n follows from the invariant and !(k < n)
}

fn main() {
  println(triangle(10));
}
```

Rules:

- The body must produce unit.
- The body may not use up a linear value created outside the loop,
  since it may run many times. It may create and use up its own, and it
  may use up a `var` array or list that it refills in the same
  iteration.
- The condition may not consume linear values or assign vars. It may call a
  function that writes what it borrows, as in `while q.sql_step(db)? {`:
  what it writes counts as written by the loop, and `decreases` is measured
  before the condition runs.
- `decreases a, b` is a tuple compared lexicographically (see
  [Proofs](proofs.md#lexicographic-measures)): on each path to the next
  iteration the first component that changes must shrink and be `>= 0`.
  The counted `for` needs none.
- A loop without `decreases` may run forever, like a recursive function
  without one. Loops in lemmas must have `decreases`.

Errors: "the loop invariant may not hold when the loop starts", "...may
not be preserved by the loop body", "cannot show this loop terminates".
These rules apply to `for` loops too.

## `for`

A counted loop: `for i in lo..hi { ... }` runs the body with `i = lo,
lo + 1, ..., hi - 1`. The checker writes the bounds invariant and the
measure itself, and steps `i`, so the loop cannot forget to.

```tygin
fn zero(a: &arr(int, n))
  ensures forall k :: 0 <= k && k < n ==> a[k] == 0
{
  for i in 0..n invariant forall k :: 0 <= k && k < i ==> a[k] == 0 {
    a[i] = 0;  // in bounds: 0 <= i && i < n
  }
  // here the invariant holds at i == n: the whole array is zero
}

// 'checked': the sum may overflow, so it is tested at run time.
checked fn sum(a: &arr(int, n)) -> int {
  var s = 0;
  for i in 0..n {
    s = s + a[i];
  }
  s
}

fn main() {
  let a = arr_new(4, 7);
  zero(a);
  for i in 1..4 {
    a[i] = i;
  }
  println(sum(a));
  free(a);
}
```

- `lo` and `hi` are int expressions, evaluated once, `lo` first, before
  the loop. Changing a var that `hi` mentions inside the body does not
  change the range.
- `i` is a new immutable int, in scope in the body (and in the
  invariants) only. Assigning it is an error: "'i' cannot be assigned:
  it is the counter of a 'for' loop". Copy it into a `var` to compute
  with it, or use `while` to step differently.
- `invariant` clauses are allowed, as many as you like, and may mention
  `i`. `decreases` is not: the measure is always `hi - i`.
- `break` and `continue` work as in `while`; `continue` steps `i` too.

The checker treats it as this `while` loop, in which only the loop
writes `i`:

```tygin
var i = lo;  // lo and hi computed once
while i < hi
  invariant lo <= i && i <= max(lo, hi) && (your invariants)
  decreases hi - i
{
  body;
  i = i + 1;
}
```

So:

1. Your invariants are proved on entry with `i == lo` (even when the
   range is empty).
2. In the body it knows `lo <= i && i < hi` and your invariants.
3. At the end of the body and at each `continue` your invariants are
   proved for `i + 1`. The measure needs no proof.
4. After a normal exit `i == max(lo, hi)`: your invariants hold **at
   `hi`** when `lo <= hi` (the usual case, e.g. `0..n` with `n: nat`),
   and at `lo` when the range is empty. Vars assigned in the body keep
   only what the invariants say, as after a `while`, even when the range
   was empty. A `break` exit gives that break's facts instead.

Thus `for i in 0..n invariant P(i)` gives `P(n)` after the loop as long
as `0 <= n` is known. With bounds that may be crossed (`lo..hi` for any
ints) only `P(max(lo, hi))` is known: state facts over `hi` in a form
that also holds when the range is empty, or check `lo <= hi` first.

### Reverse and stepped ranges

Two words after the range change how `i` moves; `rev` comes first when
both are written:

| Loop | Values of `i` | Invariants proved on entry at | Known at the loop head | After a normal exit |
|---|---|---|---|---|
| `for i in lo..hi` | `lo, lo+1, ..., hi-1` | `i == lo` | `lo <= i <= max(lo, hi)` | `i == max(lo, hi)` |
| `for i in lo..hi step k` | `lo, lo+k, ...` while `i < hi` | `i == lo` | `lo <= i` and (`i == lo` or `i < hi + k`) | that, and `i >= hi` |
| `for i in lo..hi rev` | `hi-1, hi-2, ..., lo` | `i == hi - 1` | `i <= hi - 1` and (`i == hi - 1` or `i >= lo - 1`) | `i == lo - 1` when `lo < hi` |
| `for i in lo..hi rev step k` | `hi-1, hi-1-k, ...` while `i >= lo` | `i == hi - 1` | `i <= hi - 1` and (`i == hi - 1` or `i > lo - 1 - k`) | that, and `i < lo` |

- `k` is an int expression, evaluated once after `lo` and `hi`, and must
  be proved `> 0` ("the step of a 'for' loop must be positive, and this
  one may not be"). To count down, write `rev`, never a negative step.
- With a literal step (`step 2`) the checker also knows that `i` stays a
  multiple of `k` away from where it started: `(i - lo) % k == 0`
  (`(hi - 1 - i) % k == 0` with `rev`). With a computed step it does
  not (that fact is nonlinear and makes the solver slow), so state what
  you need in an invariant.
- At the end of the body and at each `continue` the invariants are
  proved for the next value: `i + k`, or `i - k` with `rev`.
- So a `rev` loop's invariant says what holds *before* visiting `i`:
  "everything above `i` is done" is `forall k :: i < k && k < n ==> ...`,
  and after the loop it holds at `lo - 1`, i.e. for the whole range.

```tygin
fn clear_from_end(a: &arr(int, n))
  ensures forall k :: 0 <= k && k < n ==> a[k] == 0
{
  for i in 0..n rev invariant forall k :: i < k && k < n ==> a[k] == 0 {
    a[i] = 0;
  }
}

fn halves(n: nat) -> (c: int) requires n % 2 == 0 ensures c == n / 2 {
  var c = 0;
  for i in 0..n step 2 invariant 2 * c == i {
    c = c + 1;
  }
  c  // on exit i >= n, i < n + 2 and i is even, so i == n
}

fn main() {
  let a = arr_new(3, 5);
  clear_from_end(a);
  println(a[0]);
  free(a);
  println(halves(8));
  for i in 1..10 rev step 3 {
    print(i);  // 9, 6, 3
  }
  println();
}
```

### Over arrays: `for x in a`

`for x in a { ... }` runs the body once per element, first to last; `x`
is an immutable copy of the element. `for i, x in a` names the index
too. Both take `rev` and `step k` like a range.

```tygin
fn max_of(a: &arr(int, n)) -> (m: int)
  requires n > 0
  ensures forall k :: 0 <= k && k < n ==> a[k] <= m
{
  var m = a[0];
  for i, x in a invariant forall k :: 0 <= k && k < i ==> a[k] <= m {
    if x > m {
      m = x;
    }
  }
  m
}

fn double(a: &arr(int, n))
  requires forall k :: 0 <= k && k < n ==> -1000000000 <= a[k] && a[k] <= 1000000000
  ensures forall k :: 0 <= k && k < n ==> a[k] == 2 * old(a)[k]
{
  for i, x in a
    invariant forall k :: 0 <= k && k < i ==> a[k] == 2 * old(a)[k]
    invariant forall k :: i <= k && k < n ==> a[k] == old(a)[k]
  {
    a[i] = 2 * x;  // writing the array being walked is fine
  }
}

fn main() {
  let a = arr_new(3, 4);
  a[1] = 9;
  double(a);
  println(max_of(a));
  var s = 0;
  for i, x in a invariant 0 <= s && s <= 18 * i {
    s = s + x;
  }
  println(s);
  free(a);
}
```

It is exactly the counted loop

```
for i in 0..len(a) [rev] [step k] invariant I { let x = a[i]; body }
```

with `len(a)` evaluated once. With `for x in a` the index is hidden
(invariants cannot name it; use `for i, x in a` for that). So:

- `a` is a variable or a field path (`for m in s.marks`), an array of
  copyable elements (ints of any width, bool, str, float, f32, enum,
  extern struct, copyable tuple, `fn` value), or a text (`x` is then a
  byte). A computed
  value is an error ("walks an array, a list or an iterator named by a
  variable or a field, not a computed value": bind it, loop, free it); so are arrays of
  linear enums ("cannot copy the elements of this array"; walk the
  indices and `match a[i]`, which borrows in place).
- For int, bool and simple-enum arrays `x == a[i]` is known from the contents
  (for floats `same_value(x, a[i])`).
- The body may write into `a` (`a[i] = ...`, or pass it to a function
  that writes it): `x` was read before. It may not use `a` up ("'a' is
  used up inside the loop") or give a `var` array a new one ("'a' cannot
  be given a new array inside a loop over it"), since the length was read
  once.
- Lists have their own `for` (next section).

### Over lists: `for x in l`

`for x in l` and `for i, x in l` walk a list from its first element,
without moving it. A list is any enum shaped like one: a variant without
fields and a variant with exactly two, the element and the rest of the
list (of the enum's own type, in either order).

```tygin
enum list(n: nat) {
  Nil where n == 0,
  Cons(head: int, tail: list(m)) where n == m + 1,
}

fn length(l: &list(n)) -> int(n) requires n <= 1000000 {
  var c = 0;
  for i, x in l invariant c == i {
    c = c + 1;
  }
  c
}

// 'checked': the sum may overflow, so it is tested at run time.
checked fn main() {
  let l = Cons(3, Cons(4, Nil));
  var s = 0;
  for x in l {
    s = s + x;
  }
  println(s);          // 7
  println(length(l));  // 2
  free(l);             // still owned: the loop only borrowed it
}
```

- `x` binds like a field in a borrowed `match`: a copy of an int, bool,
  float, str or simple enum, a read-only borrow of a text, array or list
  (read it, pass it to `&` parameters; it cannot be freed or kept).
- `i` counts the elements before `x` (0 for the first). Invariants
  speak about the loop through it: at the loop head `i` elements have
  been walked, and at the end of the body the invariant is proved for
  `i + 1`.
- **Length index.** When the enum has an index that is its length
  (`n == 0` for the empty variant, the tail's index plus 1 for the
  other, as in `list(n)` above), the loop knows that `i` plus the length
  of the rest is `n`: `i < n` in the body and `i == n` after a normal
  exit. Such a loop always ends and takes no `decreases`. Without a
  length index (`enum words { WNil, WCons(w: text, rest: words) }`) the
  loop still runs over every element, but like a `while` without
  `decreases` it is not proved to end, and `i` is only known `>= 0`.
- `l` is a variable or a field path (`for x in b.items`), owned or
  borrowed. The loop borrows it for its whole run, so the body may read
  it but may not use it up ("'l' is used up inside the loop") or give a
  `var` a new list ("'l' cannot be given a new value inside a loop over
  it"). An owned `l` is still owned after the loop.
- A borrowing `var` declared outside the loop cannot be set to `x` (or
  to a part of it) when `l` is owned by the function: it would outlive
  the loop and could point into `l` after `l` is freed ("'x' points into
  'l', which a 'for' loop borrows only while it runs"). When `l` is a
  `&` parameter (or a part of one), it can: the caller keeps `l` alive
  for the whole call.
- `break` and `continue` work as in other loops; `rev` and `step` do
  not apply. To take a list apart while walking it (an owned walk that
  frees each node), or to walk an enum of another shape (a tree), use a
  `var` and `match` (see [Lists in `var`](#lists-in-var)).

To run the iterations on every core, see [parallel
loops](parallel.md).

### Over iterators: `for x in it`

`for x in it` and `for i, x in it` walk an iterator: a value whose type
has an `impl Iter` (`import "std/iter"`, or a trait of the same shape
named `Iter`). The loop is `for i in 0..left(it)` with `match next(it) {
Some(x) => body, None => break }` inside, so it ends without a
`decreases`, the body owns each item (a linear one must be used up
there), and the iterator stays borrowed (free an owned one after the
loop). See [Iterators](iterators.md).

```tygin
import "std/iter"

fn main() {
  let r = iter_range(0, 4);
  var s = 0;
  for i, x in r invariant r.pos == i && r.hi == 4 && s == i * (i - 1) / 2 {
    s = s + x;
  }
  assert s == 6;
  println(s);  // 6
  free(r);
}
```

Which loop a `for x in e` is depends on the type of `e`: an array or a
text walks its indices, a type with an `Iter` impl is an iterator, and
any other linear enum of list shape is a list.

## `break` and `continue`

`break;` leaves the innermost loop, and `continue;` goes on to its next
iteration.

```tygin
fn find(a: &arr(int, n), x: int) -> (r: int)
  ensures r == -1 || (0 <= r && r < n && a[r] == x)
{
  var i = 0;
  var found = -1;
  while i < n invariant 0 <= i && i <= n && found == -1 decreases n - i {
    if a[i] == x {
      found = i;
      break;  // here a[i] == x, and found == i
    }
    i = i + 1;
  }
  found  // either the loop ran out (found == -1) or it broke out
}

fn main() {
  let a = arr_new(4, 0);
  a[2] = 5;
  println(find(a, 5));
  free(a);
}
```

How the checker sees them:

- At a `break`, it records the state of that path: the facts that hold
  there (the condition, the `if` that led to it, ...) and the value of
  every var.
- After the loop it knows: **either** the loop ended normally (the
  invariant and the negated condition hold), **or** it left at one of
  the breaks (that break's facts and var values hold). So a `break`
  does not need to re-establish the invariant, and code after the loop
  cannot assume `!cond` unless every break implies it too.
- A `continue` ends the iteration early, so the invariant and the
  `decreases` step are proved there, as at the end of the body.
- In the rest of the path after a jump, nothing more happens: an `if`
  whose `then` branch breaks knows `!cond` in the code that follows it.
- The `decreases` measure is proved only on paths that go on to the next
  iteration (the end of the body and each `continue`).

Rules:

- `break` and `continue` are statements of the loop body, possibly
  inside blocks, `if` branches and `match` arms; not inside an
  expression such as `let x = if c { break; 0 } else { 1 };` ("'break'
  cannot be used inside an expression"), and not outside a loop
  ("'break' outside of a loop").
- A jump must be the last statement of its block: "this code never runs:
  it comes after 'break'".
- Linear values made in the body must be used up before a jump: "'break'
  leaves array 'tmp' alive, so it would leak".
- As at the end of the body, linear values from outside the loop must be
  as they were when the loop started ("'buf' is used up inside the
  loop"). To free an array when you break, free it after the loop.
- `if` and `match` paths that jump do not have to use up the same
  linear values as the other paths; they were checked at the jump.

## A growing buffer

`var` arrays and `break` together: read numbers until a zero, and keep
the last ones in a buffer that is replaced when it fills up.

```tygin
fn last_window(input: &arr(int, n)) -> int {
  var win = arr_new(3, 0);
  var used = 0;
  var i = 0;
  while true invariant 0 <= used && used <= len(win) && 0 <= i && i <= n {
    if i == n {
      break;
    }
    let v = input[i];
    i = i + 1;
    if v == 0 {
      break;
    }
    if used == len(win) {
      free(win);  // the old array must be used up before the var is refilled
      win = arr_new(3, 0);
      used = 0;
    }
    win[used] = v;
    used = used + 1;
  }
  let first = if used > 0 { win[0] } else { 0 };
  free(win);
  first
}

fn main() {
  let input = arr_new(8, 1);
  input[5] = 0;
  println(last_window(input));
  free(input);
}
```

The loop reassigns `win`, so its length is forgotten at the loop head;
the invariant `used <= len(win)` keeps `win[used] = v` in bounds.

## Lists in `var`

A loop walks a list (a linear enum, see [Recursive
enums](recursive-types.md#walking-a-list-in-a-loop)) through a `var`:

```tygin
// an owned walk: sums the list and frees it node by node
var cur = l;
var s = 0;
while cur != Nil decreases cur.n {
  match cur {
    Cons(h, t) => {
      s = s + h;
      cur = t;
    }
  }
}
free(cur);  // the final Nil
```

- `cur != Nil` tests the variant without moving `cur`, and `cur.n` names
  its index in the invariant and `decreases`.
- A loop that reassigns a list `var` forgets its index at the loop head,
  as it forgets an array's length: `cur` is a `list(cur.n)` for some
  `cur.n >= 0` that only the invariant constrains.
- Matching `cur` uses it up, so the body must give it a new list (`cur =
  t;`) before the iteration ends, and `break` and `continue` need it
  filled too.
- `var p = l;` with `l: &list(n)` borrows: `p` walks a list the caller
  owns, is never freed, and can only be set to other borrowed lists.

## Records in `var`

A `var` can hold a record, so a loop can grow a collection (see
[Collections](collections.md)):

```tygin
import "std/vec"

fn evens(k: nat) -> vec[int] {
  var v = vec_new(0);
  for i in 0..k invariant v.n == i {
    v = vec_push(v, 2 * i);  // takes v and gives back a longer one
  }
  v
}

fn main() {
  let v = evens(5);
  println(vec_len(v));  // 5
  free(v);
}
```

- `v = f(v);` is how a record `var` changes: the call uses up the old
  record and the assignment refills the `var`. Assigning while the old
  record is still there is "assigning to 'v' would leak the vec[int] it
  holds"; a record `var` used up in a loop body must be refilled before
  the iteration ends, like a `var` array.
- `v.n` names the record's index `n` (for `v: vec[int](n, c)`) in an
  invariant, `decreases` or `assert`, as `cur.n` does for a list (give
  fields and indices different names: an `assert` reads a field of the
  same name instead). At run time it is an error ("'v.n' is
  an index of 'v': it exists only in proofs"), whose note names the
  field or function that gives it, such as `vec_len(v)`.
- A loop that reassigns a record `var` forgets its indices and the
  contents of its arrays at the loop head, keeping only the type's
  invariant and the loop's. One that only writes through its fields
  (`v.data[i] = x`) forgets just the contents.
- Writes through fields, borrowing (`f(v)` for a `&` parameter) and
  field reads work on a record `var` as on a `let`. A `var` cannot take
  a borrowed record (a `&` parameter): it would own what the caller
  owns.

## In C

`var` is a C local, assignment is C assignment (for an array: the
pointer and length), `while` is a C `while` loop, and `for i in lo..hi`
is `for (i = lo; i < hi; i++)` with `hi` computed once before it. With
`step` or `rev` the C loop runs only when `lo < hi` and stops when the
distance left to the end (computed unsigned) is at most the step, so the
counter never overflows. `for x in a` reads `a[i]` at the top of the
body. `for x in l` over a list is a C `for` with a cursor pointer: a
`switch` on the cursor's tag leaves at the empty variant, and otherwise
binds `x`, moves the cursor to the tail and runs the body. `for x in it`
over an iterator is the counted loop up to `left(it)` with a call of
`next(it)` and a `switch` on its result at the top of the body. `break` and
`continue` become `goto`s to labels after the loop and at the end of its
body (a `match` compiles to a C `switch`, where a C `break` would mean
something else). Invariants and measures are erased.
