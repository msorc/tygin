# 15. Specifications: saying what an array holds

**Goal:** write contracts about the *contents* of arrays ("the result is
sorted", "only element `i` changed", "the output is a rearrangement of
the input"), and keep those proofs fast enough to live with.

So far our contracts talked about lengths and single values: `requires
i < n`, `-> int(x + 1)`. That is enough for memory safety, but not for
correctness: a "sort" that fills the array with zeros has the right
length. This chapter adds the vocabulary for saying what a routine
actually computes. Everything in it is *erased*: it costs nothing at
run time.

## Contents in contracts

An array of `int` or `bool` has static *contents*. In any erased
position (`requires`, `ensures`, `invariant`, `assert`), `a[i]` is the
element at `i` and `a` alone is the whole contents. In an `ensures`,
`old(a)` is the contents on entry to the function, and `a` the contents
on exit:

```tygin
// Every element ends up >= 0, and the ones that already were keep
// their value.
fn clamp_negatives(a: &arr(int, n))
  ensures forall k :: 0 <= k && k < n ==> a[k] >= 0
  ensures forall k :: 0 <= k && k < n && old(a)[k] >= 0 ==> a[k] == old(a)[k]
{
  for i in 0..n
    invariant forall k :: 0 <= k && k < i ==> a[k] >= 0
    invariant forall k :: 0 <= k && k < n && old(a)[k] >= 0 ==> a[k] == old(a)[k]
    invariant forall k :: i <= k && k < n ==> a[k] == old(a)[k]
  {
    if a[i] < 0 {
      a[i] = 0;
    }
  }
}

// Exactly one element changes: the whole contract in one equation.
fn put(a: &arr(int, n), i: int, v: int)
  requires 0 <= i && i < n
  ensures a == old(a)[i := v]
{
  a[i] = v;
}

fn main() {
  let a = arr_new(4, -5);
  a[1] = 8;
  put(a, 3, 2);
  assert a[3] == 2 && a[1] == 8 && a[0] == -5;
  clamp_negatives(a);
  assert a[1] == 8 && a[3] == 2;
  assert a[0] >= 0;
  for x in a {
    print(f"{x} ");
  }
  println();
  free(a);
}
```

```text
0 8 0 2
```

Three new pieces of notation:

- `forall k :: P ==> Q` is a quantifier over all ints, and `==>` is
  implication (`P <==> Q` is both directions). Quantifiers only appear in erased code.
- `old(a)[i := v]` is an *update*: the contents of `old(a)` with element
  `i` replaced by `v`. `a == b` between contents means "equal at every
  index". So `put`'s single `ensures` says both "`a[i]` is now `v`" and
  "nothing else changed".
- The third invariant of `clamp_negatives`, "the part not visited yet is
  untouched", is the kind of fact that is easy to forget. A loop forgets
  everything about an array it writes, except what the invariant says;
  without that line the checker cannot know that `a[i]` at the top of an
  iteration still equals `old(a)[i]`.

Notice what `main` gets to know. After `put(a, 3, 2)` it knows
`a[1] == 8` because the `ensures` says nothing else changed. A function
that never writes an array it borrows needs no such clause: the checker
works out which functions may write which parameters, and a caller keeps
everything it knew across a call that does not.

## `spec fn`: naming a property

Writing the same quantifier in five places is noisy and error-prone. A
`spec fn` names it:

```tygin
spec fn sorted(a: arr(int), n: int) -> bool =
  forall p, q :: 0 <= p && p <= q && q < n ==> a[p] <= a[q]
```

A spec fn takes ints, bools and contents (`arr(int)`, `arr(bool)`,
written without a length), and can only be used in erased positions.
Its body is expanded where it is used, so the solver sees the
quantifier itself.

A property like `sorted` is often established by a *test at run time*.
The trick is to give the test an `ensures` that turns its answer into
a fact: `ok ==> sorted(a, n)`. Code under `if is_sorted(a)` then has
the fact, and can call a function that `requires` it:

```tygin
spec fn sorted(a: arr(int), n: int) -> bool =
  forall p, q :: 0 <= p && p <= q && q < n ==> a[p] <= a[q]

// A runtime test whose result carries the fact.
fn is_sorted(a: &arr(int, n)) -> (ok: bool) ensures ok ==> sorted(a, n) {
  var ok = true;
  for i in 1..n invariant ok ==> sorted(a, i) {
    if a[i - 1] > a[i] {
      ok = false;
    }
  }
  ok
}

// Where x is, or -1; exact in both directions.
fn find(a: &arr(int, n), x: int) -> (r: int)
  requires sorted(a, n)
  ensures -1 <= r && r < n
  ensures r >= 0 ==> a[r] == x
  ensures r == -1 ==> (forall k :: 0 <= k && k < n ==> a[k] != x)
{
  var lo = 0;
  var hi = n;
  var r = -1;
  while lo < hi
    invariant 0 <= lo && lo <= hi && hi <= n && r == -1
    invariant forall k :: 0 <= k && k < lo ==> a[k] < x
    invariant forall k :: hi <= k && k < n ==> a[k] > x
    decreases hi - lo
  {
    let mid = lo + (hi - lo) / 2;
    if a[mid] == x {
      r = mid;
      break;
    } else if a[mid] < x {
      lo = mid + 1;
    } else {
      hi = mid;
    }
  }
  r
}

fn main() {
  let a = arr_new(6, 0);
  for i in 0..6 {
    a[i] = 3 * i;
  }
  if is_sorted(a) {
    println(find(a, 9));
    println(find(a, 10));
  } else {
    println("not sorted");
  }
  free(a);
}
```

```text
3
-1
```

`find`'s contract is complete: when it says `-1`, the value is
*nowhere* in the array. The two invariants that carry that claim say
"everything left of `lo` is too small, everything from `hi` on is too
big"; `sorted` is what lets the loop throw away half the range at each
step. The `break` path leaves the loop with `a[r] == x`, the normal exit
with `lo == hi`, and together they give the `ensures`.

## Uninterpreted spec fns, axioms and lemmas

Some properties are naturally recursive: the sum of a prefix, the number
of times a value occurs. A spec fn body cannot call itself, so a
recursive definition is written as an *uninterpreted* spec fn (no body)
plus axioms that state the recursion. A *lemma* then proves a general
fact once, by induction, and any caller can use it:

```tygin
// count(a, n, x): how many of a[0..n) equal x. No body: two axioms
// define it by recursion on n.
spec fn count(a: arr(int), n: int, x: int) -> int

axiom count_empty(a: arr(int), x: int) ensures count(a, 0, x) == 0

axiom count_step(a: arr(int), n: int, x: int)
  requires n >= 0
  ensures count(a, n + 1, x) == count(a, n, x) + (if a[n] == x { 1 } else { 0 })

// Proved by induction on n, used at any call site.
lemma count_bounds(a: arr(int), n: nat, x: int)
  ensures 0 <= count(a, n, x) && count(a, n, x) <= n
  decreases n
{
  if n == 0 {
    count_empty(a, x);
  } else {
    count_step(a, n - 1, x);
    count_bounds(a, n - 1, x);
  }
}

fn occurrences(a: &arr(int, n), x: int) -> (c: int)
  ensures c == count(a, n, x)
{
  count_empty(a, x);
  var c = 0;
  for i in 0..n invariant c == count(a, i, x) && 0 <= c && c <= i {
    count_step(a, i, x);
    if a[i] == x {
      c = c + 1;
    }
  }
  c
}

fn main() {
  let a = arr_new(5, 1);
  a[2] = 7;
  a[4] = 7;
  let c = occurrences(a, 7);
  count_bounds(a, 5, 7);
  assert 0 <= c && c <= 5;
  println(c);
  let tally = arr_new(6, 0);  // tally[c] is in bounds: 0 <= c <= 5
  tally[c] = 1;
  free(tally);
  free(a);
}
```

```text
2
```

How the pieces fit:

- The solver knows nothing about `count` except what you hand it. An
  axiom is a fact *you* vouch for, so keep axioms few and obviously
  true; these two are just the definition.
- Calling `count_step(a, i, x)` inside the loop adds one instance of
  the axiom, about the current contents of `a`: exactly the step the
  invariant needs. Lemma and axiom calls are erased; they are hints, not
  code.
- `count_bounds` is a lemma: its body is a proof by induction (the
  recursive call is the induction hypothesis, and `decreases n` makes it
  well-founded). Lemmas must terminate; a circular proof is rejected.
- A lemma parameter `a: arr(int)` takes the *contents*. Passing an array
  variable passes its contents at that point; nothing is moved or
  borrowed.

The payoff is in the last lines of `main`: `tally[c]` is proved in
bounds from a fact about counting.

## Ghost lets

`old(a)` names the contents on entry, but `main` has no entry state,
and sometimes you want "the contents before this step" in the middle of
a function. `ghost let s = a;` takes an erased snapshot: later writes
change `a`, never `s`. Ghosts hold ints, bools and int/bool/simple-enum contents,
and runtime code cannot read them. We use one in the next section to
say "the sorted array is a rearrangement of what was there before
sorting".

A `ghost let` names one value. For a count or a running total that only
the proof needs, use a `ghost var`, changed by the erased assignment
`ghost k = k + 1;` and kept through loops by their invariants like any
`var` ([Ghost vars](../language/proofs.md#ghost-vars)).

In specifications, `a[lo..hi]` is the part `a[lo]`, ..., `a[hi - 1]`
as contents of its own, so `sorted(a[lo..hi], hi - lo)` says a part is
sorted with the `sorted` above, and `perm(a[lo..hi], old(a)[lo..hi], hi
- lo)` that a routine only rearranged that part. A spec fn whose
parameter is `s: seq(int)` gets the length with the slice (`len(s)`),
so it is called `sorted(a[lo..hi])` (`std/mset` has `perm_seq(a[lo..hi],
old(a)[lo..hi])` likewise); and every slice is proved within
its array (`0 <= lo <= hi <= n`) where it is written
([Slices](../language/specs.md#slices-aij-and-seqt)).

## Multisets and permutations

`sorted(a, n)` alone is a weak specification for a sort: filling the
array with zeros satisfies it. The other half is "the output holds the
same elements as the input". The standard library's `std/mset` says
that with multisets: `mset(a, n)` counts how often each value occurs in
`a[0..n)`, and `perm(a, b, n)` is `mset(a, n) == mset(b, n)`. It also
has a `swap` whose `ensures` includes `perm(a, old(a), n)`, so a routine
that only rearranges through `swap` keeps `perm` as an invariant for
free. (It is for ints. `std/perm` has the same for floats and extern
structs: `perm_swap` and `perm_of`.)

Here is a selection sort, proved sorted *and* a permutation:

```tygin
import "std/mset"

spec fn sorted(a: arr(int), n: int) -> bool =
  forall p, q :: 0 <= p && p <= q && q < n ==> a[p] <= a[q]

// The index of a smallest element of a[lo..n).
fn min_from(a: &arr(int, n), lo: int) -> (m: int)
  requires 0 <= lo && lo < n
  ensures lo <= m && m < n
  ensures forall k :: lo <= k && k < n ==> a[m] <= a[k]
{
  var m = lo;
  for i in lo + 1..n
    invariant lo <= m && m < i
    invariant forall k :: lo <= k && k < i ==> a[m] <= a[k]
  {
    if a[i] < a[m] {
      m = i;
    }
  }
  m
}

fn selection_sort(a: &arr(int, n)) ensures sorted(a, n) && perm(a, old(a), n) {
  for i in 0..n
    invariant sorted(a, i)
    invariant perm(a, old(a), n)
    invariant forall p, q :: 0 <= p && p < i && i <= q && q < n ==> a[p] <= a[q]
  {
    let m = min_from(a, i);
    swap(a, i, m);
  }
}

fn main() {
  let a = arr_new(5, 0);
  a[0] = 31;
  a[1] = 4;
  a[2] = 15;
  a[3] = 9;
  a[4] = 2;
  ghost let input = a;
  selection_sort(a);
  assert sorted(a, 5) && perm(a, input, 5);
  for x in a {
    print(f"{x} ");
  }
  println();
  free(a);
}
```

```text
2 4 9 15 31
```

Read the three invariants as the algorithm's idea: the prefix
`a[0..i)` is sorted, nothing was lost or duplicated, and every element
of the prefix is at most every element of the rest. `min_from`'s
`ensures` is what makes the third one survive a step. In `main`, the
ghost `input` names the unsorted contents, so the final `assert` states
the full specification in the caller's terms.

A routine that writes elements directly, instead of swapping, calls
`mset_store(a, n, i, v)` just before the write: it says the multiset
loses one `a[i]` and gains one `v`. The library has the other lemmas
you will need (`mset_has`, `mset_ext`, ...) and the same machinery for
`bool` arrays (`trues`, `bperm`, `swap_bool`); see
[Specifications](../language/specs.md#multisets-and-permutations).

To sort in a real program, call `sort(a)` from `std/order`: a heapsort,
O(n log n), for any `Ord + Copy` element type, whose contract says the
same as the one above: `ensures perm_of(a, old(a), n)` (`std/perm`'s
permutation, for any element type) and `in_order(a, n)` (for floats,
when there is no NaN). Selection sort is here because its proof fits in
a page; see [Bounds](../language/generics.md#bounds) and
[examples/sort_search.tgn](../../examples/sort_search.tgn).

## Keeping proofs fast

Every quantifier you write is a pattern the solver must decide when to
instantiate. A few habits keep checking in the sub-second range:

- **Guard every quantifier with a range**: `forall k :: 0 <= k && k < n
  ==> ...`, not `forall k :: a[k] == ...`. The guard is usually needed
  for truth anyway (the array has no elements at `-1`), and guarded,
  array-indexed bodies are what the solver instantiates well.
- **Prefer quantifier-free `ensures` for library facts.** `std/mset`
  states everything as equations between multisets (`mset(a, n) ==
  mset(b, n)`), never as `forall x :: count...`. When a program is wrong,
  the solver then finds a counterexample quickly instead of searching
  until it times out.
- **Split invariants into several clauses.** Each `invariant` line is
  proved separately, and a failure points at the one that broke.
- **Hand over the instance.** A lemma or axiom call (`count_step(a, i,
  x)`) at the spot where a fact is needed is far cheaper than a
  quantified axiom the solver has to discover.
- **Nonlinear arithmetic is hard.** `x * y` with both unknown is
  undecidable in general; bound one side, or prove the fact once in a
  lemma.

### Reading a timeout

When the solver can neither prove nor refute a goal within its time
limit (5 seconds per obligation), the error says so instead of giving a
counterexample. This asks for Fermat's last theorem for cubes, which is
true but far beyond an SMT solver:

```
spec fn cube(x: int) -> int = x * x * x

fn check(a: nat, b: nat, c: nat) requires a > 0 && b > 0 && c > 0 {
  assert cube(a) + cube(b) != cube(c);
}
```

```text
error: assertion may not hold
  --> cubes.tgn:4:10
  |
4 |   assert cube(a) + cube(b) != cube(c);
  |          ^
  = 'assert' is checked at compile time and erased from the program
  = cannot prove: a * a * a + b * b * b != c * c * c
  = the solver ran out of time (5s) without an answer: the goal may hold, but it is too hard as stated
  = break it into steps the solver can take one at a time: 'assert' the intermediate facts, call a lemma for the hard part, or state a 'forall' only over the range you use
```

"Ran out of time" is not "false": there is no counterexample line. (A
goal the solver gives up on at once, without searching to the limit,
says "the solver gave up without a counterexample" instead.) Your
options, in order of preference: break the step into smaller `assert`s
the solver can take one at a time; prove a helper lemma by induction;
weaken what you claim; or, when the fact is a known theorem, state it
as an `axiom` and keep it small and obviously true. Answers are cached
on disk, but timeouts never are (they depend on the machine), so a
timeout is asked again on every check and slows each one down by the
full limit (see [chapter 19](19-testing-and-tooling.md)).

## When it goes wrong

Drop the third invariant of `selection_sort` (the one relating the
prefix to the rest):

```
fn selection_sort(a: &arr(int, n)) ensures sorted(a, n) && perm(a, old(a), n) {
  for i in 0..n
    invariant sorted(a, i)
    invariant perm(a, old(a), n)
  {
    let m = min_from(a, i);
    swap(a, i, m);
  }
}
```

```text
error: the loop invariant may not be preserved by the loop body
  --> sort.tgn:26:15
   |
26 |     invariant sorted(a, i)
   |               ^
  = it must hold again at the end of every iteration
  = the next iteration has 'i' one larger
  = cannot prove: sorted(a, i + 1)
  = that is: forall p, q :: 0 <= p && p <= q && q < i + 1 ==> a[p] <= a[q]
  = counterexample: a = [-2: 22114, -1: 50918, 0: 50917, 1: 50916, others: 17], i = 1
```

The counterexample lists the contents of `a` at a few indices (the
solver picks values anywhere, including outside the array; read the
ones in range). Here `a[0] = 50917 > a[1] = 50916` at `i = 1`: the
loop put a minimum of the *rest* at index 0, but nothing said that
minimum was at least as big as what the prefix already held. That is
the missing invariant.

Now "optimise" the swap into a plain copy, `a[i] = a[m];`:

```text
error: the loop invariant may not be preserved by the loop body
  --> sort.tgn:27:15
   |
27 |     invariant perm(a, old(a), n)
   |               ^
  = it must hold again at the end of every iteration
  = the next iteration has 'i' one larger
  = cannot prove: perm(a, old(a), n)
  = that is: mset(a, n) == mset(old(a), n)
  = counterexample: a = [-14681: 89619, -1: -2997, 0: 89617, 1: 89617, others: 15], old(a) = [-14681: 16, -1: 17, others: 6], n = 2
```

The result is still sorted, so `sorted` alone would have accepted it;
`perm` catches the duplicated element (`a[0] == a[1] == 89617`, while
the input held two different values).

Finally, a caller that forgets where a fact comes from. Fill the array
with a loop that has no invariant and call `find` directly:

```
fn main() {
  let a = arr_new(6, 0);
  for i in 0..6 {
    a[i] = 3 * i;
  }
  println(find(a, 9));
  free(a);
}
```

```text
error: precondition of 'find' may not hold
  --> search.tgn:49:11
   |
49 |   println(find(a, 9));
   |           ^
  = 'find' (line 16) requires sorted(a, n)
  = cannot prove: sorted(a, 6)
  = that is: forall p, q :: 0 <= p && p <= q && q < 6 ==> a[p] <= a[q]
  = counterexample: a = [0: 8855, 1: 8854, others: 4]
```

After a loop that writes `a`, only the invariant is known about `a`,
and this one has none. Either test with `is_sorted` as above, or write
what the loop does: `for i in 0..6 invariant forall k :: 0 <= k && k <
i ==> a[k] == 3 * k { ... }` makes `sorted` provable.

## Exercises

1. Write `all_equal(a: &arr(int, n), v: int) -> (r: bool)` whose
   `ensures` lets a caller conclude, under `if all_equal(a, v)`, that
   every element is `v`.
2. Using `count` from above, prove a lemma `count_all`: if every
   element of `a[0..n)` is `x`, then `count(a, n, x) == n`. Use it with
   exercise 1.
3. Write `swap_ends(a)` (`requires n > 0`) whose whole contract is one
   equation with `old(a)` and `:=`, and show in `main` that calling it
   twice restores `a[0]`.
4. Make the "When it goes wrong" `main` that calls `find` verify without
   `is_sorted`.

<details><summary>Solution</summary>

Exercises 1 to 3 in one program:

```tygin
spec fn count(a: arr(int), n: int, x: int) -> int

axiom count_empty(a: arr(int), x: int) ensures count(a, 0, x) == 0

axiom count_step(a: arr(int), n: int, x: int)
  requires n >= 0
  ensures count(a, n + 1, x) == count(a, n, x) + (if a[n] == x { 1 } else { 0 })

lemma count_all(a: arr(int), n: nat, x: int)
  requires forall k :: 0 <= k && k < n ==> a[k] == x
  ensures count(a, n, x) == n
  decreases n
{
  if n == 0 {
    count_empty(a, x);
  } else {
    count_step(a, n - 1, x);
    count_all(a, n - 1, x);
  }
}

fn all_equal(a: &arr(int, n), v: int) -> (r: bool)
  ensures r ==> (forall k :: 0 <= k && k < n ==> a[k] == v)
{
  var r = true;
  for i in 0..n invariant r ==> (forall k :: 0 <= k && k < i ==> a[k] == v) {
    if a[i] != v {
      r = false;
    }
  }
  r
}

fn swap_ends(a: &arr(int, n))
  requires n > 0
  ensures a == old(a)[0 := old(a)[n - 1]][n - 1 := old(a)[0]]
{
  let t = a[0];
  a[0] = a[n - 1];
  a[n - 1] = t;
}

fn main() {
  let a = arr_new(4, 3);
  if all_equal(a, 3) {
    count_all(a, 4, 3);
    assert count(a, 4, 3) == 4;
    println("all threes");
  }
  a[0] = 1;
  swap_ends(a);
  assert a[3] == 1 && a[0] == 3;
  swap_ends(a);
  assert a[0] == 1;
  println(a[0]);
  free(a);
}
```

Exercise 4: give the filling loop an invariant that says what it wrote.

```
  for i in 0..6 invariant forall k :: 0 <= k && k < i ==> a[k] == 3 * k {
    a[i] = 3 * i;
  }
  println(find(a, 9));  // sorted(a, 6) follows from a[k] == 3 * k
```

</details>

## What's next

[Chapter 16](16-numbers.md) leaves arrays for numbers: floats (which the
solver cannot see), fixed-width integers, overflow checking, randomness
and clocks. Reference: [Specifications](../language/specs.md),
[Proofs](../language/proofs.md) (lemmas, axioms, ghost lets,
termination).
