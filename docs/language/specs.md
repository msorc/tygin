# Specifications: array contents, `spec fn` and quantifiers

These features let a contract talk about *what an array holds*, not just
its length: "the result is sorted", "every element is zero", "this is the
input reversed". They are all erased: none of them exists at runtime.

## Array contents

An array of `int` or `bool` has static *contents*. In any erased position
(`requires`, `ensures`, `assert`, `invariant`, lemma bodies), `a[i]` is the
element at `i` and `a` alone is the whole contents.

- `arr_new(n, v)` starts with every element equal to `v`.
- `a[i] = v` updates the contents, so `assert a[i] == v` holds after it.
- A runtime read `a[i]` gives exactly that element.
- `if`/`match` branches that write different things are joined, as with
  `var`s.
- A loop forgets the contents of every array it may write (directly or
  through a call), keeping only the invariant.
- Arrays inside records have contents too: `p.items[i]` and `p.items`
  in erased positions, `old(p.items)` for a `&` record parameter, and a
  field name in a record's `requires`, as in
  `type ranks(k) requires sorted(top, k) { top: arr(int, k) }` (see
  [Writing through fields](records.md#writing-through-fields)).
- So do the rows of an array of arrays whose elements have contents of
  their own (and texts' lengths): `g[i][j]`, `old(g)[i][j]`,
  `len(g[i])`, and `g[i]` as the contents of one row (`perm(g[i], s,
  n)`); `g` alone is the contents of all rows (see [Arrays of
  arrays](arrays.md#contents-of-rows)).
- So do arrays in enum payloads: `c.xs` (or `c.Full.xs`) names the array
  `xs` of `c`'s `Full` payload, with `len(c.xs)` and `c.xs[i]`;
  meaningful when `c` is `Full`, unconstrained otherwise (see
  [Payload arrays in contracts](enums.md#payload-arrays-in-contracts)).
  Int, bool and float payloads and the indices of record payloads are
  named the same way: `r.code`, `o.value.n` ([Payload
  scalars](enums.md#payload-scalars)).
- Asserts and other erased code cannot write arrays or assign `var`s:
  they never run.

Arrays of simple enums (tag-indexed, no payloads, like `enum Color {
Red, Green, Blue }`) have contents too: their tags, ints, so a spec fn
or lemma takes `arr(Color)` (and a `Color` parameter, a tag) and
compares elements with variants (`a[i] == Red`). In a lemma or spec fn
an `arr(Color)` is just an int array: nothing says its elements are in
the tag range (state it in a `requires` if a proof needs it); in code,
every read knows the range. Arrays of floats have contents too
([Float arrays](floats.md#float-arrays)), and so have arrays of extern
structs, whose contracts name fields, `p[k].x`
([Calling C](ffi.md#arrays-of-extern-structs)). Arrays of `str`, records and enums with
payloads have no tracked contents: each read is *some* value of the
element type.

### Updates: `a[i := v]`

In erased positions, `a[i := v]` is the contents of `a` with element `i`
replaced by `v` (the array itself is not changed). It is what `a[i] = v`
does to the contents, so a contract can state a write exactly:

```tygin
fn bump(a: &arr(int, n))
  requires n > 0
  ensures a == old(a)[0 := old(a)[0] + 1]
{
  a[0] = a[0] + 1;
}
```

`==` between contents (`a == old(a)`, `a == b[i := v]`) means equal at
every index. Updates chain: `a[i := a[j]][j := a[i]]` is `a` with `i`
and `j` swapped.

### Slices: `a[i..j]` and `seq(T)`

In erased positions, `a[i..j]` is the contents `a[i], ..., a[j - 1]`
shifted to start at index 0 (element `k` is `a[i + k]`, and it is `0`,
or `false`, outside `0..j - i`). It is contents like `a` or `old(a)`, so
every spec fn and lemma that takes contents works on a part of an
array, with no ranged copy of it (`sorted_range(a, i, j)`).

A spec fn, lemma or axiom parameter declared `s: seq(int)` (or
`seq(bool)`, `seq(Color)`) takes contents *with their length*: inside,
`len(s)` is the length, `s[k]` an element and `s[i..j]` a slice (a seq
again). An argument for it is a slice `a[i..j]` (length `j - i`), an
array or array field (its length), `old(a)`, an update `a[k := v]` of
one of these, or another seq; plain contents without a length (an
`arr(int)` lemma parameter, a spec fn's result) are an error. So
`sorted(a[lo..hi])` needs no `hi - lo`:

```tygin
import "std/mset"

spec fn sorted(s: seq(int)) -> bool =
  forall i, j :: 0 <= i && i <= j && j < len(s) ==> s[i] <= s[j]

// Every part of a sorted sequence is sorted.
lemma sorted_part(s: seq(int), i: int, j: int)
  requires sorted(s) && 0 <= i && i <= j && j <= len(s)
  ensures sorted(s[i..j])
{
}

fn find(a: &arr(int, n), lo: int, hi: int, x: int) -> (r: int)
  requires 0 <= lo && lo <= hi && hi <= n && sorted(a[lo..hi])
  ensures lo <= r && r <= hi && (forall k :: lo <= k && k < r ==> a[k] < x)
{
  var l = lo;
  var h = hi;
  while l < h
    invariant lo <= l && l <= h && h <= hi
    invariant forall k :: lo <= k && k < l ==> a[k] < x
    decreases h - l
  {
    let m = l + (h - l) / 2;
    if a[m] < x {
      l = m + 1;
    } else {
      h = m;
    }
  }
  l
}

// Swapping inside a part keeps the part's elements. perm_seq and
// mset_swap_seq take seqs; perm and mset_swap, which take contents and
// a length, would need it written: perm(a[lo..hi], old(a)[lo..hi], hi - lo).
fn swap_in(a: &arr(int, n), lo: int, hi: int, p: int, q: int)
  requires 0 <= lo && lo <= p && p < hi && lo <= q && q < hi && hi <= n
  ensures perm_seq(a[lo..hi], old(a)[lo..hi])
{
  mset_swap_seq(a[lo..hi], p - lo, q - lo);  // the swap, inside the slice
  swap(a, p, q);
}

fn main() {
  let a = arr_new(6, 0);
  for i in 0..6 invariant forall k :: 0 <= k && k < i ==> a[k] == 2 * k {
    a[i] = 2 * i;
  }
  assert sorted(a[0..6]);
  sorted_part(a[0..6], 1, 5);
  println(find(a, 1, 5, 5));
  swap_in(a, 1, 5, 1, 4);
  println(a[1]);
  free(a);
}
```

A `seq` is not a new kind of value for the solver: a seq parameter is
two parameters, the contents and the length, and a call passes
`a[lo..hi]` and `hi - lo`, exactly what the explicit form writes, so
proofs are as fast either way. Slices of simple-enum arrays are their
tags, like the arrays (`all_on(a[lo..hi], hi - lo)` with `spec fn
all_on(a: arr(Light), n: int)`; `examples/enum_contents.tgn`).

**Bounds.** Every slice of an array (or a seq) is proved in bounds,
`0 <= i <= j <= n`, where it is written: in an `assert`, a ghost or a
lemma argument under the facts there; in a loop invariant at the loop
head, after the invariants written before it (so put `0 <= i && i <= n`
first); in a `requires` under the whole precondition and in an
`ensures` under the precondition and the postcondition. Inside a
formula the guards on the way are assumed: `forall k :: 0 <= k && k <=
i ==> sorted(a[0..k])` needs `k <= n` only for those `k`. The error is
"the slice 'a[i..j]' may be out of bounds". Slices of contents without a
length (an `arr(int)` lemma parameter) and slices in spec fn bodies (a
definition, total) are not checked. These slices are erased. In code that
runs, `f(a[i..j])` [lends that part](arrays.md#lending-a-part-aij), and
`slice(a, i, j)` makes an owned copy.

**Solving.** For the solver a read of a slice is a read of the array
(`a[lo..hi][k]` is `a[lo + k]` in range), so quantified spec fns over
slices are proved and refuted as fast as over whole arrays, with
counterexamples. When a goal or a fact applies an uninterpreted spec fn
such as `mset` to a slice (any `perm(a[lo..hi], ...)`), Z3 cannot build
a model of the slice; the checker then asks again with each slice's
length fixed to a small number (at most 6), where the slice is a finite
list of elements, and a model found so is a real counterexample to all
the facts. It comes with a note: `mset` of a slice is known only
through the lemma calls about it, so the values may break only what
such a call (`mset_swap`, `mset_store` on the slice) would state. When
no such model exists (the slice's bounds are a quantifier's variable,
say), the message says "the solver gave up" (check the lemma calls
about the slice), or, for a goal that does not need the slice facts,
gives a counterexample computed without them, marked "ignoring the
facts that apply spec fns to slices". See `examples/spec_slices.tgn`.

### Calls and `old(a)`

A function that borrows `a: &arr(int, n)` may or may not write it. The
checker works this out from the code, including through other calls:

- If the function never writes `a`, the caller keeps everything it knew
  about `a`.
- If it may write `a`, the caller knows only what the function's
  `ensures` says. In `ensures`, `a` means the contents *after* the call
  and `old(a)` the contents on entry. `old(a)` can also be used in the
  function's loop invariants and asserts.

```tygin
fn fill(a: &arr(int, n), v: int)
  ensures forall k :: 0 <= k && k < n ==> a[k] == v
{
  var i = 0;
  while i < n
    invariant 0 <= i && i <= n && (forall k :: 0 <= k && k < i ==> a[k] == v)
    decreases n - i
  {
    a[i] = v;
    i = i + 1;
  }
}

fn bump_first(a: &arr(int, n))
  requires n > 0 && a[0] < 1000000000
  ensures a[0] == old(a)[0] + 1 && (forall k :: 1 <= k && k < n ==> a[k] == old(a)[k])
{
  a[0] = a[0] + 1;
}

fn main() {
  let a = arr_new(4, 0);
  fill(a, 7);
  bump_first(a);
  assert a[0] == 8 && a[3] == 7;
  println(a[0]);
  free(a);
}
```

A function that returns an `option` of an int, bool, float or simple
enum states what is inside with `o.value`, the payload of `Some`:

```tygin
// The first element above x, if there is one.
fn first_above(a: &arr(int, n), x: int) -> (o: option[int])
  ensures o != None ==> o.value > x
{
  var r: option[int] = None;
  for i in 0..n rev invariant r != None ==> r.value > x {
    if a[i] > x {
      r = Some(a[i]);
    }
  }
  r
}

fn main() {
  let a = arr_new(3, 4);
  match first_above(a, 2) {
    Some(v) => {
      assert v > 2;
      println(v);
    }
    None => println("none"),
  }
  free(a);
}
```

## Quantifiers, `==>` and `<==>`

`forall x, y :: body` and `exists x :: body` range over all ints. A
variable may have another type that proofs know: `x: bool`, `x: float`,
`x: f32`, `x: real`, an extern struct without a `str` field (its body
names the fields, `v.x`, or compares the whole with `same_value`), or a
type parameter `T` of a generic. `p ==> q` is implication; it binds looser than
`||` and groups to the right. `p <==> q` says that both are true or both
are false; it binds looser than `==>` and does not chain. Quantifiers are
erased-only, while both arrows also work at runtime, as `!p || q` and
`p == q`.

Say with `<==>` when a function succeeds. With `==>` alone, one that always
gives `None` would keep to this contract:

```tygin
fn half(n: int) -> (r: option[int])
  ensures r == Some <==> n % 2 == 0
  ensures r == Some ==> r.value * 2 == n
= if n % 2 == 0 { Some(n / 2) } else { None }
```

Split cases on what goes in, not on what comes out. This contract names -1
and the results from 0 up, so for a caller `r` may as well be -2, whatever
`n` is:

```tygin
fn room(n: int, free: int) -> (r: int)
  requires 0 <= n && 0 <= free
  ensures r == -1 ==> n > free
  ensures r >= 0 ==> r == free - n
```

With `ensures n > free ==> r == -1` and `ensures n <= free ==> r == free - n`
each call has its result.
[`tygin mutate`](../tooling.md#what-contracts-leave-open) finds such a gap.

`<==>` takes conditions only; ints, texts and whole values are compared with
`==`. On two bools `==` means the same, but it binds tighter than `&&`, so
`(r == Some) == (n % 2 == 0)` needs its parentheses
([`examples/iff.tgn`](../../examples/iff.tgn)).

Keep quantifiers *guarded*, as in `forall k :: 0 <= k && k < n ==> ...`:
the solver instantiates them from the terms it sees, and guarded,
array-indexed bodies are what it handles well.

Over floats, a quantifier means every real number, the infinities and
NaN, not only the numbers that a double can hold. Arithmetic rounds in it
as it does in code, so this is proved:

```tygin
lemma shifted(d: float)
  requires is_finite(d) && d >= 0.0
  ensures forall x: float :: x >= 1.0 ==> x + d >= 1.0
{
}
```

A fact that holds only because `x` is a double is not (`x - y == 0.0 ==>
x == y`, say): state it in a lemma with parameters `x: float, y: float`.
An int field of a struct likewise ranges over all ints, also a `u8`. A
quantifier cannot range over `u8`, `nat` or an enum: write the range as a
condition.

## `spec fn`

A `spec fn` names a static function. It can appear in any erased
position, never in runtime code.

```tygin
spec fn sorted(a: arr(int), n: int) -> bool =
  forall i, j :: 0 <= i && i <= j && j < n ==> a[i] <= a[j]
spec fn sq(x: int) -> int = x * x
```

The rules:

- Parameters and the result are `int`, `bool`, `float`, `f32`, `real`
  (an [exact number](floats.md#exact-values-real)), a simple enum, an
  extern struct without a `str` field, or `arr(T)` of one of these but
  `real` (array contents, without a length). A spec fn that returns
  `arr(int)` can be indexed: `mset(a, n)[x]`. A parameter may also be
  the contents of an array of rows, `g: arr(arr(int))` (or
  `arr(arr(bool))`, `arr(arr(arr(int)))`): the body reads `g[i][j]` and `len(g[i])`, and so
  may a lemma's (`spec fn rect(g: arr(arr(int)), h: int, w: int) ->
  bool = forall i :: 0 <= i && i < h ==> len(g[i]) == w`).
- It may have type parameters ([below](#generic-spec-fns-and-lemmas)),
  but no index parameters.
- **Defined** (`= expr`): uses are expanded, so the solver sees the body.
  A body may call earlier spec fns but not itself.
- **Uninterpreted** (no body): the solver knows nothing about it except
  what axioms and lemmas state. This is how you write a recursive
  definition:

```tygin
spec fn fib(n: int) -> int
axiom fib0() ensures fib(0) == 0
axiom fib1() ensures fib(1) == 1
axiom fibn(n: int) requires n >= 2 ensures fib(n) == fib(n - 1) + fib(n - 2)

// checked: fib(n) outgrows int64 for large n, so `a + b` is tested at run time.
checked fn fib_iter(n: nat) -> (r: int) ensures r == fib(n) {
  fib0();
  fib1();
  if n == 0 {
    0
  } else {
    var a = 0;
    var b = 1;
    var i = 1;
    while i < n
      invariant 1 <= i && i <= n && a == fib(i - 1) && b == fib(i)
      decreases n - i
    {
      fibn(i + 1);
      let t = a + b;
      a = b;
      b = t;
      i = i + 1;
    }
    b
  }
}

fn main() {
  println(fib_iter(10));
}
```

Axioms are trusted, so keep them few and obviously true.

## Generic spec fns and lemmas

A spec fn, an axiom or a lemma may have type parameters, so a fact about
"an array of anything" is written once:

```tygin
extern struct cell {
  x: int,
  y: float,
}

// count(a, n, x): how often x occurs in a[0 .. n).
spec fn count[T: type](a: arr(T), n: int, x: T) -> int

axiom count_0[T: type](a: arr(T), x: T)
  ensures count(a, 0, x) == 0

axiom count_step[T: type](a: arr(T), n: int, x: T)
  requires n >= 0
  ensures count(a, n + 1, x) == count(a, n, x) + (if same_value(a[n], x) { 1 } else { 0 })

lemma count_bounds[T: type](a: arr(T), n: nat, x: T)
  ensures 0 <= count(a, n, x) && count(a, n, x) <= n
  decreases n
{
  if n == 0 {
    count_0(a, x);
  } else {
    count_step(a, n - 1, x);
    count_bounds(a, n - 1, x);
  }
}

fn main() {
  let a = arr_new(3, 0.5);
  count_bounds(a, 3, 2.5);
  assert count(a, 3, 2.5) <= 3;
  let d = cell { x: 1, y: 2.0 };
  let c = arr_new(3, d);
  count_bounds(c, 3, d);
  assert count(c, 3, d) <= 3;
  free(a);
  free(c);
}
```

- The arguments say what `T` is; `count[T = float](a, n, x)` writes it.
  In a parameter's type, `T` is used as `T`, `arr(T)`, `arr(arr(T))` or
  `seq(T)`, and each type parameter needs such a parameter.
- `T` stands for a type whose values proofs know: `int` (with `nat`, the
  fixed widths, `u64`, `i128` and simple enums, which are all ints in
  proofs), `bool`, `real`, `float`, `f32`, or an extern struct without a
  `str` field. In a generic function, a clause that uses a spec fn at
  another type is dropped there, and so is a lemma call
  ([Contents specs in generic code](generics.md#contents-specs-in-generic-code)).
- `T` has no bounds: the body is checked at each type that uses it, so
  `a[i] + a[j]` is fine at numbers and an error at a struct. Compare
  values with [`same_value`](floats.md#float-arrays), which works at all
  of these types and for NaN.
- **A generic lemma is proved at each type that uses it.** One that
  nothing calls is not proved at all: call it once, in a lemma or a test.
- `forall x: T` ranges over the values of `T` (at an int type, over all
  ints). Give it a trigger: `std/perm` is built this way.
- An `opaque spec fn` cannot be generic.

See `examples/generic_specs.tgn`. `std/hashmap` uses one for its values
(`hashmap_at`), so a lookup knows the float or the struct that was stored.

## Lemmas over arrays

Lemmas and axioms take array contents as parameters, written like spec
fn parameters: `a: arr(int)` or `a: arr(bool)`, without `&` or a
length (pass the length as an int). Such a parameter is a static value,
so the lemma can read `a[i]`, pass `a` on, and recurse on an index with
`decreases`.

At a call, an argument for an `arr(int)` parameter can be:

- an array variable: its *current* contents are passed. Nothing is
  moved or borrowed, since the call is erased; the array must still be
  alive;
- `old(a)`, an update like `a[i := v]`, or a spec fn returning
  `arr(int)`.

The lemma's facts are about the contents at the call. After a write to
the array they describe the old contents, so call the lemma where the
contents are the ones you mean (often just before or after the write),
or name the contents with a [ghost let](proofs.md#ghost-lets) and pass
the ghost later: `ghost let s = a; a[i] = v; mset_store(s, n, i, v);`.

```tygin
spec fn sum(a: arr(int), n: int) -> int
axiom sum0(a: arr(int)) ensures sum(a, 0) == 0
axiom sum_step(a: arr(int), n: int)
  requires n >= 0
  ensures sum(a, n + 1) == sum(a, n) + a[n]

// Proved once by induction, used at any call site.
lemma sum_nonneg(a: arr(int), n: nat)
  requires forall k :: 0 <= k && k < n ==> a[k] >= 0
  ensures sum(a, n) >= 0
  decreases n
{
  if n == 0 {
    sum0(a);
  } else {
    sum_step(a, n - 1);
    sum_nonneg(a, n - 1);
  }
}

fn total(a: &arr(int, n)) -> (s: int)
  requires n <= 1000
  requires forall k :: 0 <= k && k < n ==> 0 <= a[k] && a[k] <= 1000000
  ensures s == sum(a, n)
{
  sum0(a);
  var i = 0;
  var s = 0;
  while i < n
    invariant 0 <= i && i <= n && s == sum(a, i) && 0 <= s && s <= 1000000 * i
    decreases n - i
  {
    sum_step(a, i);
    s = s + a[i];
    i = i + 1;
  }
  s
}

fn main() {
  let a = arr_new(3, 2);
  a[1] = 5;
  sum_nonneg(a, 3);  // about a as it is now: [2, 5, 2]
  let s = total(a);  // total only reads a, so the fact still holds
  assert s >= 0;
  println(s);
  free(a);
}
```

## Multisets and permutations

Two libraries prove that a routine permutes an array. `std/perm` works
for elements of any type that proofs know, floats and structs too;
`std/mset`, below, is for ints (and simple enums and bools), where it
needs no quantifier and has `seq` forms for slices.

### Any element type: `std/perm`

```tygin
import "std/order"
import "std/perm"

fn sort_weights(w: &arr(float, n))
  requires forall k :: 0 <= k && k < n ==> 0.0 <= w[k] && w[k] <= 1.0
  ensures forall k :: 0 <= k && k < n ==> 0.0 <= w[k] && w[k] <= 1.0
  ensures perm_of(w, old(w), n)
{
  sort(w);
  perm_from(w, old(w), n);
}

fn main() {
  let w = arr_new(3, 0.5);
  w[2] = 0.25;
  sort_weights(w);
  println(w[0]);  // 0.25
  free(w);
}
```

- `perm_of(a, b, n)`: `a[0..n)` and `b[0..n)` hold the same elements, in
  any order. That it holds both ways round and through a third array
  needs no lemma. Elements are compared by `same_value`.
- `perm_swap(a, i, j)` exchanges two elements and ensures `perm_of(a,
  old(a), n)`. To write them yourself, call the lemma `perm_swapped(a, n,
  i, j)` before the writes.
- `perm_from(a, b, n)`: each element of `a` is one of `b`. This carries a
  fact about every element over, as above.
- `perm_same(a, b, n)`: arrays with equal elements are permutations.
- `perm_count(a, n, x)`: how often `x` occurs, with `perm_count_store`
  (one write), `perm_count_has` and `perm_count_find`.

`sort` of `std/order` ensures `perm_of(a, old(a), n)`, and that the
result is in order, `in_order(a, n)` (for floats when no element is a
NaN: [Generics](generics.md#bounds)). See `examples/perm.tgn` and
`examples/sort_search.tgn`.

### Ints: `std/mset`

Import it (the path is relative to your file):

```tygin
import "std/mset"
```

It defines:

| Name | Meaning |
|---|---|
| `mset(a, n)` | the multiset of `a[0..n)` as `arr(int)` from values to counts: `mset(a, n)[x]` is the number of `x`s |
| `perm(a, b, n)` | `mset(a, n) == mset(b, n)`: `b[0..n)` is a rearrangement of `a[0..n)` |
| `perm_seq(s, t)` | `perm` of two seqs (`s: seq(int)`): equal lengths and `perm(s, t, len(s))`, so `perm_seq(a[lo..hi], old(a)[lo..hi])` and `perm_seq(a, old(a))` need no length |
| `add_one(m, x)`, `remove_one(m, x)` | `m` with one more, or one less, `x` |
| `swap(a, i, j)` | a runtime swap that `ensures a == old(a)[i := old(a)[j]][j := old(a)[i]]` and `perm(a, old(a), n)` |

and lemmas, all proved in the file:

| Lemma | Fact |
|---|---|
| `mset_swap(a, n, i, j)` | `perm(a[i := a[j]][j := a[i]], a, n)` |
| `mset_swap_seq(s, i, j)` | `perm_seq(s[i := s[j]][j := s[i]], s)`: for a slice, `mset_swap_seq(a[lo..hi], i - lo, j - lo)` |
| `mset_store(a, n, i, v)` | `mset(a[i := v], n) == add_one(remove_one(mset(a, n), a[i]), v)` |
| `mset_ext(a, b, n)` | arrays equal on `[0, n)` have the same multiset |
| `mset_replace(a, b, n, i)`, `mset_exchange(a, b, n, i, j)` | the same as the two above, for any `b` that differs from `a` only there |
| `mset_has(a, n, i)` | `mset(a, n)[a[i]] >= 1` |
| `mset_nonneg(a, n, x)` | `mset(a, n)[x] >= 0` |

`mset` is an uninterpreted spec fn; its only trusted facts are two
axioms that define it by recursion on `n`: the empty prefix has count 0
for every value, and `mset(a, n + 1) == add_one(mset(a, n), a[n])`.

A sort that swaps through `swap` keeps `perm(a, old(a), n)` as a loop
invariant with no extra work, because equality of multisets is
transitive. A routine that writes elements directly calls the lemma
first, about the contents it is about to write:

```tygin
fn replace_first(a: &arr(int, n), v: int)
  requires n > 0
  ensures mset(a, n) == add_one(remove_one(mset(old(a), n), old(a)[0]), v)
{
  mset_store(a, n, 0, v);  // about a[0 := v], which is what a becomes
  a[0] = v;
}
```

Everything a caller gets from the library is an equation between
multisets with no quantifier, which the solver decides quickly. A wrong
program (a sort that duplicates an element, say) is rejected with a
counterexample rather than a timeout.

`examples/permutation.tgn` proves an insertion sort sorted *and* a
permutation of its input, and an in-place reverse a permutation.

Outside a function with a `&` parameter there is no `old(a)`; a
[ghost let](proofs.md#ghost-lets) names the contents instead, and also
names the contents mid-body, for a loop that permutes what an earlier
loop left (`examples/ghosts.tgn`):

```tygin
import "std/mset"

fn main() {
  let a = arr_new(3, 0);
  a[0] = 30;
  a[2] = 10;
  ghost let input = a;
  swap(a, 0, 2);
  swap(a, 1, 2);
  assert perm(a, input, 3);
  println(a[0]);
  free(a);
}
```

### Bool arrays

A multiset of bools is just how many are true, so the same file has
`trues(a, n)` (the number of trues in `a[0..n)`, for `a: arr(bool)`),
`bperm(a, b, n)` (`trues(a, n) == trues(b, n)`; `bperm_seq(s, t)` for
two `seq(bool)`s), `bit(b)` (1 or 0),
`swap_bool(a, i, j)` and the lemmas `trues_bounds` (`0 <= trues(a, n)
<= n`), `trues_ext`, `trues_replace`, `trues_store` and `trues_swap`,
the counterparts of the `mset` ones. Its two axioms define `trues` by
recursion on `n`.

Simple-enum arrays have the multisets of int arrays: their contents
are tags (ints), so `mset`, `perm`, the `mset_*` lemmas and `swap`
(generic over `T: Ord + Copy`) work on an `arr(Color, n)` as they are:

```tygin
import "std/mset"

enum Color { Red, Green, Blue }

fn reverse(a: &arr(Color, n)) ensures perm(a, old(a), n) {
  for i in 0..n / 2 invariant perm(a, old(a), n) {
    swap(a, i, n - 1 - i);
  }
}

fn main() {
  let a = arr_new(3, Red);
  a[2] = Blue;
  ghost let s = a;
  reverse(a);
  assert perm(a, s, 3);
  println(a[0]);
  free(a);
}
```

`str` and payload-enum arrays have no tracked contents (each read is
some value of the element type), so they have no multisets. Nor do
float arrays, whose contents are tracked: a multiset counts ints.

## Proof hints

Every obligation is one query to the solver with every fact of its path
in it. A proof with quantifiers holds when the solver finds the right
instances, and how it searches is a matter of its heuristics, its
random choices and the order of the facts, which change between solver
versions. Three hints make such proofs smaller and less dependent on
that luck. `tygin check -stability N` finds the proofs that need them
([Tooling](../tooling.md#proof-stability)).

### Assert by

```tygin
assert a[0] <= a[3] by {
  sorted_le(a, 4, 0, 3);
}
```

The block holds proof steps only: lemma and axiom calls, `assert`s
(with or without their own `by`), `ghost let`s and `reveal`s. Their
facts prove `e`, and are then dropped: the rest of the body knows `e`,
not what the lemma said. A lemma called for one step no longer weighs
on every later query of the function (with its quantifiers, if its
`ensures` has some), and a later proof cannot come to depend on it by
accident. A runtime statement or a call of a function there is an error.

### Triggers

The solver uses a `forall` fact by *instantiating* it: when a term like
the quantifier's pattern appears, it adds the body for that term's
values. Without a pattern it picks its own, and a poor choice either
misses the instance a proof needs or instantiates without end. A
trigger names the pattern:

```tygin
spec fn all_below(a: arr(int), n: int, m: int) -> bool =
  forall k {a[k]} :: 0 <= k && k < n ==> a[k] < m

opaque spec fn sorted(a: arr(int), n: int) -> bool =
  forall i, j {a[i], a[j]} :: 0 <= i && i <= j && j < n ==> a[i] <= a[j]
```

Each `{...}` after the bound variables is one pattern; several are
alternatives (`forall i {a[i]} {b[i]} :: ...`). A pattern's terms are
array reads (`a[i]`, `a[i + 1]`, `p.items[k]`) or calls of an
uninterpreted or opaque spec fn (`mset(a, n)`), built only from reads,
such calls, `+ - *`, variables and constants, and together they must
name every bound variable (`{a[i]}` for `forall i, j` is an error: the
solver would not know which `j` to take). A spec fn with a body is not
a term the solver meets (it is replaced by its body), so it cannot be a
trigger: make it `opaque`. Nor can a term with a slice: pass whole
sequences, `{text_at(t, p, k)}`, not `t[0..n]`, in the trigger and the
body. Triggers never change what holds, only what the solver tries, so a
trigger that rewriting makes invalid (a slice lowered to an `if`, `seq`
slices) is quietly left out.

### Opaque spec fns

```tygin
opaque spec fn sorted(a: arr(int), n: int) -> bool =
  forall i, j {a[i], a[j]} :: 0 <= i && i <= j && j < n ==> a[i] <= a[j]

lemma sorted_le(a: arr(int), n: int, i: int, j: int)
  requires sorted(a, n) && 0 <= i && i <= j && j < n
  ensures a[i] <= a[j]
{
  reveal sorted;
}
```

An opaque spec fn is uninterpreted, like one without a body, except
after the statement `reveal f;`, which assumes its definition (`forall
args {f(args)} :: f(args) == body`). Code that only passes `sorted(a,
n)` from one contract to the next then sends the solver no quantifier,
and the few places that need the definition say so (a lemma, as above,
or `reveal` at the start of a function that builds the fact). A
`reveal` holds until the end of its path: inside an `assert ... by`
block only there. `reveal` of a spec fn that is not opaque is an error.

`examples/hints.tgn` uses all three.

## A full example

`examples/sorted.tgn` has:

- a binary search that `requires sorted(a, n)` and proves its answer exact;
- an insertion sort that `ensures sorted(a, n)`;
- an in-place `reverse` proved against `old(a)`;
- a `main` that sorts and then searches, which checks only because
  `sort`'s `ensures` gives `find` its precondition.

## Limits

- Contents are tracked for `int` (fixed widths, `u64` and `i128` too), `bool`,
  float, f32, extern struct, scalar-tuple and simple-enum arrays only (not `str`,
  record, text or payload-enum arrays).
- Lemma and axiom parameters are contents, not arrays: a lemma cannot
  take a `str` or payload-enum array, or one with a length; pass `n`
  separately. A lemma's `arr(Color)` knows nothing of the tag range.
- Multisets are for `int` and simple-enum arrays (`mset`) and `bool`
  arrays (`trues`), not `str` arrays.
- A slice `a[i..j]` passed as plain contents (`arr(int)`, as `mset` and
  `perm` take) needs its length written (`j - i`); only `seq(T)`
  parameters take it along (`perm_seq`, `bperm_seq`, `mset_swap_seq`
  in `std/mset`). A `seq` exists only as a spec fn, lemma or
  axiom parameter (no `ghost let` of type seq, no seq results), and a
  spec fn cannot return one. Counterexamples for goals about an
  uninterpreted spec fn of a slice (`mset`, so `perm`) show slices of at
  most 6 elements, and none when a slice's bounds are a quantifier's
  variable.
- Floats are values in contracts, lemmas and quantifiers, but
  the solver knows rounding only by its error bounds (see
  [Floats](floats.md#what-the-checker-knows-about-floats)).
- Quantifier reasoning can fail (or be slow) where a human sees the proof
  at once. Smaller, guarded invariants help, and so do the
  [proof hints](#proof-hints).
- Triggers are terms of array reads and uninterpreted or opaque spec fn
  calls only (no comparisons, `if`, `/`, `%`, bit operators or defined
  spec fns), and the solver may still instantiate a quantifier from a
  term it builds itself. A `reveal` cannot be undone in its path (put
  it in an `assert ... by` block to limit it), an opaque spec fn's
  definition is not available to the bodies of other spec fns, and
  `assert ... by` drops every fact of its block, also ones a later proof
  would have liked (call the lemma again there).
