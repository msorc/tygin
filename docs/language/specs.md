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

Arrays of `str` and enums have no tracked contents: each read is *some*
value of the element type.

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
  requires n > 0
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

## Quantifiers and `==>`

`forall x, y :: body` and `exists x :: body` range over all ints (write
`x: bool` for a bool). `p ==> q` is implication; it binds looser than
`||` and groups to the right. Quantifiers are erased-only, while `==>`
also works at runtime as `!p || q`.

Keep quantifiers *guarded*, as in `forall k :: 0 <= k && k < n ==> ...`:
the solver instantiates them from the terms it sees, and guarded,
array-indexed bodies are what it handles well.

## `spec fn`

A `spec fn` names a static function. It can appear in any erased
position, never in runtime code.

```tygin
spec fn sorted(a: arr(int), n: int) -> bool =
  forall i, j :: 0 <= i && i <= j && j < n ==> a[i] <= a[j]
spec fn sq(x: int) -> int = x * x
```

The rules:

- Parameters are `int`, `bool`, `arr(int)` or `arr(bool)` (array
  contents, without a length), and the result is `int` or `bool`.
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

fn fib_iter(n: nat) -> (r: int) ensures r == fib(n) {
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

## A full example

`examples/sorted.tygin` has:

- a binary search that `requires sorted(a, n)` and proves its answer exact;
- an insertion sort that `ensures sorted(a, n)`;
- an in-place `reverse` proved against `old(a)`;
- a `main` that sorts and then searches, which checks only because
  `sort`'s `ensures` gives `find` its precondition.

## Limits

- Contents are tracked for `int` and `bool` arrays only.
- Lemmas and axioms cannot take arrays, so a fact about array contents
  is stated in a `spec fn` and proved in the function that needs it.
- Sorting proves sortedness but not that the result is a permutation of
  the input; stating that needs multisets, which are not supported yet.
- Quantifier reasoning can fail (or be slow) where a human sees the proof
  at once. Smaller, guarded invariants help.
