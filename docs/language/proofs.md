# Proofs

Proofs in Tygin look like code. They are checked by Z3 and produce no
machine code.

## `assert`

`assert P;` proves `P` from the facts known at that point and then
assumes it. Asserts are erased, and calling runtime functions inside them
is not allowed.

## Lemmas

A lemma is a function over ints, bools, enums and array contents
(`a: arr(int)`, see [lemmas over arrays](specs.md#lemmas-over-arrays))
whose `ensures` is the theorem and whose body is the proof. Calling a lemma adds its `ensures` to
the known facts.

```tygin
lemma mul_mono(a: nat, b: nat, c: nat)
  requires a <= b
  ensures a * c <= b * c
  decreases c
{
  if c > 0 { mul_mono(a, b, c - 1) }  // induction on c
}

fn main() {
  mul_mono(3, 5, 7);
  assert 3 * 7 <= 5 * 7;
}
```

Rules that keep proofs honest:

- A recursive lemma needs `decreases`; lemmas cannot be partial.
- A lemma may call only earlier lemmas, itself, or lemmas it is
  mutually recursive with. Every lemma in such a cycle needs `decreases`,
  and each call between them must shrink the measure (see
  [Termination](#termination)), which rules out circular proofs.
- Lemmas cannot call runtime functions, own, borrow or write arrays, or
  build records. They can read array contents passed to them as
  `arr(int)` or `arr(bool)`; a call passes an array's current contents.

## Axioms

`axiom name(params) requires P ensures Q` states a fact without proof.
Axioms are trusted, so keep them few and obviously true.

```tygin
axiom mul_nonneg(a: int, b: int) requires a >= 0 && b >= 0 ensures a * b >= 0
```

## Termination

`decreases e` gives a measure, an int. At every recursive call the
checker proves that the caller's measure is `>= 0` and that the callee's
measure, at the call's arguments, is smaller than the caller's:

```tygin
fn sum_to(n: nat) -> (r: int) ensures 2 * r == n * (n + 1) decreases n {
  if n == 0 { 0 } else { n + sum_to(n - 1) }
}
```

Functions without `decreases` are allowed but may not terminate. Lemmas
must terminate.

### Mutual recursion

Functions that call each other in a cycle form a *recursive group* (a
strongly connected component of the call graph, worked out from the
source before any body is checked). The rule above holds for every call
inside the group, from any member to any member, with each function's
own measure:

```tygin
fn is_even(n: nat) -> (r: bool) ensures r == (n % 2 == 0) decreases n {
  if n == 0 { true } else { is_odd(n - 1) }
}

fn is_odd(n: nat) -> (r: bool) ensures r == (n % 2 == 1) decreases n {
  if n == 0 { false } else { is_even(n - 1) }
}

fn main() {
  println(is_even(10));
}
```

Measures only need to be comparable ints, so they can be offset to make
one member's calls count as smaller: `size(t: &tree(s)) decreases 2 * s`
and `count(f: &forest(s)) decreases 2 * s + 1` let `count` call `size`
on a tree as large as the forest (see `examples/mutual.tgn` and
[Recursive types](recursive-types.md#mutual-recursion)).

- Either every function in a group has `decreases` or none has. A group
  where some have one is an error naming the function that lacks it; a
  group with none is allowed, and its functions may not terminate.
- Lemmas in a group must all have `decreases`, so mutually recursive
  lemmas are proved by induction on their measures, never in a circle.
- A generic function is one member however many instances it has:
  `ping[int]` calling `pong[int]` is checked against `ping`'s and
  `pong`'s measures.
- `spawn f(x)` is not a call here: the spawned task runs on its own and
  the spawner does not wait for it. Each task's own recursion is checked.
- Calls to functions outside the group are not compared. A terminating
  group can still call a function without `decreases`, or run a loop
  without one, that does not return.

Why this is enough: an endless chain of calls would have to stay inside
one group from some point on, since a call leaves a group only for a
group it cannot be called back from. Inside the group the measures would
then be an endless, strictly decreasing sequence of integers that are
all `>= 0`, which cannot exist.

`ensures` is assumed at every call, including calls inside the group;
for a group with measures that is a proof by induction on them. For a
group without `decreases` the facts hold only for calls that return
(partial correctness).

## When the solver needs help

Nonlinear arithmetic can make Z3 give up ("the solver gave up"). Break
the step into an `assert`, or call a lemma that states the fact you need.
When a proof is out of reach for now, [gradual verification](gradual.md)
lets the code run anyway: a `checked fn` tests the indices and divisors
it could not prove, and a `trusted fn` (where `assume e;` is allowed)
states a contract without proving it.
