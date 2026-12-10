# Proofs

Proofs in Tygin look like code. They are checked by Z3 and produce no
machine code.

## `assert`

`assert P;` proves `P` from the facts known at that point and then
assumes it. Asserts are erased, and calling runtime functions inside them
is not allowed.

## Lemmas

A lemma is a function over ints, bools and enums whose `ensures` is the
theorem and whose body is the proof. Calling a lemma adds its `ensures` to
the known facts.

```tygin
lemma mul_mono(a: nat, b: nat, c: nat)
  requires a <= b
  ensures a * c <= b * c
  decreases c
{
  if c > 0 { mul_mono(a, b, c - 1) }   // induction on c
}

fn main() {
  mul_mono(3, 5, 7);
  assert 3 * 7 <= 5 * 7;
}
```

Rules that keep proofs honest:

- A recursive lemma needs `decreases`; lemmas cannot be partial.
- A lemma may call only earlier lemmas, or itself, which rules out circular proofs.
- Lemmas cannot call runtime functions, touch arrays, or build records.

## Axioms

`axiom name(params) requires P ensures Q` states a fact without proof.
Axioms are trusted, so keep them few and obviously true.

```tygin
axiom mul_nonneg(a: int, b: int) requires a >= 0 && b >= 0 ensures a * b >= 0
```

## Termination

`decreases e` gives a measure. At every direct recursive call the checker
proves `e >= 0` and that the callee's measure is smaller than the
caller's:

```tygin
fn sum_to(n: nat) -> (r: int) ensures 2 * r == n * (n + 1) decreases n {
  if n == 0 { 0 } else { n + sum_to(n - 1) }
}
```

Functions without `decreases` are allowed but may not terminate. Lemmas
must terminate.

## When the solver needs help

Nonlinear arithmetic can make Z3 give up ("the solver gave up"). Break
the step into an `assert`, or call a lemma that states the fact you need.
