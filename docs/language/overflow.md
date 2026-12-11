# Integer overflow

By default the checker treats `int` as a mathematical integer while the
compiled program uses `int64_t`. Proofs about values that stay well inside
int64 are exact, but a program that overflows at runtime may still verify.

## `--check-overflow`

```sh
tygin check --check-overflow prog.tgn
tygin run --check-overflow prog.tgn
```

In this mode every runtime `+`, `-`, `*`, `/`, `%` and unary `-` must be
proved to produce a result in `[-2^63, 2^63 - 1]`. The proof may use the
facts that are always true at runtime:

- the operands are int64 values;
- every int bound to a name, every array length and every int field of a
  record in scope is an int64 value;
- a result already checked is an int64 value from then on.

```tygin
// Safe midpoint: 'lo + hi' could overflow, this cannot.
fn mid(lo: nat, hi: int) -> int requires lo <= hi = lo + (hi - lo) / 2

// A bound in the precondition makes the product safe.
fn square(x: int) -> int requires -3037000499 <= x && x <= 3037000499 = x * x

fn main() {
  println(mid(10, 20));
  println(square(5));
}
```

Code that is erased is not checked: asserts, lemma bodies and lemma
arguments. Float arithmetic is not checked either: it is IEEE and
overflows to infinity, which is defined ([Floats](floats.md)). A result
of `to_int(x)` is known to be in int64's range, since it saturates.

A failure looks like this:

```
error: this '*' may overflow int64
  = --check-overflow requires every runtime result to fit in [-2^63, 2^63 - 1]
  = cannot prove: n * r >= -9223372036854775808 && n * r <= 9223372036854775807
  = counterexample: n = 2, r = 4611686018427387904
```

Ways to fix it:

- bound the inputs with `requires`;
- test the bound at runtime and handle the big case separately (see
  `add_sat` in `examples/overflow.tgn`);
- carry a bound in a loop invariant or an `ensures`.

`INT64_MIN / -1` is the one quotient that overflows, and `x % -1` is also
undefined in C for `x = INT64_MIN`; both are caught.

A test file can ask for the mode with a second header line,
`// flags: --check-overflow`.
