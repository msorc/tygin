# Indexed types

Tygin's types can talk about values. An index is a *static* term: an
integer or boolean expression the checker reasons about with Z3 and the
compiler then erases.

## Indices on ints and bools

| Written | Means |
|---|---|
| `int` | some int (a fresh index) |
| `int(n + 1)` | an int equal to `n + 1` |
| `nat` | an int with index `≥ 0` |
| `bool(x < y)` | a bool equal to `x < y` |

Arithmetic builds index terms, so `let y = x + 1;` has type `int(x + 1)`.

## Program variables in types

A parameter `x: int` (or `nat`, `bool`) names its own value statically,
so other types and clauses can mention it:

```tygin
fn get(a: &arr(int, n), i: int) -> int
  requires 0 <= i && i < n  // i is the value of the parameter
{
  a[i]
}
```

Any other unbound name in a *parameter* type, like `n` above, becomes an
implicit universal index: `get` works for every `n`, and the caller's
argument fixes it.

## Pre- and postconditions

```tygin
fn clamp(x: int, lo: int, hi: int) -> (r: int)
  requires lo <= hi
  ensures lo <= r && r <= hi
= if x < lo { lo } else if x > hi { hi } else { x }
```

- `requires P` is proved at every call and assumed in the body. One that
  can never hold gets a [warning](../diagnostics.md#contracts-that-can-never-hold).
- `ensures Q` is proved for the body's result and assumed after every call.
- Results can be named, `-> (r: int)`, or referred to as `result` when unnamed.

## Existential results

An unbound name in a *result* type means "some value", which `ensures`
can then describe:

```tygin
fn double_len(a: &arr(int, n)) -> arr(int, m) ensures m == 2 * n {
  arr_new(2 * len(a), 0)
}
```

## Path facts

Conditions become facts on the paths they guard:

- In `if c { A } else { B }`, `A` is checked assuming `c` and `B`
  assuming `!c`. Afterwards the result type is `ite(c, a, b)`, and facts
  learned in each branch survive as `c ⇒ facts`.
- In `p && q` the right side is checked assuming `p`; in `p || q`,
  assuming `!p`. So `i < n && a[i] > 0` is safe.
- `assert P;` proves `P` and then assumes it.

## Static arguments

When an index can't be inferred from the arguments, pass it explicitly:

```tygin
fn three[k]() -> int(k) requires k == 3 = 3
fn main() {
  println(three[k = 3]());
}
```

Static parameters have sort `int`, `bool` or an enum such as
`[s: State]` (see [Enums](enums.md)).

## Static lengths at runtime

If `n` is the length of a live array `a`, writing `n` in code compiles to
`a.len`, so a length index never has to be passed separately.
