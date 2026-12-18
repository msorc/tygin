# Proofs

Proofs in Tygin look like code. They are checked by Z3 and produce no
machine code.

## `assert`

`assert P;` proves `P` from the facts known at that point and then
assumes it. Asserts are erased, and calling runtime functions inside them
is not allowed. `assert P by { lemma(x); }` proves `P` with the facts of
the block's proof steps and keeps only `P` afterwards
([Proof hints](specs.md#assert-by)).

## Ghost lets

`ghost let x = e;` names a value at one point of a body, for proofs
only. The value is an int, a bool, or the *contents* of an `int`/`bool`
array (an array variable, `old(a)`, `a[i := v]`, a field array like
`p.items`, or a spec fn returning `arr(int)`). Like an `assert`, a ghost
is erased: `e` is never computed, so it cannot call runtime functions,
and runtime code cannot read `x`. Use it in asserts, loop invariants,
`decreases` and lemma arguments.

For an array, a ghost is a *snapshot*: later writes change the array,
not the ghost. That names "the contents before this write" anywhere,
not just on entry (`old(a)`), and in `main`, which has no `old`:

```tygin
import "std/mset"

fn main() {
  let a = arr_new(4, 1);
  a[0] = 5;
  ghost let before = a;  // [5, 1, 1, 1], whatever happens to a next
  a[3] = 9;
  assert before[3] == 1 && a[3] == 9;
  swap(a, 0, 3);
  mset_store(before, 4, 3, 9);  // a lemma about 'before', called after the write
  ghost let k = len(a) + 1;     // ints and bools too
  assert k == 5;
  println(a[0]);
  free(a);
}
```

A ghost before a loop is fixed for the whole loop, so it states what the
loop keeps: `invariant perm(a, mid, n)` says the loop only rearranges
the contents `mid` it started from (`examples/ghosts.tgn`, which also
uses a ghost int `c0` in `invariant c == c0 + i`).

Rules:

- A `ghost let` is immutable: `x = ...` is an error; bind a new ghost
  for a later value, or use a `ghost var`.
- It cannot hold linear values (lists, records, files) or `str`/enum
  arrays, whose contents are not tracked: name an index or `len(a)`
  instead. Nothing is moved or borrowed by a ghost.
- An annotation may be `int`, `nat` or `bool` (`ghost let k: nat = n -
  i;` proves `k >= 0`); contents take none.
- A closure may mention a ghost in its asserts, but not in its code.

## Ghost vars

`ghost var x = e;` is a ghost that changes. It is changed only by the
erased assignment `ghost x = e;` (a plain `x = e;` is an error, so an
erased statement never looks like code), whose value is checked like a
ghost's: no runtime calls, an int, a bool or contents. Otherwise it is a
`var`: after an `if` or `match` it holds the value of the path that
ran, and a loop that assigns it forgets it except for its invariant.
Use one for what the proof counts or accumulates but the program never
needs (`examples/ghost_vars.tgn`):

```tygin
fn index_of(a: &arr(int, n), x: int) -> (r: int) ensures 0 <= r && r <= n {
  ghost var probes = 0;  // elements looked at
  var i = 0;
  while i < n invariant 0 <= i && i <= n && probes == i decreases n - i {
    ghost probes = probes + 1;
    if a[i] == x {
      break;
    }
    i = i + 1;
  }
  assert probes <= n;
  i
}
```

A ghost var of contents follows writes made elsewhere: `ghost want =
want[i := v];` next to `b[i] = v;` keeps `invariant b == want`, and
`ghost m = add_one(m, x);` keeps a running multiset. The rules of ghost
lets hold too; an annotation (`ghost var k: nat = 0;`) is proved at
every assignment, a closure cannot assign one, and `ghost s[i] = v;` is
an error (write `ghost s = s[i := v];`).

## Lemmas

A lemma is a function over ints, bools, enums and array contents
(`a: arr(int)`, see [lemmas over arrays](specs.md#lemmas-over-arrays))
whose `ensures` is the theorem and whose body is the proof. Calling a lemma adds its `ensures` to
the known facts. An `int` parameter takes a `u64` or an `i128` too: in a
proof they are the integers they equal.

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

### Lexicographic measures

`decreases a, b, c` is a tuple of ints compared lexicographically: the
call (or loop iteration) must make some component smaller, that
component must be `>= 0` before, and all components before it must be
unchanged. Later components may grow when an earlier one shrinks.
Ackermann's function needs this:

```tygin
// checked: Ackermann's values outgrow int64, so n + 1 is tested at run time.
checked fn ack(m: nat, n: nat) -> (r: int) ensures r >= 0 decreases m, n {
  if m == 0 {
    n + 1
  } else if n == 0 {
    ack(m - 1, 1)
  } else {
    ack(m - 1, ack(m, n - 1))
  }
}

fn main() {
  println(ack(2, 3));
}
```

`while` loops and lemmas take tuples too (`while i > 0 || j > 0
invariant i >= 0 && j >= 0 decreases i, j { ... }`; see
`examples/ackermann.tgn`). A single int is a tuple of length one. In a
mutually recursive group every member's tuple must have the same length
(it is an error otherwise: pad a shorter one with a constant `0`). When
a proof fails, the message shows the tuple on entry and for the call,
for example `(1, 0) on entry and still (1, 0) for this call`.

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

A goal the solver cannot settle is reported in one of two ways:

- "the solver gave up without a counterexample": Z3 answered at once
  that it cannot decide the goal (nonlinear arithmetic, quantifiers it
  cannot instantiate, a spec fn of a slice). Break the step into an
  `assert`, or call a lemma that states the fact you need.
- "the solver ran out of time (5s)": Z3 searched until the timeout.
  The goal may hold but is too hard as stated: assert the intermediate
  facts so each step is small, move the hard part into a lemma, and
  keep `forall`s guarded by the range they are about.

Neither is cached on disk (they depend on the machine), so the next
`tygin check` asks again.

Quantified facts are used by instantiating them on the terms the solver
sees, so state each one about the element the goals read. A reversal
invariant `forall k :: 0 <= k && k < i ==> a[k] == mid[n - 1 - k] &&
a[n - 1 - k] == mid[k]` says something about `a[n - 1 - k]`, but a goal
about `a[j]` for `j` near the end needs the instance `k = n - 1 - j`,
which the solver finds only by luck. Two invariants, `forall k :: 0 <=
k && k < i ==> a[k] == mid[n - 1 - k]` and `forall k :: n - i <= k && k
< n ==> a[k] == mid[n - 1 - k]`, give it directly
(`examples/ghosts.tgn`). The solver answers each obligation from a
clean state, so a proof that needs such luck fails every time, never
now and then, on one solver version; another version (or a reordered
query) may be less lucky. `tygin check -stability N` finds such proofs
([Tooling](../tooling.md#proof-stability)), and the [proof
hints](specs.md#proof-hints) fix them: `assert P by { ... }` keeps a
step's lemma facts out of the later goals, a trigger `forall k {a[k]}
:: ...` names the terms that instantiate a quantifier, and an `opaque
spec fn` is known only where `reveal`ed.

When a proof is out of reach for now, [gradual verification](gradual.md)
lets the code run anyway: a `checked fn` tests the indices, divisors,
overflow, conversions and callee `requires` it could not prove, and a `trusted fn` (where `assume e;` is allowed)
states a contract without proving it.
