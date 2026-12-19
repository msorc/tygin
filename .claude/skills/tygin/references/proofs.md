# Proofs

```tygin
// spec fns, quantifiers, old(a), a[i := v], lemmas and axioms.

// A defined spec fn is expanded where it is used (erased code only).
spec fn all_eq(a: arr(int), n: int, v: int) -> bool =
  forall k :: 0 <= k && k < n ==> a[k] == v

// An uninterpreted spec fn plus axioms: a recursive definition.
spec fn total(a: arr(int), n: int) -> int
axiom total0(a: arr(int)) ensures total(a, 0) == 0
axiom total_step(a: arr(int), n: int)
  requires n >= 0
  ensures total(a, n + 1) == total(a, n) + a[n]

// A lemma: the ensures is the theorem, the body (calls) is the proof.
lemma total_nonneg(a: arr(int), n: nat)
  requires forall k :: 0 <= k && k < n ==> a[k] >= 0
  ensures total(a, n) >= 0
  decreases n
{
  if n == 0 {
    total0(a);
  } else {
    total_step(a, n - 1);
    total_nonneg(a, n - 1);
  }
}

// Runtime code proved equal to the spec: call the axiom each step.
fn sum(a: &arr(int, n)) -> (s: int)
  requires n <= 1000
  requires forall k :: 0 <= k && k < n ==> 0 <= a[k] && a[k] <= 1000000
  ensures s == total(a, n)
{
  total0(a);
  var s = 0;
  for i in 0..n invariant s == total(a, i) && 0 <= s && s <= 1000000 * i {
    total_step(a, i);
    s = s + a[i];
  }
  s
}

// old(a) is the contents on entry; a[i := v] is an erased update.
fn fill(a: &arr(int, n), v: int) ensures all_eq(a, n, v) {
  for i in 0..n invariant all_eq(a, i, v) {
    a[i] = v;
  }
}

fn set_first(a: &arr(int, n), v: int)
  requires n > 0
  ensures a == old(a)[0 := v]
{
  a[0] = v;
}

fn main() {
  let a = arr_new(4, 0);
  fill(a, 3);
  ghost let filled = a;  // a snapshot of the contents, erased
  set_first(a, 5);
  assert a[0] == 5 && a[3] == 3;  // from the two ensures
  assert filled[0] == 3;          // the snapshot did not change
  total_nonneg(a, 4);             // facts about a's contents right now
  let s = sum(a);                 // sum only reads a: the fact survives
  assert s >= 0;
  println(s);  // 14
  free(a);
}
```

- `assert P;` proves `P` and then assumes it. A failed proof is reported
  and then assumed, so later errors are "assuming the earlier ones are
  fixed".
- Lemma facts are about the array contents *at the call*: call the
  lemma where the contents are the ones you mean, or name them first
  with a ghost and pass the ghost later.
- `ghost let x = e;` names an int, a bool or array contents at this
  point, for erased code only (asserts, invariants, `decreases`, lemma
  arguments). A ghost of an array is a snapshot: `ghost let s = a;
  a[0] = 9; assert s[0] == 0;` holds for a zeroed `a`. It cannot be
  assigned, read at runtime, or hold a list, record, file or
  str/payload-enum array.
- `ghost var x = e;` is a ghost that changes by `ghost x = e2;` (the
  `ghost` is required: plain `x = e2` is an error). Branches join it,
  loops keep only what their invariant says about it: `ghost var steps
  = 0; for i in 0..n invariant steps == i { ...; ghost steps = steps +
  1; }`. Contents change as a whole: `ghost s = s[i := v];`.
- A failing goal about `mset`/`perm` of a slice gets a counterexample with
  short slices and a note that `mset` of a slice is known only through lemma
  calls (check them).
- Nonlinear arithmetic can make Z3 give up: split it with `assert`s or
  prove a lemma (`lemma mul_mono(a: nat, b: nat, c: nat) requires a <= b
  ensures a * c <= b * c decreases c { if c > 0 { mul_mono(a, b, c - 1) } }`).
- Mutual recursion: either every function in the cycle has `decreases`
  or none, all with tuples of the same length; offset measures
  (`2 * s`, `2 * s + 1`) or use a tuple (`decreases m, n`, compared
  lexicographically) to order calls.

### Proof hints

When a quantified proof is slow, flaky or times out, give the solver
less to search:

```tygin
// Triggers, opaque spec fns with reveal, and assert ... by.

// opaque: an unknown fact except after 'reveal sorted;'. The trigger
// {a[i], a[j]} says which terms instantiate the forall.
opaque spec fn sorted(a: arr(int), n: int) -> bool =
  forall i, j {a[i], a[j]} :: 0 <= i && i <= j && j < n ==> a[i] <= a[j]

lemma sorted_le(a: arr(int), n: int, i: int, j: int)
  requires sorted(a, n) && 0 <= i && i <= j && j < n
  ensures a[i] <= a[j]
{
  reveal sorted;  // the definition, from here to the end of the lemma
}

fn is_sorted(a: &arr(int, n)) -> bool ensures result ==> sorted(a, n) {
  reveal sorted;
  var ok = true;
  for i in 1..n invariant ok ==> sorted(a, i) {
    if a[i - 1] > a[i] {
      ok = false;
    }
  }
  ok
}

fn main() {
  let a = arr_new(4, 7);
  if is_sorted(a) {
    // The lemma's facts prove the assertion, then are dropped.
    assert a[0] <= a[3] by {
      sorted_le(a, 4, 0, 3);
    }
  }
  println(a[0]);
  free(a);
}
```

- `assert e by { ... }`: the block holds lemma/axiom calls, asserts,
  ghost lets and `reveal`s only; afterwards only `e` is known.
- Quantified variables are ints; also `x: bool`, `x: float`, `x: f32`,
  `x: real`, `v: some_extern_struct`, `x: T` in a generic (not `u8`, `nat`
  or an enum: write the range as a condition). Over floats, `x` is any real
  number: facts special to doubles need a lemma with a float parameter.
- A trigger `{...}` goes between the bound variables and `::`; its terms
  are array reads or calls of uninterpreted/opaque spec fns (`+ - *`
  inside are fine), and together they name every bound variable. A spec
  fn with a body cannot be a trigger (make it `opaque`), nor can a slice:
  pass whole sequences, `{text_at(t, p, k)}`, not `t[0..n]`.
- `reveal f;` holds to the end of the path, or of the `by` block it is
  in; only an `opaque spec fn` can be revealed.
- `tygin check -stability 5 prog.tgn` re-proves everything under 5
  solver seeds and lists brittle and slow obligations (and the errors of
  a plain check).

## Properties of arrays, ghosts, slices

- **Properties of arrays**: `spec fn sorted(a: arr(int), n: int) -> bool
  = forall i, j :: ...`, then `requires sorted(a, n)` /
  `ensures sorted(a, n)`. `old(a)` is the contents on entry in
  `ensures` and invariants. Permutations: import the multiset library
  (`import "std/mset"`) and use
  `swap(a, i, j)` and `perm(a, old(a), n)` (`swap_bool` and `bperm`
  for bool arrays). For floats, extern structs and generic code:
  `import "std/perm"`, `perm_swap(a, i, j)` and `perm_of(a, old(a), n)`;
  `perm_from(a, b, n)` says each element of `a` is one of `b`, which
  carries a bound on all elements over a `sort`. A complete verified sort is
  in [patterns.md](patterns.md#sorting-and-binary-search).
- **Ghosts in use**: `invariant perm(a, s, n)` for a loop that rearranges what
  an earlier step left, `assert perm(a, input, n)` in `main` (which has no
  `old`), or `mset_store(s, n, i, v)` after the write `a[i] = v`. A `ghost var`
  counts steps or keeps a running multiset the program never needs. Ghosts hold
  ints, bools and int/bool/float/simple-enum array contents only.
- **Part of an array in a spec**: `a[lo..hi]` is the contents `a[lo]`,
  ..., `a[hi - 1]` from index 0. Declare a spec fn or lemma parameter
  `s: seq(int)` (contents with their length: `len(s)`, `s[k]`,
  `s[i..j]`) and pass the slice alone: `spec fn sorted(s: seq(int)) ->
  bool = forall i, j :: 0 <= i && i <= j && j < len(s) ==> s[i] <=
  s[j]`, `requires sorted(a[lo..hi])` (an array `a` or `old(a)` passes
  its own length). `std/mset` has seq forms: `ensures
  perm_seq(a[lo..hi], old(a)[lo..hi])`, `mset_swap_seq(a[lo..hi], p -
  lo, q - lo)` before `swap(a, p, q)`; functions taking contents and a
  length need it written (`perm(a[lo..hi], old(a)[lo..hi], hi - lo)`). Every slice is proved `0 <= lo <= hi <= n` where written: put
  `0 <= lo && lo <= hi && hi <= n` in the `requires`, and in a loop the
  bounds invariant *before* the one with the slice. Works for
  simple-enum arrays too (their tags). Erased only (at run time copy
  with `slice(a, i, j)`).
