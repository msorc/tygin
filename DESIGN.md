# Tygin design

Tygin is a language where an int or bool value can appear in a type,
where Z3 proves what the types claim, where owned values are used exactly
once, and where none of this exists at run time: proofs and indices are
erased, and the output is plain C with no runtime checks (except where
a program asks for them: see Gradual verification). This file
explains why the language is shaped the way it is. The package layout is
in [docs/internals.md](docs/internals.md), the plans are in
[ROADMAP.md](ROADMAP.md), and what is missing is in
[docs/limitations.md](docs/limitations.md).

```
source ─▶ load   (file and its imports ─▶ one program)
       ─▶ check  (signatures ─▶ bodies ─▶ SMT obligations)
       ─▶ cgen   (erase indices and proofs ─▶ GNU C11)
       ─▶ cc -O2 ─▶ native binary
```

## Principles

1. **Safety comes from proofs, not from checks.** An index is in bounds,
   a divisor is non-zero and a `match` is exhaustive because the checker
   proved it. The generated C never tests these at run time, except
   where the program asks: the checked operations (`try_get`, `try_set`,
   `try_div`) and the failed proofs of a `checked fn` or `trusted fn`.
   Safety is never silently dropped: a proof that is skipped is replaced
   by a runtime check, or the program says it trusts the claim
   (`trusted fn`, `assume`, `axiom`, `extern fn`).
2. **Proofs look like code.** Specifications are ordinary expressions
   over program variables; lemmas are functions; induction is recursion
   with `decreases`. Z3 does the arithmetic that other dependently typed
   languages make users write as proof terms.
3. **Resources are linear.** Arrays, records, heap enums, texts, files and
   channel endpoints are used exactly once (moved, freed or closed) or
   borrowed with `&`. That gives memory safety without a GC, no leaks, no
   data races between tasks, and lets the checker know that nothing else
   can change what a value holds.
4. **Errors explain themselves.** A failed proof shows a counterexample
   in the user's names, and the checker keeps going to report every
   independent error.
5. **Small trusted base.** Features are lowered onto a few mechanisms
   (index terms, path facts, linear bindings) so new features rarely add
   new soundness arguments. What is trusted: Z3, user `axiom`s, `extern
   fn` contracts, `trusted fn`s and their `assume`s, the C compiler and
   the C runtime.

## Indices and facts

- **Indices are SMT terms.** Every int and bool value has a static index
  (`x: int` is `int(x)`); arithmetic on values builds terms, and
  comparisons give `bool(term)`. Plain `int` means a fresh variable.
- **Constants are their values.** `const MAX = 64` is expanded before
  anything else is checked: the checker evaluates it and replaces each
  use with a literal that keeps the name for messages (`IntE.Const`). So
  types, contracts, termination, instances and generated C need no notion
  of a constant, and `arr(int, MAX)` is exactly `arr(int, 64)`. Textual
  expansion is safe only if a name has one meaning, hence three rules. A
  constant starts with a capital letter, because an unbound name in a
  parameter type is an implicit index and `const n = 5` would silently
  fix the `n` of every `arr(int, n)` in the file. It is visible only in
  its file and, when `pub`, in the files that import it
  (`Program.ConstScope`), so a program cannot change what a library's
  types mean. And it cannot be shadowed.
  Ints are computed without bounds and fitted to the type at the end:
  compile-time arithmetic has no overflow to report halfway. Rejected:
  constants as functions with a known result (`fn max() -> int(64)`, the
  old idiom, has no float, `u64` or `str` form usable in a type or a
  proof) and calls in constant values (an evaluator of checked code
  inside the checker).
- **Program variables appear in types directly.** In `fn f(n: nat, a:
  &arr(int, n))`, `n` is both a parameter and an index, with no separate
  binder. Unbound names in parameter types are implicit universals,
  solved at each call by unifying against the argument indices; unbound
  names in result types are existentials. `requires` becomes an
  obligation at the call and `ensures` a fact after it.
- **Path facts.** Conditions become hypotheses. An `if` (and a `match`)
  joins its branches: values become `ite(c, a, b)` and facts learned in a
  branch survive as `c ⇒ facts`. Every obligation asks Z3 whether
  `facts ⇒ goal` is valid.
- **Static lengths run.** If `n` is the length of a live array `a`, a
  runtime use of `n` compiles to `a.len`, so lengths are never passed
  twice.
- **Division** uses C truncation semantics in SMT, with a proved non-zero
  divisor. **Overflow**: static ints are mathematical and runtime ints
  int64; every runtime operation is proved to stay in range, assuming
  in-scope ints are int64 (true at run time), and so is every length a
  runtime `len(..)` gives (an element's, `len(v.data[i])`, too), so
  checked results are exact. A failure is an *error* by default, like
  any other unproved obligation: a verified program that overflows would make every other
  proof about it worthless. A file opts out with its header line
  (`overflow warn`: failures are warnings that never fail a check;
  `overflow off`: no checks, for demos whose arithmetic is unbounded on
  purpose), a run with `--warn-overflow` / `--no-check-overflow`, and
  `--check-overflow` makes every file's failures errors whatever its
  header says (to audit quiet libraries). The default came last, after
  a release with warnings by default in which the library, `examples/`,
  `apps/`, the tests and the documentation's programs were given bounds
  or an explicit `overflow off` (`docs/language/overflow.md` has the
  steps and the numbers). The repository's `overflow check` header
  lines were then *deleted* rather than kept: with `check` the default
  they say nothing, and a file that names the default invites the
  reader to look for a difference that is not there; the line stays
  accepted (and printed back by `tygin fmt`), so older code and a file
  that wants to state it explicitly still work.
- **Fixed-width integers** (`u8` ... `i32`) are refinements, not new
  arithmetic: a value is an int whose range is a fact where it is
  received and an obligation where it is stored, exactly like `nat`
  (`syntax.TNat` with a width). Arithmetic is mathematical, so there is
  no wraparound to reason about and no runtime check; wrapping is an
  explicit `wrap_u8(x)`, whose value the solver knows linearly
  (`x mod 256`, the same term in specs and code). C keeps scalars in `int64_t` and only stores
  narrow (arrays, fields, FFI), converting back on every read, so no
  operation ever runs in a narrow or unsigned C type. `u64` cannot be
  one of these: its upper half has no int64 representation (below). The width of a
  value travels in its type (`TyInt.Fixed`) only so that a plain `var`
  set from one keeps the range, which makes loops over byte arrays need
  no range invariant.
- **`u64`** is a value kind of its own (`TyU64`, C `uint64_t`), not a
  range of int, because `2^63 .. 2^64 - 1` has no `int64_t`. Its
  static term is still a mathematical integer, in `0 .. 2^64 - 1`
  (assumed where received, like a `u8`), so specs, invariants and the
  solver need nothing new: `u64` contents are int arrays, `hash[Self =
  u64]` is an int function, and a u64 and an int compare freely in
  erased code. At run time the two never mix implicitly, since every
  implicit conversion would either lose the upper half or the sign;
  `to_u64` (proves `>= 0`), `to_int` (proves `<= 2^63 - 1`) and
  `wrap_u64` (two's complement bits) are the three explicit ones.
  Literals take the type the context expects (`fs.want == "u64"`,
  the other operand of a binary operator, a parameter or field type),
  and those above `2^63 - 1` are always `u64`, so constants never need
  a conversion. `+ - * <<` follow the overflow mode like int's, with
  one difference: in `off` mode the result is `wrap_u64(math)`, the
  value C computes, so off stays sound instead of assuming an
  unbounded int (int's off mode is the mathematical one, which C agrees
  with only below 2^63). Wrapping on purpose is `wrap_u64(e)` around
  the arithmetic itself: it marks the ring operators it reaches
  syntactically (through `+ - * <<` only, since `/`, `%` and bit
  operators of a wrapped value are not the wrapped value of the
  mathematical ones), which then skip their checks, and the term is
  `math mod 2^64`. That makes hashes and PRNGs verifiable with
  contracts that state the exact wrap (`r == wrap_u64((h ^ b) * p)`)
  instead of opaque values. Bit operators reuse the int encodings (the
  operands are non-negative, so two's complement on infinitely many
  bits is the u64 operation; `~x` is `2^64 - 1 - x` and `>>` is the
  logical shift, `div` by `2^k`); constants outside int64 are `BigC`
  terms (a decimal of any size) with overflow-free folding. `u64(e)` is
  `TU64{Idx}` like `int(e)`: the value is the term, and the range fact
  is a hypothesis/ensures like any `u64` parameter's. `parse_u64`
  accepts digits only (no sign: a u64 has none, and `+` would be the one
  odd sign to allow); `to_float` of a u64 is the same SMT rounding of the
  integer as for an int, since the term is an int of sort `SInt`.
- **`i128`** (`TyI128`, C `__int128`) is a third value kind, built like
  `u64`: a mathematical integer in its range, separate from int, with
  explicit conversions. It exists because exact geometry and money need
  products of ints, and `int` cannot bound its way out: a sign test on
  64-bit coordinates has no 64-bit form. Making `int * int` give an
  i128, or converting silently, was rejected: the width of every
  operation should be read off the source, and the checker already says
  where an int is too narrow (`widenNote` then suggests the widened
  expression). `to_i128` has nothing to prove, so the cost of using the
  type is one word per operand. C's `__int128` is the whole
  implementation; a 256-bit type or a bignum would need a library and,
  with it, a different cost model, so it is not a small step from here.
  Literals stay within 64 bits (`IntE.Val`), since a larger one is
  readable as a product; a computed constant may be larger
  (`IntE.Big`). The operators go through `tl_i128_add` etc., which
  compute in `unsigned __int128`: with `overflow off` the term is
  `wrap_i128(math)`, and signed overflow would be undefined in C. A
  copyable closure's environment holds single words, so an i128 is
  captured only by a linear one.
- **Bitwise operators** keep ints mathematical: they are two's
  complement on infinitely many bits, which is int64's behavior on int64
  operands. Bit-vectors were measured and rejected: Z3's `int2bv`
  bridge timed out (10 s) on `0 <= x & y <= y` and on `x & 255 == x mod
  256` over 64 bits, and so did an exact bit-by-bit encoding. What the
  solver gets instead is linear where it can be exact (`~x = -x - 1`,
  shifts by a literal are `* 2^k` and `div 2^k`, a literal mask is a sum
  of `mod 2^j` terms per run of ones, `|` and `^` are `+`/`-` of `&`)
  and an uninterpreted `tg_band` with true facts (signs, bounds, int64
  closure) for `&` of two unknowns, added per query for each pair it is
  applied to. That is sound (the facts hold of the real operator) and
  as fast as ordinary arithmetic, but identities between two unknowns
  (`(x ^ y) ^ y == x`) do not follow from facts, and a counterexample
  to such a goal could be spurious. So a goal that mentions `tg_band`
  or `tg_pow2` and is not proved is **asked again over bit-vectors**
  (`static/bitvec.go`), as a targeted retry rather than in the main
  query (where `int2bv` was the problem): the goal (a `forall` in it
  skolemized) and the facts in its cone (sharing variables with it,
  transitively) that use only ints, bools, `+ - *`, `div`/`mod`, the
  bitwise operators, `wrap_W`, `ite` and connectives are translated to
  `(_ BitVec W)`, every int variable confined to `-2^63 .. 2^64 - 1`
  (int64 and u64), every non-literal shift amount to `0..63` and divisor
  to nonzero (the conditions C). W is computed from the terms (a
  variable 65 bits, `+` one more, `*` the sum, `<< k` k more, ...), so no
  subterm can overflow and the bit-vector operators compute exactly the
  integer ones under C: no `bvadd` overflow side conditions are needed.
  Unsat means no counterexample satisfies C; the query is then valid
  when the facts imply C (or the goal or C: a guarded quantified
  variable), an ordinary integer query. Sat gives values satisfying C,
  hence a real counterexample, used when no fact of the cone was left
  out. Runtime bitwise operators now assume their operands are int64
  (`bitOperands`, unless `overflow off`), as `noOverflow` assumes its
  result's range, so the range part is free in code; a lemma must state
  it (the error says so: `static.BitsRange`). Measured with
  `TYGIN_CACHE=off`: `examples/bit_identities.tgn` (xor swap, De
  Morgan, absorption, `x + y == (x ^ y) + 2 * (x & y)`, bits of `s | 1
  << k`, Gray code neighbours, xorshift64 keeping a nonzero state,
  popcount) verifies in about 1 s with 10 retries of 10 to 80 ms each;
  wrong identities fail as fast with real counterexamples; no other
  example, app or std file reaches the retry, and `make bench-check`
  is unchanged (21.1 s before, 21.8 s after, within noise).
  More axioms on `tg_band` (absorption, xor involution through a
  `tg_bxor`) were not taken: each identity needs its own axiom with
  E-matching triggers over nested applications, and the retry proves
  all of them, refutes the wrong ones, and leaves queries without bit
  operations untouched. Rust's precedence
  (bitwise between comparisons and arithmetic) avoids C's `x & 1 == 0`
  trap; `&`/`|` stay unambiguous because a borrow is only in types and a
  closure only where an operand starts.
- **`>>>`** is the logical shift Java and JavaScript spell that way: on
  an int, C's `(int64_t)((uint64_t)x >> k)`. Its term is `x` for `k ==
  0` and `(x mod 2^64) div 2^k` otherwise, which is that for every int64
  `x` and still linear for a literal `k` (`tg_pow2` otherwise, so the
  bit-vector retry covers it as `bvlshr` of the low 64 bits). An `x`
  outside int64 (only in erased code) loses its bits above 64, the one
  sensible reading of "the 64 bits shifted". On a u64 `>>` is already
  logical, so `>>>` is accepted as the same operator rather than
  rejected: code moved between int and u64 keeps its meaning. i128 has
  no bit operators, so no `>>>` either. `>>>=` is the compound form, as
for the other shifts.

## Errors and recovery

A failed proof is reported and then assumed (as Boogie and Dafny do),
unless the facts refute it, which would make the rest vacuous. A
structural error (types, names, linearity) skips the rest of its
statement: the names it binds get a poison type that every check
accepts, the linear values it mentions are exempt from leak and move
errors, and errors that depend on poison are dropped as cascades.
Signatures are needed by every caller, so an error in a type stops the
check before bodies; but an error in a `requires`, `ensures` or
`decreases` clause drops just that clause, which callers then neither
prove nor assume, and what it could have spoken about (the body's
parameters, a call's results) becomes poison, so the rest of the
program is still checked without cascades. Recovery only chooses which errors to show; a declaration with any error
is rejected. Counterexamples are re-explained in user terms: the values
of a loop's measure, the paths on which an invariant fails, the measure
of a recursive call.

**How a goal is printed** (`check/goal.go`). A spec fn's body replaces its
call in the term the solver sees, but the term remembers the call
(`static.Called`) and prints as it, with the body in a second note when
that is short: expanded goals ran to over 10,000 characters. The solver's
variables are the values a name had at different places, and may share
its spelling. In a failed goal a variable that is not its name's value at
that point is numbered (`b.n#1`), and a note says which line or loop
iteration made it (`fstate.births`, recorded per statement); one named
after a callee's result is shown as the part of the local that holds it.
All of this happens after the solver has answered, so no query or cache
key depends on it. A measure suggested for a loop (`howto.go`) is first
proved to work.

**Contracts that can never hold** (`check/vacuous.go`) are warnings: from
contradictory facts every goal follows, so `requires x > 0 && x < 0`
verifies any body, the mistake a user is least likely to notice. After the
bodies, one query per function and per record with a `requires` asks
whether its facts (clauses, parameter or field types, int64 ranges of
runtime ints) imply `false`, with a twentieth of the solver's time limit:
only a proof of the contradiction counts, an unknown is silence. Only then
do more queries find the first conjunct that closes the contradiction and
a minimal set it conflicts with. Instances, archetypes and copies of a
default method are grouped by the declaration's position and reported if
*all* are impossible: a contract may rule out one type, and usually the
first instance ends the search. `ensures false` and a literal `requires
false` state the intent and are silent. It is not an error because such a
function is sound: it cannot be called.

## Linearity

Linearity is checked by flow, not with separate proof objects: a
binding records where it was used up. Using an owned value by value
moves it, `&T` borrows it, and an argument cannot be moved and borrowed
in the same call. Every branch of an `if`, `match` or `select` must use
up the same values, the right side of `&&`/`||` uses up nothing, a loop
body may not change which outside values are used up, and leaks are
errors at block end. A `var` holding an array or list is refilled only
after its old value is used up.

**The program's end** (`check/stop.go`): `abort`, `todo` and `exit` assume
false and mark the path dead, as a `break` does, so what is owned there
is no leak (the process ends) and the branch does not have to use up what
the others do. Unlike after a `break`, code may follow (`abort(..); 0`),
and it is compiled, so its types are still checked. They have the type
the context expects, with fresh indices; where the context gives none,
a branch takes the type of the others and only a `let` needs an
annotation. A dead branch's value is left out of the join, so a `todo`
neither weakens nor proves the contract of the other branches. Lemmas
reject them: an unreachable end of a proof would prove anything.

**Lending a part** (`check/view.go`). `f(a[i..j])` borrows a range where a
`&` parameter takes an array or a text. There is no view type. One that
can be stored or returned needs lifetimes in types, and it would split
libraries into functions for arrays and functions for views. A view that
exists only as an argument needs neither: the callee is compiled and
checked as for any array, and C gets the same struct by value, `{j - i,
a.data + i}` (the capacity is used only to grow an owned array).

The parameter's contents are the term that specifications already had for
a range, `a[i..j]`, so the facts about a range in a `requires` and those of
the parameter are the same facts. After a call that may write the view the
array has fresh contents, equal to the old ones outside `i..j-1`, and the
callee's `ensures` is said of the new range. This is sound because the
callee reaches elements only through its parameter, and proves its indices
against `j - i`. It could be fooled only if a write through one parameter
changed what it knows of another, which is why two views of one array,
one of them written, are proved apart. That is an error also in a `checked
fn`: an `if` says better what should happen. A view and the whole array
keep the older rule, decided from the names. Rows picked by unknown indices
need no case of their own: the same cell would need the same column, so
disjoint ranges are enough, and equal ranges in different rows are
rejected although they would be fine.

The zero after a text is promised to C (`open_read`, `extern fn`s). The
byte after a view may always be read, since it is a later byte of the text
or its final zero. If it is zero the pointer is passed, otherwise a
terminated copy for the time of the call; code in Tygin never looks at it.
Texts without the final zero would copy every path instead.

**Borrowed locals** (`check/localborrow.go`). `let t = &place;` freezes the
variable at the root of the place until the end of the block, whatever part
is borrowed. So the pointer stays valid, the value of `t` is one term, and
no analysis of places is needed. Ending the borrow at the last use, as in
Rust, was rejected: a block is easier to explain, and `{ }` shortens one.
`let t = v.data[i];` without the `&` would look like a move. The frees that
`defer` puts at the end of the block come after the last statement and may
end the borrow; code deferred before them cannot use `t` any more. Only for
a `t` of the block being left, and only if the deferred expression does not
name `t`: so a loop, an operand or a `match` there cannot read it after the
write, and no order inside the expression needs to be known.

**Operands that assign** (`check/held.go`). A place that is an operand is
looked at in C after all the operands have run. One that frees a `var` and
gives it a new value (`a[{ free(a); a = arr_new(1, 0); 5 }]`) is rejected
from the syntax, as the flow analysis sees an owned array before and after.

The same goes for the element that a place goes through. `g[0][5] = v` loads
the row before `v` runs, so a `v` that swaps the row out (`replace(g, 0, x)`,
or a call that does) would leave the write in freed memory. Such an operand is
an error too (`heldElem`), for writes, reads and `replace`; ordinary calls had
that rule already.

## Termination

Functions that call each other form recursive groups: the SCCs of the
syntactic call graph, computed before bodies are checked (a generic
function and its instances are one node; `spawn` is not an edge). At
each call inside a group the checker proves `measure_caller >= 0 &&
measure_callee(args) < measure_caller`, so an endless call chain is
impossible. A measure is a tuple (`decreases a, b`), compared
lexicographically: some component i must shrink and be `>= 0` with all
earlier components equal (`lexDecreases`); one int is a tuple of length
one, and a group's tuples must have equal length. Either all members of a group have `decreases` or none do; a
group without measures is allowed but partial, and its `ensures` are
then partial-correctness facts. Lemmas must terminate, and may call only
earlier lemmas or lemmas of their own group, which rules out circular
proofs. Loops prove their `decreases` step per iteration.

## Arrays and contents

The contents of int and bool arrays are SMT arrays: `a[i]` is a
`select`, `a[i] = v` rebinds the array to a `store`, `arr_new` gives a
constant array. A borrowed parameter starts with unknown contents; a
syntactic fixed point over the call graph finds which functions may write
which `&` parameters, and only those calls give the caller fresh contents
afterwards (with the callee's `ensures`). `old(a)` names the entry
contents. `slice(a, i, j)` copies with the guarded fact `forall k :: 0 <=
k < j - i ==> r[k] == a[i + k]` (to lend a part without a copy, see
"Linearity"); the guard matters, since an unguarded
or lambda form makes failing proofs time out instead of giving a
counterexample. Arrays of *simple* enums (tag-indexed, no payloads)
are tracked the same way: an enum's static meaning is already its tag,
an int, so their contents are an int array of tags and every read adds
the tag range. That reuse is the point: spec fns, lemmas, `old`,
slices, record slots and `std/mset`'s `perm` work on `arr(Color)`
unchanged, and generic code (`map[Color, int]`) keeps its contents
clauses. The range is not a fact about whole contents (a quantifier
over every index on each array would slow every proof), so a lemma's
`arr(Color)` is just an int array. Strings and enums with payloads are
untracked as array *elements* (fresh per read): there is no term that
stands for their value. Floats and extern structs have one (below, "Float
arrays", "Arrays of structs").

An array *inside* a payload is another matter: a payload never changes
in place (a borrowed `match` binds its parts read-only, an owned one
moves them out), so the array's contents, and its length when the type
leaves it out, can be indices of the enum value that nobody writes
(`EnumDef.Slots`, made before any payload is elaborated, like a
record's slots). `Numbers(a)` records `a`'s contents in its type and
`match` hands them back; the same holds through record payloads and
generic enums (`Some(a)`), whose instances promote every hole of a
`T` payload, contents too. Indices that are never written cost only
equalities.

Contracts reach them by a static field path: `c.xs` is the slot of the
array `xs` in some payload of `c`, `c.Full.xs` names the variant
(required when several variants declare `xs`), and the path goes on
through record and enum payloads and record fields (`h.b.items`,
`s.top.xs`, `o.value`). Two other designs were weighed. Enum indices the
user declares for the contents (`enum cell(a: arr) { Full(xs: arr(int))
where xs == a }`) would make every signature carry them and need a new
index sort, and an expression that tests the variant (`c is Full`) would
add a construct where `c == Full` already exists. A path reuses what
records have (`fieldSyms`/`convField`: the same `len(p.items)`,
`p.items[i]` and contents), so `payloadSyms` only builds the tree of
slots per variant. The meaning is total: the slot is an index of every
value, and for a value of another variant it is simply unconstrained
(`constructPre` leaves it free). That is sound without a variant guard:
a contract about another variant's array can never be proved (an
`ensures` on an `Empty` result fails, a `requires` is never met for it)
and assuming it constrains a variable nothing else reads. Programs state
the variant beside it (`c == Full && len(c.xs) > 0`), the same way a
`where` would. Only what the value's indices hold is reachable: a term
mentioning a hole of a field (an indexed enum written without its
indices) or a variant's own index (fresh per read) has no static value, and the error names the type that stops
recording it (untracked.go). The paths exist only in erased code: at run
time the array is reached by `match`.

Scalar payloads are slots too (`EnumDef.Scalars`, made with the array
and float slots by `enumSlots`): an int, bool, fixed-width or `u64`
payload, the tag of an enum payload, and the indices of a record payload
written without them. So `At(i)` records `i`, `r.at` names it, and the
`match` arm that takes it out gets the same term. Nothing new is
assumed: the constructor equates the slot with the value it stores,
joins and loops treat it like any index, and the slot of another variant
is free. An int field of an extern struct and a declared index of a
record were already indices of a generic instance (`option[hit]`,
`option[box]`); they only lacked a name, which `o.value.tri` and
`o.value.n` now are.

Scalar slots go from a payload to the enum around it, and to a record
that holds the enum in a field, where they are ordinary slots rather
than frozen ones. A record's field can be written, also through a
`&job` parameter, and the caller keeps the type it passed; that is what
post-states handle (see Records): a callee that writes `j.st` has a
post-state for the variant and every payload slot of `st` (the path
"st" covers them all), forgotten by the caller unless an `ensures`
states it, and a loop that writes the field forgets them as a group.
Only the array payloads of an enum in a field stay frozen: such an enum
is linear, so the field is never assigned.

Arrays of arrays (`arr(arr(int), n)`, and `arr(text, n)`) use the same
machinery with a different meaning. A row is a linear element (built
with `arr_empty` and `arr_push`, borrowed in place, swapped by
`replace`), and what the array tracks for it depends on the row:

- Rows whose own contents are tracked are *two-dimensional*: entry `i`
  of the contents is row `i`, one term with its cells and its length. For
  rows of ints (fixed widths, `u64`, simple enums) and of texts (whose own
  contents are their texts' lengths) that is an SMT `(Array Int (Array Int
  Int))` with the row's length stored at the row's entry `-1`. Cells of
  another sort (bools, floats, structs, rows) cannot hold a length: there a
  row is a value of a solver datatype with two fields, the cells and the
  length (`static/rowsort.go`). Int rows could be such values too, but
  their encoding was there first and is measured (below), so only
  `rowsort.go` knows both. One term holds both, so every place that already carries
  contents (joins, `old`, `&` parameters' post-states, record slots,
  generic instances, ghosts) carries rows' contents and lengths with no
  new plumbing, and a stored row is `store(D, i, store(r, -1, len(r)))`.
- Other rows (texts' bytes, strs, payload enums) keep only their lengths: entry `i` is `len(a[i])`, and each
  read of such a row has fresh contents.

A separate term for the lengths would have needed no datatype, but
plumbing of its own everywhere contents go, which is what the single term
avoids. Rows of rows need nothing more: a write into `g[i][j]` is a write
of the row `g[i]`, one level at a time (`storeIntoRow`). The frame that
keeps lengths has one fact per level that every write goes through
(`keepInner`): the write paths of `fieldpaths.go` hold a step `[]` for each
index, so `q[i][j][k] = v`, at `[].[]`, leaves `len(q[i])` and `len(q[i][j])`,
and `replace(q[i], j, r)`, at `[]`, the first only. Below the last row the
same walk keeps the fields of structs that are not written. The rows that it does not write are kept
whole ("Which elements a loop or a call changes", below).

The solver handles the nested sort well. Measured before the
implementation with hand-encoded obligations (Z3 4.16, best of 5, 7 ms
of which is process start): a row write in a nested fill loop 13 ms,
the outer step 10 ms, a transpose step 14 ms, a wrong transpose (sat,
with a model) 69 ms, against 14 ms for the flat `a[i * w + j]`
encoding; `examples/matrix.tgn` (fill, identity, transpose, negate with
`old`, lent rows, a rectangular matrix record; 142 obligations) checks
in about a quarter of a second.

The cost is soundness bookkeeping: every write into a row is a write of
the outer array. `g[i][j] = v` stores `D[i := D[i][j := v]]` (the index
`i` of the place `g[i]` is kept when the row is read, `fs.rowIdx`);
`replace(g[i], j, v)` likewise; a row lent to a writing `&` parameter
(`f(g[i])`) gets the callee's post-state with its old length. Such a
write never changes a length, and the frame says so where contents
become unknown: the write-set analysis has a plain mode (every write)
and a *contents* mode that leaves out writes through an element, which
decides whether lengths may change. A two-dimensional parameter written
only through elements still gets a post-state, and the caller assumes
`keepLens` (`forall k :: 0 <= k < n ==> len(post[k]) == len(pre[k])`);
a loop that only writes into rows havocs their contents with the same
frame (`havocRows`); a record parameter written only in its rows gets
post-states for its two-dimensional slots only. The frame is guarded by
the number of rows: unguarded, a wrong goal timed out instead of getting
a counterexample. A loop that replaces or pushes rows (the contents
mode) forgets lengths too, as before. Writing the length at `-1` is
sound because every write into a row is at an index proved (or, in a
checked fn, tested) to be in `0..len`.

In static expressions a two-dimensional array is contents: `g[i][j]`,
`old(g)[i][j]`, `g[i]` as one row's contents (for `arr(int)` spec fns
and lemmas: `perm(g[i], s, n)`), `g` itself (`ghost let s = g;`, spec
fn and lemma parameters `g: arr(arr(int))`); `len(g[i])` reads entry
`-1` (and prints as `len(g[i])`). The same holds inside a generic
instance, where a clause about `T = arr(int)` values compares or stores
whole rows, with their length (`rowTerm`; see the collections' contracts
below). Lengths-only rows are reachable only as `len(g[i])`.

Rows may hold linear values (`arr(arr(text))`, `arr(arr(order))`): a
row's element is a place like any linear element (`g[i][j]`), and
`free` drops every element of every row.

## Records

`type T(i, ...) requires Inv { field: type, ... }` is a linear record
indexed by static terms. Field types may mention the indices
(`price: int(p)`), so construction infers the indices from the fields.
Only functions in `impl T` may construct or destructure a `T`: this
abstraction boundary is what makes an index such as "state is Paid"
trustworthy, while linearity keeps the value from being copied or
dropped. The invariant is proved at construction and assumed wherever a
record is received.

Fields may own arrays, linear enums and other records. Since nothing but
the record can reach an array inside it, the array's contents are one
more hidden index of the record (a *slot*, nested for records in
records): `v.f[i]` reads it, `v.f[i] = x` rebinds it, and invariants may
mention it. An array has a slot exactly when its contents are tracked
anywhere else (ints, fixed widths, u64s, bools, simple enums, rows):
`slotElem` reads that from the syntax, before types are elaborated, and
must agree with `dataSort`. Three rules keep this sound: the invariant of the record and
of every record on the path is re-proved right after each write, so it
holds between statements; a call never receives two overlapping places
when it may write one (`f(a, a)`, `f(v, v.f)`); and parts reached through
a borrowed `match` or an enum payload are read-only. A generic record
or enum held by a field (`m: map[int, int]`, `t: tagged[order]`,
`o: option[order]`) is instantiated early, while the record's own slots
are made, so the instance's slots become the outer record's. This
needs every type the instance mentions to have its slots already: they
are made on demand, and a type still being given slots (a cycle through
an enum) makes the instance late, its arrays untracked through the
field. What cannot change in place is kept as *frozen* slots
(`RecDef.Frozen`): the array payloads of an enum held by a field, the
length of an `arr(int)` or `text` field, the bytes of a text, and the
indices of a record held by a field written without them (`b: box`,
`rest: vec[text]`; the slot `b@n`). Writes, calls and loops leave them
alone, and only a new value of the record changes them.

The bytes of a text field are a frozen slot rather than one like the contents
of an `arr(int)`: a text is never written in place, and the field is linear, so
it is never assigned. That is why a loop or a callee that writes another
field keeps them without a word in its contract. All text fields have one,
not only those that an invariant names: it is one rule, a test on a field's
byte is remembered, and the cost is a term that no goal mentions (the uncached
check of `std/http*` and of `apps/stockroom` takes the same time with and
without). Texts in an `arr(text)` (their lengths only) and in a payload stay
out. That a byte is in 0..255 is said where the program reads one. For a
byte that only a contract names it would be a quantified fact per text in
every query, so it is said when a goal has failed, of the texts in scope that
the goal is connected to, and the goal is asked again (textbytes.go); a
counterexample then shows bytes too. The fact is bounded by the length, since
contents past it are arbitrary: `bytes_to_text` of an array made with
`arr_new(1, 1000)` has 1000 there.

Float and f32 fields are slots too, of a float sort (see Floats).

So are the other scalar fields that no index carries (`id: int`, `qty:
u8`, `ok: bool`, also `nat`, `u64`, `i128`), as the fields of an extern
struct always were (`scalarFieldSlot`): construction records the value,
every read gives the same term, `r.f = v` gives the slot v's value on a
local and through a `&` parameter (whose post-state carries it, only
for the paths the function writes: fieldpaths.go), joins take `ite`,
loops forget the slots they write, and contracts name them. Before,
such a field was a hole, fresh at every read, so `o.id = 7; assert o.id
== 7` failed. An enum held by a field contributes its parts as ordinary
(not frozen) slots: its variant (a tag-indexed enum written without an
index; the range is part of the record's invariant), its scalar
payloads (`EnumDef.Scalars`, shown as `j.st.code`) and its float
payloads. A write `j.st = Failed(3)` gives them all new values at once
(writeSlot); contracts reach them through the enum's own meaning
(`enumPartSym` over the field's type, whose indices are now these
slots), not as paths, so `j.st == Failed && j.st.code == 3` reads them
like a parameter's. This is what the post-states made possible: the
reason given below (under Enums) for leaving `j.st.code` untracked was
that a `&job` callee could change it behind the caller's type. The cost
is one more term per scalar field per record value; `make bench-check`
showed no measurable change (terms are free until a goal mentions them,
and loops havoc only the paths they write). The indices of an indexed enum in a field
written without them are still holes. Those of a record in a field were
too, so each read of `p.rest` had its own length and `for i in
0..vec_len(p.rest) { p.rest.data[i] }` could not be proved. A frozen slot
is sound for them: a record in a field is linear, so the field is never
assigned, a write to a field of it must equal the index that field
carries (`assignField`), and a `&` parameter's indices are fixed by its
type; only a new value of the holder has others.

**Structural equality and order** (valueeq.go). A value is its tracked
parts, so `a == b` on records and enums is a walk over them
(`valWalk.eq`): per field the equality of its terms, IEEE `==` for
floats (what `tl_eq_rec_*` computes, false for NaN), for arrays and
texts the lengths and a bounded `forall k :: 0 <= k < len ==> a[k] ==
b[k]` (not SMT array equality: contents past the length are free in
the model, so equal arrays built differently would differ), records
recursively, and an enum's tag plus, under `tag == V`, V's payloads. The
walk substitutes the owner's indices into each field's template and
treats a term that mentions one of the template's holes as untracked:
a hole is fresh at every read, and both operands would share the same
template variable, which would make the conjunct trivially true. What
cannot be expressed (a `str` in the elements of an array, a text in a payload, the
self-typed field of a recursive enum, a cycle of enums, an indexed enum's variant, a type parameter)
makes the term K incomplete. In code the result is then `K && u` with
one fresh bool u per comparison, sound because u is free; with every
part tracked it is K, so `assert a == b` is provable and a
counterexample shows the fields. In an `assert` or a contract the
incomplete case is an error naming the part (the owner's choice over a
silently weaker clause), thrown as opaque so that an instance of a
generic drops the clause, as for other untracked contents. Phantom
indices (no field carries them) are not compared, because the run time
does not compare them.

`<` mirrors `tl_cmp_rec_*`: each field gives `lt`, `gt` and `eq` (for a
float `eq` is `!(a < b) && !(a > b)`, C's `c == 0`, so a NaN field
passes the decision on), and the record's order folds them from the
last field: `lt = lt_1 || eq_1 && (lt_2 || eq_2 && ...)`. This is
quantifier-free, linear in the fields, and prints as the user would
write it (`a.x < b.x || a.x == b.x && a.y < b.y`). `a <= b` is `!(a >
b)`, so it does not give `a < b || a == b` when a float is NaN. Texts'
order is a fresh -1/0/1 tied to their equality. In contracts both sides
must be whole values named by a path (`valueView`: a name, record fields
of it, `old(..)`), the type must have `Eq`/`Ord`, and the walk must be
complete. `same_value(a, b)` on whole values is the same walk with sort
equality for floats. Trait contracts about `Self` values (`ensures
result == a`) now bind an impl at a record type whose parts are all
tracked. Elements of extern struct arrays (`a[i] < a[j]`) are left out
on purpose: tried, it made `std/order`'s `sort` prove `in_order` for
struct elements, but it also turned std/map's clauses about struct keys
(`m.keys[j] < k`) into obligations while the map's invariant
(`map_sorted_keys`, over `arr(int)`) is still dropped at a struct key,
so maps with struct keys stopped verifying. They stay as before: a
clause comparing whole elements is dropped in an instance.

Tuples are anonymous products with no invariant and no owner, so
anything may build or take one apart. Each part keeps its own index:
a tuple type in a parameter is elaborated part by part like separate
parameters (unbound names are implicit universals), in a result like
separate results (existentials). A tuple with a linear part is linear
as a whole, and the only way to use it up is to take it apart
(`let (a, b) = p;`, nested patterns desugar to one `let` per level), so
each part is still used exactly once. A tuple variable is a place,
like a record variable: `t.0` is a part's value in proofs, at run time
a copy of a copyable part, and a linear part is borrowed in place
(`len(t.1)`, `t.1[i]`, `f(t.1)` for a `&` parameter) the way a record's
array field is. `t.0 = v` writes a copyable part (the binding gets a new
type with that part replaced, SSA as for a whole reassignment); a
linear part cannot be overwritten, since the old value would be
dropped. Loops havoc only the parts they write. A `&(..)` parameter is
passed by pointer and treated like a borrowed record whose fields are
the parts: each written leaf (a scalar, an array's contents) gets a
post-state named `p.0` in `ensures`, `old(p.0)` its value on entry, and
an indexed part keeps its value, because the caller's type holds it. The
slots of a record part are leaves too, but `ensures` cannot name them.

Everywhere else a tuple stands for the record it would be with fields
`0`, `1`, ...: as a record field or a payload, its parts are fields
`f.0`, `f.1` of the enclosing record, sharing its slots, paths, field
writes and post-states, so no separate machinery was needed. An array
element is a tuple type without indices (an `Elem` of kind `RTup`
named by its type text); when every part is a scalar with a static
value the contents are tracked as an array of struct values, exactly
the extern-struct encoding (`a[k].0` in contracts, `a[i].0 = v` and
`a[i] = (x, y)` stored into the element, `same_value` on whole
elements); otherwise elements are read fresh like records'. Tuples are
type arguments part by part (`vec[(int, int)]`), channel messages and
task results (moved whole; a part that is an endpoint or a handle is
rejected), and `==`, `<` and print work part by part when every part
has the operation, compiled inline rather than through a per-type C
function.

## Enums and match

An enum without index parameters is *tag-indexed*: `State(s)` is a value
whose variant is `s`, variant names are static constants, and an enum can
be the sort of an index (`type order(s: State, p)`). Statically a tag is
an int, so Z3 needs no datatype theory, and counterexamples still print
variant names. An enum with parameters (`enum reply(ok: bool) {
Fail(code: int) where !ok, Done(value: int) where ok }`) proves a
variant's `where` at construction; the disjunction of all `where`s is its
invariant.

`match` checks exhaustiveness by proof: every variant without an arm
must be unreachable under the current facts, so `requires` or a result
type like `reply(b != 0)` can remove arms without a `_` fallback or a
runtime check. Arms join like `if` branches.

`x == V` with only a variant's name tests the variant, in code as in contracts
and whatever V's fields hold; `x is V` would be a second spelling for one
question. Code compares the tag with a number and moves nothing. For a
tag-indexed enum the test is the term `tag = V`, so its facts live and die with
the value's index like any other. An indexed enum has no static tag: the test is
a fresh bool that implies V's `where`, and its negation the disjunction of the
others', each with fresh names for the variant's own indices.

`match` has no arm that binds the rest of an owned enum (`other => other`).
After `if m == A { .. } else { .. }` the else branch owns an `m` known not to be
an A, which is the same. Most arms that only rebuild their variant change
the type of the result or stand in a two-variant enum, where there is no rest
to save arms on. And a misspelled lower-case variant would become a catch-all.

An enum on a cycle of types (`list` inside `list`, `tree`/`forest`), or
one whose payload holds a linear value, is linear: a heap node, used up
exactly once. Names in a payload type that are not enum indices (`m` in
`Cons(head: int, tail: list(m)) where n == m + 1`) are the variant's own
indices, solved at construction and fresh in each arm, so indices flow
through the recursion and `decreases n` proves termination. An owned
`match` moves the fields out and frees the node; a borrowed one borrows
them. Arrays of linear enums treat an element as a place, like a field:
`a[i]` borrows in place and `replace(a, i, v)` is the only way in or out.

Records and texts are array elements on the same terms (`arr(order, n)`,
`arr(text, n)`), and the hard part is construction: `arr_new(n, v)`
fills every slot with one value, which a linear enum can do only with a
payload-free variant (one shared static node that freeing skips), and a
record cannot do at all. The options were a constructor from a fill
function (`arr_from(n, |i| make(i))`), an array type with a capacity
index whose unfilled slots are unreadable, or growth. We chose growth:
`arr_empty[T = order](cap)` is an empty `arr(order, 0)`, `arr_push(a, x)`
moves both in and gives `arr(T, n + 1)`, and `arr_pop(a)` gives the last
element and `arr(T, n - 1)`. The type keeps meaning "n elements, all of
them present", so no read, `free` or `replace` needs to know which slots
are filled, and no proof obligation is new (only `n > 0` for a pop); the
capacity lives in C only (`tl_arr_*.cap`, 0 for an array made exactly
full, which the first push treats as full). A fill function would need
closures that capture linear values to build anything from existing
records, and a capacity index would put a second length into every
array rule (reads, `free`, loops, joins). Growth also works for every
element type, so `std/vec` is one type for all of them: `data: arr(T,
n)` grown by `arr_push`, with the capacity `c` a field kept for the type
(it tracks the C capacity exactly: the vector starts with room for `c`
and doubles when full, as `arr_push` does). The elements of an array of
records are tracked ("Arrays of structs"). Of an extern struct with a `str`
an element read gets fresh indices and the record's invariant (like a channel
message).

Since nothing about such an element survives its read, writing into one in
place is cheap to make sound: `a[i].price = v` and `a[i].items[k] = v`
read the element once (fresh indices plus its invariant), give it the
new value (for a field, any index that no other field carries takes
the value's), and prove its invariant, and that of every record on the
path, for the result; nothing is recorded, as the next read is fresh
anyway. The array must be one that may be written (owned, a `&`
parameter or a field of one, not a part of a borrowed value), and the
write counts as a write of its root (`computeWrites`). The same
statement on a local record variable (`o.price = v`, `o.state = Paid`)
changes the variable's type exactly as `a[i] = v` changes an array's
contents: the binding is rebound, branches join it with `ite` indices,
and a loop forgets the indices only the assigned fields carry, so a
state transition can be a field write instead of a rebuild in the
impl. A `&` record parameter is different: the caller keeps its type
from the signature, so there a field that carries an index must keep
its value and only unindexed fields (`id: int`, a slot with a
post-state, which the caller learns from the `ensures`) change freely. For that, C
passes a borrowed record by pointer (`tl_rec_R *`, the parameter used
as `(*p)`); it used to pass a copy of the struct, which shared the
arrays' buffers but not the scalars. The pointer is uniform (every
`&R`, whether the callee writes or not), because function types, trait
objects and generic instances must agree on one C shape per Tygin type;
it also saves copying large records at every call. A field of a field
(`b.o.price = v`) keeps its indices for the same reason as a parameter:
the type of `b.o` is fixed by `b`'s. A call that writes an array inside
an element (`fill(a[i].items, v)`) is checked like `a[i].items[k] = v`:
the element as the argument read it stands in, gets the callee's
post-state, and its invariant is proved after the `ensures`. `replace(a, i, v)` was widened to copyable elements for the same
generic code: `map[K, V: type]` swaps a value with it whatever `V` is.
A record cannot hold an array of itself: C lays out an array of records as their
structs, and anonymous struct typedefs cannot refer to themselves.

## Generics

Generics are monomorphized at the AST level: each use clones the
declaration with its type arguments substituted and checks the clone like
a hand-written one. There is no generic type theory to get right; proofs,
linearity and `==` are checked per concrete type, so `dup[T](x: T) ->
(T, T)` works for `int` and is rejected for a linear record. The costs
are C++-template-like: an unused body is never checked, and errors point
into the generic body with a note naming the instance and its use.

Type arguments carry no indices, but indices still flow through `T`.
Before bodies are checked, each generic body is analysed for which inputs
each result can be (a parameter, a payload or field of one, or a
constructor of these, under `match`/`if` guards), and every instance gets
that as an extra `ensures`. The analysis is not trusted: the clause is
verified by the instance like any postcondition, and what it does not
understand gives no fact. Generic enums and records are instantiated the
same way (`option[int]` is a type name); a payload of type `T` keeps its
index as an extra index of the instance, so `Some(3)` holds an `int(3)`.
Type arguments may be linear (records, texts, arrays, linear enums): an
instance whose payload or field holds one is linear itself, so
`option[text]`, `option[arr(int)]` and `result[order, E]` follow the
same use-exactly-once rules as what they hold, and a text's or an
array's length or a record's indices flow through `T` the same way
(their array contents do not). An array type argument is written
without its length (`arr(int)`, like `text`): the length is a property
of each value, so it becomes an index of the instance, and inside a
generic function's instance a lengthless array type means "some length".
An instance that uses such a `T` as an element (`vec[arr(int)]`) is
an array of arrays (below).

Constructor indices that neither the payload nor a `where` equation fixes
come from the expected type when the context states it: the function's
result type (through blocks, branches and arms) or a `let` annotation.
So `PFail(e)` in a function returning `pval(i, n)` is `pval(i, n)`, and
only the `where` of the variant is left to prove.

Where the context says nothing (`let p = if c { None } else { Some(1) };`), the
branches tell each other (`check/sibling.go`). A branch that ends in a variant
which leaves a type parameter open (`None`, `Ok(x)`) is checked after those that
do not, with their type expected. Each branch starts from the same state and its
facts are kept by its place, so the order cannot be seen. Two halves (`Ok(1)`
and `Err("x")`) are not put together: that needs types with holes, which nothing
else here has.

**Fixed widths in type arguments.** A plain value makes `T = int`
whatever its width: were `T` the width of the first argument, `max(px[0],
x)` with an int `x` would be an error. The width comes instead from what
cannot be an int: an array or an instance among the arguments, an
explicit `T = u32`, or the call's expected result (`widthsFromResult`),
which reaches the parts of a tuple too (`expect.parts`). That is what
lets a library's `(Some(old), m)` be checked at `V = u32`.

Bounds (`T: Eq`, `Ord`, `Copy`, `Show`, joined with `+`) move capability
errors out of instances. A call checks each type argument against its
bounds. A function with any bound is also instantiated once with an
*archetype* per type parameter: a placeholder enum without variants or
indices, linear unless a bound allows copying, on which `==`, `<` and
`print` are allowed only as the bounds say (and `match`, arithmetic and
`free` never). That instance is checked like any other and never
compiled, so the body is checked against its bounds once, even if never
called, by the same checker code rather than a second type system.
Concrete instances are still checked, which keeps the proofs that need
the real type (indices through `T`); errors the archetype already
reported are not repeated. Only `Copy` makes the archetype copyable:
`Eq`, `Ord` and `Show` are also had by linear texts and records, and a
trait by any record. Unbounded generics (`T: type` only) keep the
template-style checking.

Traits are user-defined bounds, built from the same parts. A trait's
method is a generic function template `hash[Self: Hash](x: &Self) ->
int` with no body; a call infers `Self` like any generic call, checks
the bound (an `impl Hash for T` exists, or the archetype has the bound),
and then calls the impl's method directly instead of instantiating the
template. Dispatch is therefore static (no vtables), and the C code is
an ordinary call. Inside the archetype check the template *is*
instantiated, as a body-less function whose contract is the trait's, so
a bounded generic is verified against the trait alone. What makes that
sound is the rule for impls, borrowed from function values: an impl's
method must refine the trait's signature at its type, its `requires`
implied by the trait's and its `ensures` implying the trait's, proved
by the same `refines` check that admits a named function as a value of
a function type. Concrete instances are checked again with the impls'
own (stronger) contracts. Coherence is global (one impl per trait and
type in the whole program), which plain imports make natural; there are
no orphan rules because there are no separately compiled packages. The
impls of a method share one write set (what any of them may write
through a borrowed argument, every call of the method may write), and a
call of a method is an edge to every impl in the termination call
graph. Generic enums and records take bounds as well, checked whenever
a type is written with arguments.

The three extensions reuse the same machinery. A *default method* (a
trait method with a body) is copied into every impl that leaves it out,
with `Self` replaced, so it compiles and dispatches like a written
method; its body is also checked once as a bounded generic whose `Self`
is an archetype bounded by the trait, which is what makes a default
sound for any future impl: it uses only the trait's contracts, and
every impl refines them. Errors the copies share with that check are
reported once. A *supertrait* (`trait Sub: Super`) is a bound that every
impl's type must have, checked where the impl is written; in return a
bound `T: Sub` expands to its supertraits (transitively) when the
archetype's capabilities are computed, so no call site changes. A
*generic impl* (`impl[T: Hash] Hash for option[T]`) is a family of
impls: its type is a pattern (a generic type applied to the impl's
parameters), a type has the trait when the pattern matches it and the
bindings satisfy the parameters' bounds, and a call instantiates the
impl's method for the type on demand, the way a generic function is
instantiated (same locking, same queue, same per-instance refinement
check and error notes). The method templates stay in the declaration
list, so the call graph and the write sets treat a generic impl like a
generic function, and its instances share its recursive group. The
impl is also checked once with archetypes for its parameters, like a
bounded generic. Coherence stays global and is decided on types only:
two impls overlap when their patterns unify, whatever their bounds.
That rules out specialization and blanket `impl[T] Tr for T` impls, but
keeps the question "which impl" a syntactic one, answered before any
body is checked.

*Static methods* (`fn zero() -> Self`, no parameter that mentions
`Self`) need nothing new either: the template `zero[Self: Zero]() ->
Self` is an ordinary generic function whose only type parameter no
argument gives. So `Self` comes from an explicit `zero[Self = int]()`,
or from the call's expected type: `widthsFromResult`, which already
bound type parameters inside an expected `option[T]`, also binds a bare
`T` result from the expectation's type argument (`expect.arg`, carried
from `let`/`var` annotations, the function's result, arguments of known
parameter types and fields). That rule is not specific to traits: any
generic whose result is a type parameter no argument gives is inferred
the same way. `T.zero()` is the call `zero[Self = T]()` when `T` is a
type parameter of the enclosing declaration or `Self`; method sugar is
decided by syntax before anything is resolved, so a local named like a
type parameter of its function is an error, and `T.m()` never depends
on what is in scope. A trait method must still mention `Self` somewhere
(a parameter or the result), or it would not be about the type.
Dispatch, refinement, defaults, archetypes and the call graph are those
of any method; a static method recurses like any function (a call of
`zero` is an edge to every impl's `zero`, and termination is proved
only where a `decreases` says so).

A trait's contract may speak about `Self` values (`ensures result ==
0`, `requires a + b < 1000` over `a: Self`). The template is
instantiated in three places, and each treats such a clause as an
instance of a generic treats a clause about `T` values (opaque.go):
at a concrete impl type the trait's signature is elaborated as the
refinement target (`implSpecs`, marked as an instance), so the impl is
held to the clause where the type tracks it (an int, a float) and to
nothing where it does not (a record's `==` when the record holds an
array of records); at an archetype
(a bounded generic's own check, a default body's check) the clause
cannot be stated and is dropped, neither proved nor assumed; default
copies are checked as instances of the default at the impl's type.
That is sound for the reason opaque.go gives: a dropped `ensures` only
gives fewer facts, and a dropped `requires` at an archetype is not
relied on, because every compiled instance is checked again at its
concrete type, where the call goes to the impl's own sig and its
`requires` is proved. The archetype check is an early report, not the
guarantee. The one place where a trait's contract is the guarantee
for a compiled call is dynamic dispatch, which no later check repeats,
so object safety now has two more conditions: every method takes a
`Self` value (a static method has no packed value to find the impl
from), and no `requires` names the `Self` parameter (at `Self = dyn
Tr` such a clause would be dropped, the call would not prove it, and
the impl the table runs would rely on it). Both are whole-trait rules
checked where `dyn Tr` is first written, so a `dyn Tr` can never stand
for `T` in a generic that calls a static method or relies on a `Self`
requirement: the type does not exist. `dynLayout` re-checks that no
`requires` was dropped from a dyn instance, as a guard.

*Associated types* (`type Item;` in a trait, `type Item = int;` in each
impl, `I.Item` in generic code) keep the rule that the impl is found
from `Self` alone: an associated type is a function of `Self`, fixed by
its one impl, which is why traits still have no type parameters. A
projection is resolved, never reasoned about (assoc.go). Every place
that substitutes type arguments into a declaration (instances, impl
methods at `Self = T`, the trait's contract at an impl's type, generic
type instances) resolves a projection whose base it substituted, at
once: a concrete base gives the impl's binding (a generic impl's with
its own type arguments substituted, matched like any generic impl), so
the instance is a program a user could have written by hand and the
existing proofs apply unchanged; an archetype base gives one more
archetype, `I.Item@f`, named from the base's name so that every
occurrence in one check is the same type, the instantiated trait
templates included (an opaque archetype per occurrence would make
`zero()` annotated `I.Item` and `next(it)`'s payload different types).
Its bounds are the trait's (`type Key: Ord + Copy;`) and the
function's (`[I: Iter, I.Item: Copy]`); like any archetype it is linear
unless `Copy`, with no variants or indices, so a bounded generic's own
check stays an early report and each compiled instance is checked
again. Impls' bindings are collected before types are elaborated (a
record field may already need one) and validated after: every
associated type bound once, to a plain type argument with the trait's
bounds (a generic impl's at its archetypes), never mentioning `Self`.
Declarations are checked syntactically first: a projection starts
from `Self` or a type parameter in scope whose bounds declare the name,
the trait is recorded on it (`(T as Tr).Item` when two bounds declare
it), and a type parameter cannot be named like an import alias, so
`m.Shape` and `T.Item` never mix. Resolution terminates because a
binding names only its impl's parameters, strictly smaller than the
impl's type; a depth limit (32) reports what the checks miss.
Inference skips parameters whose type is a projection (`I.Item = int`
does not determine `I`), and projection bounds are checked after
inference, like any bound. cgen never sees a projection, and asserts
so.

*Equality constraints* (`I: Iter[Item = int]`) stay inside the same
rule: a projection is resolved, never reasoned about. At the archetype
check the constrained projection resolves to the given type (its other
type parameters as archetypes) instead of a new archetype, so the body
uses ints as ints; at each call the impl's binding must be that type,
compared on resolved types, so every instance is again a program a user
could have written by hand. A type parameter that only a constraint
names is inferred by matching the constraint against the binding once
its base is known. A generic impl's parameters take constraints too
(`impl[A: Iter, B: Iter[Item = A.Item]] Iter for chained[A, B]`), with
the same two halves: its archetype check resolves `B.Item` to `A.Item`'s
archetype, and a concrete type the pattern covers has the trait only
when the bindings agree (`genImplBounds`, beside the bounds), so every
instance the checker makes is one a user could have written by hand.
Impl selection still never depends on bindings: an impl is found by its
pattern alone and coherence ignores constraints as it ignores bounds,
so a constraint can only make the one impl a pattern picked not apply
(the type then has no impl), never pick another, and two impls that
differ only in constraints overlap. A generic type's parameters still
take none: a type instance would exist or not depending on bindings,
and nothing needs that (`chained[A, B]` is any two iterators; only its
impl, and `iter_chain` that builds one, ask for equal items). *Trait objects with associated types* fix them in the type, `dyn
Iter[Item = int]`, named canonically (every associated type of the
trait and its supertraits, in declaration order, as resolved type
arguments), so two spellings of one type are one type; object safety
requires every one fixed, and then `Self.Item` in a method is a type
that does not depend on the packed value, so the table's signatures
are fixed. Packing projects each associated type from the packed
type's impl and rejects a written or expected type that differs, so
whichever impl the table runs was checked (by refinement at its own
binding) against the trait's contract at exactly the fixed types,
which is what a call through the object assumes and proves (a
`requires` about an `x: Self.Item` included; one about the `Self`
value stays excluded).

*Trait objects* (`dyn Shape`) add dynamic dispatch without a new proof
rule. A `dyn Shape` is a value of some type that implements `Shape`,
packed by `dyn Shape(x)`; the checker sees exactly what a bounded
generic sees of its `T`, an archetype: an opaque type with the trait's
methods and nothing else (no variants, no indices, no `==`, `print` or
`match`). So a method call on one instantiates the method's body-less
template, whose contract is the trait's, and the refinement rule for
impls is what makes it sound: whichever impl runs requires no more and
ensures no less. Packing checks that the type has the trait (and its
supertraits) and records the impls' functions; the C value is a box
and a per-(trait, type) table of small thunks that load the value and
call the impl's ordinary C function, so impls compile unchanged and
static calls keep their direct C call. A trait object is always
linear, whatever it holds: it owns the box, and `free` runs the packed
type's own drop through the table (a copyable value would make the
object copyable only if the box were shared or copied, which is more
runtime machinery for little gain). Borrowing is the usual `&dyn
Shape`. A trait is *object safe* when each method takes `Self` once,
as its first parameter (`&Self` borrows the object, `Self` uses it
up), and nowhere else: then a table entry's signature does not depend
on the packed type; and no `requires` names that parameter (see static
methods above). Other traits are rejected at the first `dyn`, with
the method named; nothing is checked for traits never used as objects.
The syntax is Rust's `dyn Tr`, because the type is not a trait but an
existential over it, and packing is explicit (`dyn Shape(r)`) rather
than an implicit coercion, so the allocation is visible and moves `r`
like any by-value argument. An array holds trait objects directly, as
it holds records: a trait object has no value to copy into every slot
of a new array, so the mixed array `arr(dyn Shape, n)` starts empty
(`arr_empty[T = dyn Shape](cap)`) and grows with `arr_push`; for the
element rules a trait object is a linear enum (`a[i]` is a place,
`replace` swaps, `free` frees every element through its table). Calls through objects are not edges to a known callee in
the termination graph's measure check (like function values, a
`decreases` proves termination modulo them), but they are edges to
every impl for the write sets and recursive groups, as static calls of
the method are.

The standard collections (`vec`, `map`, `set`, `deque`, `hashmap`,
`slotmap` in `std/`) are written in Tygin on top of these
pieces rather than built in: a generic record owning `arr(T, c)` with
its size as an index, functions
that take it and give it back (linearity makes that an in-place update),
and bounds for what the elements must support. The library is checked
like user code, so its specs are proved, not trusted. What a generic
signature can say is limited by the type system: sizes always;
contents only where they are tracked, that is for int, bool, float,
extern struct and simple-enum arrays. A generic may still state contents: in each instance, a
conjunct of a contract, record invariant, loop invariant or assert
that names contents not tracked there (an `arr(T, c)` at `T = text`
or at an archetype, a float, an archetype value) is dropped, neither
proved nor assumed (`check/opaque.go`). Dropping is sound because a
clause about untracked contents could not have been used by the body
of that instance anyway, and every concrete instance is checked on its
own, so at `T = int` the clause is proved. The alternative, int-only
copies of each function (`vec_push_int`, the older approach, now gone
from `vec`), duplicates code and loses the facts as soon as a user calls
the generic function; tracking contents of float arrays would need
the solver to see their values, which it cannot for floats and for
archetypes. With dropping, `map` states its key array's
sortedness in the type's invariant and membership in the contracts of
`map_insert`, `map_remove`, `map_has` and `map_get_or` (over the spec
fn `map_in_keys`), and `set` inherits them, at int and simple-enum
keys.

What is inside an `option` result is stated through its payload's
promoted index: in an instance `option[int]` the payload of
`Some(value: T)` is an index of the type (see generic types), and a
static expression names it `o.value` (`enumSym`'s `payloadIdx`). So
`map_get` says `o.value == m.vals[i]` for the key's index `i`, with no
new spec construct. Only scalar payloads (int, bool, float, simple
enum) have such a name (an array or text payload is named by its
contents, the payload slots); for a record the promoted indices are its
indices, which `o.value` would misdescribe, so there (and at an
archetype) `o.value` is opaque and the clause is dropped like
untracked contents.

For a text or an array value the collections state its *length* and not
its contents. `len(o.value)` is the payload's promoted length, and
`len(m.vals[i])` the tracked length of a row of an array of texts or
arrays, which an instance has (rows' lengths are tracked through
`arr_push`, `arr_pop` and `replace`); so `map_take` says `len(o.value)
== len(m.vals[i])` for the key's index, `map_put` records `len(v)` at
the key, and every function that moves entries keeps the other lengths
(`map_insert_at`/`map_remove_at` carry them in their loop invariants,
`vec_push`/`vec_pop`/`vec_replace` and the hash map's `hashmap_add`/
`hashmap_remove_entry` state them). At an int or record value such a
clause names `len` of a non-array, which is opaque (dropped there). The
contents of an array value are stated by the same clauses as an int's,
`same_value(r.data[n], x)` and `a == old(a)[i := x]`. They need care, because
a row's contents and a plain array's are different things: a row of ints
carries its length at index -1 (rows.go), an array value does not, so an
equality of contents would be false. So a comparison with a row, and a store of
one, is of `Row(x, len x)`: the same cells and the same length (`rowTerm`,
`sameRow`). This is an equality of whole terms, also of the cells outside the
range, so it proves that a value *moved*, which is what the collections say. A
row of texts is known by the texts' lengths (`sym.cells` is off): it is
compared as other values with an unknown part (`markKnown`). Clauses about
a text key (`m.keys[i] == k`, from a run-time `==` whose static result knows
equal lengths only) stay dropped, since a text's bytes in an array are not
tracked. A generic spec fn takes no rows as its `T`, so
`hashmap_at` says nothing of array values. A record value has no static value
at all (its indices are not named by a generic contract), so nothing is
stated for it.

Collections of records and texts avoid fill values the same way `vec`
does: no array slot is ever empty. A map keeps its keys in an `arr(K,
n)` and its values in an `arr(V, n)` of exactly its entries, so its only
index is its size; an entry goes in or out at an index by carrying
elements along with `replace` (`map_insert_at`/`map_remove_at`: each
element is swapped with the one carried from below, O(n), no second
array), which works for every element type and, on copyable ones, is a
tracked write, so the same generic function states the shifted
contents at `K = int`. A deque is two stacks (the front half reversed)
instead of a ring buffer, whose unused slots would need a value; a pop
from an empty half first moves half of the other over, which keeps pops
amortized O(1).

Keys that are texts or records needed an order on linear values. The
choice was between a second, trait-based order (`trait Order { fn
cmp(a: &Self, b: &Self) -> int }`, with impls per type) and widening the
built-in bounds. Tygin widens them: `Eq`, `Ord` and `Show` are
operations that only look at their operands, so `==`, `<` and `print`
borrow linear operands in place (texts compare by bytes, records field
by field in declaration order, like Rust's derived `PartialOrd`), and
texts and such records satisfy the bounds. A trait would have made
every simple enum key need an impl and given the solver nothing more
(its contract cannot relate two `Self` values).

At first a built-in bound still implied `Copy` in a generic's own check,
so existing `T: Ord` code that copied values kept working, and
linearity at a text or record was checked only per instance: `max[T:
Ord](a, b) = if b < a { a } else { b }` verified on its own and failed
in `max[text]`, an error inside a library at the user's call. Now only
`Copy` copies: a `T: Ord` value is linear in the declaration's own
check, so that mistake is reported once, at the declaration, with the
two fixes in a note: `T: Ord + Copy` when the generic is meant for
copyable types (a text is then rejected at the call), or `&T` (a plain
copy when `T` is copyable, so `index_of(xs, 3)` and `map_has(m, 7)`
still work), moving each owned value once and dropping the rest with
`free(x)`, which takes a value of any type and does nothing for a
copyable one (`std/order`'s `max`, `min` and `clamp` free the arguments
they do not return, so they work at texts). Since `==`, `<` and
`print` only borrow, generics that just compare or print need no
change. The migration was `+ Copy` on the generics that copy elements
out of arrays (`max_of`, `sort`, `swap`) and `&T` on the ones that only
look at a value (`index_of`, `vec_find`); the LSP offers `+ Copy` as a
quick fix on the error.

A generic states an order on its elements with `<` of `T` itself, as
in `std/order`'s `sort`: `ensures no_nan(old(a), n) ==> no_nan(a, n) &&
in_order(a, n)`, where `in_order` is a generic spec fn `forall i, j ::
.. ==> !(a[j] < a[i])`. This needed no change to the language: at the
archetype the clause is about untracked contents and is dropped, and
each instance proves it with that type's own `<` (int, the tags of an
enum, IEEE for floats). `!(a[j] < a[i])` rather than `<=` is what a
generic can write (`Ord` gives `<`); at ints it is the same. Floats are
why the promise has a condition: a NaN is unordered, so a sort over
one leaves the array out of order, and `no_nan` (`a[k] ==
a[k]`, true at every other `Ord + Copy` type, so ints and enums pay
nothing) says there is none. The alternatives were a sort per tracked
type (`sort_int`, ..), which duplicates the algorithm, and a trait
contract on `Ord` (a strict weak order), which contracts cannot state
(they never relate two `Self` values).

The sort itself is a heapsort: it moves elements only by exchanging two,
so `perm_of` is kept by the same `perm_swapped` step per exchange as an
insertion sort, and it needs no scratch array. Its order proof is
`heap_from` (no child above its parent, children `2p + 1` and `2p + 2`,
stated without a division), `split_ok` (the heap is below the sorted
tail) and a lemma that the top of a heap is its largest element; every
fact is under `no_nan`, as a NaN breaks the transitivity they use. A
merge sort would be stable, but merging into a second array changes
which positions hold what, so its permutation needs counts over ranges
of two arrays rather than one lemma per exchange; stability is not
promised.

The hash map takes its hash function from a trait (`K: Hash + Eq`).
That equal keys hash alike cannot be a trait contract (contracts
speak about ints and bools, never relate two `Self` values), so it is
a rule on the impls of `std/hash.tgn`'s `Hash` (`check/hashagree.go`):
`hash` is deterministic, which is syntactic (its body and everything
it calls use only built-ins whose result depends on their arguments,
no extern fn, no function value, no `select`; Tygin has no global
state), and the key type holds no float, the one `Eq` type whose `==`
is not identity (`0.0 == -0.0`). Together they give the agreement for
every key type.

The agreement also makes the hash a function the solver may name: for
a key type whose values are static terms (int, bool, simple enums by
tag), `hash[Self = T](x)` in a specification is an uninterpreted
function, and each runtime call of the impl assumes its result equals
it (`check/hashspec.go`). This is sound because the impl is
deterministic and `==` on such keys is equality of the terms; it
promises nothing about the value, so no proof depends on what an impl
computes.

The hash of a text reads eight bytes at a time, as `t[i] | t[i+1] << 8
| ..`, which gcc and clang turn into one load. Byte-wise FNV-1a took three
times as long from 32 bytes on, and kept to 48 bits it left texts that
differ only in the top bits of their bytes in one cluster of the table.

The hashes are keyed with `hash_seed()`, a number drawn once per process, so
keys from a request cannot be chosen to collide. That keeps the rule above:
within a run it is a constant, like `arg(i)`, so `hash` is still a function
of its argument, and the solver never knew its values. A seed in each map
would need the hash to take it as an argument, in the trait and in the map's
invariant. Texts use SipHash-1-3, which costs a map with text keys 10 to 20%
over the unkeyed mixer before it. Its state is four `var`s in one loop:
passed around as a tuple, gcc kept it in memory, and it took twice as long.
Numbers use two multiplications. They had no hash at all (`hash(x) = x`), and
30,000 keys that are multiples of 2^20 took a second to insert; now it is 1.4
ms. The price is locality: a map of a million ints 0, 1, 2, .. used to be
walked in the order of its table, and lookups in it now miss the cache (three times as
long). At a thousand entries there is no loss.

The hash map keeps its entries dense, like Python's dict: `keys:
arr(K, n)` and `vals: arr(V, n)` hold exactly the entries, so keys and
values may be linear (texts, records, lists): no slot has to be filled
with a value that is never read, which is what kept the first,
slot-array map at `Copy` keys and values. Entries are pushed by
inserts; a removal moves the last entry into the hole (`arr_pop` and
`replace`), so an entry's index is stable only until the next removal.
An index table `slots: arr(int, c)` (0 empty, -1 a removed mark, i + 1
entry i) is probed; each entry also stores its key's hash (`hs`, so
rebuilding the table never hashes a text again, and a probe compares
hashes before keys) and its slot (`pos`, so a removal finds its slot
without a search). The type's invariant states the probe discipline:
slots and entries correspond one to one (`slots[pos[i]] == i + 1`),
every slot on an entry's probe sequence before its slot, from the slot
of its hash (`hash_slot_of`, defined by an axiom so its `%` stays out
of other proofs), is full or removed, each stored hash is
`hash[Self = K](keys[i])`, and the keys are distinct. That is what
makes "an empty slot ends the search" a proof. Sizes are exact for
free: the size is the length of the entry arrays.

Two choices keep it cheap. The table part of the invariant is one
uninterpreted predicate, `hashmap_table_ok(hs, pos, slots, n, c)`,
defined by an axiom only the library calls: a user's queries carry it
as an opaque fact, so they stay quantifier-light and a wrong claim gets
a counterexample (with the quantifiers in every map value's invariant,
the failing claims of `tests/fail` timed out). And all the table work
(finding a free slot, rebuilding, linking and unlinking an entry) needs
only the hashes, so it lives in functions that are not generic: a
bounded generic is checked once at its archetypes and again in every
instance, a plain function once per program. A first dense version
with the probing inside the generic functions took twice the
obligations of the slot-array map; this one takes fewer than it did.

The rest of the invariant is private too. Even with the table behind
`hashmap_table_ok`, a wrong claim about *two* maps in one function
(their values compared, or two `&hashmap` parameters) timed out at 5 s
while one about a single map got a counterexample in 0.4 s. The cause
is Z3's array theory: every array passed to an uninterpreted function
(`table_ok`, `dom`, `at`) becomes a shared term, and Z3 decides the
equality of every two such arrays of a sort by extensionality, each
time with a fresh index (13,000 `array-ext-ax` in 3 s); the invariant's
`forall i :: hs[i] == hash(keys[i])` turned each index into new terms,
and the one-to-one `forall` over the keys has finite models only for a
small `n`, so the model search never closed. With one map there are
too few arrays for it to matter. Patterns, `smt.relevancy 0`, weaker
array options and shorter timeouts each fixed some of the queries and
not others. Instead the three conjuncts only the library uses (the
table, the hashes, distinct keys, now `hashmap_distinct(keys, n)`, one
more uninterpreted predicate) are guarded: `hashmap_private() ==> ..`,
with `hashmap_private()` a nullary spec fn made true by an axiom that
only the library calls, first thing in every function that reads the
invariant. Proving `g ==> P` for an unknown `g` is proving `P`, so every
construction still proves the whole invariant; elsewhere the facts are
satisfied by taking the guard false, Z3 never instantiates them, and
the arrays are compared only where the goal needs it. The two-map
failures (`tests/fail/hashmap_two_*.tgn`) now answer in 0.4 to 0.6 s
with counterexamples, and the 21 repository files that import
`std/hashmap` check in 15.6 s instead of 18.1 s (`TYGIN_CACHE=off`; a
`tests/fail` case with bool keys went from 1.35 s to 0.5 s); nothing a
program proved needed those facts. `make bench-check` is unchanged
(20.7 s before, 20.8 s after, over 112 files).

The public contracts speak about two uninterpreted functions of the
entry arrays: the key set `hashmap_dom(keys, n)` (an array indexed by
key) and the values `hashmap_at(keys, vals, n)`, defined by two axioms
that only the library calls (the value one requires distinct keys, so
it never defines two values for a key), and two lemmas that do the
extensionality steps for an added entry and for swap-with-last. An
insert is then `dom(r) == dom(m)[k := true]`, quantifier-free, and user
proofs about keys are fast both ways (stating the effect as "for every
old entry there is a new one with its key, and the reverse" makes two
existential facts that feed each other, and Z3 loops on them). The
key set takes `arr(int)`, and `hashmap_at` is generic in the values
(`check/genspec.go`); at bool keys (whose contents are
`arr(bool)`) an instance reads each bool as the int 0 or 1
(`check/boolint.go`, `static/b2i.go`): bool contents passed for int
contents become `((_ map tg_b2i) a)` (Z3's array map of `ite(b, 1,
0)`), a bool index or a bool on one side of `==` with an int becomes
`(tg_b2i b)`. The reading is injective, so membership and equalities
mean at bool what they mean at int, and like any instance clause it is
proved by the instance's body and assumed by its callers in the same
form. Only instances convert (the lookup function carries the mode):
in ordinary code a bool where an int is expected stays an error. Array
map rather than a lambda: Z3 gives up on a failing proof that applies
an uninterpreted function (`hashmap_dom`) to a lambda (no model, like
a slice, seg.go), while the map is part of its array theory and gives
counterexamples; reads of a converted array are lowered to converted
reads (`b2i(a)[i]` is `b2i(a[i])`) so quantifiers over the bool array
are instantiated from the goal's terms. Measured: files importing
`std/hashmap`, `std/map` or `std/vec` check within 1% of before. Text
and record keys still drop these clauses (their contents are not
tracked), keeping size bounds and, through `hashmap_put`/
`hashmap_take`'s `option`, whether the key was there.

**Slot maps.** `std/slotmap` names values by a copyable handle (slot,
generation). The values and their slot numbers are dense arrays of
exactly `n` (swap-remove), and each slot has a generation and a position.
Four choices. (1) *One signed array for generation and liveness*:
`gens[s]` is the generation of a live slot and minus the last one of an
empty slot. A handle's generation is a `u32`, so one comparison tells both
"live" and "the same value", and the whole effect of an operation on
which handles are valid is one array store (`r.gens == m.gens[h.slot :=
h.gen]`), which callers reason about without quantifiers. The price is
one bit: generations stop at 2^31 - 1. (2) *Retire, never wrap*: a slot
is dropped from the free list when its last generation is removed, so
"stale stays stale" holds without a bound on the number of operations.
(3) *A free stack, not a list threaded through the slots*: the threaded list
saves 4 bytes per empty slot but needs a proof that it has no cycle; with
the stack, "no slot is listed twice" is the same back-pointer fact as for
the values (`pos[avail[i]] == i`). Its length is not an index of the type
(`avail: arr(u32)`, named by `len(avail)` in the invariant), so it does not
show in signatures. (4) *The cross links are an opaque spec fn*
(`slotmap_linked`), revealed only in the library. This does what
`hashmap_table_ok` and `hashmap_private` do for the hash map, without an
axiom. The library checks in 0.15 s on its own and
`examples/slotmap.tgn`, with three instances, in 1.7 s.

## Errors as values

Failure is a value: `result[T, E]` and `option[T]` are ordinary generic
enums, added like the I/O enums (`line`, `opened`) only to programs that
use them, so a program's own `option` still wins. `e?` returns the `Err`
(or `None`) from the function. Tygin has no `return`, so `?` is sugar
over `match`: before checking, a statement with a `?` and the rest of
its block become the `Ok` arm, and the `Err` arm rebuilds the error.
Proofs, linearity and C are then those of a hand-written `match`, and
the formatter keeps the sugar because it never sees the rewrite. That
is why `?` turns into a `match` only where the rest of the block is the
rest of the function (the body and branches in tail position), and why
its operands run before the rest of their statement. Everywhere else (in
a loop's body or condition, and in branches that are not the function's
result) the `Err` arm is instead an
internal early return (no surface `return` exists): the checker checks
its value as the function's result and marks the path dead, as a
`break` does, so loops need no new exit state, and the `match` has the
value of its other arm. `a && f()?` is rewritten to
`if a { f()? } else { false }` (`||` likewise), so a `?` that may not run
is always in a branch, and the facts are those of an `if`. A branch with
such a `?` must not run in the middle of its statement: in
`use(buf, if c { f()? } else { 0 })` `buf` would already be moved and the
early return would leak it unseen. So the whole `if` is hoisted into a
temporary, in its place among the statement's other `?`s, and `buf` is
found alive at the `?`. Where nothing is evaluated before it (a `let`'s
value, a result, the first argument when no later one has a `?`) it
stays, which keeps the type expected there. When the operand of a `?`
has a structural error, the `Ok` arm, which holds the rest of the
function, is checked with a poisoned value, so later errors still show.
The early path would skip the code that
uses up linear values, so an owned linear value alive at a `?` is an
error rather than an implicit drop: every use of a value that has a name
stays written.

*Temporaries* (`check/temp.go`, `cgen/temp.go`) are the one exception. A
linear value that is made where it is only borrowed, as in `expect(find(3) ==
None)`, `text_eq(int_to_text(n), "4")` or `make().n`, is freed when that call,
comparison or read is done. For a long time it was an error whose message gave
the three lines to write instead (`let`, the use, `free`). Every recorded agent
that wrote tests with owned results ran into it, and std, the examples and the
apps had over two hundred such triples, which say nothing that the one line does
not. It is safe because the value has no name, so nothing can use it later, and
a call cannot give back what it borrowed. Neither reason against destructors
applies: values with a name stay linear, and only values made of memory go this
way, whose end has no result to lose. A file, a connection, a task, a function
value with captures, a trait object or a C handle (or what holds one) still
needs a name, and so does a type parameter without `Copy`, which may be one of
these. An `Err` can go unseen in `f(x) == Ok`, but it was compared; a result
that nothing looks at stays an error. The value goes right after the call and
not at the end of the statement, as in C++ and Rust: a longer life would only
matter to a borrow that outlives its call, which does not exist. The checker
marks the expression that makes the value (`Node.Temp`), and the generated C
binds it, in its place among the operands, in a statement expression around the
borrower. The value of a `?` is a variable there already (its `Ok` arm's), so
borrowing it uses that variable up. One that is held while a later `?` may
return stays an error, as for every other value.

*Deferred cleanup* (`defer e;`, `errdefer e;`) lifts most of that cost
without giving the principle up. Destructors that run implicitly (Rust's
`Drop`) would make values affine rather than linear, and would hide the
result of a fallible cleanup: `close_file` reports a failed flush with
`false`, which a silent drop would lose. A `defer` is still written,
once, next to the value; the checker (`check/defer.go`, before `?` is
desugared) copies its expression to every exit of its block: the end
(around the block's result, into the branches of a result `if`/`match`,
else `let r = result; e; r`, typed with the function's result where
it is a `result` or `option` so a bare `Ok` still finds its type), each
`break`/`continue` that leaves it, and each `?` in it, whose Err arm
runs its `TryE.Cleanup` first. `errdefer` goes only to the last. From
then on the checker sees written frees: nothing new is proved, linearity
counts them like any others, and C gets them inline with no run-time
bookkeeping. The copies carry the `defer` they came from, which only
improves messages (a value used up before its deferred free; an
`errdefer`'s value still owned on success) and requires the expression
to be `unit`, so a result is never discarded. Scoping is by block, as
in Zig, not by function as in Go: a `defer` in a loop body runs every
iteration, and no run-time list of pending calls exists. A name the
`defer` uses must not be bound again in its block, since the copy at
the exit would see the new binding.

When the operand's error type differs from the function's, `?` applies
a *conversion*, declared as `convert fn f(e: E1) -> E2`. Rust's answer,
`impl From<E1> for E2`, needs traits with type parameters, which Tygin's
traits do not have (a method's result cannot vary with the impl), and a
trait per target type would make `?` search every trait for a method of
the right shape. A marked function is explicit, needs no new type
machinery and stays an ordinary verified function. The rules keep the
choice out of the checker's hands: one conversion per pair of types
(compared as written, like the error types of `result`), no chaining, a
by-value parameter (the error is moved) and no `requires` (every error
must convert, there is nothing to prove at a `?`). The operand's type
is known only while the body is checked, so the desugared `Err` arm is
completed there; the call graph, built earlier, has an edge from every
function with a `?` to every conversion, so a conversion that calls
back into a recursive function cannot escape the termination check.

## Derived JSON

`derive Json for order;` is sugar for an `impl` that the compiler writes.
General reflection or macros would be a second, larger language for one use,
and `derives Json` on the type would have no place for names and bounds.

*It adds no trust.* The impl is made as source, before anything is checked
(`check/derive.go`), and goes through the same checks as source text: bounds,
invariants, ownership, overflow, termination. A mistake of the generator is an
error, never a hole; what stays unproved is meaning (two `int` fields swapped),
which the round-trip tests cover. A decoder therefore *tests* each rule of the
type and the checker proves the invariant from the tests. A rule without a
runtime test is an error at the `derive`: a decoder must not assume a rule of
its input, and leaving it out would fail in generated code.

*The generated code must verify in every program*, so it is plain. It has one
lookup per field (`json_field`, in `std/json`) and not one loop with an option
per field, so it has no loop whose invariant would have to be written or found;
the only loops are those of `forall` tests, with their invariants written out.
Its cost is a walk per field, which is small for the objects people write.
The functions over `json` take the function for an element as a value where the
element's type cannot have an impl (a `u8`, a tuple, an `arr`). Calls through a
value are no edges of the call graph, so each generated function says
`decreases s, k`: `s` is the size of the JSON value and `k` orders the
functions that pass the same value on.

*Names.* Generated source has holes for everything of the user's (types,
fields, variants, string literals) and is parsed before they are filled, so no
name of the program can change its meaning; library functions are found by
their merged name, whatever the file imports or declares, and a local takes
another name when the program has a top-level one like it. Positions point at
the field, the rule or the `derive`, and an error inside the generated code
says so.

*A rule as a test* (`check/exectest.go`) computes `+ - *` in i128, with the
range of every part known, so the test itself cannot overflow; an expression
that could pass 128 bits is refused. A `forall` is a function with a loop and
`ensures ok ==> forall ..`.

*The format.* `derive` is in the type's file, since it reads private fields.
Missing fields and duplicates are errors and unknown fields are not (Go's
choice, for servers that add fields), unless `strict`. A missing `option` is
`None`, so there are no other defaults. `option[option[T]]` would give `null`
two meanings and is refused. An integer outside int64 keeps its digits in
`JBig`, because a u64 read as a float would come back changed. A decode error
has a path that each level extends at the front, so a decode that succeeds
builds none. Decoding borrows the tree: an error path has nothing of the input
to free.

## Method calls

`x.f(a, b)` is sugar for `f(x, a, b)`, rewritten before anything walks
bodies (the prelude scan, `?`, the call graph, write sets), so every
later pass and the C code see a plain call and the receiver follows
`f`'s first parameter (borrowed, moved or copied) with no new rule. The
same spelling already called a function value held in a record field;
fields keep it, decided by the name alone: a field of function type
named `f` anywhere in the program makes `x.f(..)` a field call, and a
name that is both such a field and a function is an error, since a
silent choice would change meaning when a record gains a field. A
syntactic rule (rather than the receiver's type) is what lets the
rewrite run before type checking, and the language server, which
resolves names without types, applies the same rule. Names are not
derived from the receiver (`v.push(x)` finding `vec_push`): the library's
full names keep calls greppable.

### Methods that share a name

Functions of different `impl T { }` blocks and methods of different
traits may share a name: `area` for every shape, `size` in two
unrelated traits. The loader spells each such method `Owner.name` (the
owner's own spelling: `p.get`, `m.A.size`, `hid.p.get`) and every other
name as before, so C names and messages of programs without shared
names do not change. A call of the bare name gets the spellings of
those the file sees (`CallE.Overloads`), and the checker picks, at the
call, the one whose receiver fits the first argument's type: a
function of `impl T` for a `T`, a trait's method when the type
implements the trait. `Owner.name(args)` names one; the loader rewrites
it before renaming, while it still knows which names are types.

The pick needs the argument's type before the argument is checked,
since the callee decides whether it is moved, borrowed or copied. So it
is read off the expression without side effects (`receiverType`): a
local's type, a field or element of one, a literal, a constructor, the
declared result of a call. Anything else is an error asking for a
`let` or an explicit owner, never a guess. In a bounded generic, a
parameter of type `T` picks by `T`'s bound once, syntactically, so
every instance runs what the archetype check proved, even at a type
that implements both traits.

Passes that run before types (the call graph and its termination
groups, write sets, field writes) take every candidate of an unpicked
call: a call counts as reaching, and writing what, any of them writes.
That is the rule trait methods already followed for their impls; it is
sound and only loses precision where a name is shared.

A plain function, a type or a constant cannot share a name with
methods: a call `f(x)` would then mean a function or a method depending
on `x`, and every non-method use (a function value, an `operator`
line) needs one meaning. Whether a name is shared is decided for the
whole program, so adding a method to one file can change another
file's spellings (never its meaning).

## Function values

A plain `fn` value owns nothing, so it is copied freely and needs no
linearity rules: a top-level function, or a closure that captured small
copyable values (see below); `own fn` and `once fn` values own a heap
environment and are linear. Its
type is a signature without a name,
`fn(x: int) -> (r: int) requires x > 0 ensures r > x`, elaborated exactly
like a declaration's signature,
so a call through a value is checked by the same code as a direct call:
the type's `requires` is proved, its `ensures` assumed. The soundness
burden moves to the place where a named function becomes a value: there
the checker proves the function *refines* the type (for arguments the
type admits, the function's preconditions hold; its postconditions imply
the type's). With no contract in the type, a function with a
precondition simply does not fit, and the caller of the value learns
nothing about the result, which is the sound default. Values of
different function types never convert into each other (types compare
by their canonical spelling), so refinement is only ever checked against
a named function's own, known contract, with no subtyping between
contracts to get right.

A `&` parameter of a function type whose type is copied (`fn(&int) ->
bool`, and `fn(&I.Item) -> bool` at `Item = int` or `I.Item: Copy`) is
the by-value parameter: the types are one type (`copyRefParams`, when
types are resolved), as `&T` at `T = int` is a copy in an instance.
A borrow of a copied value can only read it and a copy reads the same
value, so nothing a caller or callee proves changes, and C passes the
value either way. This lets one generic predicate type serve linear
items (borrowed: `fn short(t: &text) -> bool`) and copied ones
(`fn odd(x: int) -> bool`), so `iter_filter` keeps the very item it
tested and needs no `I.Item: Copy` (which an impl's brackets cannot
state). Top-level functions still write by-value parameters for copied
types: `x: &int` stays an error there, where it would only be a
second spelling.

What the checker cannot know about an unknown callee it assumes the
worst of: a call through a value may write every array and record it
borrows (the write analysis treats a call through any local name that
way), and the call graph has no edge for it, so `decreases` proves
termination modulo the values called, like a call out of a recursive
group. That is safe because erased code never sees a function value:
lemmas cannot take, name or call one, so no proof depends on a run-time
function terminating. Generic functions stay monomorphized per type
argument, not per function passed.

A closure (`|x: int| x + k`) is checked where it is written, as a
function of its type: the expected function type if there is one, else
the type its annotations spell. Its body gets an fstate of its own that
starts from the facts at that point, assumes the type's `requires` and
proves its `ensures`, so a closure is a refinement proved by checking
the body rather than by comparing contracts. Names the body does not
bind fall through to the enclosing function and are captured: a copy of
the value, with the index terms (and so the facts) it has there, which
the body cannot assign. The names are collected from the syntax
(`check/freenames.go`) and all captured before the body is checked.
Capturing at the first use instead gave the captures of one branch or
one iteration no value in the others: joins and loop heads did not see
that such a capture had changed, so a length from one arm could be used
in the other. Callers see only the type: the
captured facts never leak through it, which keeps function types closed
and comparable by spelling. Calls in a closure body count as calls of
the enclosing function (call graph edges, checked with its `decreases`
measure), so a closure cannot hide a recursion.

The representation decides what can be captured. A value is
`{code, env[4]}` in C: the environment is four 64-bit words inline in
the value, so a copyable closure (`fn`) may capture at most four values
that fit in a word (ints, bools, floats, `str`s, enums without
payloads); a tuple of such values counts one word per part, and cgen
places each capture at the word after the previous one's size. Copying the value copies the captures; nothing is allocated
or freed, and plain function values use the same struct (their thunk
ignores `env`). In C every call through a value passes a pointer to the
value first and casts `code` to the real type, so struct ordering never
depends on function types.

Anything else a closure captures (an array, a record, a text, a list, a
trait object, another function value, an enum with payloads, a fifth
value) needs a heap environment, and Tygin frees memory explicitly: a
copyable value with a heap environment would need a count of its
owners, with increments at every copy and decrements at drop points
that copyable values do not have. So such a closure is *linear*, and
the type says so, because a caller must know whether a value may be
copied or must be freed: `own fn(..) -> R` and `once fn(..) -> R` are
types of their own (compared by spelling like every function type: the
kind is part of it), not a hidden property of a value. Linearity then
comes for free from the existing rules (`isLinear`): moves, borrows
with `&`, `free`, leak errors, `var`s, fields, payloads (an enum with
one is linear), arrays and channel messages, with `tl_fn_drop` calling
the drop function stored at the head of the environment.

There are two kinds because what the body may do with a captured linear
value depends on how often it runs. An `own fn` is called any number of
times, through a borrow, so its body only reads its captures (they are
bound like the parts of a borrowed value: read-only, lent for the call)
and the closure keeps them until it is freed. A `once fn` is used up by
its call, so its body owns what it captured, like owned parameters: it
may write, move or free them and must use the linear ones up (the leak
check at the end of the body), and a `&once fn` cannot be called. One
kind that allowed both (consume on a by-value call, borrow otherwise)
would need the body checked twice or a run-time record of which
captures the body used up; two kinds keep one check per body, and the
choice is visible at every use. A closure gets its kind from the
expected type; without one it is a `fn` if its captures fit inline and
an `own fn` otherwise (`once` is never inferred: a body that frees a
capture is an error that names the fix). In both kinds the facts about
a captured value where the closure is written stay true in the body,
since the value moved in and nothing else can change it (an `own fn`
only reads it; a `once fn` runs once), so the body starts from those
facts exactly as for copies. A borrowed value (`&` parameter) cannot be
captured, since the closure could outlive the borrow; captures move at
creation, not at the first call, so the outer binding is used up at the
closure.

State between calls: an `own fn` may assign a captured scalar `var`
(int, bool, float, str, payload-free enum). The closure changes its own
copy, kept in its heap environment and written in place, so the next
call sees it. Only an `own fn` keeps such state: a copyable `fn` would
duplicate it at every copy, and the closure must be *given* an `own fn`
type (a closure without an expected type that assigns a capture is an
error), because the change goes to the copy and never to the outer var,
which would surprise a reader who did not ask for it. Soundness needs
nothing new from the caller: a closure's contract mentions only its
parameters, so callers know nothing about the state anyway, and the
body starts each call knowing only the copy's type (its value is
havocked, like a loop's vars at the head; a `nat` or `u8` range is kept
and proved at every assignment), since any number of calls may have
run.

An `own fn` may also change the linear values it captured: write an
array's elements or a record's fields, pass them to a function that
writes them, or replace a captured `var` (`v = vec_push(v, x)`). A
capture the body writes (found syntactically: assignments, element and
field stores, `try_set`/`replace`, arguments of callees that may write
them and of calls through values) is *state*: the body owns it while a
call runs, starts from its type only (fresh contents, and a fresh
length or fresh indices when the body assigns it), and must leave it
alive at every return, the normal one and each early return of a `?`
(the next call reads it). In C it lives in the heap environment and is
read and written there in place. No annotation is needed, unlike
scalar copies: the value moved into the closure, so the change is to
the closure's own value and nothing outside could expect otherwise.

State needs one more rule, against reentry. While a call of the closure
`h` runs, could anything call `h` again? Then the inner call would
change the state under the outer one: replace (and free) an array the
outer call is still reading, or set a counter the outer call has facts
about. (Before this rule a scalar copy already had the problem: a
record `c` with `h` in a field, `c.f(c)`, let the inner call set the
copy the outer call had just proved small, and an index went out of
bounds.) Reaching `h` again needs a way to it from the code running in
the call: its captures were built before `h` existed and cannot hold
it; Tygin has no globals; a running `h` is borrowed, so it cannot be
sent to another task or moved elsewhere. That leaves its arguments. So
a closure that keeps state (scalar copies or linear values) gets a type
whose parameters cannot hold, at any depth (records, enums, arrays,
tuples, instances), a value with an environment that might be `h`: an
`own fn`/`once fn` value or a trait object (`holdsLinFn`). Plain `fn`
values hold only word-sized copies, and a named function holds
nothing. The other designs were heavier: an exclusive-borrow rule for
every call of every `own fn` (two shared borrows `k(h, h)` and
`r.f(r)` would have to be told apart from ordinary sharing, everywhere,
since a type does not say whether a closure keeps state), a separate
kind for closures with state (another axis in every function type,
conversion and message), or a run-time "busy" flag (a check in
generated code, against the rule that safety comes from proofs). The
restriction is only on closures that keep state, and those rarely take
closures as arguments.

Conversions between kinds go only where uses are taken away: a `fn`
(any number of copies and calls, owns nothing) fits an `own fn` (one
owner, many calls) and a `once fn` (one call), and an `own fn` fits a
`once fn`. The value is boxed: the box is a heap environment whose drop
frees it (dropping the `own fn` inside), and whose code calls the value
inside; for a `once fn` the code then frees the box. The checker marks
the converted expression (`Node.FnConv`) where a value of one kind
meets an expected type of the other with the same key otherwise, so
every place that passes an expected function type (arguments, results,
annotations, fields, payloads, elements, messages) converts.

Function types as type arguments: instances are named by their type
arguments' spellings, and a plain function type is spelled by its kind
and parameter and result types. A function type with indices or a
contract keeps them as a type argument, and its spelling is then its
canonical key (`TFn.ArgKey`: the key that identifies function types
anyway, with parameter and result names made positional), so
`option[fn(x: int) -> (r: int) ensures r > x]` is an instance of its
own, apart from `option[fn(int) -> int]`, and the two spellings of one
contract share one. The instance's payload or field then has the full
type, so a value taken out of it is called against its contract like any
function value. A function value is never part of a static expression,
so in a generic instance a clause about one (`vec_get`'s `ensures r ==
v.data[i]`) is dropped like other contents clauses (opaque.go). Long
names become C identifiers through a prefix and a 64-bit hash. A plain `fn` is `Copy` and has
no `Eq`, `Ord` or `Show`; an `own fn`/`once fn` instance is linear
through the ordinary rule (its fields' linearity).

### Parallel loops

A task owns what it works on, so N tasks that read one mesh need N
copies. `parallel for` shares arrays instead. The aim is the sequential
loop's result to the bit, so everything rests on the iterations being
independent, and that is proved or rejected, never assumed.

`owns` is always written. It could be inferred for `out[i]`, but then the
proofs of no overlap would hang on a guess, and their errors would point
at nothing. The proofs are for an arbitrary iteration `i` and a later
`j`: the parts are in bounds, and `end(i) <= start(j)`, or else merely
apart. Order is tried first because it is easier to prove and because it
gives a frame: below the first and above the last part nothing changed.
For unordered parts "every cell that nobody owns" would need an `exists`
under a `forall`, so nothing is promised.

An iteration sees its own part as it was before the loop, and unknown
values elsewhere. This is what makes the one check stand for all: it
holds whatever the others have done, in particular for the final
contents, so `forall i :: ensures(i)` follows. Reads outside the part are
rejected, not just unknown, since they race. A view of an owned array is the
same question for a range: it must lie inside one part. The other outer bindings
reuse the flag of read-only borrowed values (`view`). A mention of an
owned array that is not an element access is rejected by default, as is a
built-in that is not on the list of those that only compute
(`check/effects.go`): a new one must be decided on, and a test says so.
The effects of callees are checked once every call is resolved, so an
instance's trait impls and operators count.

The body becomes a C function over a range. It runs on a pool of its own:
the task runtime wakes idle workers now and then to look for deadlocks
(after 1 ms, then ever later, up to 128 ms: every millisecond cost an idle
service with 32 workers 14% of a CPU), and a long chunk must not hold up a task's worker. Waking every thread
for a short loop made it up to 5 times slower than no threads at all in
the prototype, so the caller starts alone, measures itself, and wakes one
helper per 10 microseconds of estimated remaining work.

Reductions (`reduce s with op`, check/reduce.go) keep the aim in a
weaker form: the result does not depend on the threads or the
scheduling, but a float sum is grouped differently from the sequential
loop's. The range is cut into blocks whose size is a function of the
number of iterations only (the smallest power of two giving at most 4096
blocks: enough to share among the threads, few enough that the partials
are a small heap array and the final combine is cheap); each block
combines its shares in index order from the identity, the partials are
combined pairwise in a fixed balanced tree, and the var's old value comes
last. Exact operators lose nothing by this; for floats the alternative,
the sequential order, would forbid any parallelism.

In the body the var is the iteration's *share*, starting at the
operator's identity, and it may only be updated as `s = s op e` (or `s
op= e`, `s = min(s, e)`): the body is checked once for an arbitrary
iteration, so the share is the only value the var has there that the
check can speak of, and reading it in running code would read a block's
partial. Erased code may name the share, which is how the loop's
`ensures` describes it. Each update is checked as written on the share,
overflow included, which is exactly what the generated C does (a local
per iteration, combined into the block's partial at the end of the
iteration). `min` and `max` are spelled as calls but are the
reduction's own operators (std/order's definition, `b` unless `b < a`):
otherwise their meaning would hang on an import, and the checker could
not use it. `*` on ints is left out, since no per-iteration bound makes
an arbitrary grouping of a product safe without bounding the product
itself.

Overflow of an int `+` must be ruled out for every grouping, not just
the sequential one. A partial sum over m of the n shares is m times
their average, so if n * c and s0 + n * c fit for every share c, every
partial sum (m/n of a point of the same interval, which contains 0) and
s0 plus all of them fit by convexity. That is one per-iteration proof,
with no bounds the user has to name. What is known afterwards needs
bounds, though: a sum of n unknown values is no first-order fact. The
loop's `ensures` conjuncts `L <= s`, `s <= H` over loop-invariant terms
give `s0 + n * L <= s <= s0 + n * H`; finding such bounds by search was
rejected as slow and loose. For the operators whose result is
first-order in the shares (`min`, `max`, `&&`, `||`), the shares become
an array of fresh values that the `ensures` constrain for every
iteration, and the result is stated exactly in terms of it. Floats get
nothing: IEEE comparisons make even "the minimum is at most every share"
false with a NaN, and `==` cannot state that an empty loop keeps the
value.

## Loops

Compound assignment (`x += e;`, also `-= *= /= %= &= |= ^= <<= >>= >>>=`) is
sugar made by the parser: `x op= e;` becomes the ordinary assignment `x =
x op e;` (var, `a[i]`, `a[i].f`, `o.f`), so the checker, the overflow
rule and cgen never see it. The assignment node keeps the operator in
`Op` so that `tygin fmt` prints the user's spelling back. The place is
duplicated, so a place with a call, `?` or block is rejected (the call
could run twice or differ); a name bound first fixes it. Diagnostics point
at the statement as for `x = x op e`.

`var` bindings are tracked SSA-style: a binding's type is the type of its
current value. A `while` proves the invariant on entry, havocs every var
the body assigns (fresh values, lengths and contents), assumes the
invariant, checks the body under the condition, re-proves the invariant
and the measure step, and keeps only `!cond` and the invariant
afterwards. The write analyses are syntactic, so what a loop head, the
next call of a closure or a caller keeps rests on a list of all the ways
to write. That list had gaps (a method name shared by two impls, rows in
a tuple, `for x in it` as a hidden `next(it)`), and each gap was a false
fact. So what is kept is also checked, as an invariant
(`check/kept.go`): where the iteration, the closure's call or the
function ends, an index that was kept and is not the same term any more
must be proved equal to it. The terms differ only where an analysis
missed a write, so this costs no solver query in programs it got right.
A parallel loop, after which everything but the owned parts is as before,
gets the same check. `tests/fuzz` looks for what is still missed, with
random programs whose runs refute what the checker proves
(docs/internals.md, "The fuzzer").
`break` records its path's facts and `continue` proves the
invariant; after the loop a fresh exit index picks the normal exit or one
of the breaks. `for i in lo..hi` is the same machinery with an immutable
counter and an implicit measure; `rev` and `step k` only change the
counter's start, step and head fact (`k > 0` proved, with the
congruence modulo a literal `k`). `for x in a` / `for i, x in a` is
desugared before checking into `for i in 0..len(a) { let x = a[i]; ...
}` with a hidden index, so array loops need no rules of their own
beyond "the loop never gives `a` a new array".

`for x in l` over a list cannot be desugared that early: only the type
says whether `l` is an array or a list. The checker (`forList`) rewrites
the loop when it meets it into a counted loop over a hidden borrowing
cursor, `match cursor { Nil => break, Cons(x, t) => { cursor = t; body
} }`, so the element binds exactly like a field in a borrowed `match`,
and the cursor steps before the body, so `continue` needs nothing. Two
choices make it more than sugar. First, the remaining list has no name
of its own: the counter `i` (the elements already walked) is the name
invariants use, and when the enum has a length index (checked once per
loop with the solver from the variants' `where`s: `Nil ==> n == 0`,
`Cons ==> n == tail.n + 1`) the loop head knows `i + rest == n`, which
holds of every finite list by induction, so the loop is total without a
`decreases` and its exit gives `i == n`. A user-chosen name for the
rest (`for x in l rest r`) would add syntax for a fact the counter
already carries; enums without a length index give partial loops, as a
`while` without `decreases` is. Second, an owned list must be borrowed
for the loop only: a cursor into it is not lent for the call the way a
`&` parameter is. Such bindings carry a *loan* (the owner), and a
borrowing `var` declared outside the loop cannot take one, so nothing
that points into the list survives the loop; the body may not use the
list up or reassign it (the rules for `for x in a`).

`for x in it` over an *iterator* (a value whose type implements a trait
named `Iter` with `left(&Self) -> nat` and `next(&Self) ->
option[Self.Item]`: `std/iter`'s, or the program's own of that shape)
is the third reading of the same syntax, also decided by type in the
checker (`forIter`): arrays and texts walk indices, an `Iter` impl
makes an iterator (ahead of the list shape, since an impl is the more
specific request), other linear list-shaped enums are lists. It is
rewritten once into the plain counted loop `for i in 0..left(it) {
match next(it) { Some(x) => body, None => break } }` and from then on is
an ordinary range loop for the checker and for cgen, so termination,
`break`/`continue`, invariants over `i` and the linearity of items (the
body owns `x` like any `match` binding) need no new rule. The bound
`left` replaces a measure: a trait cannot state that `left` shrinks on
each `Some` (contracts cannot call trait methods, and a Self-value
contract relating two calls is not expressible), and does not need to,
because a counted loop ends whatever `next` does; a `left` that is too
small only stops the loop early, which is safe. Iterators own what they
walk because records hold no borrows; std/iter gives the source back
with `*_done` functions. What an iterator promises lives in its impl's
contracts (`range_iter`'s `next` gives `Some(old(r.pos))` while
`r.pos < r.hi`), which calls at the concrete type see, so loops over
std iterators prove facts about their items through invariants over the
iterator's fields. Adapters are records owning what they wrap; their
contracts can speak only of their own fields (`iter_enumerate`'s count
`e.i`, `iter_take`'s `k`), since the wrapped iterator's progress is a
trait method's business. `iter_chain` needs both items to be one type,
an equality constraint on its impl (Generics); its `left` saturates at
int64's largest, which at worst stops a loop early.

### Inferred invariants

`0 <= c && c <= i` says nothing that a reader does not know, and writing
such lines was the most common repair of a rejected program. So the checker
finds them (`check/loopinfer.go`, `check/loopcand.go`), by the Houdini
algorithm (known from ESC/Java): guess a fixed set of candidates from the
syntax, assume them all at the loop heads, drop those that do not hold on
entry or after an iteration, and repeat until nothing is dropped.

- **Only after a failure.** A declaration is checked as written first. If a
  proof failed after a loop head, or a `checked fn` would get a run-time
  check there, it is checked again from the original tree. Verified code
  thus sends not one query more, and its proofs do not rest on facts
  nobody asked for. The unit is the whole declaration with its closures,
  since an error after one loop may need a fact from another.
- **Sound by construction.** In the last pass an inferred invariant is proved
  like a written one, on entry, at the end and at every `continue`, and
  everything assumed was proved in that same pass; a candidate that fails
  there starts another pass. The syntactic part (`stepOf`: how much an
  iteration adds to a var) only chooses what to try, so a mistake in it
  costs a candidate and not soundness.
- **Search passes** skip every ordinary proof: they ask only about
  candidates. The pass that counts comes after them. Its errors are the
  ones reported, with a note of what was found, and its tree goes to cgen,
  because the checker leaves marks in it. If it does worse than the plain
  one, the plain result stands.
- **Deterministic.** Candidates have a fixed order and the solver's work
  limit (`Solver.Cheap`, a count of steps, not time), so neither `-j`, nor
  the load of the machine, nor the cache changes what is found. 64
  candidates and 8 passes are the limit for a declaration.

The candidates: the value before the loop as a bound; the number of
iterations times the largest step (in a `while` the clock is another var
that moves by constants, preferably one the condition names); the bound
that the negated condition implies; a copy of the counter; the
invariants written on the loops around. The last needs no framing rule: a
loop forgets only what its body assigns, so an outer `keep <= w` is lost
in an inner loop because that loop changes `w`, and must be proved there
again, which is what offering it does.

Tried on the 1019 clauses that `std/`, `examples/` and `apps/` had, this
set made 40% of the needed ones needless, 63% of the simple comparisons.
What is left are sums, lengths of growing arrays, contents: what the loop
means. Rejected: all pairs of vars (three times the candidates for 5% more
clauses, and a proof of `examples/delaunay.tgn` broke under the extra
facts); intervals or octagons (a second model of every operation, next to
the solver's); templates with unknown coefficients (time and result hard
to predict); trying candidates always (every verified loop would pay); an
axiom that no loop runs 2^63 times, which would allow the counter of a
server loop: the C compiler may replace a loop by its result, so it is
false of simple loops, and `checked` or `wrap_u64` says what is meant; a
command that writes the invariants into the source, which would bring the
noise back.

### Mutable arrays, lists and records

A `var` may hold an array, a list or a record; all three stay linear (a
new value only after the old one is used up), and a loop that reassigns
one forgets its indices, keeping the type's invariant. In invariants
`cur.n` / `v.n` name an index of such a `var`, so a loop that grows a
`vec` can say how long it is.

## Specifications

`spec fn`s are static-only functions: defined ones expand by
substitution, undefined ones are uninterpreted functions, constrained by
axioms. `P <==> Q` is the `==` of two bools with a precedence of its own,
below `==>`: the parser marks the comparison (`BinE.Iff`), so that proofs, C and
derived parsers treat both alike, and the checker asks for bools on both sides. It
exists because agents write it unasked, from Dafny, and because
`(a == b) == (c < d)` hides what it says. The checker prints a goal that way
if a side is more than a name. It does not chain: `P <==> Q <==> R` reads as "all three alike", which
is not what associativity makes of it. Quantifiers, `old(a)`, array updates `a[i := v]` and
equality of contents are allowed only in erased positions. Lemmas take
array *contents* as arguments, not arrays, so they can be called on
`old(a)` or on an update without moving anything. The multiset library
is ordinary Tygin (`std/mset.tgn`): one uninterpreted function, two
defining axioms, and lemmas proved by induction, kept quantifier-free in
their `ensures` so wrong programs get counterexamples, not timeouts.
Bool arrays get the same through a count of trues. `perm_seq` and
`mset_swap_seq` are `perm` and `mset_swap` over `seq(int)` parameters,
so slices pass their own length; the old forms stay because a `ghost
let` snapshot and a lemma's `arr(int)` have no length to pass.

A spec fn, lemma or axiom may have type parameters (`check/genspec.go`).
It is instantiated by *sort*, not by type: a call inside a formula knows
only the sorts of its arguments, and the solver sees nothing else, so
`u8`, `nat` and a simple enum share the int instance. An uninterpreted
spec fn's instance is a solver function of its own, named after its sorts
(plainly at int, so a library spec that became generic asks at int the
queries it asked before); a defined one's body is converted per instance.
Checking per instance rather than once was chosen because the second
needs an abstract sort, and because a lemma could then use no `+` or `<`
on `T`; the price is that a lemma nothing uses is not proved. The two
orders that make definitions and proofs well founded survive: a body
converted late still sees only the spec fns declared before its own
(`SpecDef.order`), and the instances of a lemma share its declaration
index, so "only earlier lemmas" and the `decreases` check of a recursive
group apply to them. At a type without static values a use is dropped
like any clause about untracked contents. Type parameters have no bounds,
since a bound would promise operations that proofs check anyway.
`opaque` is refused: `reveal f;` could not say which instance.

A quantifier ranges over any of these sorts. Over floats it ranges over
the whole solver sort, which has every real number and not only the
doubles, and that has to be the same in every use. An `exists` is proved
by the solver with any value of the sort, so a `forall` must not be proved
with a fact that only doubles have: it once could be, when a goal that
rounds is opened and its variables become free ones (`openGoal`), and then
"some finite float is above the largest double" and "none is" were both
provable. Such variables are marked (`Var.Any`) and get only the facts
true of rounding any real (`floatSupport`; `tests/fail/quant_float_exists.tgn`).
The other way, a guard "is a double" on every quantifier, would need the
set of doubles in the solver's terms, and would make `perm_of` carry it.

`std/perm` is the multiset for elements that cannot index an array:
`perm_count(a, n, x)` is an uninterpreted function with the two axioms of
`mset`, and `perm_of` says `forall x: T` that the counts agree. The
quantifier has the two counts as triggers, so the solver uses it only for
counts already in the query, and goals stay fast both ways (a wrong
insertion sort of floats gets its counterexample in under a second).
`std/mset` stays: equality of two count arrays needs no quantifier.

`std/utf8.tgn` follows the same shape for texts: the well-formedness
table of the Unicode standard is a quantifier-free spec per byte
position (`utf8_width_bytes`, `utf8_cp_bytes`), named by uninterpreted
`utf8_width`/`utf8_cp` with one defining axiom each so that failed goals
print as calls rather than as the expanded table, and whole-text
validity and code point counts are uninterpreted functions defined by
recursion on `n - i` with one axiom each. Decoding, validation, counting
and encoding are ordinary Tygin over `byte_at`, masks and shifts, so
UTF-8 needed no built-in: string literals are already the source's
UTF-8 bytes and printing is byte for byte.

`std/text.tgn` states a match by `text_at(t, p, i)`, an opaque spec fn
around the quantifier over the needle's bytes. A search then says "here,
and nowhere before" in terms of `text_at` alone, and a caller that needs
only positions (all that `slice` asks for) carries no quantifier about
bytes; `reveal text_at` gives them to one that does. The pieces of a
split are elements of an `arr(text)`, whose bytes the checker does not
track, so `text_split`, `text_words` and `text_lines` state counts and
lengths. An empty separator is a `requires`, not a special case.
`std/path.tgn` writes into one buffer of the path's length; that the
result fits is the loop invariant `w <= i`. `std/args.tgn` keeps
declarations and results in one record, because a program then frees one
value on every path; names are strs, which have no static value, so an
undeclared name is the one mistake left to an `abort`.

The service modules are Tygin as well. `std/sha256.tgn` is not bound to
OpenSSL, which `cgen` links only for programs that use TLS: that would put
`-lssl -lcrypto` on every program that hashes, for a factor that tokens and
signatures do not feel (200 MB/s as compiled C, 1500 with the processor's
SHA instructions). `sha256_equal` folds the differences with `|`, and two
bit-vector lemmas prove that the fold is 0 exactly for equal texts. In
`std/base64.tgn` the relation between characters and bytes is stated group
by group (`t[3 * g]`, `s[4 * g + 1]`), never with `k / 3`, behind opaque
specs; strict decoding makes the encoding unique, so the round trip is a
lemma over the two contracts. `std/csv.tgn` reads bytes through one buffer,
which a file refills and a text fills once; the width of the rows is a
plain field, so that a caller who sets it has `row.n` proved. A logger
(`std/log.tgn`) is an extern struct because those are copied, and a line is
a linear record because that makes a forgotten `log_end` an error. A line
goes out in one `write`, through an `extern fn` without a contract:
opening `/dev/stderr` as a file fails where standard error is a socket,
as under systemd.

The registry of `std/metrics.tgn` is a linear record with one owner, and other
tasks send it events. A handle to counters in shared memory, as other
languages have, would be faster (atomics in C against 0.4 µs for a message),
but would bring in shared mutable state through a C file, and nothing in it
would be proved. A sender waits when the channel is full: the owner never
waits for it, so there is no deadlock and no number is wrong, which a count of
dropped events would only admit. Names are strs in the program, so that they are
allowed is a `requires` over their bytes and a mistake is a compile error; two
metrics with one name can only be seen at run time, and stop the program at
its start. Labels are kept in the form in which they are written, sorted by
name: that text is the key of the series, and writing a page copies it. Its
invariant is that it holds no line end, so a value from outside cannot forge a
sample. The limit of series folds into one with `overflow="true"`, not into
nothing: the total stays right, and the page shows the mistake.

HTTP is four modules: messages without I/O (`std/http.tgn`), their bytes
(`std/http_wire.tgn`), the server and the client. The reader works on a
conn or on a text handed out in pieces of any size, so that tests and
fuzzing can ask for the same result however the bytes come; what is wrong
first in the bytes decides the fault. Allowed header bytes are a `requires` of
`http_header_new`, the only function that makes one, and not an invariant of
the record: they are older than facts about the bytes of a text field.
`http_with_header` tests them and marks the message `refused` instead of giving a `result`: a chain stays a chain, and nothing
unsafe is written. Tasks share no memory, so there are two kinds of server: a
plain `fn` called by the task of each connection, and an `own fn` whose state
one task owns. Connections go to that task through a channel, as records,
since an endpoint to answer on cannot be sent; another task then writes the
response. It costs a spawn for each request, which leaves about a third of the throughput.
With metrics a third task owns the registry. The server sends it one small
message when a request begins and one when it has been answered, without
labels as texts: with events of `std/metrics` for the same, four for each
request, that task was the limit at a seventh of the throughput. `GET
/metrics` goes there over the same channel, so it is answered after what was
told before it. The channels to it exist in a server without metrics too, one
pair for the whole server, and nothing is sent on them.
A failed check, an `abort` or a stack overflow in a handler ends the process, and
the service is started again from outside, with its listener kept open
(`listen_inherited`). There is no `recover`. Going back to the server from the middle of a
handler is easy (`longjmp`), but linear values are freed by code that the
compiler put at each exit, and this is none of them. Memory would only leak; an open
SQLite transaction would keep the write lock and block every later writer, a channel end
that is never closed makes its reader wait for ever, and the state of
`http_run_state` may be half changed while the proofs for the next request take it as whole.
Doing it right needs a second exit from every call that frees everything in all
functions above: that is `?`, which exists, is checked, and is visible in the code. So what
a handler should survive is an `Err`, and after anything else nothing is known to hold. The
process is the unit that can be thrown away whole, since the kernel gives back
memory, files and locks.
The client's `http_session` keeps one connection and not a pool, since a pool
for several tasks would be a task of its own that hands connections over
channels, which cannot carry a `conn`. It tests a kept connection for
something to read before it uses it: that is its end, or bytes that would be
taken for the next answer. A `POST` is never sent twice by itself.
`write_text_within` and `connect_tcp_within` are built-ins because no library
could bound those waits: a client that never reads would hold its task, and
a shutdown, for ever.

`std/sqlite.tgn` binds the system's SQLite through `std/c/sqlite.c`. The
extern fns have no `ensures` and the glue checks every index and state
itself, so a mistake there costs an error value and no proof. `free` of a
linear value takes no precondition, so the types cannot demand that the
statements of a connection go first. Threading the connection through every
call would (`db` used up by `sql_prepare`, given back by a finalize), but
then a `?` would lose it and two statements could not be open at once;
counting open statements in a field of `sql_db` would put an `ensures` about
the count on every function that takes a connection, and `free` would still
not look at it. So what runs a statement takes the connection too, an index
(the connection's number) ties the two, and the glue counts references, so
that memory is safe in any order. The number of columns is an index as well:
`sql_query` states it, and a row function has it in its parameter's type.
That a statement stands on a row is *not* a field, though a field would
make reading without a row a compile error: each row function would have to
require it, and one that reads a row in a helper would have to say so too. Binds report through the next step because nobody could
miss it there, and a `?` on every bind is noise. SQL is a `str` because
strs are literals: injection is a type error. SQLite's busy handler sleeps
in C and would hold a worker, with one worker the very one that the lock's
holder needs; ours only notes that SQLite would have waited (it does not ask
in a deadlock), the step fails, and the task sleeps and steps again. This is
repeated only for a statement that gave no row yet and whose transaction is
still the same. The C file travels inside the compiler: a `link` to a file
in the embedded `std/` has its source in `syntax.Link.Src`, and `cgen` puts
it after the generated C, so `emit-c` is complete and only programs that
import the module name `sqlite3.h`.

`std/postgres.tgn` speaks PostgreSQL's protocol itself. libpq would block a
worker thread in each wait, or need its asynchronous half driven from C, and
would be one more library to install; the protocol is a few message types,
and written in Tygin the parser of what a server sends is proved to stay in
bounds. The API is that of `std/sqlite`, so that a program (or an LLM) that
knows one knows the other. It differs where a network makes it a different
thing:
- *The whole result is fetched at the first step.* The protocol answers in
  order, so a result that is half read blocks every other statement on the
  connection; reading ahead makes nested queries work and costs memory,
  which `max_result` bounds.
- *After a timeout the connection is broken*, not resynchronized: a cancel
  request needs a second connection and races with the answer. The server's
  own `statement_timeout` is there for those who want to go on.
- *`free(tx)` only marks.* A drop has no connection at hand and could not
  report a failure, so the `ROLLBACK` goes out with the next statement;
  `pg_rollback` exists because locks should not wait for that. After
  `pg_commit` the transaction counts as over even if it failed, because at the
  server it is. A connection lost during `COMMIT` has a code of its own.
- *TLS is checked or off.* libpq's `prefer` and `require` protect from nobody
  who is in the way. MD5 and cleartext logins are refused, or a server that is
  not the one meant could ask for them. The options hold the password in a
  record with a function value, because that has no `print`: a log line cannot
  give it away.
- *Statements are prepared once per connection and SQL text*, under a name,
  up to 500 of them. Only `str`s are, which a program has a fixed number of.
- Values travel as text but for `bytea`: PostgreSQL has one text form for each
  type, so dates and `numeric` need no code here.

`start_tls` is a built-in for the protocols that begin in plain text. It takes
the `conn` and gives one back, so the plain one cannot be used again, and it
refuses bytes that have been read ahead, which someone in the middle could
have put before the handshake (CVE-2021-23222 was that in libpq).

A loop condition may call a function that writes what it borrows, for `while
q.pg_step(db)? {`. The test belongs to each round: what it writes is havocked
with the body's writes, and the measure is taken before it, or a condition
that raises the measure would make a loop without an end pass. A plain
assignment in a condition stays an error: it reads as a mistake.

`ghost let x = e;` binds a name to a static value mid-body: `e` is
checked as erased code and `x` is bound to its index term (a fresh
variable equal to it, for contents). Because array writes rebind the
array's contents to a new term (SSA style), a ghost of an array is a
snapshot for free; nothing is copied, at compile time or at runtime. A
ghost is readable only in erased code. A `ghost var` is a ghost with the
rules of a `var` (its binding's type is its current value, so branches
join it and loops havoc it), changed only by `ghost x = e;`: the
assignment says it is erased, so no statement that looks like code
lacks code, and a plain `x = e` to it (or `ghost x = e` to a runtime
var) is an error rather than a silent change of meaning.

A slice `a[i..j]` is a contents term (`seg(a, i, j)`), so it works in
signatures, where no side fact could be kept, and everywhere contents
do. The solver sees a total macro (a lambda: `a[i + k]` in range, 0
outside), so equal slices are equal arrays and a write into the array is
a write into the slice by the array theory, with no quantifier. Reads of
a slice are rewritten into reads of the array before a query (a bound
variable read through a slice is shifted), so a quantified spec fn over
a slice is instantiated from the goal's own terms. Measured against an
uninterpreted seg with guarded axioms and against a constant per slice
with guarded definitions (the runtime `slice`'s form): those made
failing proofs time out (up to 10 s), the macro answers in milliseconds.
Z3 builds no model for an uninterpreted function of a lambda, so a
failing goal about `mset(a[i..j], n)` comes back "unknown" at once. Such
a query is asked again with each slice's length fixed: a slice of
length L is exactly the store chain `const(0)[0 := a[lo]]...[L - 1 :=
a[lo + L - 1]]` (`lo` symbolic), quantifier-free, so it has models. The
lengths come from a weaker query (each slice a fresh array, lengths in
0..6), the exact one then gives a real counterexample to all the facts,
in about 10 ms each (measured on the slice tests: no check got slower).
Alternatives tried: a pointwise quantified definition of a fresh array
per slice (a ranged `forall`) is the timeout-prone form above; dropping
the mset axioms keeps the lambda, which is what has no model. When no
length works (or a slice's bounds are a quantifier's variable), a goal
without slices is asked without the slice facts and its model is marked
as such; else the message says the solver gave up.

Slices carry no length (a term is contents only), so spec fns take
the length separately (`sorted(a, n)`). A `seq(int)` parameter makes
the pair implicit: it is two solver parameters, contents and length, and
the checker passes `a[i..j]` with `j - i`, an array with its length.
That was chosen over rewriting calls that pass a slice to an `(arr,
n)` pair (which parameter is the length is a guess, and a call that
passes a different length on purpose would silently change meaning)
and over a seq sort in the solver (a datatype or a pair would change
every query; this way a seq query is the same text as the explicit
one, so proof times are unchanged). Slice bounds are proved where the
slice is written, like an index: out of bounds a slice is still a total
value (zeros), so this is not about soundness but about specifications
that say what they mean. Contract slices are proved under the whole
precondition rather than left to right (the order of conjuncts is not a
proof step in Tygin), loop invariants after the invariants before them
(the loop head has no other facts about the loop's vars), and inside a
formula under the guards on the way.

A goal the solver cannot decide says whether it ran out of time (it may
hold; split it) or gave up at once (quantifiers, nonlinear arithmetic):
the solver's `:reason-unknown` tells them apart. Floats get their own
sort and per-query facts about rounding (see Floats below).

Proof hints give the program a say in how the solver searches, which is
what changes between solver versions. `assert e by { steps }` checks
the steps (only lemma and axiom calls, asserts, ghost lets and reveals:
nothing that runs), proves `e` with their facts, then truncates the path
facts back to before the steps and assumes `e`: a lemma used for one
step stops weighing on every later query of the function, which is
where the instability of long bodies with many lemma calls comes from.
Triggers are written `forall i {a[i]} :: body`, braces between the
bound variables and `::`, one group per multi-pattern, as in Dafny's
`{:trigger}` without the attribute word (`{` cannot follow a bound
variable otherwise, so it needs no keyword, and the parser, formatter
and the language server's lexical scopes see a balanced group). They
become Z3 `:pattern`s. The checker accepts only what Z3 takes without a
warning (a warning would corrupt the answer read from the pooled
process): terms that are array reads or uninterpreted applications, made
of reads, stores, uninterpreted applications and `+ - *`, covering every
bound variable; a spec fn with a body is not a term the solver ever
sees (it is substituted), so it is rejected with a pointer to `opaque`.
Rewrites (substitution, the b2i and slice lowering) carry triggers
along, and `Quant.SMT` leaves out a group that stopped being valid
(a slice read lowered to an `if`): dropping a trigger is always sound,
it only lets the solver choose. `opaque spec fn f` is the uninterpreted
function of a spec fn with a body; `reveal f;` assumes `forall args
{f(args)} :: f(args) == body` as a path fact, so it lasts to the end of
the path, or of the `by` block it is in (the same truncation), and needs
no scoping machinery of its own. Opaque functions keep quantified
definitions out of every query that only passes the fact along, the
usual cause of matching loops in big contexts.

Proof stability is measured, not hoped for. `tygin check -stability N`
checks a file N times with the solver perturbed the way a new version
or an unrelated edit perturbs it: run k sets Z3's `smt.random_seed` and
`sat.random_seed` to k and asserts the facts of every query in an order
shuffled by k (a function of k and the count, so a query is one text per
run); run 0 is the plain configuration. `check.Observe` sees every
obligation's position, message, goal, answer and time; an obligation
whose answer differs between runs is brittle (exit 1), one whose time
varies widely is slow. The errors of run 0 are printed as by a plain
check and make the exit status 1 as well. The solver's version is part
of the disk cache's key, `tygin version` and `check -v` print it next to the version the
repository is tested with, and `TestQueriesDeterministic` checks that a
query's text never depends on map order or scheduling (each file is
checked twice and the multisets of query hashes compared).

Measured with Z3 4.16.0 over every file of `examples/`, `apps/` and
`std/` (112 files, about 19,800 distinct obligations, 32 CPUs): no
obligation is brittle, with 5 seeds and again with 10. One was slow:
`xorshift`'s `ensures` in `examples/bit_identities.tgn` took the 5 s
timeout in the integer encoding under seeds 2 and 4 (0.03 s otherwise)
before the bit-vector retry proved it, so its answer was stable but a
solver change could have made it fail; one `assert` per shift makes
each step instant under every seed (now at most 0.19 s over 10 seeds).
The longest obligation left takes 0.68 s (`std/tz.tgn`); the ones whose
time varies more than 5 times stay under 0.35 s (`utf8_append`'s
`ensures` in `std/utf8.tgn`, 0.04 s to 0.24 s, and a few `std/hashmap`
and `std/map` goals checked through `examples/collections.tgn`, which
vary with the machine's load). Checking all 112 files 10 times each
takes about 250 s (5 runs: about 130 s).

## Concurrency

`spawn f(args)` starts a green thread on an M:N runtime in C: one worker
per core, per-worker deques with stealing, `ucontext` tasks on lazily
committed `mmap` stacks with guard pages. (macOS's `makecontext` zeroes the stack it is
given, so there it is given only the top 32K.) A spawned call takes no
borrows, and channel endpoints are linear, so a value moved into a task
or a message is owned by exactly one task: there are no data races by
construction. Messages are scalars, arrays, records or linear enums;
non-scalars move, and the receiver learns fresh indices plus the
invariant.

Every wait is a `select` (plain send/recv are one-arm selects). Each arm
queues a waiter; whoever completes an operation claims the select with
one CAS and hands the message over before waking the task, so wakeups
are never retried or lost. The scan starts at a random arm for fairness.
Timers and fd readiness go through one poller thread (epoll, kqueue on
macOS, else poll(2)), so `read_int`, `print` and `sleep_ms` park the task, not its
worker. A global deadlock is detected exactly at run time.

On macOS a kqueue registration is for one report (`EV_ONESHOT`), made
again by every wait, so a given-up wait or a closed fd needs no removal.
kqueue refuses some devices (`/dev/tty`, `/dev/null`), and macOS's
`poll` does too; while a task waits on one, the poller sleeps in `select`
on it and on the kqueue instead.

Main's task is pinned to the process's first thread, because C libraries
tie windows and GL contexts to it. That thread runs no other task: a task
is never preempted, so one that landed there would hold up a frame. It
is therefore a thread on top of the N workers, its wakes go to a slot of
its own instead of a deque, and it spins briefly before it sleeps, since
a hand-over between main and a task now crosses threads. With one worker
there is one thread, as before.

Counted channels (`channel[T = int, n = k]`) make a protocol property
static: each endpoint carries the number of messages it has left, `send`
and `recv` prove it positive and decrement it, `clone` splits it and a
sender closes only at zero. With linearity, `n = sent + open sender
counts`, so a `recv` on a counted receiver never finds no sender and no
message. Deadlock freedom is not claimed.

A `spawn f(args)` expression gives a join handle, a linear `task[T]`:
at run time the receiving end of a channel with room for one message,
on which the task sends `f`'s result and closes; `join(t)` receives and
closes, so a task waiting in `join` is blocked on a channel and the
deadlock check counts it. In the checker a handle is a receiver type
marked as a task, so linearity, `var`s and parameters work as for
endpoints, and no channel operation takes it. The spawned call is
checked as an ordinary call at the spawn, which assumes `f`'s `ensures`
about a fresh result, in terms of the argument values then. Those are
the values the task runs with (moved or copied in, no borrows, no
shared mutable state), so the facts hold when it ends, and the handle
carries that result type to `join`. Where the handle's origin is lost
(a parameter, a `var` after a loop, a join of branches with different
spawns) `join` gives fresh indices and the invariant, like `recv`. A
handle must be joined: there is no `detach`, so a result is never
dropped unnoticed; a task nobody waits for is a `spawn f(x);` statement
of a function that returns nothing.

Cancellation is cooperative and needs no runtime support: a worker
checks a `done` receiver between steps with `select { closed(done) =>
.., after(0) => .. }`, and closing the sender cancels it. Tasks are not
preempted; `yield_now()` lets a long loop give way: the task is queued
at the stealing end of its worker's deque (behind every waiting task,
since the owner pops the other end) only after it is switched out, so
no worker resumes it before its context is saved.

An endpoint may live in a `var`, like an array: it is linear, so the
old one must be closed or passed on before the `var` is reassigned, and
a loop havocs a counted endpoint's count to a fresh `len(tx) >= 0` that
its invariant pins down. This is what lets a helper that takes and
returns a counted endpoint (`tx = put(tx, x)`) run in a loop; the
counting argument is unchanged, since the `var` still holds exactly one
endpoint.

## Texts and files

`str` is a copyable literal; an owned string is `text(n)`, which
internally *is* a byte array, so every array rule (linearity, borrows,
`var`, fields, joins, channels) applies without new code. Texts are
immutable; literals have known bytes. A `file` is a
linear handle with no indices, so a forgotten close is a compile error.
Operations that can fail return enums declared in Tygin source
(`opened`, `line`, `maybe_int`) and added only to programs that use
them, so every failure is handled where it happens, with no runtime
checks beyond the OS calls. Interpolation `f"... {x} ..."` is a text
built by appending the pieces; it parses to an ordinary call whose
arguments are the holes, so the checker's borrow and leak rules apply
unchanged, and one that is only borrowed is a temporary like any other
value (*Temporaries*).

A literal between `"""` quotes (SQL, JSON, usage texts) is only a new
way to spell the same token: the lexer gives the checker and the code
generator the `str` or f-text they get from `"..."`, so lengths and bytes
are known as before, and no pass after the parser knows the difference. The
spelling is Python's, Java's, Swift's and Kotlin's, not Go's backticks: a
backtick text removes no indentation, so inside a function it either
carries its spaces or breaks the layout, and it has no form with holes.
Escapes are replaced as in `"..."` rather than left raw (Kotlin, C#),
because Python, Java and Swift replace them and `\n` that silently means
something else than an author or a model expects is worse than a doubled
backslash, of which the repository has few. The whitespace before the
closing quotes is what is removed (not the smallest indentation of the
lines, as in Java): then a text may begin with spaces on every line, one
edited line cannot change all the others, and a mistake is an error that
points at the line instead of a value that changed. It is removed before
the escapes are replaced, so `\t` at the start of a line stays a tab, and
`\` at a line's end joins lines; the last line break is not part of the
value (a final empty line gives it), and `\r\n` sources give the same value
as `\n` ones, so a checkout setting cannot change a program. Three or more
quotes close with the last three, so a text may end in a quote, and
adjacent literals are not joined (a forgotten comma stays an error). The
token keeps its source form, as numbers do, for `tygin fmt`, which
re-indents a block with the code around it and cannot change its value;
the holes of an `f"""` keep their own lines and columns, so the editor
finds them on later lines.

A `str` argument is lent as a text wherever a `&text` is expected, so a
search for a fixed string needs no `text_of`/`free` pair. The call gets
the C struct of a text around the str's own bytes. Three facts make that
sound: the bytes of a str are never changed or freed, so they outlive
the call, and a borrowed text cannot; nothing writes through a borrowed
text; and a str ends at its first zero byte, which the lexer keeps out
of literals, so the length measured in C is the one the checker assumes
and a zero follows the last byte, as after every text. A str is a copied
value and not a place, so the rules on aliasing have nothing to check.
The length of a literal is known. That of another str is a new unknown
at each reading, because a str has no index to carry it. The conversion
happens only where the parameter is written `&text`: for a generic `&T`
the argument decides `T`, and guessing `text` there would change which
instance a call means.

File writes are buffered in the C support code; the buffer goes out
when full, at `flush` and at `close_file`. Linearity makes this safe
without an exit hook: a verified program closes every file it opens on
every path, so only the runtime's error exits can drop buffered bytes.

The other ways to open (`open_append`, `open_update`, `open_new`) are
more built-ins that give the same `opened`, not a mode argument: the
mode is fixed at each call site, the result type stays one, and a mode
enum would add a prelude type for five cases. A file open for update has
both buffers, but never both full: a read writes the write buffer out
first, a write gives the read-ahead back with an `lseek` (a pipe, which
cannot, keeps it), so the program's order of reads and writes is the
file's. Permission bits and owner are `file_perms`, beside `file_info`
rather than three more fields of `Info`, so existing patterns
`Info(size, kind, mtime)` stay valid; `chmod` proves its mode is
permission bits. Locks are `flock(2)`, which exists on Linux and macOS
alike and conflicts between two opens of a file in one process, so
tasks of one program exclude each other. A blocking `flock` would hold
up a worker of the task runtime, which has no thread to hand a blocking
call to, so with tasks `lock_file` tries `LOCK_NB` and sleeps the task
between tries (1 ms doubling to 50 ms): no FIFO order, but the worker
runs other tasks, also the one that will unlock. `unlock_file` flushes
first, since buffered bytes written under a lock must reach the file
before the next holder reads it.

Bytes go to and from an `arr(u8)` without a text in between.
`read_bytes(f, a, i, j)` is a write into `a` for the checker:
`builtinWrites` names its array argument, so loops and callers forget
the contents as for a user function (`computeWrites`), the elements
outside `a[i..j]` are kept by a frame fact, and the invariant of a
record that holds the array is proved again. Its result is a new enum,
`bytes_read(max)`, not `chunk`: the count is an index, and an error has
an arm of its own. The errno of a failed read sticks to the `tl_file`,
so `read_bytes` also tells what ended a `read_text` loop; that is how
`std/files` reports errors with no new text built-in. A seek writes the
buffer out at the old place, drops what was read ahead and clears the
end and the read error. Reads under 4 KiB go through the read buffer,
larger ones straight into the array.

`std/bytes` is plain Tygin: one spec fn per width and byte order over
`seq(int)` (`le32(s, at)`), puts that state it and the frame, gets that
return it. The 64-bit puts are proved as two 32-bit halves; as one sum
of eight bytes the solver timed out. A C compiler joins byte accesses
into one load or store only when it sees one base pointer and constant
offsets, so `a[x + k]` with a small literal `k` in a byte array is
emitted as "pointer to `a[x]`, plus `k`". With that gcc and clang at
`-O2` compile every put and get to one load or store (and a byte swap).

TCP sockets reuse the file handle: `conn` and `listener` are the same
`TyFile` type with a kind, the same C `tl_file` (a descriptor and a read
buffer), so `read_line_from`, `write_text`, records holding them and
their drop come for free; only the checker keeps the three apart (a
`conn` cannot be passed where a `file` is expected). Their results
(`listened`, `accepted`, `connected`, `chunk(max)`) are prelude enums like
`opened`. `chunk(max)`'s `Data(t: text(n)) where 1 <= n && n <= max`
gives a read's length bound as an ordinary variant fact. With tasks the
sockets are non-blocking, and every wait (accept, connect completion,
read, write) is `tlrt_wait_fd` on the poller; the poller updates an
fd's epoll registration before it wakes the fd's waiters, since a
woken task may close the fd at once and its number be reused. A UDP
socket is a third kind of the same handle (`bind_udp`, `send_to`,
`recv_from`; datagrams are texts, the sender comes back as an owned host
text and a port). A timed wait (`read_text_within`, `wait_readable`) is
one select of two events: the fd's wait node and a timer share a
`tlrt_sel` word, claimed by one CAS, so whichever fires first wakes the
task once and the task unlinks the other from the poller's lists
(`tlrt_wait_fd_until`); without tasks it is poll(2) with the time left.
It is a separate result enum (`timed_chunk`) so that programs without
timeouts need no `TimedOut` arm. A
directory listing is a prelude linear list `entries(n)` built in C from
the sorted names.

TLS uses the system's OpenSSL rather than a TLS stack of our own or a
vendored one: writing TLS is out of scope for a language project, and a
library the operating system updates gets its security fixes without
a new Tygin. The Go code stays stdlib-only; the generated C calls
OpenSSL through hand-written glue (`cgen/tls.go`), included only in
programs that use TLS, and the CLI links those with `-lssl -lcrypto`
when it sees the `TYGIN_TLS` marker (a missing libssl gets a message
naming the development package). On macOS, which has no OpenSSL headers,
the CLI adds the directories of Homebrew's OpenSSL, since Homebrew leaves
them out of the compiler's search path. Nothing of OpenSSL is copied into
Tygin; OpenSSL 3 and later is Apache-2.0 and is linked by the user's
program, not by Tygin, so the compiler stays MIT. A TLS conn *is* a
`conn` (its `tl_file` carries an `SSL`), so every conn built-in,
record, payload and task rule applies unchanged; only the I/O hooks in
the file code branch on it. The new failures did not get new enums:
`connected` and `listened` gained a `bool` index, and their
`TlsFailed`/`CertFailed` variants are `where tls`, so a `match` on
`connect_tcp` proves them unreachable and old programs need no new
arm. The client verifies by default (trust store, host name, SNI) and
offers no switch to turn that off; `connect_tls_ca` is for private CAs.
A server-side handshake runs at the conn's first read or write (as Go's
`crypto/tls` does), in the task that serves it, so `accept` stays quick
and a slow client cannot stall the accept loop. TLS sockets are always
non-blocking and every `SSL_ERROR_WANT_READ/WRITE` waits through the
same `TL_WAIT_FD` as plain sockets (the poller with tasks, poll(2)
without). OpenSSL's error queue is per thread and a task may resume on
another worker, so every call clears it first and reads it before the
task can park. The BIO is our own, sending with `MSG_NOSIGNAL`:
OpenSSL's socket BIO writes with write(2), whose SIGPIPE would kill the
program, and ignoring SIGPIPE process-wide would change what a closed
stdout does. No resumption (no session cache or TLS 1.3 tickets: a
client that closes before reading a ticket makes the server's kernel
reset the connection).

TLS options (client certificates, ALPN, a handshake timeout) are
arguments of two more built-ins, `connect_tls_with` and
`listen_tls_with`, with `""`/0/`false` for an option not used, rather
than an options record: records are built only inside their `impl`, a
built-in has no such impl, and a fixed argument list is checked by
arity like every other built-in, while `connect_tls` and `listen_tls`
stay as they were. ALPN lists are comma-separated strs (a protocol name
never holds a comma). The negotiated protocol is a small enum
(`negotiated`), like `env`, not `option[text]`, which would need a
generic instance per program. A server picks the first of its own
protocols the client offers and, with none in common, goes on without
ALPN rather than failing the handshake: the program sees `NoProtocol`
and decides. The server's list lives in its `SSL_CTX`'s ex_data and is
freed with the context, which accepted conns keep alive after
`close_listener`. The timeout of `connect_tls_with` covers the TCP
connect and the handshake with one deadline and fails as
`ConnectFailed(ETIMEDOUT)`, a code a program can test, not as a
`TlsFailed` text; it makes the socket non-blocking even without tasks,
so the same `TL_WAIT_FD_UNTIL` waits serve both runtimes. With TLS 1.3
a client's handshake ends before the server has checked its
certificate, so a refused client learns at its first read: that is the
protocol, not something to paper over.

Unix domain stream sockets reuse `conn` and `listener` whole: only the
address differs, so `connect_unix`/`listen_unix` return
`connected(false)`/`listened(false)` and no new type or enum exists.
`listen_unix` replaces a stale socket file, tested by a connect that is
refused, because a crashed server would otherwise need a manual
cleanup before it could start again; it never removes a live socket or
a file of another kind, and `close_listener` leaves the file (the
program may have forked, or may want it kept), as C servers do. The
probe connect reaches a live server's accept queue; that server sees a
connection that ends at once, which a server must tolerate anyway.
`listen_inherited()` speaks the protocol of `sd_listen_fds`, without the
library. A counter in C hands out each socket once, whatever task asks: a listener is
linear, and two owners of one descriptor would close it twice. The variables stay in
the environment, since changing it races with `getenv` in another task; `LISTEN_PID` keeps
children from believing them.
Socket options are two bool setters on a borrowed conn; `listen_tcp`
already sets `SO_REUSEADDR`, so there is no setter for it.

## Processes and signals

A child is a `process`: one more kind of the file handle (`TyFile`,
a `tl_file` in C whose fd is a pidfd or -1, with the pid beside it),
so linearity, records holding one, `spawn` and the leak message come
for free; only `wait_process` uses it up, so every child is reaped
exactly once. That also makes `kill_process` safe: an unreaped child
stays a zombie, so the pid a live handle names cannot have been reused.
Dropping a record that holds one waits for it.

Its pipes are not a new type. A piped stream comes back as a plain
`file` (C kind `TL_PIPE`), so every file built-in works on it; only the
C side differs: writes are unbuffered, as for a `conn`, and never raise
SIGPIPE (macOS: `F_SETNOSIGPIPE`; elsewhere SIGPIPE is blocked in the
thread for the write and a SIGPIPE it raised is taken back with
`sigtimedwait`, since ignoring it process-wide would change what a
closed stdout does). Which streams are pipes is static: the modes are
the simple enum `stdio`, whose tag is an index, so `spawned(pi, po,
pe)` carries `pi == (stdin == Piped)` and the `pipe_end(on)` of each
stream has its other variant `where`-excluded, as `TlsFailed` is for
plain sockets. A `match` needs one arm, and no `option` of a file
appears.

Spawning uses `posix_spawnp`, not `fork`: after a `fork` in a
multi-threaded process only async-signal-safe calls are allowed, and a
lock held by another worker would stay held in the child. Pipes are made
close-on-exec (`pipe2`), so a child spawned by another thread at the
same time does not inherit them, and the child gets an empty signal mask.
Errors from the exec (no such program) come back from `posix_spawnp` as
an errno, so `SpawnFailed(code)` covers them. Print's buffer is written
out first, so the child's output on an inherited stdout follows it.

`wait_process` in a task parks: on Linux the task waits on the child's
pidfd through the poller like any fd, which needs no SIGCHLD handler
(one would be process-wide and fight a C library's own); on macOS on a
kqueue per child with `NOTE_EXIT`, itself an fd the poller takes;
elsewhere it
polls `waitpid(WNOHANG)` with a timer backing off to 32 ms, which is
portable and costs nothing while it sleeps. Without tasks it blocks.

Signals arrive as messages so that `select` covers them with no new
arm kind: `watch_signals` returns an ordinary `receiver[signal]`. The
handler only writes the tag to a self-pipe (async-signal-safe); a
thread of the runtime reads it and does a non-blocking send to each
watcher's channel under the channel lock, dropping a signal a full
buffer cannot take, as Go's `signal.Notify` does. A thread rather than
a task, because a task would keep the program alive and count in the
deadlock check; a thread rather than the poller, so the poller's loop
stays as it is. The runtime keeps the sender, so a recv never finds the
channel without senders; while a watcher's receiver is open the
deadlock check asks a hook (`tlrt_hold`) and waits instead of stopping
the program, and since that answer can come later than the counts it
read, it reads them again. When the receiver is closed the watcher is
dropped at its next signal, and a signal nobody watches gets its default
action back and is raised again, so closing a watcher restores the old
behaviour without a hook in `close`.

## Foreign functions

An `extern fn` is a C function with a Tygin signature and no body. What
is checked and what is trusted is the same split as for lemmas and
axioms: its `requires` is an obligation at every call, its `ensures` is
assumed afterwards without proof, it is trusted to terminate (it calls
no Tygin code, so it never joins a recursive group), and it is trusted
to write only the borrowed arrays its `writes` clause names. The clause
is the seed of the write analysis (`computeWrites`), which has no body to
look at: from there on a C write is like any other, so callers forget
the contents, keep the length, re-prove record invariants and reject
overlapping arguments, with no rule of its own. `old(a)` of an array not
named is an error, since `a[0] == old(a)[0] + 1` would then be false and
a false `ensures` proves anything. Erased code cannot call it. Only types with one fixed
C form cross the boundary (int64_t, bool, double, const char *, pointer plus
length for arrays and texts, void * for handles), and cgen declares the
C function itself under a private name bound to the symbol with an asm
label, so no header is needed and none can conflict. An `extern type` is
an opaque `void *` that is linear like a file; its declared drop
function is what `free` and the drops of records and enums holding it
call, so ownership rules are unchanged at the boundary: a handle passed
by value belongs to C from then on. `link` lines name C libraries and
glue files for the build; the loader resolves files relative to their
`.tgn` file.

**Structs by value.** An `extern struct` lists a C struct's members in
order, and cgen defines the struct itself from them, so the layout is
the C compiler's for those member types: the same as any C declaration
with the same members, with no header to find or parse. (Reading the
header would tie the build to include paths and a C parser; declaring
the members is what the FFI already does for functions.) It is a record
underneath, with two changes: its values own nothing, so it is copied
(`TyRec.Copy`; linearity, encapsulation and drops do not apply), and
every int and bool field is a slot, as float fields are in any record
(see Floats). That is what makes contracts useful at the boundary:
`ensures q.quot * d + q.rem == n` speaks about a result by its fields, a
field read knows its value, and the fixed-width ranges, also those of
nested structs, become the struct's invariant. A Tygin function may
write any field of a borrowed struct, and its post-state reaches the
caller; C receives a `const` pointer and writes nothing. Int fields were
indices of the struct's type at first. Then a borrowed struct's int field
could not be written, one inside a nested struct was unknown, and a
function over `T` fields would have worked at float and not at int;
graphics APIs' C floats are `f32` members, stored as C `float` and
never promoted. `==` on two of them is the conjunction of the fields'
equalities (IEEE's for floats, so it is what C computes also for NaN and
-0.0): every field has a value here. The same walk now serves every
record (Records: structural equality).

**Generic extern structs.** An instance is an ordinary extern struct, so
the checker and cgen have nothing to learn: `genRecs` already held
generic records, and what differs is that a struct's fields of type `T`
are slots, not promoted indices, and that a struct is never linear
whatever `T` is. Decisions:

- The keyword stays `extern struct`. Plain `struct` would be a second
  name for one thing, and these do have C's layout.
- A type argument that no field holds does not count as held
  (`heldTypes`): `half { next: handle[half] }` is finite, and a handle of
  a linear record is copied. This is why handles can be typed at all.
- Type arguments are taken from the expected type first, since a phantom
  one is in no field; a generic call takes what no argument gives from
  the result's expected type, and an argument is inferred with what the
  earlier ones fixed (`slotmap_has(m, slotmap_none())`).
- A field of type `T` at an archetype is allowed when the bound has
  `Copy`; the error asks for it. Contracts on it are dropped there, as
  for array contents.
- Generic types that contain themselves, or need ever larger instances
  (`a[T] { x: id[a[b[T]]] }`), are found on the templates
  (`checkGenericCycles`), before an instance would recurse for ever.
- A generic function has the same problem (`f(Some(x), n - 1)` in `f[T]`),
  but what it calls is known only when an instance is checked, after
  inference and the choice of impls. So each instance remembers the
  function that first needed it, and one that ends a chain of 8 ever
  larger instances of the same generic is refused (`growing`,
  generic.go). Only ancestors count: nesting a type deeply from outside
  (`wrap(wrap(..))`) is no chain.

**Operators on extern structs.** `operator + = vec3_add` makes `a + b`
a call, and nothing else: `fs.operator` types the operands, finds the
function by their types, and hands an ordinary `CallE` to `fs.call`
with the types it has (`fstate.known`, so no operand is checked twice);
cgen compiles the call left on the node. Contracts, proofs and messages
of the call need no second mechanism. Decisions:

- A line that names a function, not a special function name or a trait:
  the library's functions stay as they are and usable by name, and
  `v * k` and `k * v` are two visible lines. A trait `Add` would need
  associated result types and a second type parameter for `vec3 * float`.
- A generic function is matched against the operands' types when the
  operator is used (`genOperator.fits`). Whether two declarations can
  overlap is not decided up front: if two fit one use, that use is the
  error, which is exact and needs no unification.
- Only in the file of one of the structs, once per operand types, so the
  meaning of `a + b` is a property of its types and no import can change
  it.
- Extern structs only. They are copied; an operator on linear values
  would use its operands up, which `a + b` does not show.
- Code only. In contracts an operator would have to mean the function's
  `ensures`, which need not determine the result (`|| is_nan(..)`);
  naming the fields says exactly what is meant.
- The call graph for termination is made from syntax, before operands
  have types. Instead of typing it, the checker records each operator's
  call and rejects one that closes a cycle (`operatorCycles`): the same
  call written by name is seen by the graph and gets its `decreases`
  proof. The determinism rule of Hash impls reads the record too.

**Callbacks.** A function-typed parameter of an extern fn is a C
function pointer, and its argument must name a top-level function:
cgen emits a static trampoline with exactly the pointer's C type that
converts the arguments and calls the Tygin function. A closure or
function value cannot cross, since a C function pointer has nowhere to
keep an environment; the `void *` user data that C callback APIs carry
is an extern handle passed to the extern fn and borrowed (`&h`) by the
callback, which keeps state behind extern fns. Only values that own
nothing cross (scalars, extern structs, the borrowed handle), so C may
call any number of times without touching linearity, and the type has
no contract: C is not checked, so the function passed must have no
`requires` (it tests its arguments), and its `ensures` would tell C
nothing. Termination is modulo the callback, like any call through a
function value (the call graph has no edge for it); that is sound for
the same reason, since erased code never calls an extern fn. The
runtime question is threads: during the extern fn's call the callback
runs on the calling task's stack and thread, which is the case the
guarantees cover. A callback C calls from a thread of its own has no
task, so it may compute but not wait; checking that would need an
effect system, so it is documented as trusted instead.

## Floats

`float` is a C double, and the checker knows its value the way the
hardware computes it, so contracts may speak about floats (`requires x
>= 0.0`, `ensures lo <= r && r <= hi`, `to_int(x)` of a bounded float as
an index) without ever assuming rounding away. A float has a static
term of its own sort; there is still nothing to prove about floats
themselves: IEEE arithmetic has no undefined behaviour (division by zero
gives an infinity or NaN), and the one C conversion that has some
(double to int64 out of range, or NaN) goes through a helper that
truncates, saturates and maps NaN to 0, which the model states exactly.
Ints and floats never mix implicitly, and a float is never an index, a
length or a measure.

**The model.** A float is a value of an SMT datatype `num(r: Real) |
inf(positive: Bool) | nan`, both zeros being `num(0)`. Comparisons are
IEEE's (with NaN all false but `!=`; `-inf < num < inf`). An operation
on two numbers is the exact real result passed through `round`, an
uninterpreted function, with the IEEE rules for NaN and the infinities
around it (`inf - inf`, `0 * inf`, `0 / 0`, `inf / inf` are NaN).
`round` gets, per application in a query, only facts that are true of
round-to-nearest-even: never NaN; finite exactly below the overflow
threshold `2^1024 - 2^970`, infinite with the argument's sign above it;
within `|a| * 2^-53 + 2^-1074` of its argument; monotone between any two
applications; a fixed point at every double the query names (literals,
float variables and other rounded results, whose values are all doubles:
`a <= d` gives `round(a) <= d`); and exact on integers up to `2^53`.
`fabs`, `floor`, `ceil`, `round` and `to_int` are exact definitions;
`sqrt` is NaN below zero and otherwise an uninterpreted real with its
own facts (non-negative, monotone, fixed at 0 and 1, between 1 and `x`
above 1); `pow`, `exp`, `log` and the trigonometric functions are fresh
(C does not round them correctly), those of `sin`, `cos` and `atan2`
with a range (below). The facts are generated per query, like those of
`x & y` (bits.go), so the solver never sees a quantifier for them. The
abstraction is sound because every concrete run maps to a model value:
doubles are reals, and every fact is true of the real rounding. Two
places need care. The sign of a zero is not in the model, so a nonzero
`x` over a zero is an infinity whose sign is a fresh bool at each
runtime division (a static `1.0 / x` uses an uninterpreted sign of `x`
and `y`, a fixed meaning that runtime values never claim to match). Only
a divisor written as `0.0` or `-0.0` in the division has a known sign
(`LitZeroDiv`): the syntax is asked, never the term, because both zeros
are one value in the solver and a term that folds to `0.0` may stand for
`-0.0` after a join or an equality. And a value with no term (a `pow`, a
float read from a record in an array) is "some float", fresh at each read; a name always stands
for one value, joins take the branches' values or none, and loops forget
float `var`s they assign, like ints.

**Infinity and NaN as values.** `inf()`, `nan()` (and `inf_f32()`,
`nan_f32()`) are built-ins, not literals, like `pi()`: a call with no
arguments is already how a constant is spelled, and a literal would need
a lexer change and a spelling `tygin fmt` and C both keep. Their terms
are the model's own constants `tgf_inf(true)` and `tgf_nan` (`-inf()` is
`fneg` of the first, folded), so they are exact in code and contracts at
no cost: the rounding facts already guard every fixed-point and range
fact with "is a number", and the interval pass skips non-finite
constants. Since the model has one NaN, `same_value(nan(), x)` says
only that `x` is a NaN, never which bits it has (NaN payloads and signs
are not in the model, as the sign of a zero is not). They cannot define
a `const`: constant folding compares with Go's operators, which would
need NaN's rules spelled out everywhere, and a `const` is documented as
finite. In C they are `__builtin_inf()` and `__builtin_nan("")`.
`parse_float` reads what `print` writes (`inf`, `-inf`, `nan`), in any
case, plus `infinity` and C99 hex floats; it still turns down a decimal
or hex number that overflows, so only a text that says infinity gives
one.

**Ranges of libm results.** `sin`, `cos`, `atan2` give a fresh value
per call, about which the checker assumes (`LibmRange`): NaN exactly for
the arguments IEEE/C Annex F say, else in [-1, 1], or in [-P, P] with P
pi rounded to the width. For f32 P is above pi and glibc's `atan2f` returns it (macOS
gives the f32 below);
for doubles P is below pi, so a libm that is only faithfully rounded
could return the next double up. IEEE 754 does not require these
functions to be correctly rounded and no libm manual promises an exact
range, so the facts are not left to libm: the C wrappers (`tl_sin`,
`tl_atan2`, ...) clamp to the range, a couple of comparisons per call
that never fire with glibc (checked on all 2^32 f32 inputs of `sinf`,
`cosf` and `atan2f(y, -1)`, and on 10^9 sampled pairs; the test
`internal/static/libm_test.go` samples the unclamped functions). They
are assumptions on the call's fresh value, not an uninterpreted function
of the argument, so two calls need not agree (the C compiler may fold
one with a correctly rounded value and call libm for the other). `tan`
is unbounded and gets nothing. `std/math` (`acos`, `hypot`, ...) does the
same in Tygin: its extern fns state only the NaN cases, and a wrapper
clamps, so the ranges are proved rather than trusted (`fmod` is exact in
C, so its bounds are stated on the extern fn).

**Remainder.** `x % y` on floats is C's `fmod`/`fmodf`, which is exact
(no rounding), so unlike libm's functions it can be a function of its
operands: `tgf_fmod(x, y)`, one uninterpreted function for both widths
(the remainder of two f32s is the double remainder, an f32). It is
well defined on the model's values: the zeros' signs only decide the
sign of a zero result, which the model does not keep either. Its facts
are those of `std/math`'s `fmod` (NaN exactly for a non-finite `x` or a
NaN or zero `y`; `|r| < |y|`, `|r| <= |x|`; the sign of `x`) plus `r ==
x` when `|x| < |y|`, added per application like rounding's. An exact
definition (`x - y * trunc(x / y)`) was not taken: it is nonlinear for
every variable divisor. Because it is a function, `x % y` means the same
in contracts as in code (`ensures same_value(r, x % y)`), and since a
quantified contract over an array (`a[k] % 360.0`) has applications the
per-query facts cannot name, a query with an application under a
quantifier also gets the facts as one axiom with the pattern
`tgf_fmod(x, y)`, the only float fact stated that way. Like `/`, `%`
needs no proof: a zero divisor gives NaN.

**Bits.** `float_bits` gives a fresh value, not a function of its static
argument: the model has one zero, so a term would prove that `0.0` and
`-0.0` have equal bits. The other way is a function:
`float_from_bits(b)` is an uninterpreted function of `b` (equal bits
give equal floats), and `float_bits(x)` gives a fresh `v` with
`float_from_bits(v) == x`. So a float written as bytes and read back is
proved to be the same value, and contracts may name it, without a claim
about the bits of `0.0` or about which NaN it is.

**Differences.** Each `-` also gets "both numbers and a result of 0
means equal operands" (`floatSubFact`): the difference of two values of
one width is a multiple of the smallest subnormal, so it cannot round to
0 unless it is 0. With monotonicity and the fixed point at 0, `a < b`
then gives `a - b < 0`. It is attached to the subtraction, not to
`round`, because it is false of arbitrary reals (a product of two tiny
numbers rounds to 0). It needs gradual underflow: tygin never passes
`-ffast-math` or sets flush-to-zero. `std/mat4`'s perspective uses it
(`near - far` is not 0). The sum `a + b` has the same property (0 only
for `a == -b`) and does not get the fact, nothing having needed it.

**Float fields and payloads** are slots (see Records): a float or f32
field is one more hidden index of the record, of the float sort, made by
`recSlots` next to the contents of int arrays, and a float payload one
of the enum (`enumSlots`), so `option[float]`'s `o.value` names it too.
Everything slots have already works for them unchanged: construction
solves the slot from the field's value, a read substitutes it (stable
across reads), `fieldSyms` gives the path `r.x` (`b.pos.x` nested) in
contracts and invariants, `old(p.x)` is the entry value of a `&`
parameter, a function that may write a `&` record gets post-states for
its slots, joins take `ite`s and generic instances (`pair[float, int]`)
get the slot from the instantiated field. Only the write is new
(`floatslot.go`): `r.x = v` sets the slot on a local record and on a
`&` parameter alike, and through fields of fields (`b.pos.x = v`, the
outer record's slot "pos.x"), then re-proves the invariants on the path;
an indexed int field cannot do that on a `&` parameter, because its
index is in the signature's type, but a slot is a post-state the
caller already expects to change. The alternative, float indices
written in types (`type vec3(x: float, ..)`), would have put the values
in every signature and still left `&` writes out. A loop forgets a
record's slots when it writes the record; for float slots that is
narrowed to the ones it may write (a direct write to that field or a
prefix of its path, or the record or part of it lent to a function that
may write it), so moving `b.pos.x` in a loop keeps `b.mass`.
`examples/float_fields.tgn` (45 obligations: exact vector sums,
scaling through `&`, an invariant on a mass, a loop on a field,
payloads) verifies in 0.06 s with `TYGIN_CACHE=off`.

**Float arrays.** The contents of an `arr(float, n)` are a `(Array Int
TgF)`, of a sort of their own for each width (`SArrFloat`, `SArrF32`) so
that a read has its width's facts. Everything that handles contents
(slots, spec fns, slices, ghosts, loops, generic clauses) already worked
on a sort, so it needed no change. Three things did:

- *Every write must update the contents or forget them.* A float may have
  no term (`exp(x)`), where an int always has an index; such a write
  stores a fresh value (`stored` in `rows.go`). Skipping it would leave
  the old value proved.
- *Rounding facts are made per query, for the terms it names*, and a term
  with a bound variable is not one of them. A goal that rounds under a
  `forall` is therefore proved for fresh variables (`openGoal`); other
  goals are left as they are, because opening them made proofs in
  `std/geom` time out. A *fact* that rounds under a `forall` gets no
  rounding facts for its instances: the solver instantiates it after the
  facts were made. The program names the instance with an `assert`.
  Axioms about every rounding would cover it, and would bring back the
  quantified float facts that the per-query ones exist to avoid.
- *`==` is not the equality of contents.* IEEE's `==` is false for NaN, so
  "the result is the element" needs another word. It could not be `===`
  or a different `==` in contracts, which would make a contract and the
  `if` beside it disagree; it is a spec function, `same_value`, the
  solver's own equality. In the library it replaced `==` wherever a
  value is moved; `vec_find` keeps `==`, because that is what it tests.

A generic whose own contents clauses say `==` was accepted at `T = float`
while those clauses were dropped there. They are now checked, and fail for
NaN, with a note that names `same_value`.

**Which fields a call changes** (`check/fieldpaths.go`). A function that
writes `p.x` used to make its caller forget every float field of `p`. For
int fields, which could not change before they were slots, that would have
broken programs that rely on `p.id` after a call. So the write analysis
collects paths, through calls and to a fixed point, and only the
slots under a written path get a post-state. It is the one fact about a
callee that does not come from its contract, like the existing one that
an array is not written at all: an edit of a body that writes a new field
can break a caller. An array in a record is kept in the same way when no path
leads into it. The analysis is
syntactic and errs to "written": a call through a function value or a
field of function type writes everything lent to it. (The older analysis
of arrays missed calls through a field, so `h.cb(a)` inside a called
function left `a` "unchanged" for the caller.)

The elements of an array are kept the same way, by loops and by callees. A
path goes through an element as `[]`: `p.items[i].at.x = v` writes
`items.[].at.x`, which changes the slot `items` and, of each element, the
field `at.x` (`changedFields`, with an index that the field carries; never a
length or the bytes of a text, which only a new value has). What is kept is one
fact, `forall k :: 0 <= k < n ==> new[k] == rec { id: old[k].id, x: new[k].x,
.. }` (`keepFields`). One fact per field took the solver twice as long. A write
that ends at the array and not in an element (`replace`, a call through a
function value) keeps nothing. The terms are never the same afterwards, as they
are for a slot not written, so the check that the write analysis missed
nothing is a proof here (`fieldsKept`), at the end of the loop body and of the
function.

**Which elements a loop or a call changes** (`check/keptelems.go`). In an
array of rows or of records, an inner loop over `g[i][j]` used to make every
other row unknown, so each level of a nest restated what the levels around it
had done. Now the analysis collects the index of each write too, the one
nearest to the variable, and where all of them are known at the loop head the
rest is a fact, `forall k {new[k]} :: 0 <= k < n && !written(k) ==> new[k] ==
old[k]`. `written(k)` is `k == t` for an index `t` that no iteration changes,
and `lo <= k < i` for the counter: what the loop has passed. A step counts the
elements between too, which costs nothing in practice and needs no `%`. For
callers an index is a parameter that the body never rebinds, or a literal;
summaries go through calls to a fixed point like the paths. Any other index
gives no fact at all, never a wrong one, and `elemsKept` proves the fact at the
end of the iteration and of the function, as `fieldsKept` does.

These proofs are the checker's own, so one that runs out of time is an error
that nobody can fix. Eight `if`s in a row that write the array did that: the
solver tried each way through all of them. So from three joins on the proof
goes one join at a time (`keptGoal`, `check/kept.go`): the checker remembers
which contents came from which, proves the fact for the contents after the
first `if`, assumes it for those after the second, and so on. A join inside a
branch is proved under the conditions of the branches around it. Thirty `if`s
take seconds.

The trigger is the new array's element: a proof asks about the array as it is
now, and the solver's own choice, which also took the old one, made
`examples/particles.tgn` half as slow again. Arrays of plain values are left
out. They were tried: every loop that fills an `arr(int)` got the fact, few
needed it, and an invariant of `std/grid3f` that takes the solver no time ran
into its limit (5 s to 20 s for the file).

**Arrays of structs.** An element of an `arr(vec3, n)` is one value of a
solver datatype made per struct, flat: a constructor and a selector for
each int, bool and float, `pos.x` for a nested one
(`static/struct.go`, `check/structarr.go`). The other encoding, an array
per field, needs no datatype and would have let the fields be independent
slots. It proves correct loops as well, but a loop that mixes up two
fields had no answer in 10 s where the datatype gives a counterexample in
0.03 s; and a contents term per array is what every other part of the
checker expects. Outside arrays a struct stays a set of indices and
slots; a read selects the fields, a store constructs the value.

The risk is in the writes. For other scalars `a[i] = v` is the only write
of an element; a struct element also changes by `a[i].x = v`, `a[i].pos.x =
v` and by a call that borrows it, `f(a[i])`. Arrays of rows have the same
kinds, so structs use their machinery (`storeIntoRow`, `havocRows`, the
"deep" writes of the write analysis) instead of one of their own. A place
in a record that is itself an element (`ms[0].pts[0].x = v`) changes
nothing that outlives the statement, but may break that record's
invariant, which is proved again on a stand-in. Rows lacked that proof:
`gs[0].cells[0][0] = 2` was accepted against an invariant about that
entry until this was written.

Records are elements of the same kind: the datatype has a field for each index
and slot of the record, so an element is known exactly as a record in a variable
is. An index that is the value of one field has the field's name, so contracts
and writes go by paths and never see the index; another one is named like the
index of a variable (`a[k].grid.w`). Three things differ from structs. Elements stay
linear, so whole ones move only through `replace`, `arr_push` and `arr_pop`,
which store and read the contents. A record has an invariant: every write in
place proves it for the element, so a read in bounds may assume it. But
contents are total, and entries outside the array (a slice is zero there)
hold no record, so a read of `old(a)[k]`, a ghost or a lemma's contents
assumes nothing. And whether a record qualifies is decided once, at the first
question, because slots are given before generic field types are resolved and
the two answers must agree.

A part without a term (a `str`, a text in a payload) is a hole in the type of
the field, fresh at every read, and the element's term says nothing of it. Two
elements with the same term may then differ, so whatever takes equal terms for
equal values asks first: `oneTerm` for elements, `unknownPart` for `==` on
contents. In a contract such a comparison is an error. Comparing the known parts
instead would let `ensures a == old(a)` hold for a function that writes the
`str`. In an instance of a generic nobody wrote the clause for this type, and
dropping it as a whole left `vec_push` saying nothing of an order with a `str`.
There `same_value` (and `==`) is about the known parts (`markKnown`,
opaque.go), on both sides: the body proves it, the caller learns it. That claims
less than was written, so the clause stays dropped where claiming less of the
comparison claims more of the values (under `!`, in an `==` or a condition): a
trusted fn that finds two values different may have seen it in the `str`. It
also stays dropped in the contract of a trait's method: an impl is checked
against that contract without the clause, so a call through `dyn` may not learn
it. A comparison that is `true` because both sides are one term (before a loop,
`b` is `a`) still counts as known; only one with no known part is dropped.

A text or an array in an element is two fields of the datatype, its contents
and its length, as it is two slots of a record in a variable. So datatypes
hold arrays and arrays datatypes, and `structSupport` declares each after what
it is made of. Every write goes one way: the element is read as it is now, the
part replaced (`elemField`, `putElem`), and the element stored back, through as
many rows and elements as the place has. What is read of the element before
the statement's operands run is of no use then: they may write it. A call that
writes two parts of one element (`set2(a[0].x, a[0].y)`) proves the invariant
once, of the element both writes leave: proved after each on the part alone, `x
== 0 || y == 0` held twice and not at the end.

Two such elements are the same when a walk over their fields says so
(`sameElems`), with texts and arrays compared up to their lengths. The solver's
equality on datatypes compares what lies past the length too, and two texts
that were built in different ways differ there. Elements of scalars keep the
one equation (`oneTerm`).

The cost is in failed proofs. Z3 looks for a counterexample among arrays inside
datatypes inside arrays, and after a write through a part of an element's array
it often found none within its 5 s. Without its axiom of extensionality it
answers those in 20 ms, but some proofs need the axiom. So a query about
structs that hold arrays gets a tenth of the time as it is, and without an
answer is asked again without the axiom (`answerParts`): fewer axioms prove
nothing false. What is lost is a proof that needs the axiom and more than half
a second. A joined value of such an array is also given a name
(`fs.named`): every field of every element is read from it, and a few `if`s on
one element that write another made terms of megabytes.

A struct with a `str` has a part without a term. Tracking the rest would make `same_value(a[0], a[1])` hold
for structs that differ, so their arrays are not tracked at all.

Outside an array a struct is its fields, one term each, so a path to one
(`o.value`, `r.at`) has no term of its own. `same_value` puts the struct's
value together from them (`wholeAt`): this is what lets a collection's
generic contract, `same_value(o.value, v.data[i])`, hold for structs.

`==` on two structs named in a contract is the fieldwise IEEE `==` that
the program computes, so false for NaN (Records: structural equality).
On elements of struct arrays it stays out of contracts: in a generic
contract it would turn clauses that are dropped for a struct
(`m.keys[i] == k` for a struct key) into new obligations.

**Relevance filtering** (`relevance.go`). The facts about rounding grow
with the square of the roundings in a query: each result against every
float the query names, and monotonicity between pairs. So a few float
equations among the path facts made every later obligation expensive,
whatever it was about: after one `mat4_mul` (16 equations, 112
roundings), `assert i >= 0` was a query of 9.8 MB and 13,469 assertions
that took 2 s. Measured, the equations themselves were 123 KB of it; the
query without the generated facts took 0.02 s, so it is the facts that
cost, not the hypotheses. When the path facts that share no chain of
symbols (variables, uninterpreted functions) with the goal hold at least
16 roundings, the goal is first asked from the connected facts alone
(and so without the float facts about the rest). Fewer facts never prove
more, so "valid" stands. Any other answer is thrown away and the whole
query is asked, exactly as it would have been: no proof is lost
(including one that holds only because unconnected facts contradict each
other, as on a path that cannot be taken), and counterexamples are those
of the whole query. The first query has a fifth of the time limit, which
bounds what it adds to a goal that does not prove, and a goal without
symbols (is this point reachable?) is never filtered. The function after
the `mat4_mul` above (8 such goals) checks in 1.5 s instead of 10.2 s.
A goal about the product's operands or result is connected to all 16
equations and costs what it did; narrowing that would take guessing
which equations a proof needs.

**Why not Z3's FloatingPoint theory.** Exact IEEE semantics
(`(_ FloatingPoint 11 53)`, RNE) was the first option, and it is too
slow: Z3 bit-blasts every operation. Measured with Z3 4.16.0 on single
small queries over doubles: `x * y == y * x` (refuted by a NaN) took
7.4 s, `x + y == y + x` 7.9 s and associativity of `+` 8.7 s to find
that NaN; `x, y >= 1 ==> x * y >= x` and `x * y / y == x` ran into a
10 s timeout; `sqrt(x) >= 0` for `x >= 0` took 0.3 s alone but timed
out at 5 s in incremental mode (`push`), which is how every Tygin query
runs; conversions between ints and doubles (`to_fp` of an int,
`fp.to_real` for `to_int`) answered `unknown`. A dedicated tactic
(`fpa2bv`, `bit-blast`, `sat`) brought `+` to 0.1 s but `*` stayed at 3 s
and monotonicity of `*` still timed out. One float multiplication in a
contract would have cost seconds, and failing proofs (the case that
matters while writing code) timeouts instead of counterexamples.

The datatype model answers the same kinds of queries in 0.1 to 0.2 s per
Z3 process including its start, proved or refuted, with linear real
arithmetic unless the program multiplies two unknowns (then Z3's
nonlinear real arithmetic, still fast for these sizes). In the checker:
`examples/float_facts.tgn` (24 obligations: clamp, a `to_int` bucket, a
root mean square, exact float counting) verifies in 0.06 s with
`TYGIN_CACHE=off`; a file of six wrong float contracts (NaN through a
clamp, `inf / inf`, a strict bound on `to_int`, a rounding-sensitive
counter beyond `2^53`, an overflowing `lerp`) fails in 0.10 s with a
counterexample for each; all of `examples/` and `apps/`, uncached, took
19.8 s against 19.5 s before (noise: queries without floats get no
float declarations at all). The cost is completeness: facts about
rounding are bounds, so `x / 2.0 < x` or `w + 1.0 < 11.0` from `w <
10.0` are not proved even where they hold, and a counterexample may pick
a real that is not a double (shown with a `~`) or a rounding the
hardware would not do. Both err on the side of rejecting. Nonlinear
terms are the expensive part: a generated chain of 30 statements
`x = x * a + b * 0.5` with an assert every ten took 29 s (three
timeouts) with every fact, and the error bound and the pairwise facts
over products of two unknowns were what Z3's nonlinear arithmetic
choked on; those roundings now get only the range facts, which leaves
one timeout on that chain (17 s) and changes nothing in the examples.

**The C side must match.** The model is one IEEE operation per
operator, rounded to nearest even, which is what x86-64 SSE2 computes
for C doubles (no excess precision, unlike the x87). The build passes
`-ffp-contract=off` so that the C compiler never fuses `a * b + c` into
one FMA (one rounding instead of two; GCC contracts by default on
targets with FMA, clang within expressions), and never uses
`-ffast-math` (which would reorder operations, flush subnormals and
assume no NaN). Literals are the doubles Go's `strconv` reads, which C
reads the same; `pi()` is the double nearest to pi; `sqrt` is correctly
rounded in C as in IEEE; `round` is half away from zero in both.

**Exact values.** A contract that compares only floats cannot say how
wrong a result is: its own arithmetic would round. `real(x)`
(`check/real.go`, `static/real.go`) is the number inside the model's
`num`, an SMT `Real`, and reals have the exact `+ - *`. They exist in
proofs only, which the parser enforces for the type (spec fns, lemmas,
axioms) and the checker for the call, so nothing had to be decided about
representing them. Spec fns take floats and reals for the same reason
they take ints; a bound is usually worth a name. A float literal beside a
real is the double it denotes, not the decimal written: otherwise `x <=
0.1` and `real(x) <= 0.1` would differ, and a constant would change its
value with its neighbour. There is no division: it would need its divisor
proved nonzero where nothing runs, or a value for `a / 0.0` that readers
would have to know.

A query that mentions a real gets two facts that others do without. One
is the error bound of a product or quotient of unknowns, left out
elsewhere because it is costly (above) and here what the goal is about.
The other is that a finite sum has a *relative* error only: values below
the normal range add exactly, so the absolute `2^-1074` of the general
bound never applies to `+` and `-`. Without it, an error of a coordinate
difference would carry a constant that the next product multiplies by the
other factor, and no bound relative to the result would follow.
`TestSumErrorIsRelative` samples the fact for both widths. Queries
without reals are unchanged.

**Interval facts.** Those facts are per rounding, and an error bound over
a formula is their sum over a nonlinear problem: Z3 ran out of time on
the error of `a * b * c`, of a sum of eight, of a 2D orientation and of a
3x3 determinant, and did not prove `is_finite(a * b * c)` for factors in
-100..100 (the product of two unknowns gets range facts only, above).
When the inputs have constant bounds, the answer is arithmetic the
checker can do itself. `static/interval.go` walks each float expression
of a query, takes bounds for its inputs from the facts and from the
negated goal (comparisons with constants, `fabs`, the `if x < 0.0 { -x }
else { x }` spelling, `let` definitions), and computes with exact
rationals an interval of doubles for the result and a constant bound on
its distance from the exact formula: rounding is monotone, so the ends of
the exact interval rounded give the result's interval; the error of a
product is `|x| e_y + |y| e_x + e_x e_y` plus its own rounding; a
quotient's denominator is kept as a factor (`|v * D - N| <= c`), which is
also how a contract has to state it without division. The query gets
"bounds ==> finite and in [lo, hi]", and with reals "bounds ==> error at
most c". The bounds are premises of each fact, so finding them is a
heuristic that can only miss: a wrong guess leaves a fact that never
applies. What is trusted is the arithmetic, and `TestIntervalFactsHold`
samples it against hardware doubles and f32s (subnormals and the ends of
the bounds included); it fails when the error carried from the operands,
that of the rounding itself or that of a quotient is made smaller.
Facts are limited to 64 expressions a query, error bounds to expressions
of 48 operations. The bound is the worst case: a goal relative to the
computed value (`std/predicates_float`) still needs its lemmas.

The same change spells each rounded operation as a macro
(`tgf_round_mul x y`, defined in the prelude as `tgf_mul x y (tgf_round
(* (tgf_val x) (tgf_val y)))`). Spelled out, each operand appeared twice,
once as the operand and once inside the rounding's argument, so the text
of a query doubled with each level of an expression: a Horner polynomial
of degree 8 was a 730 MB query. Z3 shares the expanded terms, so the
macro changes nothing it sees. Uncached, the examples, apps and std went
from 101 s to 86 s, mostly in the matrix and quaternion files.

**f32.** `f32` (C `float`, IEEE binary32) reuses the datatype model
rather than adding one: its values are the same `TgF` values, of a
static sort of their own (`SF32`) so that the checker keeps the widths
apart, and only the rounding differs. Its operations go through a second
uninterpreted function, `round32`, whose facts are those of `round`
with binary32's numbers: relative error `2^-24` plus `2^-149` (the
smallest subnormal) absolute, infinite exactly from `2^128 - 2^103` on,
exact on integers up to `2^24`, monotone between f32 roundings, and a
fixed point at every f32 the query names (f32 literals, variables and
rounded results; never at doubles, which need not be f32s). sqrt gets
its own `rsqrt32` with the same facts. A separate function, not `round`
restricted further, because the two roundings of the same real differ
and a query may hold both. `to_f32(x)` is `round32` of the float's or
int's value (one rounding: C's `(float)` of a double or an int64 is
correctly rounded), NaN and infinities kept; `to_float(x)` of an f32 is
the same `TgF` value (every f32 is a double). The width is chosen per
operation from its operand's sort, so the static terms, the printing of
terms and the per-query fact generation (`floatSupport`) are shared,
parameterised by an `fwidth` record; queries without f32s get no f32
declarations. Ints and the two float widths never mix implicitly, in
code or contracts, and literals carry the suffix (`1.5f32`) instead of
taking a width from the context: a context-typed `0.1` would mean a
different number as a float and as an f32, which is the kind of
difference that should be visible in the source. The model is checked
against real binary32 arithmetic (`internal/static/float32_test.go`
asks the solver whether hardware results for sampled operands,
subnormals, overflow and integers near `2^24` included, are allowed by
the facts), and `examples/f32.tgn`'s tests check that the generated C
computes in single precision.

On the C side an f32 is a `float` and never meets a double in an
expression (the checker rejects mixing), so C's usual arithmetic
conversions never widen it; literals are emitted with the `f` suffix,
the math built-ins call `sqrtf`, `floorf`, ... through prototypes that
take and return `float`, and only `printf`'s varargs widen an f32, which
is exact. x86-64 SSE and arm64 compute `float` with no excess precision
(`FLT_EVAL_METHOD` 0), and `-ffp-contract=off` keeps `a * b + c` two
roundings as for doubles. A double converted to f32 beyond the f32
range is an infinity on every IEEE (Annex F) target, which the model
states.

**Geometry in the standard library.** `std/vec3` and `std/mat4` are
extern structs, not records: a vector is a value that games copy
everywhere, and a linear record would make every `a + b` a `free`; an
extern struct is copyable, has C's layout (an `arr(vec3f, n)` is a
vertex buffer, a `mat4f` the `float[16]` of a uniform), and its float
fields are slots like a record's. A `mat4` is four `vec4` columns
rather than 16 fields, which reads like GLM (`m.c3.x`) and lets bodies
build a matrix from four short column literals: the formatter keeps a
struct literal on one line, and 16 float `let`s instead put 64 rounded
products into every query of the function (2 s per goal, against
milliseconds when the fields are the literal's terms). Contracts are
"the rounded result, unless it is NaN" (`r.x == a.x + b.x ||
is_nan(a.x + b.x)`) with no preconditions, so the functions take
values with no facts and callers with finite inputs get the exact
equation; what needs the value of a product of unknowns or of
trigonometry (unit length after normalizing, rotations, the inverse)
is left unstated and tested, apart from the ranges of rotation entries
and the signs of the projections' scales and depth entries. `std/quat`
follows the same rule: products and rotated vectors are stated, so the
identity is proved neutral, and what makes a quaternion a rotation is
tested. Its functions return an `option` only where there may be no
rotation at all; interpolation, called per frame and bone, returns its
first argument instead when the result cannot be normalized, which keeps
"no NaN in, no NaN out" provable. `quat_from_mat4` converts its answer
back and compares, because a scale or a mirror image would otherwise
become a plausible wrong rotation. `std/mat3` sits above both: it
imports `std/mat4` and `std/quat` and holds every conversion, so they do
not depend on it. Its determinant is short enough to state, so when
an inverse exists is proved too. 2D transforms are `mat3`s with functions
named `_2d`, not a type of their own, because their products are the
same products. `std/geom` proves what comparisons
decide (containment, a ray that points away from a box misses it) and
tests what rounding decides (the hit point is on the surface). Its slab
test compares where a direction component is 0 instead of multiplying
by an infinite reciprocal: `0 * inf` is NaN, and the branch is also what
makes the contract provable. The f32 modules are
generated from the float ones by a test (`std/f32_test.go`: `float` to
`f32`, literals suffixed, names given an `f`, then formatted) that also
fails when they drift. They predate generic extern structs, and a
`vec3[T]` would not replace them: nearly half of the functions have float
literals (`0.5`, a tolerance), which are of one width, and there is no
bound that says "a float of either width".

`std/bvh` and `std/grid3` are laid out so that the bounds need almost no
proof. The tree is numbered like a heap (children `2k` and `2k + 1`,
leaves `n..2n-1`), so there are no links whose validity an invariant
would have to carry, and no stack: a query climbs with `k / 2`. One bit
per level of the place in the visit says whether the sibling is done,
which allows the nearer child first, and the measure is the part of the
tree not yet passed (each child counts half of its parent): climbing
keeps `left - width`, so no power of two enters the proof. A query is a
cursor, a copyable extern struct, not a callback: a closure cannot borrow
the caller's mesh, and the caller's loop can shorten the ray. The cursor
is checked when it is used, so the contracts need no precondition that
the caller's loop would have to carry as an invariant. Above the leaves a
ray is tested with a reciprocal and a margin for its rounding; the leaf
test is `ray3_hit_aabb` itself, so the result is that of a loop over all
boxes, and the tests compare for equality. Where a fact needs a proof
that buys no safety (the sizes of the grid's cells add up to `n`), the
code has a test that never fails instead. The median split was chosen
over surface area for this layout; the grid over hashed cells, because
clamping to a given box keeps rows of cells contiguous and a flat world
costs no empty layers.

`std/predicates` takes integer coordinates, the first choice where a
program owns its data: snapping is one visible rounding, after which every
answer is consistent, and the contract is the textbook determinant with
nothing about rounding. The functions return the `i128` value, not a
sign, because the value is what callers can reason with (and
`orient2d`'s is an area). The proofs are shaped by the solver: a
determinant of degree 4 or 5 over coordinate differences is expanded
into hundreds of monomials and times out, so the differences become
parameters of a helper, each product gets its bound in a helper's
`ensures`, and `orient3d_det` is opaque so that `insphere` multiplies it
as one unknown. Each then takes milliseconds.

`std/predicates_float` is for coordinates that must not move. The usual
design is kept: floats with an error bound first (the filter), and an
exact sum of floats (Dekker, Shewchuk) when the bound does not decide. An
error bound was chosen over interval arithmetic because it needs no
rounding-mode changes, which C compilers do not respect, costs two or
three extra operations, and is what the checker can prove. The filter is
proved for each predicate, underflow included: `pf_add`, `pf_sub` and
`pf_mul` are the only rounded operations and state their error as a
multiple of the rounded result; lemmas over reals alone add the errors
up, always against a computed size (the same formula with absolute
values), so no step divides or compares two unknown products. The
constants are 1.35 to 2.1 times the best published ones, which only sends a
few more inputs to the exact path. The exact path is
`trusted`: its correctness is a theorem about bits (when the error of a
sum is itself a float), and the checker knows rounding only by bounds. It
is kept short, works with plain loops over arrays instead of unrolled
sums, and is tested alone as well as behind the filter. The limits of a
coordinate make it exact: 1e-45 is a multiple of 2^-202, so a product of
five is one of 2^-1010, above the smallest float. They also hold every
finite f32. Shewchuk's stages of growing precision between the two were left
out: they matter only on nearly degenerate input.

## Gradual verification

Proving everything is the goal, not the price of entry. Three levels
let unproved code in without losing safety. The checked operations
`try_get`, `try_set` and `try_div` test their precondition and return
it as a value (`maybe[T]`, a built-in generic enum, or a bool) together
with the facts the test gives, so they need no proof and lose nothing
where a proof exists. In a `checked fn` the proofs that guard an
operation (an index in bounds, a divisor non-zero, a `match` covering
its value, a result that does not overflow, a shift amount in `0..63`,
a built-in's bounds, a callee's `requires`) become runtime checks *only
where they fail*: the checker marks that one node, cgen emits a test
that stops the program with status 4, and the fact is assumed
afterwards. Such a check stands for the proof exactly: the test is the
goal itself, evaluated on the runtime values (an overflow test by the C
compiler's overflow builtins; a callee's `requires` conjunct as the
term the solver was asked about, over the call's arguments bound once,
in `__int128`, admitted only when every intermediate value provably
fits there). So only a condition that exists at run time can be tested:
array contents, quantifiers, spec fns and ghosts cannot, and a
`requires` part over them stays a proof, as do the function's own
contract, written invariants, record invariants, termination and
linearity, which are what other code relies on. Overflow becomes a
check only where overflow is an error (`overflow warn` and `off` keep
their meaning). A `checked` line at the top of a file marks every plain
fn of that file checked (in the loader, per file like `overflow`). A
`trusted fn` is a checked fn that skips exactly its own contract: its
`ensures` and the indices of its result type, which callers rely on as
they do on an axiom's. Every obligation that protects code outside it
(callee `requires`, record invariants, enum `where`s, counted channels)
and every fact it would assume itself (loop invariants) is still proved
or tested, so a trusted fn can mislead other code only through its
stated contract.
A goal that a runtime check can stand for gets a fixed amount of solver
work (`Solver.Cheap`, Z3's `rlimit`, about a quarter of a second), not
the 5 s of a proof that must succeed: in unverified code such goals fail
often, and one that Z3 could not decide (`k + 1` beside quantified facts
about a hash map) took 5 of the 7 seconds of a whole check. Work, unlike
time, is the same in every run, so which checks stay does not depend on
the machine's load, and "not proved" is kept in the disk cache like a
proof. The limit proves 99.9% of all obligations of the examples and
changed none of the 279 runtime checks in the examples and docs.
The range proofs of conversions (`to_u8`, `to_int` of a `u64` or `i128`,
...) and of values stored in fixed widths work the same way: the failed
node is marked (`CallE.RTConv`, `Node.RTFit`) and tested in C, and the
range is assumed after. A failed `requires` check names the argument
values it reads, by the names the term carries (`CheckTerm.Label`).
The one other escape is `assume e;`, allowed only in a trusted fn, so
every unproved fact sits in a function whose signature says so.
`tygin audit` lists them all (Tooling, below). See
[docs/language/gradual.md](docs/language/gradual.md).

**Hardened builds** (`--hardened`) reuse these tests the other way round.
Nothing in the C guards against a hole in the checker or a false contract
of an `extern fn`, so with the flag `proveGuard` and `builtinCheck` mark the
node although its goal is proved, and still require the proof: both builds
accept the same programs. Only what can corrupt memory is marked: indices,
views, text bounds, lengths, divisors, missing arms. Overflow wraps, and an
index made from the result is tested. The marks are apart from those of a
failed proof (`RTProved`, `ReqCheck.Proved`), for three reasons: the message
says that this was proved and asks for a report, `tygin audit` does not list
them, and `cgen/order.go` does not count them as effects, so the order of
evaluation is pinned down in the same places as in the plain build. It is a
flag and not the default because loops with tests are often not vectorized
(up to 5.5 times slower, [Tooling](docs/tooling.md#hardened-builds)). The
fuzzer builds every program both ways.

## Code generation

The C output uses GNU statement expressions (gcc or clang). Lemmas,
`assert`s, indices and counts produce no code. Records and tuples are C
structs passed by value; enums are a tag plus a union; linear enums are
pointers to nodes, with shared static nodes for variants without fields;
`match` is a `switch` whose default is `__builtin_unreachable()` (a
runtime stop in checked and trusted fns when coverage was not proved, and
in a hardened build). Every
linear type gets a generated drop function, emitted in dependency order
so mutually recursive types free each other. `main` runs on a lazily
committed 1 GiB stack, and `-O2` turns tail calls and accumulations into
loops, so recursion over long lists works. Runtime support (tasks, texts)
is included only when a program uses it.

**Cross builds.** `tygin build -target linux/arm64` changes only which C
compiler runs (`cmd/tygin/target.go`): the C chooses the platform by the
compiler's own macros, so there is one output to test, `emit-c` needs no
target, and the proofs are about none. The compiler's macros are read
before it is used, since a wrong `CC` would otherwise give a binary for
the wrong machine without a word. What the target's kernel decides cannot
be known by then: arm64 Linux runs with pages of 4K, 16K or 64K, so stack
guards there are 64K. `zig cc` is told not to trap undefined behaviour,
which it does in `-O0` builds only and the other compilers do not.

**Windows** is not a second runtime: under `_WIN32` a layer
(`cgen/windows.go`) gives the few Unix calls that the runtime makes. Fibers
stand behind the names of `ucontext`, and Windows reserves, commits and
guards their stacks. The runtime converts names, arguments and what a
console types or shows between UTF-8 and UTF-16; a manifest in the `.exe`
would do that with less code, but is lost when someone compiles the C of
`emit-c`. Bytes are never translated, so output is the same everywhere. A
read of a pipe or a console can only block there, so with tasks a thread of
its own reads stdin, but only once a task asks for more than has come. It
takes the mingw-w64 headers and libraries, which have pthreads; those of
Microsoft would need a runtime without. A program ends with
`TerminateProcess` after its output is written and its `atexit` handlers
have run (`tl_exit`): the thread library of llvm-mingw frees its
thread-local slot in `exit` and aborts if a thread that still runs needs it.
What is missing (`winMissing`) is an error of `tygin build` at the call and
not a failure at run time that a user meets first. It counts only if `main`
can reach it, since a module such as `std/http` brings along functions that
open sockets.

`tygin` itself runs there with few differences: no `cc`, so it looks for the
compilers that also cross-build; a lock file in the temporary directory,
because a directory cannot be locked; and renames that are tried again while a
virus scanner has the file open. Messages show paths with `/` on every system,
so tests and tools read one form.

**Evaluation order.** Tygin evaluates arguments and operands left to
right, as the checker reads them; C leaves the order of a call's
arguments and of most operators' operands unspecified (gcc evaluated
`f(read_int(), read_int())` right to left). Temporaries for every
operand would keep the order but bury the C in statement expressions, so
`cgen/order.go` binds an operand to an `__auto_type` temporary only when
a later operand could tell the difference: both may have an effect
(input or output, a channel, a runtime check that may stop the program,
a call of a function value, trait object, non-`parallel` extern fn or a
fn that does one of these, or that may not end), or one may write a
variable the other reads. A record is lent as the address of its place, and
where finding that has an effect (`f(v[pick()], g())`) the address is bound. With no global state a call writes only what
it is lent or moved, and a lent array passes a struct that no borrow can
change, so `f(g(x), h(y))` with pure fns `g` and `h`, `x + read_int()`
and `f(a, g(a))` lending an array stay as they are. Tuples, records, payloads and `spawn` arguments were
already built field by field in order.

**C compiler flags.** The default is `-O2`, and with gcc also
`-fvect-cost-model=dynamic`. The generated loops have no bounds checks,
so they vectorize like hand-written C, but a loop over two array
parameters needs a test at run time that they do not overlap, and gcc's
`-O2` cost model refuses such loops (`d[i] = d[i] + s[i]` ran 4x slower
than it could). The checker knows they do not overlap, but emitting
`restrict` would make that one more thing the generated C has to get
right, and it measured no faster than the test. `-O3` enables the same
vectorization, but its loop interchange made a repeated array update
2.7x slower. clang vectorizes these loops at `-O2` and rejects the flag,
so `tygin` asks the compiler for its predefined macros to tell them
apart.

**Layout and calls.** Nine choices were measured on the programs of the
Goose suite (trees, arenas, interpreters):

- The node of a linear enum is a union of its variants' structs, each
  opened by the tag, so a small first field shares the tag's word:
  `Node(v: i32, l: tree, r: tree)` takes 24 bytes and not 32 (a third less
  memory with glibc's `malloc`).
- The node of `Node(v, build(a), build(b))` is allocated before the calls in
  its payload run (`parentFirst` in `cgen/order.go`), so a tree lies in
  memory as a walk from its root reads it; summing one took half the time.
  With `let l = build(a); let r = build(b); Node(v, l, r)` the parent still
  comes last. A payload with a block in it is evaluated first, since a
  `break` or `?` there would leak the node.
- An array struct has three words, which the calling conventions pass in
  memory. A function that borrows arrays takes them as two words in
  registers (`tlv_f` in `cgen/view.go`, with an inline `f` around it). With
  gcc only for functions with leaf calls, large records or a loop over two
  borrowed things: elsewhere gcc splits such arguments by itself, and the
  wrapper made its inlining worse.
- The pointers of `tlv_f` are `restrict`. The checker makes that true: a
  call may not lend overlapping places if the callee may write one, nor
  move and lend the same one. gcc -O2 vectorizes a loop from one array to
  another only with it: a 3x3 blur of bytes took a quarter of the cycles.
  A change that lets two parameters reach one array must drop it.
- A recursive function that takes an array and gives it back, as one that
  builds a tree in an arena does, gets its three words in registers, and
  gives back the first number of its result in one and the rest through
  pointers (`tlp_f`, `cgen/flat.go`). In memory they were copied twice per
  call; building and walking an arena tree took a sixth fewer cycles. A
  function that may end in a call of itself keeps the plain form, for the
  next point.
- A tail call must be a loop, or programs that loop by recursion run out of
  stack. The C compiler does that for numbers and pointers on every machine,
  but for a struct of more than 16 bytes, which every owned array is, only
  where the calling convention allows: arm64 passes the address of a copy
  in the caller's frame, so the frame has to stay. A function that takes
  structs by value therefore assigns its parameters and jumps to its start
  itself (`cgen/tail.go`); one that only borrows arrays does so with gcc
  alone, as clang gets those in registers and makes the better loop. A
  call that lends another record than the function was lent stays a call,
  as that record may be in the frame.
- A recursive function takes a record of more than 16 bytes by address
  and reads it into a local first (`cgen/bigrec.go`), so the caller writes
  no copy per call and nothing it does later reaches the callee. A walk
  that composes 48-byte transforms took a quarter fewer cycles. Functions
  that may end in a call of themselves keep the plain form here too.
- Most calls of a recursion over a tree are for leaves. A function that
  calls itself twice or more, behind a cheap test with a small branch that
  does not recur, makes those calls through `tlq_f` (`cgen/leaf.go`), an
  inline function with the test and the small branches that calls `f` for
  the rest: no call for a leaf, and every runtime check stays. Building and
  checking arena trees took a quarter to a third fewer cycles. For a
  function from numbers to numbers only clang gets it: gcc merges equal
  calls of `fib`, which leaf calls would hide.
- A `match` on a variable, field or element reads the enum through a
  pointer, not from a copy of its own. gcc wrote such copies in pieces of
  one size and read them in another, and the processor stalled on each:
  passing `log[i]` to a function that matches it took 60% more cycles. An
  arm reads its payload before its body, so the body may change the place.
- What formats the message of a failed check is out of line (`TL_COLD`), so
  its buffers are not in the frame of every function that tests something.

### Traces

A program that stops prints addresses, and `tygin trace` makes names and lines of
them from the line table that the C compiler put into the program (`-g1` and
`#line`). A program in which something is wrong then does the least: it walks its stack
with the unwinder of the C compiler, linked statically so that a small container
needs nothing, writes one line, and allocates nothing, which matters
when the reason is that there is no memory. Until then it costs nothing: no frame pointers,
and the same instructions as without a line table. The price is size: a small server
grew from 114 KB to 239 KB, or stripped from 103 KB to 139 KB.

A table of names in the program would need no second step. It was tried:
it doubled the program, and it was wrong where it mattered, since what had been inlined had
the name of whatever stood before it in the file. The line table knows inlined calls.

The number in the line is a hash of the C, the flags and the linked files.
Without it a trace read with the program of another day would give names that
look right. The paths in the table are those of messages, so that the program
says nothing of the machine that built it.

`debug/dwarf` finds a line only in a table that is in the order of the addresses.
gcc's is not: it moves code that seldom runs to another section, and a program
stops just there. So `cmd/tygin/trace.go` searches the pieces itself.

A stack overflow writes its message first and then walks the innermost 64
frames, in the signal handler. If the fault came while the C library held a lock,
that could wait for ever, so an alarm ends the program after five seconds.

## Tooling

Imports are resolved before checking (`std/...` paths come from the
standard library embedded in the binary, or `$TYGIN_STD`): the loader merges files into one
program and implements visibility and qualified imports (`as m`) by
renaming, so the checker and code generator see ordinary names. Proof obligations are
canonicalized and cached on disk, and checked in parallel per
declaration over a pool of persistent Z3 processes with push/pop. The
formatter prints the AST back with the parser's comments and layout, and
must stay idempotent and AST-preserving. The language server reuses the
checker with an opt-in table of local types and facts for hover.

References and rename resolve names from each file's tokens (scopes by
braces and statement ends), not from checker results, so they work
while a program has errors; a rename is offered only after the server
reloads the program with the edits and finds every name still meaning
what it meant.

`tygin init` writes the skill for coding agents from the compiler itself,
so what an agent reads is the language of the compiler it runs. The skill
in `.claude/skills/tygin/` is the only copy: the Go package at the root of
the repository embeds it, because `go:embed` does not reach out of a
package's directory. The skill is kept or replaced as a whole (`-skill`),
since its files refer to each other. Its `SKILL.md` holds only what every
task needs, and each file in `references/` one topic, because an agent
pays for what it loads; signatures stay in `tygin doc`. `tygin init
-service` writes `apps/stockroom` the same way: the skill used to say to copy it from the
repository, which an agent at work elsewhere does not have. `tygin init` is
also the only command that creates a manifest.

`tygin audit` lists what a verified program relies on beyond proofs. It
reads what the check leaves behind (the marks for runtime checks on the
AST, the clauses dropped in each instance on its `Sig` or `RecDef`)
rather than looking for keywords, so its `runtime` entries are exactly
the tests cgen emits. Termination is computed for the report alone: a
function without `decreases` is legal, but its `ensures` is then a
partial contract, and that passes to its callers. A call through a
function value counts as one that may not return, since function types
do not say. Entries are merged by source position, where all instances
of a generic meet. A baseline compares file, function, kind and a detail
in source words, and counts repeats; line numbers would make it fail on
every edit, and a set would let a second unproved `a[i]` hide behind the
first. std is a line of counts, and never denied: its authors' trust is
not something a user can act on. There is no percentage of verified
functions: it would reward trivial ones and says nothing about how
strong the contracts are.

`tygin mutate` is about that. An agent that cannot prove what was asked can
prove less, and the check is as green. No rule can tell that a contract is
too weak, but a change to the body that it does not notice is a question
that a reader can answer. A change is an edit of the source text, and
the changed program is loaded and checked as a whole. An entry
into the checker for one body would save the 50 ms that this takes (all other
proofs come from the cache), and would have to know about generics, `derive`,
`?` and copies of default methods. Tests count, because the answer to a
line may be a test as well as a clause; what only a run-time check in a `checked fn`
would find counts as noticed too, since the proof was lost. A changed body
that is a constant or a parameter is tried first, and ends the search in
that function: `None` for a search says more than ten lines about its loop. Changes that say the
same as another (`x < 6` beside `x <= 5`) are not made. It fails nothing
by default: some changes are as right as the code, and a gate would
be met with clauses that repeat the body.

A gap between the cases of a contract is looked for separately, since a small change
of right code seldom falls into it: `full <==> r == -1` and `r >= 0 ==> ..` leave
-2 open where there is room, and no change of `free - n` is just that. Two of three agents wrote just that for
one function of the `enrol` task, with a test that hid it from `mutate`
(`evals/baselines/README.md`). So the values come from the contract: those
next to its literals that make every condition on the result false, put where the body
ends. That the body still verifies is the proof that the contract allows it, with no
new kind of obligation, and tests do not count. One condition alone is not a
gap: with only `r >= 0 ==> ..` the reader sees that the rest means "none".

`tygin check -json` prints JSON lines, not one document: a tool can show
the first error while the rest is checked, and an output cut short still
parses line by line; the summary comes last, so a missing one means the
run did not finish. The goal, counterexample and verdict are fields of
`diag.Error`, set where the proof fails, and the text is made from them,
so the two cannot differ. Several files are checked one after another
with one solver rather than merged: each is a program of its own (two may
declare the same names), and the proof cache removes the repeated work.

Tests are ordinary verified code: a `test fn` is checked like any
function (so a test cannot pass by reading out of bounds), and
`expect`/`expect_eq` are runtime checks for what proofs do not cover
(floats, strings, input, C results). `tygin test` builds one binary
and starts it once per test, so a crash, deadlock or timeout fails only
that test. A test that returns a `result` or an `option` is called through
a C wrapper that fails on `Err` and `None`: the checker needs no rule for
it, since `?` works in any function with such a result. Benchmarks reuse the same machinery: a `bench fn` is a test
fn (`Test` and `Bench` both set) that `tygin test` skips, compiled by
`GenerateBench` with a C harness that calibrates the iteration count
inside the process (the way Go's testing does), so timing includes no
process start and no checker overhead; `black_box` is an empty `asm`
with a memory operand, the cheapest barrier that works on every C
compiler we target. Debug builds (`-g`) put `#line` directives into the C at
each statement, so gdb and lldb step through `.tgn` lines without a
Tygin-specific debugger.

Finding the library is part of the tooling, because the likeliest
mistake in new code is a name that exists but is not imported. The
loader adds the note to an "unknown ..." error when it renders it (the
checker stays unaware of std: it says what was asked for, `diag.Ask`, with
the receiver's type and the number of arguments), from an index of the pub
names of std that is built on the first unknown name, so a program that
checks pays nothing. A guess is seldom a typo: agents and newcomers write
the word of another language (`vec_append`, `m.contains_key`), which edit
distance maps to something unrelated. `internal/names` therefore scores
words: the noun (`vec`, or the receiver's type) must fit, the verb counts
through a table of synonyms, and letters decide only between words that are
in no table. Below a cutoff nothing is suggested: a wrong name costs more
than none. `tygin doc` prints the same pub declarations from the parsed
std source with the formatter's signature printer, in source order, so
saved output diffs as a change of contract.

### Visibility

A top-level declaration is private to its file unless it is `pub`, and a
file sees its own names and the `pub` names of the files it imports
directly; `pub import` passes a file's names on. Before this, a plain
import put every name of a file, and of everything it imported, into one
namespace: library helpers (the hash map's invariant guards, probing
helpers) could be called from anywhere, a user function could not share
a name with a helper of a file the user never imported (a user `fn f`
even broke `std/iter`, whose `m.f(x)` calls a field), and code built
because of imports it did not name.

- **Private by default.** The safe default: a new helper stays hidden
  until someone decides it is API. Tygin has no outside users, so the
  repository's own code was updated in the same change, by hand for std,
  where choosing what to hide is the point.
- **The unit is the file**, the module `import` and `as` already name,
  and the rule constants already followed. A package level (helpers
  shared by the files of one library) is left out until a library needs
  it.
- **Not transitive.** Names clash only where they meet, and a file's
  imports are the honest list of what it uses.
- **In the loader, by renaming, like `as`.** Every name keeps its
  spelling, except a name two files declare: each non-root declaration
  of it (with the enum or trait it belongs to, whose variants or
  methods `qualifiedMethod` expects under the same prefix) is spelled
  `prefix.name`, the prefix made from the file's name. Uses are then
  rewritten file by file to the declaration they see; a name a file
  cannot see is an error that says where it is declared and which
  import or `pub` is missing. The checker, instances and generated C are
  unchanged: they only ever see unique names, as with `as` before.
  Renaming only on a clash keeps messages and C names as they were for
  almost every name (the alternative, a prefix on every library name,
  would have made `std/vec.vec_push` of every diagnostic).
- **Inside a type, an unbound name is an implicit index**, not a
  reference, so `syntax.Rename` resolves names in index positions softly
  (renamed if visible, else left alone, never an error).
- **A method call `x.f(..)` resolves `f` like a call** among the names
  the file sees; when none is visible and some record has a field `f`
  of function type, the call becomes one through the field.
- **A pub declaration names only pub types** (a caller could not name
  them): a function's signature, a `pub` field, an enum's payload, a
  trait's method. The loader tells each importer, and a library that is
  checked itself (`Result.Interface`, reported next to the checker's
  errors). But a contract may name private spec fns: callers carry them
  along without stating them, which is how `std/hashmap` keeps its
  invariant's guards private.
- **A declaration named like one the file imports is an error**, not a
  silent shadow: the reader of the file would expect the import.
- **Record fields are private too, unless `pub`.** Only `impl T` could
  build or take apart a `T` already, which keeps its indices honest, but
  any file could read and write its fields, so a library could not
  change a type's representation, and a field with no invariant was
  open to any value. A field without `pub` is used only in its record's
  file and the type's `impl` blocks. The rule is in the checker, not the
  loader: which record a field path names needs types. It is decided by
  the position of the access against the record's file, so the
  instances of a library's generic code, cloned with their template's
  positions, keep the template's rights wherever they are made. Code
  is checked at each field read and write with the record's type in
  hand; a contract by its parameters' and results' declared types; a
  loop invariant or ghost value by the types of the locals it names
  (`receiverType`). Enum payloads have no visibility of their own: they
  go with the enum, which `match` takes apart anywhere.
- Rejected: public by default with `priv` (every helper public until
  hidden), an underscore convention (hides nothing, still clashes),
  Go-style capitals (constants already start with one), private names
  with transitive imports (public names would still be one namespace).

### Packages

Versioned packages ([docs/packages.md](docs/packages.md), `internal/pkg`)
follow Go modules in the parts that keep builds simple and
reproducible, and leave out the rest:

- **No central registry.** A package path is where its git repository
  lives (`github.com/you/geom`), and a version is a tag `vX.Y.Z`. There
  is nothing to run, name squatting is the hosts' problem, and a mirror
  or a directory of local repositories is one variable away
  (`TYGIN_PKG_GIT`). Fetching shells out to `git` (`ls-remote`, a
  shallow `clone` of the tag), which already knows proxies and
  credentials; nothing else in Tygin touches the network or git.
- **Minimal version selection.** The build list takes, for each package,
  the highest version some manifest in the graph requires, never the
  newest one published. It needs no SAT solver, gives one answer that
  depends only on the manifests (not on the day you build), and a
  release of a dependency changes nothing until someone asks for it.
  Only the project's `replace` lines count, so a dependency cannot
  redirect another package for everyone.
- **Lock file with hashes.** Under MVS the manifests already determine
  versions; `tygin.lock` adds what they cannot: the commit and a
  sha256 over every file of each package (not only `.tgn` files: the C
  files a `link` names and the package's manifest are part of a build).
  Tags can be moved and caches edited; the hash makes both an error,
  checked on every load and again whenever `tygin pkg get` sees a version
  it has locked. A verified language that compiled unproved code because
  a tag moved would undercut its own guarantees.
- **Loading never fetches.** `check`, `run`, the language server and the
  rest resolve package imports through the manifest and lock file to the
  read-only module cache, so a check is never slow or different because
  of the network, and a missing package is an error that says to run
  `tygin pkg get`.
- **Packages are just files to the checker.** The loader maps an import
  to a file in the cache and names it `PATH@VERSION/file.tgn` in
  diagnostics; qualified imports, `overflow` header lines per file and
  everything else stay as they were, so packages needed no checker or
  code generator changes.

A path is a package import when its first element contains a dot and
some manifest line covers it; otherwise it stays a relative import (a
directory named `v1.x` keeps working). The project's own files may
import only what the manifest requires, so the manifest is the honest
list of direct dependencies that `tygin pkg tidy` keeps.

[docs/reference.md](docs/reference.md) lists every keyword, built-in,
standard module, command and environment variable on one page.
