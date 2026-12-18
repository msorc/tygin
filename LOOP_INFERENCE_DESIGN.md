# Loop invariant inference

Proposal for step 3.1 of [LLM_PLAN.md](LLM_PLAN.md). When a proof in a function
with loops fails, the checker tries a small fixed set of simple invariants,
keeps those it can prove, and checks the function again. No new syntax. The
numbers below come from a throwaway prototype in the checker, run on this
repository.

## Decisions for you

1. **Build it**, for bookkeeping only: counters, positions, how far a variable
   can have moved. Default: **yes**.
2. **Candidates:** groups A to E below. Group F (every pair of variables) finds
   50 more clauses of 1019, but tries three times as many candidates, and
   `examples/delaunay.tgn` then failed. Default: **A to E**.
3. **Inner loops** are offered the invariants of the loops around them. This
   answers the `path_clean` question. Default: **yes**.
4. **Checked functions:** infer before inserting a runtime check. Default:
   **yes**.
5. **Invariants written by hand today:** delete those in `std/` and `apps/` that
   inference makes unnecessary, but keep them in examples that teach
   invariants. Default: **yes**.
6. **Counters of endless loops** can still overflow in theory, and stay an
   error. Default: **yes**.
7. **`overflow off`:** do not expect inference to clean up the examples. See
   below. Default: **do that work by hand**.

## The problem

This is rejected today:

```
var c = 0;
for i in 0..n {
  if a[i] > 3 {
    c = c + 1;      // error: this '+' may overflow int64
  }
}
```

The counter needs `invariant 0 <= c && c <= i`. Such lines say nothing a reader
does not know. `std/path.tgn` has 8 loops with 27 invariant clauses; most are
like this one, from `std/path.tgn:103`:

```
var r = hi - 1;
while r > lo && out[r] != 47
  invariant lo <= r && r < hi
  decreases r
{
  r = r - 1;
}
```

## The proposal

The loops above verify without their `invariant` lines. Nothing else changes:
invariants you write are still checked, and the inferred ones are added to
them.

What stays yours is what the loop computes:

```
while r > 0 && p[r - 1] != 47
  invariant forall k :: r <= k && k < n ==> p[k] != 47
  decreases r
```

`decreases` is not inferred. A `while` without it is still allowed, and still
not proved to terminate.

### Candidates

`v0` is the value of `v` before the loop, and `t` the number of iterations so
far. Only `int` variables that the body assigns are considered, fixed-width
ones included.

| | Candidate | Offered when |
|---|---|---|
| A | `v0 <= v`, `v <= v0` | always |
| B | `v - v0 <= K * t`, and the same for decreases | every assignment adds a constant; one iteration adds at most `K` |
| C | from `while x < e`: `x <= e`; from `x <= e`: `x <= e + K`; also "or no worse than `v0`" | the condition compares a changing variable |
| D | `r <= i`, `r < i` | the body copies the counter: `r = i` |
| E | each written invariant of an enclosing loop | it names something the inner loop changes |

- In a `for`, `t` is `i - lo`, or `hi - 1 - i` with `rev`. In a `while`, any
  variable that moves by constants in one direction serves as `t`.
- `K` follows the paths of the body: the larger branch of an `if` or `match`,
  the sum of a sequence. A change inside a nested loop has no bound, so B is
  not offered for it at the outer loop.
- If each iteration adds exactly `K`, the reverse of B is offered too, which
  gives `v == v0 + K * t`.

For the counting loop the checker finds `0 <= c` and `c - 0 <= i - 0`.

### Method

1. Check the function as today. No error: done. Verified code pays nothing.
2. Otherwise, if it has a loop, check it again from the original tree, with all
   candidates at all its loops.
3. At each loop, prove each candidate on entry. Assume the remaining ones
   together with the written invariants, check the body, and prove them again
   at its end and at each `continue`.
4. Drop what failed and repeat from step 2 until nothing is dropped.
5. Report the errors of the last round.

Candidates only disappear, so this ends. This is the Houdini algorithm, known
from ESC/Java.

### Nested loops: the `path_clean` question

`path_clean` (`std/path.tgn:30`) has the outer invariant `keep <= w`, and its
inner loop states it again. I checked why:

- A loop forgets only the variables its body assigns. A fact about other
  variables stays: `keep <= 10` survives an inner loop that does not touch
  `keep`. **This framing exists already.**
- `keep <= w` is lost because the inner loop changes `w`. It is not a fact
  about untouched names, and keeping it without a proof would be unsound.

Groups A and B recover it: `w0 <= w` is proved, `keep <= w0` was kept, so
`keep <= w`. The prototype finds all three bounds of the inner loop this way.
Its fourth clause, `w > 0 ==> (out[0] == 47) == rooted`, depends on array
contents. Group E finds it, because the outer loop states it.

So no framing rule is needed. The outer loop still needs four of its eight
clauses, such as `w <= i`.

## Survey

All 137 files in `std/`, `examples/` and `apps/` with an invariant: 438 loops
whose invariants take part in a proof, with 1019 clauses (parts between `&&`).
I removed each clause in turn and left it out if the file still verified. 45
more clauses are not counted, because the checker does not use them at all.
Column A-C has A only for variables that change by constants.

| Clauses that can go | of | today | A-C | A-E | A-F |
|---|---|---|---|---|---|
| `std/` | 306 | 53 | 125 | 162 | 181 |
| `examples/` | 681 | 246 | 343 | 404 | 435 |
| `apps/` | 32 | 11 | 21 | 25 | 25 |
| **all** | **1019** | **310** | **489** | **591** | **641** |
| simple comparisons | 639 | 231 | 403 | 490 | 540 |
| `forall` and contents | 234 | 17 | 17 | 30 | 30 |
| record fields | 70 | 15 | 21 | 21 | 21 |
| others (mostly `==>`) | 76 | 47 | 48 | 50 | 50 |
| loops that need none | 438 | 89 | 151 | 188 | 202 |

- 310 clauses are unnecessary already. Many of them are in examples whose
  arithmetic is not checked.
- Of the 709 that are needed today, A to E remove **281, or 40%**. Of the 408
  needed comparisons they remove **259, or 63%**.
- What remains among the comparisons: sums (`s <= 1000 * i`), lengths of arrays
  that grow (`len(t) == j`), relations that are the point of the loop
  (`2 * s == i * (i - 1)`).
- Group E contributes 19 of the 591, 12 of them about contents.

### `overflow off`

I expected inference to make many of these files verify. It does not:

| | `examples/` | `docs/`, README, skill |
|---|---|---|
| Files or blocks with the line | 24 | 98 |
| Loops in them | 95 | 106 |
| Loops with an overflow error, checks on | 48 | 56 |
| **of these, fixed by inference** | **2** | **0** |
| Files that verify without the line already | 2 | 4 |

These programs add up unbounded inputs (`s = s + a[i]`), multiply, or recurse
(`1 + length(t)`). Those can really overflow, so no sound inference fixes them.
They need a bound on the input, a `checked fn` or a `wrap_` function. Section
1.1 of LLM_PLAN.md says that inference makes many of these easy. That is wrong.

`examples/perm.tgn` and `examples/generic_specs.tgn` verify without the line
today; it can be deleted now.

### Cost

Measured on a busy machine with ten or more checks at once, so compare the
times only with each other.

- Verified files: no extra queries.
- The 137 files with every unnecessary clause deleted, proof cache empty:
  15,931 queries instead of 10,723. Inference ran for 212 functions, with 449
  rounds (about two each) and 1216 candidates, of which 679 held.
- That took 202 s of checking instead of 91 s, summed over all files. Three
  files (`std/grid3.tgn`, `std/grid3f.tgn`, `examples/records_mut.tgn`) make
  up half of the difference. A file that depends on inference is thus checked
  more slowly the first time, about twice on average.
- With the solver's normal time limit for candidates the same run took 366 s and
  found the same 591 clauses. So candidates get the short limit.
- Functions that really are wrong: the 316 files in `tests/fail/` with loops
  took 154 s instead of 119 s. **Every one still fails with its expected
  message.**

## Exact rules

- Inference runs when a function has an error that is not a warning, or in a
  `checked fn` when a runtime check would be inserted. Only functions, lemmas
  and tests that contain a loop are affected.
- The unit is the whole declaration, closures included. An error after one loop
  may need a fact from another.
- A `parallel for` has no invariant and gets no candidates. A loop inside its
  body does.
- `float`, `u64` and `i128` variables get no candidates in the first version.
  Nor do ghost variables and fields.
- Generics: each instance infers for itself, and so does the general check of a
  bounded generic.
- Limits per function: 64 candidates, 8 rounds. No function of the
  survey needed more than 18 and 5. When a limit is reached, the errors of the
  plain check are reported, with a note that says so.
- Order is fixed: loops as in the source, candidates as in the table. The result
  does not depend on `-j`.
- A candidate that the solver cannot decide in time is dropped. A slow machine
  can therefore lose one, as it can lose any proof today.
  `tygin check -stability` includes the inferred ones.

## Why it is sound

An inferred invariant is proved exactly like a written one: on entry, and after
an arbitrary iteration that assumes only the invariant and the condition. In the
last round everything assumed was also proved. If the written invariants fail,
the function has an error anyway. A wrong `K` only costs time: its proof fails.

## What you see

- **Editor:** hover on `for` or `while` lists them, marked as inferred:
  `inferred: 0 <= c, c <= i`. The value before the loop prints as
  `c at loop entry` when it is not a constant or an unchanged variable.
- **Errors:** if inference ran and failed, the message has a note, so that nobody
  adds those lines again:

  ```
  error: this '+' may overflow int64
    = the checker found these invariants itself: 0 <= i, i <= n
  ```
- **`tygin check -v`** prints them per loop. There is no command that writes them
  into the source, because that would bring the noise back.

## Other features

- **Borrowing, `consumed`, tasks, channels:** no influence; candidates are
  about integers, and each round starts with a fresh state.
- **Checked functions:** in `examples/parallel_reduce.tgn`, 5 of 7 runtime checks
  disappear. In the other five files that use `checked`, none do.
- **Formatter:** nothing to do.
- **C generation:** it must see the tree of the last round, because
  the checker leaves marks in it (runtime checks, chosen impls).

## Rejected

- **Trying candidates always.** Every verified loop would pay, and an error would
  depend on facts nobody asked for.
- **Abstract interpretation (intervals, octagons).** It needs its own model of
  every operation, next to the solver's. Group F is the cheap version of
  octagons, and gained little.
- **Templates with unknown coefficients, or learning from counterexamples.** They
  find more, but time and result become hard to predict.
- **Array contents (`forall`).** These clauses are what the loop means; only
  group E touches them.
- **An axiom that no loop runs 2^63 times.** It would allow `n = n + 1` in a
  server loop, about 7 of the 48 loops above. But the C compiler may replace a
  loop by its result, so it is false for simple loops. `checked` or `wrap_u64`
  says what is meant.

## Implementation steps

1. `internal/check/check.go`: split `checkDecl` into one pass and the driver. The
   driver clones the body before the first pass (`syntax.CloneExpr`) and repeats
   with the candidate set.
2. New `internal/check/loopinfer.go`: the candidates (`candidates(loop)`) and the
   change per iteration (`stepOf(name, body)`).
3. `internal/check/loop.go`, `loopStmt`: take the entry values before `havoc`;
   prove and assume the candidates next to the invariants. `jump` proves them for
   a `continue`.
4. `internal/check/gradual.go`: count the runtime checks of a pass, so that the
   driver knows when to run.
5. `internal/static`: use `Solver.Try` for candidates, which has a short limit and
   asks for no counterexample.
6. `internal/check/info.go` and `internal/lsp`: the inferred list per loop. Notes
   on errors.
7. Delete unnecessary clauses in `std/` and `apps/`. `make bench-check` before and
   after.
8. Docs: `docs/language/loops.md`, the loop section of DESIGN.md, the skill. They
   should say first what you need not write.

The prototype (steps 1 to 5) was about 500 lines.

## Tests

- `examples/loop_inference.tgn`: counting, two counters, `rev`, `step 2`, a
  search from the end, a nested loop.
- `tests/fail/`: a sum of unbounded inputs, a counter in an endless loop, an index
  off by one. Each checks the note with the inferred invariants.
- Go tests: the candidates and `K` for small bodies (branches, `match`,
  `continue`, nested loops).
- A test that a verified file sends the same number of queries as before.
- The same result with `-j 1` and `-j 8`, and with an empty and a full cache.
