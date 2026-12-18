# Plan: Tygin as a general language written mostly by LLMs

_Written at `a615524` on 2026-12-18. Merges CLAUDE_LLM_ANAL.md ("CLAUDE")
and ASTRA_ANAL.md ("ASTRA"), after checking their claims against the
compiler. Approved on 2026-12-18; ROADMAP.md lists what is still open._

## Summary

Both documents agree that the type system is ahead of everything around it,
and that the next work is tooling for agents, everyday libraries and a way to
measure the result. I would do it in this order:

1. **Close the cheap trust holes and add `tygin audit`.** A model must not be
   able to pass by weakening the check without anyone noticing.
2. **Build an eval suite and record a baseline** before any other change.
3. **Make the API findable:** import hints in errors, `tygin doc`.
4. **Add text, path and argument libraries.**
5. **Infer routine loop invariants**, the language change I expect to help most.
6. **Shrink the skill, add `tygin init` and `check -json`.**
7. **Service libraries**, then the larger language designs: JSON derivation
   and borrowed slices.

Steps 3-6 can be reordered by what the baseline shows.

## What I checked

Run with a compiler built at `a615524`.

| Probe | Result | Consequence |
|---|---|---|
| `requires x > 0 && x < 0`, `ensures r == 42`, body `7` | Verified, no warning | Contradictory contracts pass silently |
| `axiom bad(x: int) ensures x == x + 1`, then `a[i]` with any `i` | Verified | Expected of an axiom, but nothing reports that one was used |
| `f(x)` that only calls itself, with an impossible `ensures` | Verified | Without `decreases` a contract holds only if the call returns; not reported |
| `search` returning `-1` always, `ensures -1 <= r && r < n` | Verified | ASTRA's weak-contract example is real |
| A file that imports that `search` and states a stronger `ensures` | Rejected, with a counterexample | A hidden caller can grade a contract |
| Counting matches: `for i in 0..n { if .. { c = c + 1; } }` | Error: `+` may overflow | An ordinary loop needs `invariant 0 <= c && c <= i` |
| The note on that error | Its first suggestion is `overflow off` | The compiler advertises the escape hatch |
| `vec_push` without `import "std/vec"` | "unknown function", no hint | The compiler has the std embedded, but does not name the import |
| `{ abort("todo") }` as the body of an `int` function | Type error | There is no way to leave a body open |
| Recheck of `apps/mesh_stl.tgn` | 2.45 s cold, 0.15 s cached, 0.87 s after an edit to `torus` that re-proved 31 goals | The proof cache already gives most of incremental checking |
| Files with an `overflow off` line | 24 in `examples/`, 34 in `docs/`, 3 in the skill | The material a model copies from teaches it |

One correction: CLAUDE counts 618 `pub` declarations in `std/`; there are 670
lines starting with `pub`.

## How the two documents compare

| Topic | CLAUDE | ASTRA | Decision |
|---|---|---|---|
| First step | Eval suite | JSON diagnostics | **Evals**, with `audit` just before them, since evals need it for scoring. A model reads the current text errors well; JSON mainly serves tools |
| Verification audit | `tygin audit`, last of three commands | "Most important issue" for trust | **ASTRA's priority, CLAUDE's scope** |
| Weak contracts | Left to tests and review | Analysis, mutation testing | Contradictions now; weak results as an experiment later |
| API lookup | `tygin doc`, `-search` | `doc`, `search`, `symbols`, `explain`, `context`, MCP | One command, `tygin doc`; any agent with a shell can run it |
| Incremental checking | Already fast enough | Daemon, function-level checking | **No daemon**: see the timings above |
| Invariant inference | Not mentioned; "more proof power" ruled out | High priority | **Do it**, for loop bookkeeping only |
| Libraries | Text, path, args, then services | HTTP, JSON, databases first | Text first: URL, HTTP and CSV all need it |
| Diagnostic codes | Not mentioned | Stable identifiers | Not yet: the fix is in the note already. Expose the verdict instead |
| Spec-first workflow | Not mentioned | Holes, contract diff | A `todo` body; contract changes via `tygin doc` and `git diff` |
| Reference application | Not mentioned | REST service with SQLite | **Yes**, as the acceptance test for the service libraries |
| Windows | Below all of this | Phase 2 | Below, unless you need it yourself |

CLAUDE is more precise about scope and files. ASTRA is stronger on trust and
on working from a specification, but its roadmap is too wide to start from,
and parts of it (proof cache, parallel checking, package tooling) exist.

## Milestone 1: trust and measurement

### 1.1 Cheap trust fixes

- **Overflow note:** suggest a bound, a loop invariant or `checked fn`. Stop
  offering `overflow off` there; it stays in the reference.
- **Contradictory contracts:** one solver query per function asks whether its
  `requires` and parameter types can hold at all. If provably not, warn at the
  clause. Say nothing on `unknown` or a timeout. Do the same for a record
  whose invariant no value satisfies.
- **Examples:** remove `overflow off` from `examples/`, `docs/` and the skill
  wherever overflow is not the topic. This is work by hand: a survey found that
  invariant inference (3.1) would fix 2 of 48 such loops in `examples/` and none
  of 56 in the docs. Most are sums of unbounded inputs, products or recursion.

### 1.2 `tygin audit FILE...`

Lists, by source line, what the program relies on beyond proofs:

| Kind | Reported |
|---|---|
| `runtime` | Each runtime check left in a `checked` or `trusted` fn |
| `trusted` | `trusted fn`s and `assume`s |
| `axiom` | Axioms the program can reach |
| `extern` | Contracts of `extern fn`s |
| `overflow` | Files with `overflow off` or `warn`, and command-line overrides |
| `partial` | Functions with an `ensures` that are not proved to terminate |
| `dropped` | Contract clauses dropped in an instance of a generic |
| `todo` | Open bodies (4.1) |

- The program's own entries come first; those of the std are one summary line,
  so they do not hide the user's.
- `-deny KINDS` exits 1, for hooks and CI. `-json` for tools.
- `-baseline FILE` fails only on new entries. Key them by function and kind,
  not by line, so that unrelated edits do not trip it.
- Sources: the `RTCheck`, `RTOverflow`, `RTShift`, `RTConv` and `ReqChecks`
  marks on the AST, and `Dropped`/`ReqDropped` on signatures. The last two are
  booleans today and must record the clause.

No percentage of "verified functions": it rewards trivial functions and says
nothing about contract strength.

### 1.3 Eval suite: `evals/`

About 20 tasks: text processing, command-line tools, JSON, collections, files,
tasks and channels, TCP, repairing a broken program, proving checked code.

Each is graded by up to three hidden parts:

1. **Behaviour:** `test fn`s, or stdin/stdout cases.
2. **Contract:** a file that imports the solution and proves what a caller
   needs. This catches a weakened contract without comparing text; the probe
   above shows it works.
3. **Audit:** no `trusted`, `axiom` or `overflow off` unless the task allows
   them. Remaining runtime checks are recorded, not failed.

Rules:

- `evals/run.sh [TASK..]` runs `claude -p` in an empty directory with only the
  binary and the skill. The graders stay outside that directory.
- It costs tokens, so it is opt-in. `tests/run.sh` only checks that each
  reference solution passes its graders.
- Record the model ID, passes, number of checks, tokens, wall time and the
  first error of each failed check.
- Three runs per task. With 60 runs, a change of a few points is noise:
  compare task by task and act only on clear differences.
- Keep five tasks out of all tuning, so the skill is not fitted to the suite.
- Run the application tasks once in Go as a control. It separates "hard task"
  from "hard in Tygin". Rust and Python would add cost, not a decision.

**Done when** a baseline is committed with raw numbers and failures grouped by
cause: unknown API, syntax, ownership, overflow, invariant, other proof, wrong
behaviour.

## Milestone 2: find and use the library

### 2.1 Import hints and `tygin doc`

- **Unknown name:** if a std module exports it, add the note
  `'vec_push' is in std/vec: add import "std/vec"`. Otherwise suggest the
  closest visible or std name. This repairs the mistake where it is made, with
  no tool for the model to remember.
- **`tygin doc [MODULE|FILE] [NAME]`:** signatures, contracts and doc comments
  of `pub` declarations; `-search WORDS` over the whole std. Build it on
  `internal/load` and `format.Signature`, as the language server's outline is.
- Print in a stable order, so `git diff` of saved output shows contract
  changes. That replaces a separate `contract-diff` command.

### 2.2 `std/text`, `std/path`, `std/args`

As in CLAUDE, part B:

- `std/text`: find, contains, starts/ends with, trim, split, lines, words,
  join, replace, ASCII case, repeat, all prefixed `text_`.
- `std/path`: join, base, dir, ext, clean. `std/args`: flags, options,
  positionals, generated usage.
- Contracts state the lengths and index ranges a caller needs for `slice`.
- Rewrite the hand-written word splitting of `examples/capstone_kv.tgn` and
  tutorial 20 on top of them.

### 2.3 Smaller, portable skill

- Cut SKILL.md from 62 KB to about 20 KB: workflow, mental model, loop recipe,
  top pitfalls. Point to `tygin doc` for APIs.
- `tygin init [DIR]` writes `tygin.pkg`, a `main.tgn` with a test, and the
  embedded skill, so the skill always matches the compiler.
- Add the rule: state in `ensures` what callers need, write tests, and show
  the `tygin audit` output in the final report.
- Keep the cut only if the eval pass rate holds.

### 2.4 Output for tools

- `tygin check -json`: one object per diagnostic, with file, line, column,
  severity, message and notes. `goal`, `counterexample` and `verdict`
  (`refuted`, `timeout`, `unknown`) become fields of `diag.Error` instead of
  text inside notes. The verdicts exist already in `proveWhy`.
- `check` and `test` accept several files, and with no argument the whole
  package.

## Milestone 3: language improvements

Ordered by expected gain. Each needs a short design document for you to review
before implementation, except 3.2.

### 3.1 Inferred loop bookkeeping

Design, waiting for approval: [LOOP_INFERENCE_DESIGN.md](LOOP_INFERENCE_DESIGN.md).

Today a counter needs a hand-written invariant, and a `while` loop needs
`0 <= i && i <= n` as well. Infer these, only when a proof in or after the
loop fails:

1. Collect candidates from the syntax: for a variable changed only by adding
   constants, its bound from the start value and, in a `for`, from the number
   of iterations; for a `while i < n` counter, `i <= n`.
2. Prove each on entry and through the body, dropping failures until the rest
   hold together.
3. Recheck the failed goals with what survived.

Every candidate is proved, so this adds no trust. Code that verifies today
pays nothing. Conditions: deterministic results, a fixed limit on queries, and
`make bench-check` without a regression. The editor should show the inferred
invariants.

This does not cover a sum of unbounded inputs: that can really overflow, so
the error should stay. Quantified invariants are also out of scope.

### 3.2 Fewer restrictions on `?`

Allow it in branches whose value is used, then in loop conditions and the
right side of `&&` and `||`. Add a helper that puts context on an error.
[Limitations](docs/limitations.md#errors) has the current rules.

### 3.3 Derived JSON encode and decode

Design, waiting for approval: [JSON_DERIVE_DESIGN.md](JSON_DERIVE_DESIGN.md).

Generate `to_json` and `from_json` for a record or enum from its definition.
Questions for the design:

- spelling, field names, optional and unknown fields;
- errors that carry the path to the bad field;
- record invariants: a decoder must test them at run time and return an error,
  never assume them.

Make it one built-in derivation, as structural `==` and `print` are. General
compile-time reflection is a much larger language, with one known user.

### 3.4 Borrowed runtime slices

Design, waiting for approval: [BORROWED_SLICES_DESIGN.md](BORROWED_SLICES_DESIGN.md).

`slice` copies, so a parser pays for it or passes `(t, i, j)`. Start with the
smallest useful form: a view passed to a `&` parameter, which cannot be stored
or returned. Specifications already have `a[i..j]`; lending part of an array
to a call would use the same notation. Views in records, and so borrowing
iterators, would need lifetimes: decide that separately, if evals or the
reference application show the need.

## Milestone 4: applications

### 4.1 Specification first

- `todo("why")`: an expression of any type that stops the program when
  reached. The contract is checked and callers verify against it; `audit`
  lists it.
- A person writes signatures, contracts and `todo` bodies; the model fills
  them in; `tygin doc` and `git diff` show whether a contract moved.

### 4.2 Service libraries

URL, base64, SHA-256 and HMAC, logging and CSV, then an HTTP/1.1 client and
server over the existing TCP and TLS, then SQLite through the FFI. Use OpenSSL,
already linked for TLS, for the cryptography. Postgres and regex wait for a
concrete need.

### 4.3 Reference application

ASTRA's suggestion: a concurrent REST service with SQLite, JSON, logging and
tests, written mostly by a model. Start it when HTTP works, and log every place
where the model got stuck. That log orders the work after this plan.

### 4.4 Distribution

Tagged releases with prebuilt binaries for Linux and Apple Silicon and a
pinned z3, plus CI. Today there are no tags and no CI, and an install needs Go.

## Later, as experiments

- **Weak contracts:** replace a body by a trivial one (`0`, `-1`, an argument)
  and report a contract that still holds. Useful, but many correct contracts
  are deliberately loose, so make it an opt-in command and never an error.
- **Property tests:** run a function on generated inputs that satisfy its
  plain `requires`, with shrinking. This checks `extern`, `trusted` and
  `checked` code, where proofs do not.
- **Regression tests from counterexamples:** only for goals at function entry.
  Inside a loop the solver's state may be unreachable, so the "test" would be
  wrong.

## Not planned

- A compiler daemon, an MCP server, a REPL or a package registry.
- `tygin context --at`: the language server's hover has much of it. Reconsider
  if evals show models lost about ownership or facts in scope.
- General metaprogramming, implicit drops, garbage collection, shared mutable
  state.
- GUI bindings and WebAssembly, for this goal.

## Commits and verification

One squashed commit per numbered section, each meeting CLAUDE.md's definition
of done. In addition:

- 1.1: `tests/warn/` cases for contradictory contracts; no new warning in
  `std/`, `examples/` or `apps/`.
- 1.2: for `examples/prototype.tgn`, `audit` lists the same sites as the
  `tl_check_*` calls in its C.
- 2.1-2.3: in an empty directory without `TYGIN_STD`, `tygin init`,
  `tygin doc std/text` and `tygin test` work.
- 2.2: `tygin check -stability 5` on the new modules.
- 3.1: the counting loop above verifies without an invariant, and a loop that
  can overflow still fails.
- After each section of milestones 2 and 3: rerun the evals and record the raw
  numbers, including when nothing improved.

## Decisions

Approved with the recommended defaults: trust and evals come before the
libraries, and Windows comes after milestone 4.
