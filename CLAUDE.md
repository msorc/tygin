# Tygin — project guide for Claude Code

Tygin is a clean-room, MIT language:
integer-indexed dependent types checked by Z3, linear (use-exactly-once)
arrays and records, erased proofs, and compilation to GNU C. The owner is
Misha (Go backend developer). **Keep the code clean-room and MIT.**

## Build and test

```sh
go build -o tygin ./cmd/tygin
./tygin check FILE.tygin      # verify only
./tygin run FILE.tygin        # build with cc -O2 and run
./tygin emit-c FILE.tygin     # inspect generated C
tests/run.sh                 # examples/ and apps/ must run; tests/fail/ must fail with the expected text
go test ./...                # same checks from Go (skips if z3 is missing)
```

Needs Go 1.22+, gcc or clang, and `z3` on PATH (`pip install z3-solver`).
Env: `TYGIN_SMT` (solver binary), `CC`.

Every change must keep `tests/run.sh` at 0 failures. A new language feature
gets: a passing example (in examples/ or apps/) plus `tests/fail/*.tygin`
cases. Each fail case starts with `// expect: <substring of the diagnostic>`.

## Layout

| Path | What |
|---|---|
| `cmd/tygin` | CLI: check / emit-c / build / run |
| `internal/syntax` | lexer, AST, recursive-descent parser. `Node.RT` = runtime type filled by checker |
| `internal/static` | static terms (`Var`, `IntC`, `BoolC`, `App`), light simplifying constructors, `Subst`; `smt.go` shells out to `z3 -in -smt2` per query, with a cache and model parsing for counterexamples |
| `internal/check` | `sig.go` elaborates signatures and record types; `check.go` holds per-function state, `prove`, return matching and leak errors; `infer.go` handles expressions and statements, linearity, `if` joins, records and fields; `call.go` handles calls, built-ins, index unification and termination |
| `internal/cgen` | emits GNU C11 (statement expressions `({ ... })`); erases lemmas, asserts and indices |
| `internal/diag` | Rust-style diagnostics with source caret and notes |
| `examples/`, `apps/` | programs that must verify and run |
| `tests/fail/` | programs that must be rejected |

## How the checker works (key invariants)

- Every int/bool value has a static index term; `int` alone means a fresh
  variable. Arithmetic builds terms; comparisons give `bool(term)`.
- Path facts live in `fstate.hyps`. An `if` assumes the condition per branch,
  then joins: types become `ite(c, a, b)` and branch-learned facts become
  `c ⇒ facts`. `&&`/`||` assume the left side while checking the right side.
- Obligations go through `fs.prove(goal, pos, msg, notes...)`, which throws a
  `diag.Error` with a counterexample. Errors are panics (`throw`/`errf`)
  recovered per declaration.
- Signatures: unbound names in param types become implicit universals
  (`Sig.Statics`, `Sig.Names`). Unbound names in result types become
  existentials (`Sig.RetVars`). Params named `x: int` or `nat` get a static
  var named `x`, so `requires i < n` refers to values.
- Calls: callee statics are solved by unifying `Var` patterns against argument
  indices, or given explicitly with `f[n = e](...)`. Other index equalities
  and `requires` become obligations. `ensures` is assumed afterwards with
  fresh result vars.
- Termination: at a direct recursive call, prove `dec >= 0 && dec' < dec`.
  Lemmas must have `decreases` if recursive, and may only call earlier lemmas.
- Linearity: `fstate.consumed` maps binding to the position where it was
  consumed. Using a variable by value moves it. `&T` params borrow. Both `if`
  branches must consume the same pre-existing bindings. A value can't be both
  moved and borrowed in one call. Leaks are checked at block end and for
  owned params at function end (`leakErr`).
- Runtime use of a static array length `n` is rewritten to `len(a)`
  (`VarE.LenOf`).
- Division uses C truncation semantics in SMT (`TruncDiv`/`TruncMod`), with
  a divisor `!= 0` obligation.
- Records (`type T(i..) requires Inv { fields }`): linear, indexed. Field
  types may mention indices (`price: int(p)`), and construction infers
  indices from fields. The invariant is proved at construction and assumed for
  params and results. **Only functions in `impl T { }` (FnDecl.Owner) may
  construct `T { ... }` or destructure `let T { f, g: x } = v;`.** Field reads
  `v.f` borrow and are allowed anywhere.
- Tuples: results only (`-> (a: T, b: U)` or `-> (T, U)`), built with
  `(x, y)`, consumed with `let (x, y) = e;`. No nested tuples, no tuple
  params.

## Language cheatsheet

```tygin
fn get(a: &arr(int, n), i: int) -> int requires 0 <= i && i < n { a[i] }
fn fact(n: nat) -> (r: int) ensures r >= 1 decreases n { if n == 0 { 1 } else { n * fact(n - 1) } }
lemma l(a: nat, b: nat, c: nat) requires a <= b ensures a * c <= b * c decreases c { if c > 0 { l(a, b, c - 1) } }
axiom ax(a: int, b: int) requires a >= 0 && b >= 0 ensures a * b >= 0
type order(s, p) requires 0 <= s && s <= 2 && p >= 0 { id: int, state: int(s), price: int(p) }
impl order { fn new_order(id: int, price: nat) -> order(0, price) = order { id: id, state: 0, price: price } }
```

Built-ins: `arr_new(n, v)`, `free(a)`, `len(a)`, `print(x)`, `println(x?)`,
`read_int()`. Comments: `//` and `/* */`. Int literals allow `_`.

## Known gaps (milestone 2)

- No integer overflow checking: static ints are mathematical, runtime ints are int64.
- Array elements are plain int/bool (no per-element indices). Arrays can't hold records.
- Record fields are scalars only (int/nat/bool/str). No sum types, generics or loops.
- One z3 process per query; checking is sequential.
- Only the first error per declaration is reported.

## Roadmap (agreed order)

1. **Sum types and `match`**: `enum State { Created, Paid, Shipped }` and
   indexed variants, with exhaustiveness checks. Then rewrite
   `apps/orders.tygin` with named states instead of 0/1/2.
2. Generics by monomorphization (`fn map[T](...)`).
3. `while` loops with `invariant` and `decreases` (SSA locals).
4. Green threads: an M:N C runtime with work stealing, `spawn`, and linear
   channel endpoints (race freedom from linearity).
5. A persistent z3 process with push/pop, and parallel per-function checking.
6. LSP, formatter, packages; overflow-checking mode; uninterpreted static
   functions for properties like `sorted`.

## Style

- Go code is gofmt'd and dependency-free (stdlib only). Run `go vet ./...`.
- Diagnostics must be readable: say what failed in user terms, add a `Note`
  with the fix, and keep counterexamples in the user's variable names.
- Keep the generated C free of runtime checks: safety comes from proofs.
