# Tygin design notes

## Pipeline

```
source ─▶ syntax (lexer, parser, AST)
       ─▶ check  (signature elaboration ─▶ body checking ─▶ SMT obligations)
       ─▶ cgen   (erase indices/proofs ─▶ GNU C11)
       ─▶ cc -O2 ─▶ native binary
```

| Package | Role |
|---|---|
| `internal/syntax` | Tokens, AST and recursive-descent parser. The checker annotates nodes with runtime types (`RT`). |
| `internal/static` | Static term language (int/bool, + − × div mod, comparisons, ite) and the Z3 bridge over SMT-LIB 2, with result caching and model parsing. |
| `internal/check` | Elaborates signatures, then checks bodies. It tracks path facts, linear ownership and termination. |
| `internal/cgen` | Emits C. Lemma calls, `assert`, static parameters and proofs produce no code. |
| `internal/diag` | Rust/Elm-style diagnostics. |

## Core ideas

1. **Indices are SMT terms.** Every int and bool value has a static index
   (`x: int` becomes `int(x)`). Arithmetic on values builds index terms,
   and conditions become path facts. At a join, `if` produces `ite(c, a, b)`,
   and the facts learned inside each branch survive as implications
   `c ⇒ facts`. Z3 discharges nonlinear arithmetic obligations that
   would otherwise need explicit proof terms.
2. **Program variables appear in types directly.** `fn f(n: nat, a: &arr(int, n))`
   works with no separate `{n:nat}` binder and no singleton-type plumbing.
   Unbound names in parameter types become implicit universals, and unbound
   names in return types become existentials.
3. **Static lengths can be used at runtime.** If `n` is the length of a live
   array `a`, then using `n` in code compiles to `a.len`.
4. **Linearity is checked by flow, not with views.** Owned arrays are moved
   when used by value. `&arr` borrows them. Both branches of an `if` must
   consume the same resources, the right side of `&&`/`||` cannot consume
   anything, and an argument cannot be moved and borrowed in the same call.
5. **Proofs look like code.** Lemmas are ordinary functions restricted to
   ints and bools. They can only call earlier lemmas or themselves, which
   rules out circular proofs. A recursive lemma needs `decreases`.
6. **Termination.** At every recursive call the checker proves
   `measure ≥ 0 ∧ measure' < measure`. Functions without `decreases` are
   allowed but may be partial. Lemmas
   cannot be partial.

## Soundness notes and known gaps (milestone 1)

- **Integer overflow:** static arithmetic uses mathematical integers, while
  runtime uses `int64_t`. Planned: an optional
  `--check-overflow` mode that proves every operation stays in range.
- **Division:** C truncating division is modeled exactly
  (`TruncDiv`/`TruncMod`), and divisors are proven non-zero.
- **Array elements** are plain `int`/`bool` with no per-element indices,
  so you cannot yet prove facts like "sorted".
- **No mutation of locals.** Use recursion: tail calls become loops in C at -O2.
- GNU statement expressions are used in the C output, so gcc or clang is required.

## Records (milestone 2)

`type T(i, ...) requires Inv { field: type, ... }` declares a linear
record indexed by static terms. Field types may mention the indices
(`price: int(p)`), so building a record infers its indices from its
fields. The invariant is proved at every construction and assumed for
every record parameter and result. Only functions inside `impl T` may
construct or destructure a `T`. This abstraction boundary is what makes
an index like "state = PAID" trustworthy, while linearity stops a value
from being copied or silently dropped. Records compile to plain C
structs passed by value, and tuples to generated structs.

## Roadmap

1. **Generics by monomorphization** (`fn map[T](...)`), with inference.
2. **Sum types** (records are done; see above): `type list(T, n) = Nil where n == 0 | Cons(T, list(T, m)) where n == m + 1`,
   with pattern matching and exhaustiveness checking.
3. **`while` loops with invariants**: `var` locals renamed into SSA, havoc
   plus invariant at the loop head, and `decreases` for termination.
4. **Green threads**: an M:N scheduler in a small C runtime (one worker per
   core, work-stealing deques, `ucontext`/hand-written context switch,
   growable stacks). Tasks start with `spawn f(args)`. Channels are linear
   endpoints (`chan_send(c: &chan(T), v: T)`), and an array moved into a
   task is owned by that task, so linearity rules out data races
   statically. Blocking I/O goes through an epoll/kqueue poller.
5. **Faster checking**: a persistent Z3 process with push/pop instead of
   one process per query, incremental re-checking, and parallel
   per-function checking.
6. **Tooling**: LSP (hover shows the inferred index, failed obligations
   become squiggles with counterexamples), a formatter, and a package layout.
7. **Uninterpreted static functions plus quantified lemmas**, so you can
   state facts like `sorted(a, lo, hi)` about array contents.
