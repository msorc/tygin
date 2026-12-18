# The Tygin tutorial

This tutorial teaches Tygin from the first `println` to a complete,
verified application. Each chapter builds on the previous ones, with
complete programs you can run, the real diagnostics you will meet, and
exercises with solutions.

The [language reference](../README.md) describes every feature in
full; the tutorial explains them in order, with the reasons behind them,
and links to the reference pages for the details.

## How to use this tutorial

**What you should know.** You should be comfortable programming in
some language (Go, Rust, C, Java, Python, ...). You do *not* need to
know anything about dependent types, theorem provers or formal
verification: the tutorial explains proofs intuitively, as "facts the
checker knows" and "goals it must show".

**What you need installed.** a C compiler (`gcc` or `clang`) and the `z3` solver (a release archive
ships it beside `tygin`; from source, put `z3` on your `PATH` with
`pip install z3-solver`, and build with Go 1.24.7 or newer). [Chapter 1](01-first-program.md) walks
through the setup. Build the compiler from the repository root with
`go build -o tygin ./cmd/tygin`.

**Running the examples.** Every complete program in the tutorial (a
code block with `fn main`) is checked by the repository's test suite,
so it verifies with the current compiler. Copy one into a file and run

```sh
tygin run example.tgn       # verify, compile and run
tygin check example.tgn     # verify only
```

The expected output follows each program in a `text` block. Programs
that read input say so; give it on standard input
(`echo 4 | tygin run example.tgn`). Code shown in `text` blocks, or
without `fn main`, is a fragment or a deliberately broken variant.

**Exercises.** Each chapter ends with 3 to 5 exercises. Try them with
`tygin check` before opening the solution: the checker's messages are
part of the lesson, and an exercise is done when it verifies. Solutions
are hidden in a "Solution" block under the exercises; those that are
complete programs are verified by the test suite too.

**When it goes wrong.** Every chapter has a section showing typical
mistakes with the exact diagnostics they produce, and how to read them.
[Diagnostics](../diagnostics.md) explains the general format.

## Part 1: the core language

| Chapter | What you learn |
|---|---|
| [1. Your first program](01-first-program.md) | Installing, hello world, `tygin check`/`run`/`fmt`, reading a diagnostic and a counterexample |
| [2. Values and functions](02-values-and-functions.md) | `int`, `nat`, `bool`, `str`, `let` and `var`, functions, `requires`/`ensures`, indexed types like `int(n)`, compound assignment (`+=`), tuples |
| [3. Proving things](03-proving-things.md) | How the checker reasons (path facts, `if`, `&&`), `assert`, counterexamples, lemmas and axioms, termination with `decreases` (also lexicographic), division and overflow obligations |
| [4. Arrays and loops](04-arrays-and-loops.md) | `arr(int, n)` and bounds proofs, `&` borrowing, `while` with `invariant`/`decreases`, `for i in lo..hi` (`rev`, `step`, `for x in a`, pointers to `for x in l` and `for x in it`), `break`/`continue`, array contents and `old(a)` |
| [5. Ownership](05-ownership.md) | Linear values: moves, `free`, leaks, borrows, refilling `var` arrays, a first look at `defer`, why there is no GC and no data races |
| [6. Enums and match](06-enums-and-match.md) | Enums, variants as type indices, indexed enums with `where`, `match` exhaustive by proof, structural `==` and `print` |
| [7. Records](07-records.md) | Records with indices and invariants, the `impl` boundary, fields that own arrays, writes through fields, structural `==` and `<`, plain fields tracked by value, records in `var`, an order state machine |

## Part 2: building programs

| Chapter | What you learn |
|---|---|
| [8. Lists and recursion](08-lists-and-recursion.md) | Recursive enums (lists, trees) as linear heap values, indices through recursion, borrowed and owned `match`, walking a list in a loop |
| [9. Generics and traits](09-generics-and-traits.md) | Generic functions and types by monomorphization, `option[T]`, bounds like `T: Ord`, user-defined traits and their contracts, static methods, associated types |
| [10. Errors](10-errors.md) | `result[T, E]` and `option[T]`, the `?` operator, linear values on early returns, `defer` and `errdefer` |
| [11. Text and I/O](11-text-and-io.md) | Owned texts `text(n)`, `f"..."`, reading lines, parsing, files as linear handles (append, update, permissions, locks), program arguments, sockets (TCP, Unix, TLS), child processes |
| [12. Collections and the standard library](12-collections-and-std.md) | `std/vec`, `map`, `set`, `deque`, `hashmap`: growable collections with proved sizes; sorting with `std/order`; iterators with `std/iter` |
| [13. Functions and closures](13-functions-and-closures.md) | Function values, closures and captures, contracts in function types |
| [14. Concurrency](14-concurrency.md) | `spawn` and join handles, channels, counted channels, `select` and timeouts, cancellation and signals, parallel loops and reductions, moving arrays and records between tasks without races |

## Part 3: verification in depth and real programs

| Chapter | What you learn |
|---|---|
| [15. Specifications](15-specifications.md) | `spec fn`, quantifiers, lemmas over array contents, ghost lets, multisets and permutations (proving a sort), `std/order`'s proved `sort` |
| [16. Numbers](16-numbers.md) | Fixed-width integers (`u8`, `i32`, ...), bits and `>>>`, overflow checking, floats (`inf()`, `nan()`), random numbers and time |
| [17. Gradual verification](17-gradual-verification.md) | Code that is not proved yet: `try_get`, `checked fn` (runtime checks of indices, overflow, conversions, ...), `trusted fn` and `assume`, and how to move to full proofs |
| [18. Calling C](18-ffi.md) | `extern fn` with trusted contracts, linear `extern type` handles, linking C libraries |
| [19. Testing and tooling](19-testing-and-tooling.md) | `test fn` and `tygin test`, imports and modules, the formatter, the language server, debugging |
| [20. Capstone](20-capstone.md) | A complete verified application that brings the parts together |
