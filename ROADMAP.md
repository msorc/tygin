# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in the "Known gaps" of [CLAUDE.md](CLAUDE.md).

## Done

| Area | What | Showcase |
|---|---|---|
| Indexed types | int/bool indices as SMT terms, `requires`/`ensures`, lemmas and axioms, termination of recursive groups | `examples/` |
| Records | linear indexed records with invariants, `impl` as the abstraction boundary, linear fields, array contents tracked through records, writes through fields | `apps/portfolio.tgn`, `examples/records_mut.tgn` |
| Sum types | tag-indexed and indexed enums, `where` clauses, exhaustive `match` by proof | `apps/orders.tgn` |
| Recursive types | linear heap enums with indices through the recursion, mutually recursive types, loops over lists, a 1 GiB lazily committed main stack | `examples/lists.tgn`, `examples/list_loops.tgn` |
| Arrays | contents as SMT arrays, `old(a)`, `slice`, arrays of linear enums (`a[i]` borrows, `replace`) | `apps/order_book.tgn`, `examples/linear_arrays.tgn` |
| Generics | functions, enums and records by monomorphization; indices through `T` by inferred pass-through postconditions; bounds `T: Eq`/`Ord`/`Copy`/`Show` checked at the call and once in the declaration; generic `max`/`min`/`sort` in `apps/lib/order.tgn` | `docs/language/generics.md`, `examples/bounds.tgn` |
| Loops | `var` (scalars, arrays, lists and records), `while` with `invariant`/`decreases`, `break`/`continue`, counted `for i in lo..hi` | `docs/language/loops.md` |
| Collections | verified library code in `apps/lib/`: growable `vec[T]` (doubling, proved length, contents specs for `vec[int]`), ordered `map[K, V]` (sorted arrays, binary search) and `set[T]`, ring-buffer `deque[T]`, `option[T]`; held in `var`s, sizes as indices (`v.n`) | `examples/collections.tgn`, `docs/language/collections.md` |
| Concurrency | M:N work-stealing green threads, linear channels, fair `select` with timeouts and `closed` arms, an epoll/poll(2) poller, arrays/records/lists as messages, counted channels whose `recv` never meets "no senders left" | `examples/counted.tgn`, `examples/messages.tgn` |
| Texts and files | owned `text(n)`, `read_line`, linear files, fallible built-ins returning enums, command-line arguments (`arg_count`, `arg`) and `get_env` | `docs/language/text-and-files.md`, `examples/args.tgn` |
| Floats | `float` (C double), opaque to the solver; IEEE arithmetic, `to_float`/`to_int` (truncating, saturating), `sqrt`, `floor`, `ceil`, `fabs`, `pow`/`exp`/`log`/trigonometry/`round`/`pi`, `parse_float`/`float_to_text`, shortest round-trip printing | `examples/floats.tgn`, `docs/language/floats.md` |
| Time and randomness | `now_ms` (monotonic, `>= 0`), `wall_time_s`, `random_int(lo, hi)` (proved `lo < hi`, result in `[lo, hi)`), `random_float`, `seed_random`; thread-safe | `examples/stdlib.tgn`, `docs/language/floats.md` |
| Specifications | `spec fn`, quantifiers, lemmas over array contents, `a[i := v]`, multisets | `examples/permutation.tgn`, `apps/lib/mset.tgn` |
| Checking | Z3 process pool with push/pop, parallel per-function checking, disk proof cache, error recovery, explained counterexamples, `--check-overflow` | `docs/diagnostics.md` |
| Foreign functions | `extern fn` bound to C symbols with `requires` proved and `ensures` trusted, linear `extern type` handles with a drop function, `link` for C libraries and glue files | `examples/ffi.tgn`, `docs/language/ffi.md` |
| Tooling | `import` / `import ... as m`, `tygin fmt`, `tygin lsp` (diagnostics, hover with inferred indices, definition, completion), source-level debugging (`-g`), a Claude Code skill | `docs/tooling.md` |

## Next (agreed order)

With C FFI and floats done, the first three items decide whether Tygin stays a
verified niche language or becomes a general-purpose language that also
verifies.

1. **User-defined bounds and the rest of the collections.** Built-in
   bounds (`T: Eq`, `Ord`, `Copy`, `Show`) and the collection library
   (`vec`, ordered `map`/`set`, `deque`) are done; next are user-defined
   bounds (`trait Hash { ... }`, `impl Hash for point`, resolved by
   monomorphization), bounds on generic types, then a hash map, specs
   for the contents of generic collections (membership, sortedness),
   collections of records and linear values, and a standard-library
   import path (`import "std/vec"`).
2. **Function values.** Plain function pointers first (no captures:
   comparators, callbacks, `map`/`filter`), then closures. A closure that
   captures a linear value is linear itself (called once, or borrowed).
3. **Gradual verification.** A path for code that is not proved: checked
   operations (`get(a, i) -> option`, run-time bounds-checked indexing as
   an opt-in), an explicit trust escape per function, and loops without
   invariants where nothing needs proving. Verification becomes
   something added step by step, not a price of entry. This relaxes "no
   runtime checks" only where the program asks for it.
4. **Error handling.** A standard `result[T, E]` and a propagation
   operator (`?`), so a chain of fallible calls is not a nest of
   `match`es.
5. **Standard library.** Facts about float values, string formatting
   and interpolation, UTF-8 texts, directories, buffered file writes,
   sockets (and kqueue on macOS), JSON, a time type (dates, formatting).
   (Done: command-line arguments, environment, float math, `parse_float`,
   clocks and random numbers.)
6. **Data structures in the type system.** Contents tracked through enum
   payloads and generic record fields; records directly as array
   elements (with a constructor that does not copy); channels in
   `var`s (records are done); tuples as parameters and nested tuples; records
   and arrays as type arguments.
7. **Language polish.** `for x in a` over arrays and lists, reverse and
   stepped ranges; method-call syntax;
   `==`/`print` on records and enums with payloads; fixed-width integers
   (`u8`, `i32`) and overflow checking on by default.
8. **Specifications.** Ghost lets to name contents mid-body, multisets
   of `bool`/enum arrays, sequence slices in specs.
9. **Tooling.** Versioned packages (manifest, lock file); references,
   rename and quick-fixes in the LSP ("add this invariant"); a test
   runner (`test fn`) and benchmarks; proofs stable across solver versions,
   with clear timeout messages and proof hints; Windows and
   cross-compilation.
