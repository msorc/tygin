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
| Generics | functions, enums and records by monomorphization; records and texts as type arguments (`option[text]`, `result[order, E]`, linear instances); constructor indices from the expected type; indices through `T` by inferred pass-through postconditions; bounds `T: Eq`/`Ord`/`Copy`/`Show` checked at the call and once in the declaration; bounds on generic enums and records; generic `max`/`min`/`sort` in `std/order.tgn` | `docs/language/generics.md`, `examples/bounds.tgn`, `examples/type_args.tgn` |
| Traits | user-defined bounds (`trait Hash { fn hash(x: &Self) -> int }`, `impl Hash for point`), contracts that every impl is proved to refine, static dispatch by monomorphization, one impl per trait and type, impls for built-in types, records, enums and generic instances, qualified imports | `examples/traits.tgn`, `docs/language/traits.md` |
| Function values | `fn(int, int) -> bool` types, top-level functions passed, returned and stored in records and enums, calls through values and fields (`b.on_click(x)`); contracts in function types (`requires`/`ensures`) with each named function proved to fit; closures `\|x\| x + k` that capture small copyable locals by value (inline environment, no allocation), keep the captured facts in their body and prove the expected type's contract from it; conservative writes and termination for unknown callees; one generic instance per type, not per function | `examples/fnvalues.tgn`, `examples/closures.tgn`, `docs/language/functions.md` |
| Loops | `var` (scalars, arrays, lists and records), `while` with `invariant`/`decreases`, `break`/`continue`, counted `for i in lo..hi`, reverse and stepped ranges (`rev`, `step k`), `for x in a` / `for i, x in a` over arrays and texts | `docs/language/loops.md`, `examples/for_in.tgn` |
| Collections | verified library code in `std/`: growable `vec[T]` (doubling, proved length, contents specs for `vec[int]`), ordered `map[K, V]` (sorted arrays, binary search) and `set[T]`, ring-buffer `deque[T]`, `hashmap[K: Hash + Eq, V]` (open addressing), lookups returning the built-in `option[T]`; held in `var`s, sizes as indices (`v.n`) | `examples/collections.tgn`, `docs/language/collections.md` |
| Concurrency | M:N work-stealing green threads, linear channels, fair `select` with timeouts and `closed` arms, an epoll/poll(2) poller, arrays/records/lists as messages, counted channels whose `recv` never meets "no senders left" | `examples/counted.tgn`, `examples/messages.tgn` |
| Texts and files | owned `text(n)`, `read_line`, linear files, fallible built-ins returning enums, command-line arguments (`arg_count`, `arg`) and `get_env`, buffered file writes (`flush`, flushed by `close_file`), directories (`list_dir` as a linear list `entries(n)`, `make_dir`, `remove_dir`) | `docs/language/text-and-files.md`, `examples/args.tgn`, `examples/buffered.tgn` |
| Networking | TCP sockets as linear `conn`/`listener` handles, `listen_tcp`/`accept`/`connect_tcp` results as enums, `read_text` with a proved length bound, `read_line_from`/`write_text` on connections, a task per connection with every wait parked on the poller (blocking calls without tasks) | `examples/echo.tgn`, `docs/language/network.md` |
| Structural equality and printing | `==`/`!=` and `print`/`println`/`f"{x}"`/`expect_eq` on records and enums with payloads (deep, borrowed, iterative on the last field of a recursive enum), `Eq`/`Show` satisfied by types whose fields have them | `examples/structural.tgn`, `docs/language/enums.md` |
| Formatting | `f"total {n}, mean {m:.2}"` interpolated owned texts (int, float, bool, str, borrowed text, simple enum holes; width, `<` and float precision specs); `print`/`println`/`write_text` free the temporary | `examples/format.tgn`, `docs/language/text-and-files.md` |
| Fixed-width integers | `u8`, `u16`, `u32`, `i8`, `i16`, `i32`: ints with a range, proved where a value is stored as one (arguments, results, fields, annotated `let`/`var`, array writes, messages) and known where it is received; no implicit wraparound (`to_u8` proves, `wrap_u8` wraps on purpose); compact arrays (`arr(u8, n)` is a `uint8_t` buffer) and record/payload fields; generics, channels and the FFI (`uint8_t`, `int32_t`, ...) | `examples/fixed_width.tgn`, `examples/ffi.tgn`, `docs/language/overflow.md` |
| Floats | `float` (C double), opaque to the solver; IEEE arithmetic, `to_float`/`to_int` (truncating, saturating), `sqrt`, `floor`, `ceil`, `fabs`, `pow`/`exp`/`log`/trigonometry/`round`/`pi`, `parse_float`/`float_to_text`, shortest round-trip printing | `examples/floats.tgn`, `docs/language/floats.md` |
| Time and randomness | `now_ms` (monotonic, `>= 0`), `wall_time_s`, `random_int(lo, hi)` (proved `lo < hi`, result in `[lo, hi)`), `random_float`, `seed_random`; thread-safe | `examples/stdlib.tgn`, `docs/language/floats.md` |
| Error handling | built-in generic `result[T, E]` and `option[T]` (added when used; a program's own `option` wins), the propagation operator `e?` (desugared to `match`, or an early return inside loops and statement branches; same error type required; no owned linear value may be alive at a `?`) | `examples/errors.tgn`, `docs/language/errors.md` |
| Standard library path | `import "std/vec"` finds the library embedded in the binary (`std/`), from any directory; `$TYGIN_STD` overrides it | `docs/tooling.md`, `examples/collections.tgn` |
| Specifications | `spec fn`, quantifiers, lemmas over array contents, `a[i := v]`, multisets of `int` and `bool` arrays, ghost lets (`ghost let s = a;` snapshots contents or names an int/bool mid-body, erased) | `examples/permutation.tgn`, `examples/ghosts.tgn`, `std/mset.tgn` |
| Checking | Z3 process pool with push/pop, parallel per-function checking, disk proof cache, error recovery, explained counterexamples, `--check-overflow` | `docs/diagnostics.md` |
| Foreign functions | `extern fn` bound to C symbols with `requires` proved and `ensures` trusted, linear `extern type` handles with a drop function, `link` for C libraries and glue files | `examples/ffi.tgn`, `docs/language/ffi.md` |
| Gradual verification | checked operations `try_get`/`try_set`/`try_div` returning `maybe[T]` or `bool`; `checked fn` (failed index, divisor and `match` proofs become runtime checks, exit status 4); `trusted fn` with `assume` as the explicit trust escape; loops without invariants where nothing needs proving | `examples/checked.tgn`, `docs/language/gradual.md` |
| JSON | `std/json.tgn`: linear `json(s)` value with size indices, a proved-terminating parser with byte-offset errors (escapes, `\uXXXX` to UTF-8, numbers by the JSON grammar, depth limit), compact and pretty printers, `json_clone`, accessors (`json_get`, `json_at`, `json_get_int`, ...) | `examples/json.tgn`, `docs/language/json.md` |
| Tooling | `import` / `import ... as m`, `tygin fmt`, `tygin lsp` (diagnostics, hover with inferred indices, definition, completion, references, rename, outline and workspace symbols, quick fixes), source-level debugging (`-g`), a Claude Code skill, `tygin test` (`test fn`, `expect`, `expect_eq`, one process per test) | `docs/tooling.md`, `examples/testing.tgn` |

## Next (agreed order)

With C FFI, floats, gradual verification, error handling and function
values done, the first two items decide whether Tygin stays a verified
niche language or becomes a general-purpose language that also verifies.

1. **The rest of the collections.** Bounds (built-in and traits), bounds
   on generic types and the collection library (`vec`, ordered
   `map`/`set`, `deque`, `hashmap`) are done; next are specs for the
   contents of generic collections (membership, sortedness, a proved
   `Hash`/`Eq` agreement), generic impls (`impl[T: Hash] Hash for
   option[T]`), default methods and supertraits, trait objects
   (dynamic dispatch, e.g. a mixed array of shapes), growable collections
   of records and texts (`vec[order]`; records and texts are type
   arguments of `option`, `result`, generic records and generic lists
   already).
2. **Standard library.** Facts about float values, UTF-8 texts, kqueue on
   macOS, UDP, TLS and read timeouts on sockets, file metadata, a time
   type (dates, formatting).
   (Done: `f"..."` interpolation with width and float precision,
   command-line arguments, environment, float math, `parse_float`,
   clocks and random numbers, TCP sockets, buffered file writes,
   directories.)
3. **Data structures in the type system.** Contents tracked through enum
   payloads and generic record fields; records directly as array
   elements (with a constructor that does not copy); channels in
   `var`s (records are done); tuples as parameters and nested tuples;
   arrays as type arguments (records and texts are done:
   `option[text]`, `result[order, E]`, `pair[order, int]`).
4. **Language polish.** Closures that capture linear values (linear
   themselves: called once, or borrowed), function values and more than
   four words; arrays and messages of function values; `for x in l`
   over lists (arrays, `rev` and `step` are done); method-call syntax;
   error conversion
   between error types for `?` (`?` inside loops is done), `?` in loops
   inside closures (fixed-width integers are done); overflow checking
   on by default: measured, 55 of the 70 repository programs fail
   `--check-overflow` (260+ operations), so the plan in
   `docs/language/overflow.md` comes first (`--no-check-overflow`, a
   per-file opt-out, warnings for a release); `u64`; bitwise operators
   on fixed-width ints; conversions between `arr(u8)`, `arr(int)` and
   `text`; `to_u8`/`wrap_u8` in static expressions; a plain `var` of a
   `u8` expression keeping its range (today it is an int).
   **List iteration** (`for x in l`; arrays, `rev` and `step` are
   done): rewrite to the existing borrowing-cursor loop (`var p = l;
   while p != Nil decreases p.n { match p { Cons(x, t) => { body; p = t; } } }`).
   Needs: recognising a list-shaped user enum (one nullary variant, one
   variant with exactly one self-typed field) and rejecting others
   clearly, or a trait-based iterator instead; borrowing an *owned*
   local for the whole loop (today a borrowing `var` starts only from a
   `&` parameter or a field reached through one); stepping the cursor
   at `continue`; a name for the remaining list in invariants (like
   `rest.n`); termination only when the enum has a length index,
   otherwise the loop is partial.
5. **Specifications.** Sequence slices in specs (`sorted(a[i..j])`,
   kept stable for the solver), `ghost var`s, multisets of enum arrays
   (needs tracked enum contents). (Done: ghost lets, `bool` multisets.)
6. **Tooling.** Versioned packages (manifest, lock file); benchmarks; proofs stable across solver versions,
   with clear timeout messages and proof hints; Windows and
   cross-compilation.
7. **Diagnostics and rough edges found while writing the tutorial.**
   Bugs first: a spec fn's quantifier variables capture outer names in
   printed goals (`sorted` over `i, j` with a loop counter `i`); a
   counterexample can print raw SMT (`(lambda ((x!1 Int)) ...)`); an
   `extern fn` whose C function returns `int` but is declared `-> bool`
   reads only the low byte (`isdigit` is always false: declare such
   results as C `int` and convert); `std/hashmap` fails
   `--check-overflow` (lines 96, 151); `TYGIN_STACK=0` overflow exits
   255 silently. Messages: a fixed-width extern param reports its range
   instead of the written `requires`; `-> u8` results should name the
   range; the `Ok`/`Err` hint should say `result[int, E]` and
   `Ok[E = ...]` the error type; a field bound by a borrowed `match` is
   called "a '&' parameter"; `free` of a borrowed value says "cannot
   move"; "pass the function itself" is wrong advice for a closure;
   note and goal mix `r` and `result`; some precondition failures
   (`vec_get`, constant-false) print no counterexample; a failed call
   also reports a leak of its result; a float in `requires` hides other
   errors; `tygin check` of a missing file shows a caret on an empty
   line. Hover: `index of x` and a named result shadowed by a `var`
   leak internal names. Small: `unit` cannot be a parameter name; fmt
   drops the comma after a `match` arm whose body is `if ... else`;
   `for i in 0..n` over a record index `n` (an array's is rewritten to
   `len(a)`).
