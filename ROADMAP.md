# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in the "Known gaps" of [CLAUDE.md](CLAUDE.md).

## Next (agreed order)

The first two items decide whether Tygin stays a verified niche language
or becomes a general-purpose language that also verifies.

1. **The rest of the collections.** Specs for the
   contents of generic collections (membership, sortedness, a proved
   `Hash`/`Eq` agreement), generic impls (`impl[T: Hash] Hash for
   option[T]`), default methods and supertraits, trait objects
   (dynamic dispatch, e.g. a mixed array of shapes), growable collections
   of records and texts (`vec[order]`).
2. **Standard library.** Facts about float values, UTF-8 texts, kqueue on
   macOS, UDP, TLS and read timeouts on sockets, file metadata, a time
   type (dates, formatting).
3. **Data structures in the type system.** Contents tracked through enum
   payloads and generic record fields; records directly as array
   elements (with a constructor that does not copy); channels in
   `var`s; tuples as parameters and nested tuples; arrays as type
   arguments.
4. **Language polish.** Closures that capture linear values (linear
   themselves: called once, or borrowed), function values and more than
   four words; arrays and messages of function values; `for x in l`
   over lists; method-call syntax; error conversion between error types
   for `?`, `?` in loops inside closures; overflow checking
   on by default: measured, 55 of the 70 repository programs fail
   `--check-overflow` (260+ operations), so the plan in
   `docs/language/overflow.md` comes first (`--no-check-overflow`, a
   per-file opt-out, warnings for a release); `u64`; bitwise operators
   on fixed-width ints; conversions between `arr(u8)`, `arr(int)` and
   `text`; `to_u8`/`wrap_u8` in static expressions; a plain `var` of a
   `u8` expression keeping its range (today it is an int).
   **List iteration** (`for x in l`): rewrite to the existing borrowing-cursor loop (`var p = l;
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
   (needs tracked enum contents).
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
