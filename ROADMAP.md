# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in the "Known gaps" of [CLAUDE.md](CLAUDE.md).

## Next (agreed order)

The first two items decide whether Tygin stays a verified niche language
or becomes a general-purpose language that also verifies.

1. **The rest of the collections.** Contents specs where they are
   still missing: the hash map's membership (an invariant over probe
   sequences), maps and sets with simple-enum keys (needs tracked enum
   contents, item 5), the value inside `map_get`'s `Some`, and `vec`'s
   contents through the generic functions rather than `vec_*_int`;
   generic impls (`impl[T: Hash] Hash for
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
   four words; arrays and messages of function values; method-call
   syntax; error conversion between error types
   for `?`, `?` in loops inside closures; overflow checking
   on by default: measured, 55 of the 70 repository programs fail
   `--check-overflow` (260+ operations), so the plan in
   `docs/language/overflow.md` comes first (`--no-check-overflow`, a
   per-file opt-out, warnings for a release); `u64`; bitwise operators
   on fixed-width ints; conversions between `arr(u8)`, `arr(int)` and
   `text`; `to_u8`/`wrap_u8` in static expressions; a plain `var` of a
   `u8` expression keeping its range (today it is an int).
5. **Specifications.** Sequence slices in specs (`sorted(a[i..j])`,
   kept stable for the solver), `ghost var`s, multisets of enum arrays
   (needs tracked enum contents).
6. **Tooling.** Versioned packages (manifest, lock file); benchmarks; proofs stable across solver versions,
   with clear timeout messages and proof hints; Windows and
   cross-compilation.
7. **Diagnostics and rough edges found while writing the tutorial.**
   Messages still open (not reproduced or deep): note and
   goal mixing `r` and `result`; a failed call also reporting a leak of
   its result; a float in `requires` hides other errors (a signature
   error stops body checking, since callers need the signature); hover
   of a named result shadowed by a `var`; `std/vec` fails
   `--check-overflow` (`2 * c`, line 79).
