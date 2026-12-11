# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in the "Known gaps" of [CLAUDE.md](CLAUDE.md).

## Next (agreed order)

The first two items decide whether Tygin stays a verified niche language
or becomes a general-purpose language that also verifies.

1. **The rest of the collections.** Contents specs where they are
   still missing: the hash map's membership (an invariant over probe
   sequences), the value inside `map_get`'s `Some`, and `vec`'s
   contents through the generic functions rather than `vec_*_int`;
   maps, sets and
   deques of records and texts (`vec[order]` exists; a deque needs a
   ring buffer without fill values, a map values moved in and out by
   key); writing in place into an element of an array of records.
2. **Standard library.** Facts about float values, UTF-8 texts, kqueue on
   macOS, TLS on sockets; IANA time zones with daylight saving
   (`std/time` has fixed UTC offsets only).
3. **Data structures in the type system.** Contents tracked through enum
   payloads and through generic records whose type arguments are
   records or enums with payloads (a field `t: tagged[order]` whose
   `tagged` also holds an `arr(int)`); borrowed tuples and tuples in
   `var`s; arrays of arrays (`vec[arr(int)]`).
4. **Language polish.** Closures that change what they captured
   between calls (mutable captures; an `own fn` only reads its
   captures); `?` in loops inside closures; function types as generic
   type arguments (`vec[own fn(int) -> int]`, `option[fn() -> int]`);
   conversions between function kinds (a `fn` where an `own fn` is
   expected); overflow checking
   as an error by default: phase 1 is done (warnings by default,
   `--no-check-overflow`, `overflow off|warn|check` per file); what
   remains is bounds for the 55 of 70 repository programs (the standard library is done: every `std/*.tgn` is `overflow check`) that fail
   `--check-overflow` (260+ operations; or `overflow off` where
   unbounded math is the point), a release with warnings, then `check`
   as the default (`docs/language/overflow.md`); `u64` (unsigned 64-bit
   arithmetic of its own, not a range); conversions between `arr(u8)`,
   `arr(int)` and `text`; identities of `x & y` between two unknowns
   (only facts today: bounds and signs).
5. **Specifications.** Counterexamples for failing goals about an
   uninterpreted spec fn of a slice (`perm(a[i..j], ...)`, `mset` of a
   slice: Z3 builds no model of a function of a lambda, so they "give
   up" at once); slices that carry their length (`sorted(a[i..j])`
   without `j - i`); bounds of a slice proved where it is written
   (`0 <= i <= j <= n`; today the spec must state them).
6. **Tooling.** Versioned packages (manifest, lock file); benchmarks; proofs stable across solver versions,
   with proof hints; Windows and
   cross-compilation.
7. **Diagnostics and rough edges found while writing the tutorial.**
   Messages still open (not reproduced or deep): note and
   goal mixing `r` and `result`; a failed call also reporting a leak of
   its result; a float in `requires` hides other errors (a signature
   error stops body checking, since callers need the signature); hover
   of a named result shadowed by a `var`.
