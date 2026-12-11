# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in the "Known gaps" of [CLAUDE.md](CLAUDE.md).

## Next (agreed order)

The first two items decide whether Tygin stays a verified niche language
or becomes a general-purpose language that also verifies.

1. **The rest of the collections.** Contents specs where they are
   still missing: the hash map's exact size (an insert adds one entry
   exactly when the key is new: a count of full slots) and its bool
   keys/values, the value inside `map_get`'s (and `hashmap_get`'s)
   `Some`, and `vec`'s
   contents through the generic functions rather than `vec_*_int`;
   hash maps with record or text values, and keys that are texts in the
   generic `map`/`set`/`hashmap` (an order bound for linear types, so
   `textmap`/`textset` need not be separate); assigning a `&` record's
   own scalar fields (a borrowed record is a copy of its struct in C)
   and an indexed field of a local record (its type would change);
   calls that write an array inside an array element.
2. **Standard library.** Facts about float values, kqueue on
   macOS, TLS on sockets; time zones: abbreviations, wall-clock to
   instant conversion and Julian-day footer rules (`std/tz` has offsets
   and dates).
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
   `--no-check-overflow`, `overflow off|warn|check` per file); phase 2 is done for
   `std/`, `examples/` and `apps/` (49 files `overflow check`, 29
   `overflow off` where unbounded sums/factorials/received values are
   the point; `tests/stdin` and `tests/test` programs and the docs
   blocks are not yet clean); what remains is a release with warnings,
   then `check` as the default (`docs/language/overflow.md`); `u64` (unsigned 64-bit
   arithmetic of its own, not a range);
   identities of `x & y` between two unknowns
   (only facts today: bounds and signs).
5. **Specifications.** Counterexamples for failing goals about an
   uninterpreted spec fn of a slice (`perm(a[i..j], ...)`, `mset` of a
   slice: Z3 builds no model of a function of a lambda, so they "give
   up" at once); slices that carry their length (`sorted(a[i..j])`
   without `j - i`); bounds of a slice proved where it is written
   (`0 <= i <= j <= n`; today the spec must state them).
6. **Tooling.** Versioned packages (manifest, lock file); proofs stable across solver versions,
   with proof hints; Windows and
   cross-compilation.
7. **Diagnostics and rough edges found while writing the tutorial.**
   Messages still open (not reproduced or deep): note and
   goal mixing `r` and `result`; a failed call also reporting a leak of
   its result; a float in `requires` hides other errors (a signature
   error stops body checking, since callers need the signature); hover
   of a named result shadowed by a `var`.
