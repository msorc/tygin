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
2. **Standard library.** kqueue on
   macOS, TLS on sockets; time zones: abbreviations, wall-clock to
   instant conversion and Julian-day footer rules (`std/tz` has offsets
   and dates).
3. **Data structures in the type system.** Contracts that name the
   arrays in a payload (payload contents are tracked inside a function
   and through records and generics, but no `ensures` can state them);
   contents of the rows of an array
   of arrays (only their lengths are tracked) and rows of linear values
   (`arr(arr(text))`).
4. **Language polish.** Closures that change the linear values they
   captured (an `own fn` keeps state only in scalar `var` copies);
   function types with contracts as type arguments; overflow checking
   as an error by default: phase 1 is done (warnings by default,
   `--no-check-overflow`, `overflow off|warn|check` per file); phase 2 is done: `std/`,
   `examples/`, `apps/`, `tests/stdin` and `tests/test` are `overflow
   check` (real bounds) or `overflow off` (26 files in `examples/`
   where unbounded sums/factorials/received values are the point), and
   the docs blocks that warned (149 of 254) start with `overflow off`;
   what remains is bounding more of those examples, a release with warnings,
   then `check` as the default (`docs/language/overflow.md`); `u64` (unsigned 64-bit
   arithmetic of its own, not a range);
   identities of `x & y` between two unknowns
   (only facts today: bounds and signs).
6. **Tooling.** Versioned packages (manifest, lock file); proofs stable across solver versions,
   with proof hints; Windows and
   cross-compilation.
7. **Diagnostics.** An error in a parameter or result type (a float
   as a length, say) still stops body checking: callers need the
   signature (clause errors no longer do; see `docs/diagnostics.md`).
