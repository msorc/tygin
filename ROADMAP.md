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
   hash maps with text or record keys and values (`map`/`set` take them;
   the hash map's slot arrays are filled, so it needs dense entries
   behind an index table); `Ord` without `Copy` in a generic's own check
   (today linearity at a text or record is checked per instance).
2. **Standard library.** kqueue on
   macOS, TLS on sockets; time zones: abbreviations, wall-clock to
   instant conversion and Julian-day footer rules (`std/tz` has offsets
   and dates).
3. **Data structures in the type system.** Contents of the rows of an
   array of arrays (only their lengths are tracked): a 2-D SMT array is
   cheap for Z3 (DESIGN.md has the measurements), but every write into
   a row must then become a write of the outer array with lengths kept
   (write sets, loop havoc, `&` post-states, calls lending a row, record
   slots, generic instances), and the same would give rows of texts
   their texts' lengths.
4. **Language polish.** Closures that change the linear values they
   captured (an `own fn` keeps state only in scalar `var` copies);
   function types with contracts as type arguments; overflow checking
   as an error by default: phase 1 is done (warnings by default,
   `--no-check-overflow`, `overflow off|warn|check` per file); phase 2 is done: `std/`,
   `examples/`, `apps/`, `tests/stdin` and `tests/test` are `overflow
   check` (real bounds) or `overflow off` (24 files in `examples/`
   where unbounded sums/factorials/received values are the point), and
   the docs blocks that warned (149 of 254) start with `overflow off`;
   what remains is bounding more of those examples, a release with warnings,
   then `check` as the default (`docs/language/overflow.md`); `u64`
   parsing and text conversion, `to_float` of a u64 and `u64(e)` indexed
   types;
   identities of `x & y` between two unknowns
   (only facts today: bounds and signs).
6. **Tooling.** Versioned packages (manifest, lock file); proofs stable across solver versions,
   with proof hints; Windows and
   cross-compilation.
