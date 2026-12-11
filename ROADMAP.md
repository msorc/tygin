# Tygin roadmap

How the language is built is in [DESIGN.md](DESIGN.md); what is missing
in detail today is in the "Known gaps" of [CLAUDE.md](CLAUDE.md).

## Next (agreed order)

The first two items decide whether Tygin stays a verified niche language
or becomes a general-purpose language that also verifies.

1. **The rest of the collections.** Contents specs where they are
   still missing: the hash map's bool keys/values (its `arr(int)` spec
   fns drop them, so sizes are exact only for int and simple-enum
   keys) and the value inside `Some` for record, text and array values;
   `Ord` without `Copy` in a generic's own check
   (today linearity at a text or record is checked per instance).
2. **Standard library.** kqueue on
   macOS, TLS on sockets.
4. **Language polish.** Overflow checking
   as an error by default: phase 1 is done (warnings by default,
   `--no-check-overflow`, `overflow off|warn|check` per file); phase 2 is done: `std/`,
   `examples/`, `apps/`, `tests/stdin` and `tests/test` are `overflow
   check` (real bounds) or `overflow off` (18 files in `examples/`
   where unbounded sums/factorials/received values are the point, each
   with a comment saying why), and 115 of the docs and skill programs
   (of 150 at the start of this round) still start with `overflow off`;
   what remains is bounding more of those, a release with warnings,
   then `check` as the default (`docs/language/overflow.md`).
6. **Tooling.** Versioned packages (manifest, lock file); proofs stable across solver versions,
   with proof hints; Windows and
   cross-compilation.
