# Imports, visibility, packages

## Imports

```
import "lib/ints"            // the pub declarations of lib/ints.tgn, unqualified
import "lib/stock" as stock  // qualified: stock.item, stock.take(it, 3), stock.Low
pub import "lib/shapes"      // also passes lib/shapes' pub names on to importers
```

Paths are relative to the importing file, except `std/...`, the
standard library built into `tygin`. Imports come first. A top-level
declaration is private to its file unless written `pub` (`pub fn`,
`pub type`, `pub enum`, `pub trait`, `pub const`, `pub spec fn`; in
`impl T { pub fn f(..) }` per function; variants and trait methods
follow their enum or trait; trait impls, `main` and `test fn` take no
`pub`). A file sees its own names and the `pub` names of the files it
imports directly: imports are NOT transitive, so import every std
module whose names you write (`std/hash` for `Hash`, `std/vec` for
`vec_*`, even when another import uses them). A pub fn's signature may
name only pub types. Record fields are private to their record's file
and `impl` blocks unless written `pub` (`pub id: int`): other files read
and write only those, in contracts too. Private names of different files never clash; two
imports that both export a name make its use ambiguous (import one
`as`). `std/` has the collections (`vec`, `map`, `set`,
`deque`, `hashmap` with the trait `Hash` in `hash`; map and hash map
keys and set elements may be texts and records), `order` (generic
`max`, `min`, `sort`) and `mset` (multisets for permutation proofs).

A path starting with a host name is a file of a versioned package
(`import "github.com/you/geom/shapes" as geom`): it needs a `tygin.pkg`
manifest in the project (`tygin init`), `tygin pkg get PATH[@vX.Y.Z]`
to fetch the git tag into the module cache and pin it in `tygin.lock`,
or a `replace PATH => ../dir` line for a local directory. Loading never
fetches: a missing package is an error telling to run `tygin pkg get`.
Diagnostics name package files `github.com/you/geom@v1.2.0/shapes.tgn`.

- "which this file does not import" names the import to add. `pub import "x"`
  re-exports `x`. In a library file mark the API `pub` and leave helpers
  private.
- `tygin init [DIR]` writes `tygin.pkg`, a `main.tgn` with a test, a
  `.gitignore` and this skill, and leaves files that exist alone (`-service`: a REST service over SQLite to start from; `-skill`:
  update only the skill to the one in this compiler).
- "not in the module cache" or "has no lock file": run `tygin pkg get`; "do not
  match tygin.lock": the cached copy changed. `tygin pkg tidy` drops unused
  requires, `tygin pkg verify` checks hashes offline.
