# Packages

A **package** is a tree of `.tgn` files in a git repository, named by
the repository's path: `github.com/you/geom`. A **version** is a git
tag `vMAJOR.MINOR.PATCH` of that repository. A project says which
packages it needs in a manifest, `tygin.pkg`, and `tygin pkg get` fetches
them into a read-only module cache and records exactly what was fetched
in a lock file, `tygin.lock`. After that, `tygin check`, `run`, `test`,
`bench` and the language server find everything in the cache, with no
network, and check on every load that the cached files are the ones the
lock file names.

There is no central registry: a package path is where its repository
lives.

## A project

```sh
tygin init -name github.com/you/myapp myapp  # writes tygin.pkg, among others
cd myapp
tygin pkg get github.com/you/geom       # the latest vX.Y.Z tag
tygin pkg get github.com/you/geom@v1.2.0  # or an exact version
```

`tygin.pkg` is a few lines:

```
// comments start with // or #
package github.com/you/myapp
version 0.3.0

require github.com/you/geom v1.2.0
require github.com/other/text v0.4.1

replace github.com/other/text => ../text
```

| Line | Means |
|---|---|
| `package NAME` | the project's own path (required; other projects require it by this name) |
| `version X.Y.Z` | the project's own version (informational; the git tag is what counts) |
| `require PATH VERSION` | this project needs `PATH` at `VERSION` or later |
| `replace PATH => DIR` | take `PATH`'s files from the directory `DIR` (relative to the manifest), not from the cache |

`tygin pkg get` edits the `require` lines in place and keeps the rest of
the file (comments too).

## Importing a package's files

An import path that starts with a host name (its first element contains
a dot) names a file of a package: the package path, then the file's path
inside the package, without `.tgn`:

```tygin
import "github.com/you/geom/shapes" as geom  // shapes.tgn at the package root
import "github.com/you/geom/util/clamp"      // util/clamp.tgn, unqualified
```

Everything about [imports](tooling.md#files-and-imports) works as for
local files: only `pub` declarations cross the import, with or without
`as`, not transitively, once per file. A
package's own files import each other with relative paths
(`import "util/clamp"` inside `shapes.tgn`), which must stay inside the
package. The project may import its own files by its own path too
(`import "github.com/you/myapp/lib/show"`).

The project's own files may import only packages that `tygin.pkg`
requires (or replaces); a package's files may import any package of the
build list (they are listed in their own manifest).

Diagnostics in a package's file name it by package, version and path:

```
error: precondition of 'clamp' may not hold
  --> github.com/you/geom@v1.2.0/util/clamp.tgn:4:3
```

A package's `overflow` header line applies to its own files, as for any
imported file ([overflow](language/overflow.md)): a library without
one (or with `overflow check`) reports its overflows as errors in every
program that uses it, and one that says `overflow off` stays quiet.

## Versions: minimal version selection

Each package may have a `tygin.pkg` of its own with `require` lines.
The versions a build uses, the **build list**, come from **minimal
version selection**: starting from the project's requirements, follow
the requirements of every version reached and take, for each package,
the *highest version anyone requires*. That is the oldest version that
satisfies every manifest. A new release of a package changes nothing
until some manifest asks for it (`tygin pkg get PATH` moves the project
to the latest release, `PATH@vX.Y.Z` to a given one), so builds are
repeatable without a solver and without surprises.

If `geom v1.2.0` requires `text v0.4.0` and `chart v2.0.0` requires
`text v0.5.1`, the build uses `text v0.5.1`, even if `v0.9.0` exists.

Only the project's `replace` lines apply; those of dependencies are
ignored. A replaced package's requirements are read from the
`tygin.pkg` in its directory.

## The lock file

`tygin.lock` lists the whole build list, one package per line:

```
github.com/you/geom v1.2.0 3f9c2a5d0e... sha256:8b1d...
```

- the exact version,
- the git commit the tag pointed to when it was fetched,
- a sha256 over the package's files (every file, by sorted path, with
  the sha256 of its content; `.git` excluded).

Commit `tygin.lock` with the project. Every load checks the hash of each
package it imports against the lock file; a changed file in the cache is
an error. `tygin pkg get` checks a version it fetches again (after the
cache was cleared, on another machine) against the lock file too, so a
tag that was moved to other content is an error rather than a silent
change. Replaced packages are not locked: they are your own directories.

## Commands

| Command | Does |
|---|---|
| `tygin init [-name NAME] [DIR]` | write `tygin.pkg` for the package `NAME` (default: the directory's name) and a first program ([Tooling](tooling.md#starting-a-project)) |
| `tygin pkg get` | fetch everything the build list needs into the cache and write `tygin.lock` |
| `tygin pkg get PATH[@VERSION]...` | require `PATH` at `VERSION` (default, or `@latest`: the highest `vX.Y.Z` tag), then as above |
| `tygin pkg tidy` | drop the `require` lines that no `.tgn` file of the project imports (the manifest's directory tree, without hidden directories and nested projects), recompute the build list and rewrite `tygin.lock`; if an import has no require that provides it, reports it and changes nothing |
| `tygin pkg verify` | without the network: check that `tygin.lock` is the build list of the cached manifests, and that every locked package is in the cache with its locked hash and commit |

The `pkg` commands find `tygin.pkg` in the current directory or the
nearest one above it. `check`, `run`, `build`, `emit-c`, `test`, `bench`
and `lsp` find it by walking up from the file they load; `fmt` needs no
manifest.

Fetching runs `git ls-remote --tags` (to find the latest version) and
`git clone --depth 1 --branch vX.Y.Z`. Nothing else in Tygin uses the
network or git.

| Variable | Means |
|---|---|
| `TYGIN_PKG` | the module cache (default `~/.cache/tygin/pkg`) |
| `TYGIN_PKG_GIT` | fetch `PATH` from `$TYGIN_PKG_GIT/PATH` instead of `https://PATH` (a mirror, or a directory of local repositories) |

## The module cache

A version lives in `$TYGIN_PKG/PATH@VERSION/` (for example
`~/.cache/tygin/pkg/github.com/you/geom@v1.2.0/`), with the commit and
hash in `PATH@VERSION.info` beside it (and `PATH@VERSION.lock`, which
serializes two fetches of the same version). Its files are read-only. The
language server's go-to-definition opens them there, diagnostics link to
them, and rename refuses names declared in a package. Debug builds
(`-g`) point their `#line` directives at the cached files.

To fetch a version again, delete its directory and `.info` file and run
`tygin pkg get`.

`tygin pkg get` and `tidy` write `tygin.pkg` and `tygin.lock` together:
if either changed since the command read them, it stops with "changed
during package update; retry the command", and if the lock file cannot
be written the manifest is restored. Loading a project takes a shared
lock on its directory so it never sees one file updated without the
other (on Unix; without `flock` support it reads unlocked).

## Errors you may meet

| Message | Fix |
|---|---|
| `no package provides "...": there is no tygin.pkg` | create a manifest (`tygin init`) and `tygin pkg get` the package |
| `no package required by tygin.pkg provides "..."` | `tygin pkg get PATH`, or add a `replace` line |
| `tygin.pkg has no lock file` / `tygin.lock has no entry for ...` / `tygin.lock locks ... but tygin.pkg requires ...` | `tygin pkg get` |
| `the package ...@v1.2.0 is not in the module cache` | `tygin pkg get` (a new machine, or a cleared cache) |
| `the files of ...@v1.2.0 do not match tygin.lock` | the cached copy was changed: delete it and `tygin pkg get` |
| `... does not match tygin.lock ... the tag v1.2.0 was moved` | the repository's tag now names other content; check it before trusting it |
| `the import "..." leaves the package ...` | a package's relative imports stay inside it |
| `"..." names the package ..., not a file in it` | import a file: `"PATH/FILE"` |

## Limits

- Versions are `vMAJOR.MINOR.PATCH` tags only (no pre-releases, no
  branches or commits), and there is no notion of major-version
  incompatibility: `v2.0.0` is just a higher version of the same path.
- A package is a whole repository (its root holds the package's
  `tygin.pkg`); there are no packages in subdirectories of a repository.
- Private repositories work only as far as `git clone` does with your
  credentials (no prompts are shown: `GIT_TERMINAL_PROMPT=0`).
- The project's own files are found by walking its directory tree
  (`tygin pkg tidy`); a file outside it that imports packages is not
  seen.
