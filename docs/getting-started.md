# Getting started

## Requirements

- A C compiler: `gcc` or `clang`. The output uses GNU statement expressions.
  Debian/Ubuntu: `apt install build-essential`; Fedora: `dnf install gcc`;
  macOS: `xcode-select --install`. On Windows [`zig`](https://ziglang.org/download/)
  (`winget install zig.zig`) or
  [llvm-mingw](https://github.com/mstorsjo/llvm-mingw/releases), on `PATH`.
- `z3`: a release archive ships it next to `tygin`. Otherwise `z3` on `PATH`
  (`pip install z3-solver` installs the binary) or `TYGIN_SMT=/path/to/z3`.
  `tygin` looks at `TYGIN_SMT`, then beside its own executable (symbolic
  links resolved), then `PATH`.
- Go 1.24.7 or newer (the version in `go.mod`), only to build from source.

## Installing from a release archive

A release has `tygin-VERSION-OS-ARCH.tar.gz` for `linux-amd64`,
`linux-arm64` and `darwin-arm64`, `tygin-VERSION-windows-amd64.zip`, and a
`SHA256SUMS` file. Each archive holds
`tygin`, the `z3` it was tested with, their licenses and a short README.
`scripts/install.sh` picks the archive for your machine from a directory or
a base URL, checks its checksum, unpacks it (no `sudo`, no changes to your
shell profile) and prints the `PATH` line to add:

```sh
scripts/install.sh -s https://example.org/releases -v v0.1.0 -p ~/.tygin
export PATH="$HOME/.tygin:$PATH"
tygin version
```

On Windows, unpack the zip and add its directory to `PATH`; `install.sh` does
the same in Git's bash. What programs there cannot do yet is in
[Programs for Windows](tooling.md#programs-for-windows).

The `z3` in the archive needs glibc 2.26 or newer on `linux-amd64` and 2.38 on
`linux-arm64` (Ubuntu 24.04, Debian 13). On an older system install another
one (`pip install z3-solver`) and set `TYGIN_SMT` to its path; `install.sh`
says when this is needed.

`make release` builds the archives into `dist/` (the same commit gives the
same bytes). `make publish-release VERSION=v0.1.0` publishes one:
it pushes `master`, waits for CI, tags the commit, waits for the archives that
GitHub builds and publishes the release. It can
be stopped and run again; with `DRAFT=1` it stops before publishing.

## Building from source

```sh
go build -o tygin ./cmd/tygin
```

## A new project

```sh
tygin init myapp
cd myapp
tygin test          # proves main.tgn and runs its test
tygin run main.tgn
```

`tygin init` writes the manifest `tygin.pkg`, a `main.tgn` with a test, a
`.gitignore` and, for coding agents, the skill that teaches the language as
this compiler has it. Files that exist are kept
([Starting a project](tooling.md#starting-a-project)).

## The `tygin` command

| Command | What it does |
|---|---|
| `tygin init [DIR]` | Start a project: `tygin.pkg`, `main.tgn` with a test, `.gitignore` and the skill for coding agents; `-service` starts with a [REST service over SQLite](service.md); `-skill` updates only the skill ([Starting a project](tooling.md#starting-a-project)) |
| `tygin check [FILE...]` | Type-check and prove the files, or without one every file of the [package](packages.md); prints how many proof obligations went to the solver ([Checking](tooling.md#checking)) |
| `tygin emit-c FILE.tgn` | Print the generated C |
| `tygin emit-derive FILE.tgn` | Print the impls that `derive` lines stand for ([JSON](language/json.md#records-and-enums)) |
| `tygin build FILE.tgn [-o OUT] [-target OS/ARCH]` | Compile to a native binary, for this machine or [another platform](tooling.md#building-for-another-platform) |
| `tygin run FILE.tgn [-- ARGS...]` | Build into a temporary directory and run; `ARGS` go to the program ([arguments](language/text-and-files.md#arguments-and-environment)) |
| `tygin fmt [-check] FILE...` | Format files in place; with `-check`, list the files that would change and exit 1 ([Tooling](tooling.md#formatter)) |
| `tygin test [FILE...] [-run PATTERN] [-v]` | Verify, then run each `test fn` of the files (or the package) in its own process; prints `ok`/`FAIL` per test and exits 1 if any failed ([Testing](tooling.md#testing)) |
| `tygin bench FILE.tgn [-run PATTERN] [-time 1s]` | Verify, then time each `bench fn` of the file in its own process; prints name, iterations and ns/op ([Benchmarks](tooling.md#benchmarks)) |
| `tygin audit FILE...` | Verify, then list what the program relies on beyond proofs: runtime checks, trusted code, axioms, C contracts ([Audit](tooling.md#audit)) |
| `tygin trace PROGRAM` | Name the functions and lines in the trace that a program printed when it stopped ([Traces](tooling.md#traces)) |
| `tygin mutate FILE...` | List small changes to the code that neither a contract nor a test notices ([What contracts leave open](tooling.md#what-contracts-leave-open)) |
| `tygin lsp` | Run the language server on stdin/stdout ([Tooling](tooling.md#language-server)) |
| `tygin pkg get\|tidy\|verify` | Versioned packages: fetching tagged versions into the module cache, the lock file `tygin.lock` ([Packages](packages.md)) |

`FILE.tgn` may `import` other files, plainly (`import "lib/ints"`) or
qualified (`import "lib/ints" as ints`, then `ints.max(a, b)`); they are
loaded and checked with it ([Tooling](tooling.md#files-and-imports)).
`tygin check` on a file
without `fn main` checks it as a library.

Flags (for `check`, `emit-c`, `build`, `run` and `test`; they may come before or
after the file, as in `tygin check --no-color f.tgn` or
`tygin build f.tgn -o f`):

| Flag | Meaning |
|---|---|
| `-j N` | Check N declarations in parallel (default: one per CPU) |
| `--warn-overflow` | Int arithmetic that may overflow int64 is a warning in every file, not an error (by default it is an error; [Overflow](language/overflow.md)) |
| `--no-check-overflow` | Do not check int arithmetic for overflow at all, in any file |
| `--check-overflow` | A possible overflow is an error in every file, even in one whose header says `overflow off` or `overflow warn` |
| `-o OUT` | Output binary for `build` |
| `--cflags "..."` | C compiler flags (default `-O2`, with gcc also `-fvect-cost-model=dynamic`, see [Speed](tooling.md#speed-of-the-generated-code); `-std=gnu11 -ffp-contract=off` always come first, so floats compute what the checker assumes: never add `-ffast-math`) |
| `--ldflags "..."` | extra linker arguments after the sources, e.g. `-L/opt/lib` (C files and libraries named by `link` lines are added automatically; see [Calling C](language/ffi.md)) |
| `-g` | Debug build: `#line` directives to the `.tgn` source and `-g -O0` ([Debugging](tooling.md#debugging)) |
| `--hardened` | Not for `check`: also test at run time the indices, views, divisors and `match`es that are proved ([Hardened builds](tooling.md#hardened-builds)) |
| `-json` | `check` and `test`: JSON lines on stdout, for tools ([Checking](tooling.md#json-output)) |
| `--no-color` | Plain diagnostics |
| `-run PATTERN` | `test` only: run the tests whose name matches this regular expression |
| `-v` | `test` only: show the output of passing tests too |
| `-timeout D` | `test` only: time limit of each test (default `1m`) |
| `-- ARGS...` | `run` only: everything after `--` goes to the program |

`tygin fmt` takes `-check`; `tygin lsp` takes `--check-overflow`,
`--warn-overflow` and `--no-check-overflow`. A possible int64 overflow is
an error by default; a file whose header says `overflow warn` (or a run
with `--warn-overflow`) gets warnings instead, which never fail `check`,
`run` or `test` (at most three are printed in full, then a count), and
`overflow off` turns the checks off for that file.

Environment:

| Variable | Meaning |
|---|---|
| `TYGIN_SMT` | Solver binary (default `z3`) |
| `CC` | C compiler (default `cc`; on Windows the first of llvm-mingw's clang and `zig` on `PATH`), with arguments if you like: `CC="zig cc"` |
| `TYGIN_CACHE` | Directory for the proof cache (default: your user cache dir, e.g. `~/.cache/tygin/smt`, `%LocalAppData%\tygin\smt`); `off` disables it |
| `TYGIN_WORKERS` | Worker threads for programs that `spawn` (default: one per CPU), besides `main`'s own; 1: one thread runs everything. Also the number of threads for [parallel loops](language/parallel.md#how-it-runs), the caller included |
| `TYGIN_STACK` | Stack size of a compiled program's `main`, read when it runs: bytes or `512M`, `4G` (default `1G`, reserved lazily; `0` or a malformed value: the default) |
| `TYGIN_TASK_STACK` | Stack size of each spawned task, read when the program runs (default `64M`) |
| `TYGIN_SMT_ONESHOT` | When set, start a solver per query instead of reusing a pool |
| `TYGIN_STD` | A directory of `.tgn` files that replaces the standard library built into `tygin` (`import "std/vec"` then reads `$TYGIN_STD/vec.tgn`; [Tooling](tooling.md#the-standard-library)) |
| `TYGIN_PKG` | The module cache of [packages](packages.md) (default `~/.cache/tygin/pkg`) |
| `TYGIN_PKG_GIT` | Fetch package `PATH` from `$TYGIN_PKG_GIT/PATH` instead of `https://PATH` (a mirror or a directory of repositories) |

All of these, with every keyword and built-in, are listed in the
[language reference](reference.md).

## How checking stays fast

- Function bodies are checked in parallel, and errors are still reported
  in source order.
- Proof obligations go to a pool of long-running Z3 processes, with each
  query isolated by `push`/`pop`.
- Results are cached on disk, keyed by the query with its variables
  renamed canonically. Re-checking an edited program only sends the
  obligations that changed, and `tygin check` reports how many were sent.
  Timeouts are never cached on disk.

## Your first program

```tygin
// 'checked': the product may overflow, so it is tested at run time.
checked fn fact(n: nat) -> (r: int)
  ensures r >= 1
  decreases n
{
  if n == 0 { 1 } else { n * fact(n - 1) }
}

fn main() {
  print("10! = ");
  println(fact(10));
}
```

`tygin run hello.tgn` proves that `fact` terminates and returns at
least 1, then compiles and runs it. `fact` is `checked` because 21! no
longer fits in an int: the multiplication is tested at run time, and an
overflow stops the program instead of giving a wrong number.

## Tests

```sh
tests/run.sh     # examples/ and apps/ must run; tests/fail/ must be rejected
go test ./...    # the same checks from Go (skipped when z3 is missing)
make check       # vet, gofmt check and both test suites
```

A file in `tests/fail/` starts with `// expect: <text>`, and the test
passes only if checking fails with a diagnostic containing that text.
