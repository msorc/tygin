# Tygin — project guide for Claude Code

Tygin is a clean-room, MIT language: integer-indexed dependent types
checked by Z3, linear (use-exactly-once) arrays, records and enums,
erased proofs, and compilation to GNU C. The owner is Misha (Go backend
developer). **Keep the code clean-room and MIT.**

Where things are written down:

- [DESIGN.md](DESIGN.md): the design and its reasons, by area. Read the
  section for the area before changing it; the code and its comments
  are the detailed reference.
- [docs/limitations.md](docs/limitations.md): what the language does not
  do yet.
- [ROADMAP.md](ROADMAP.md): the agreed order of open work.
- [docs/reference.md](docs/reference.md): every keyword, built-in, std
  module, command and env var; `docs/language/*.md` per feature area.
- `.claude/skills/tygin/`: how to write Tygin (load the `tygin` skill
  before writing `.tgn` code).

## Build and test

Needs Go 1.24.7+, gcc or clang, and `z3` on PATH (`pip install z3-solver`).

```sh
go build -o tygin ./cmd/tygin
./tygin check FILE.tgn        # verify (-j N parallel; -stability N: brittle/slow proofs)
./tygin run FILE.tgn [-- ARGS]  # cc -O2 and run; -g: #line directives, cc -g -O0
./tygin emit-c FILE.tgn       # inspect generated C
                              # --hardened (build, run, test, bench, emit-c): also test proved bounds at run time
./tygin fmt [-check] FILE...
./tygin test|bench FILE.tgn [-run RE] [-v]
./tygin emit-derive FILE.tgn  # the impls that `derive` items stand for
./tygin audit FILE...         # what the files rely on beyond proofs
./tygin mutate [FILE...]      # small changes that no contract or test notices
./tygin trace BIN [LOG]       # functions and lines of the traces that programs print
./tygin doc [MODULE] [NAME]   # std and package APIs (-search WORDS)
./tygin init [DIR] | lsp | pkg get|tidy|verify | version
tests/run.sh                  # the main suite: must stay at 0 failures (SHARD=1/4: one of four parts)
HARDENED=1 tests/run.sh       # its programs that run, built with --hardened; after cgen/gradual changes
go test ./...                 # Go tests (skip without z3); also go test -race ./...
go vet ./...
tests/stress/run.sh [RUNS]    # TSan/ASan runtime stress; run after cgen/runtime.go changes
tests/cross.sh                # cross-builds for linux/arm64, run under qemu; after cgen changes
TARGET=windows/amd64 tests/cross.sh   # the same for Windows, under wine (WINEPREFIX=DIR keeps its files)
make fuzz                     # random programs against the checker; run after checker changes
evals/run.sh                  # how well an agent writes Tygin; costs money (evals/README.md)
make bench-check              # check time of every example/app/std file
make site                     # web site from docs/, DESIGN.md, ROADMAP.md into site/dist
```

`tests/run.sh` covers: `examples/` and `apps/` verify, run, are
`fmt`-clean, and pass `tygin test`/`bench` if they have test/bench fns
(`// args:` header gives arguments); `tests/fail/*.tgn` fail with their
first line `// expect: <substring>`; `tests/warn/` (overflow warnings);
`tests/test/X.tgn` (→ `X.out`, `X.code`); `tests/stdin/X.tgn` (some also with `--hardened`; `X.in` →
`X.out`, `X.code`, `X.err`; `X.darwin.out` replaces `X.out` on macOS, `X.windows.out` on Windows); `tests/pkg/X/` projects; and every
```` ```tygin ```` block containing `fn main` in README.md, `docs/` and
the skill (use fragments without `fn main` for snippets).
`cmd/tygin/doclines_test.go` checks `std|examples|apps|tests/...tgn:N`
line references in all Markdown files.

Env vars: `TYGIN_SMT`, `TYGIN_CACHE` (dir or `off`: use `off` when
debugging the solver bridge), `TYGIN_STD`, `TYGIN_PKG`, `TYGIN_PKG_GIT`,
`TYGIN_WORKERS`, `TYGIN_STACK`, `TYGIN_TASK_STACK`, `TYGIN_TRACE`, `TYGIN_SMT_ONESHOT`,
`CC` (all in docs/reference.md).

`TYGIN_TEST_POSTGRES=URL` lets `tests/test/postgres_server.tgn` run against that
database, a scratch one (`postgres://user:password@127.0.0.1:5432/test?sslmode=disable`);
without it, as in CI, the file passes and does nothing. Set it after changes to `std/postgres`.

## Definition of done

Every change keeps `tests/run.sh` at 0 failures. A new language feature
gets **all** of:

1. a passing example in `examples/` or `apps/`;
2. `tests/fail/*.tgn` cases for its errors;
3. docs: the `docs/` page for the area (or a new page linked from
   `docs/README.md`) and `docs/reference.md`;
4. in step: README.md's tour, `docs/limitations.md`, DESIGN.md,
   ROADMAP.md (delete the finished item; it lists open work only), and
   the skill (`.claude/skills/tygin/SKILL.md` and `references/`).

## Pipeline and packages

```
load (file + imports -> one Program) -> check (signatures -> bodies -> Z3) -> cgen (GNU C11) -> cc
```

| Package | Role |
|---|---|
| `cmd/tygin` | CLI; every subcommand loads through `internal/load` |
| `internal/syntax` | lexer, parser, AST, `clone.go` (generic instantiation), `rename.go` (qualified imports) |
| `internal/load` | imports, visibility (`pub`, `resolve.go`), std (embedded `std/`), versioned packages, merging, diagnostics per file |
| `internal/pkg` | `tygin.pkg`/`tygin.lock`, module cache, MVS, git fetch (only `pkg get`/`tidy` fetch) |
| `internal/static` | static terms, SMT encoding, Z3 process pool, proof cache, counterexample models |
| `internal/check` | the checker: indices, proofs, linearity, generics, traits, termination, recovery |
| `internal/cgen` | C generation, green-thread runtime, texts/files/net/TLS support code |
| `internal/format`, `internal/lsp`, `internal/diag` | `tygin fmt`, `tygin lsp`, diagnostics |
| `std/` | standard library in Tygin (embedded; new files need no registration) |
| `site/` | web site generator (stdlib only) |

`docs/internals.md` has a file-by-file map of the checker.

## Core rules of the checker

The few rules almost every change touches (details in DESIGN.md):

- Every int/bool value carries a static term; path facts live in
  `fstate.hyps`; branches join with `ite`. Obligations go through
  `fs.prove`/`fs.proveWhy`: a failure is recorded with a counterexample
  and the goal is then assumed, so checking continues.
- Structural errors are panics (`throw`/`errf`) caught per statement by
  `recover.go`, which binds the poison type `TyErr`; new error sites need
  no extra handling.
- Linear values are used exactly once: `fstate.consumed`, `&T` borrows,
  leak checks at block and function end.
- Generics are monomorphized at the AST level; each instance is checked
  on its own, bounded generics also once at archetypes. In instances,
  contract conjuncts about untracked contents are dropped (`opaque.go`).
- Code that runs while bodies are checked (in parallel) writes shared
  state only through `checker.mu` or atomics.
- Generated C has no runtime checks: safety comes from proofs, except
  where the program asks (`checked`/`trusted` fns, `try_get`/`try_set`/
  `try_div`).
- `derive` writes source that the checker then checks like any other
  (`check/derive.go`); never assume anything for it.
- Messages print terms as Tygin source, never SMT spelling.

## Style

- `.tgn` in `examples/`, `apps/` and docs blocks are `tygin fmt`-clean.
- Go is gofmt'd, `go vet`-clean, stdlib only.
- Diagnostics say what failed in user terms, add a `Note` with the fix,
  and keep counterexamples in the user's variable names.

## Git

Squash a branch (or a background agent's/worktree's work) into **one
commit** before it lands on `master` (`git merge --squash BRANCH`, one
`git commit`). No merge commits, no "fix typo"/"address review"
follow-ups; the message names the whole task, the body lists the parts.
