# Tygin — project guide for Claude Code

Tygin is a clean-room, MIT language:
integer-indexed dependent types checked by Z3, linear (use-exactly-once)
arrays and records, erased proofs, and compilation to GNU C. The owner is
Misha (Go backend developer). **Keep the code clean-room and MIT.**

## Build and test

```sh
go build -o tygin ./cmd/tygin
./tygin check FILE.tgn      # verify only (-v: also print the solver's version)
./tygin check -stability N FILE.tgn  # prove every obligation under N solver seeds (shuffled facts, no disk cache); list brittle (exit 1) and slow ones
./tygin version             # tygin's revision, the solver's version, the version tested (cmd/tygin/stability.go: TestedSolver)
./tygin run FILE.tgn [-- ARGS]  # build with cc -O2 and run (ARGS go to arg_count/arg)
./tygin emit-c FILE.tgn     # inspect generated C
./tygin run -g FILE.tgn     # also build/emit-c: #line directives to the .tgn source, cc -g -O0 (debug with gdb)
./tygin fmt [-check] FILE...  # format in place (-check: list files that would change, exit 1)
./tygin test FILE.tgn [-run RE] [-v]  # run the file's `test fn`s, one process each; exit 1 if any fails
./tygin bench FILE.tgn [-run RE] [-time 1s] [-v]  # time the file's `bench fn`s (ns/op), one process each
make bench-check             # tests/bench_check.sh: `tygin check` time of every example, app and std file, proof cache off, slowest first
./tygin lsp                   # language server on stdio (docs/tooling.md)
./tygin pkg init|get [PATH[@vX.Y.Z]]|tidy|verify  # versioned packages: tygin.pkg, tygin.lock, module cache (docs/packages.md)
tests/run.sh                 # tests/warn/ (overflow warnings of `overflow warn` files or `// flags: --warn-overflow`: `check` passes and prints `// warn:` text); examples/ and apps/ must run (a header line `// args: a b c` gives the program its arguments); tests/fail/ must fail with the expected text; tests/test/X.tgn run with `tygin test` must print X.out and exit with X.code (default 0), and a file in examples/ or apps/ with `test fn`s must also pass `tygin test`, and one with `bench fn`s `tygin bench -time 5ms`; tests/stdin/X.tgn must print X.out given X.in (and exit with X.code, default 0; stderr must contain the line in X.err if present); tests/pkg/X/ is a project (tygin.pkg with 'replace' lines, empty module cache): X/main.tgn must print X/main.out, X/fail_*.tgn fail with their '// expect:', 'tygin pkg verify' passes
make site                    # generate the web site from docs/, DESIGN.md and ROADMAP.md into site/dist (make site-serve ADDR=:8080 serves it)
tests/stress/run.sh [RUNS]   # runtime stress under TSan, ASan+UBSan and the poll fallback (slow; run after runtime.go changes)
go test ./...                # same checks from Go (skips if z3 is missing)
```

Needs Go 1.22+, gcc or clang, and `z3` on PATH (`pip install z3-solver`).
Env: `TYGIN_SMT` (solver binary), `CC`, `TYGIN_WORKERS` (task threads), `TYGIN_STACK` /
`TYGIN_TASK_STACK` (stack sizes of a compiled program's main and tasks, default 1G / 64M), `TYGIN_STD` (directory that replaces the embedded standard library), `TYGIN_PKG` (module cache, default ~/.cache/tygin/pkg), `TYGIN_PKG_GIT` (fetch package PATH from $TYGIN_PKG_GIT/PATH, default https://PATH), `TYGIN_CACHE` (proof cache dir or
`off`), `TYGIN_SMT_ONESHOT`. `-j N` sets parallel checking. Checker code
that runs while bodies are checked must not write shared state except
through `checker.mu` or atomics (`go test -race ./...`).

Every change must keep `tests/run.sh` at 0 failures. A new language feature
gets **all** of:

1. a passing example (in examples/ or apps/),
2. `tests/fail/*.tgn` cases, each starting with
   `// expect: <substring of the diagnostic>`,
3. **documentation in `docs/`**: update the page for that area (and `docs/reference.md`), or add a
   page and link it from `docs/README.md`. Keep README.md's language tour,
   this file's cheatsheet and invariants, DESIGN.md (the design and its
   reasons), ROADMAP.md (delete the finished item; it lists only open work) and the
   Claude Code skill (`.claude/skills/tygin/`: SKILL.md and `references/`,
   which teach other agents to write Tygin) in step.

`tests/run.sh` also checks every complete program (a ```` ```tygin ````
block containing `fn main`) in `README.md`, `docs/` and the skill
(`.claude/skills/tygin/`, checked as if one level inside the repository,
so `import "std/mset"` works wherever it sits; docs pages are checked from a
mirror of their own directory), so these examples must verify. Use fragments without `fn main` for snippets that are not
whole programs.

## Layout

| Path | What |
|---|---|
| `cmd/tygin` | CLI: check / emit-c / build / run / test / fmt / lsp / version (`test.go`: the test runner; `stability.go`: `check -stability N`, `version`, `TestedSolver`). Every subcommand loads programs through `internal/load` |
| `internal/syntax` | lexer, AST, recursive-descent parser (`fixed.go`: the fixed-width int types and their ranges). `Node.RT` = runtime type filled by checker. `clone.go` copies a generic function with its type parameters substituted; `rename.go` (`Rename`) rewrites a file's top-level names in place (for qualified imports). The parser joins `alias . name` into one identifier `alias.name` for the aliases of the file's `import ... as alias` lines. `dyn.go`: trait objects are spelled as names, the type `dyn Tr` a `TNamed` named `"dyn Tr"` (`DynName`/`DynTrait`/`IsDyn`; the parser reads `dyn` before a name in type position and `dyn Name(` in an expression, which is a `CallE` named `"dyn Tr"`; `rename.go` renames the trait part), so clone, fmt and the walkers need nothing new; `DynPack`/`DynCall` are what the checker leaves for cgen. `trait T { fn m(x: &Self) ... }` parses to `Program.Traits` (methods without bodies, `FnDecl.Trait` set; `trait` is a keyword only at the top level before a name and `{`), `impl Tr for T { }` to decls with `Trait` and their own copy of `For`. `ParseFile(file, src)` also fills `Program.Imports`, `Items` (source order, `impl` blocks, traits), `Comments` and `Layout` (end positions, parentheses, `= expr` bodies, `_` literals) for tools; the checker ignores them |
| `internal/pkg` | versioned packages (no checker involvement): `manifest.go` (`tygin.pkg`: `package`, `version`, `require PATH vX.Y.Z`, `replace PATH => DIR`, `//`/`#` comments, edited in place by `SetRequire`/`DropRequire`; `tygin.lock`: `PATH VERSION COMMIT sha256:..` per build-list package; semver `vX.Y.Z` only; `ValidPath`, `LooksLikePackage`: first element has a dot), `cache.go` (`CacheDir`: `$TYGIN_PKG` or `~/.cache/tygin/pkg`; `ModDir` = `CACHE/PATH@VERSION`, files 0444, `PATH@VERSION.info` with commit and hash; `HashDir`: sha256 over every regular file's sha256 and slash path, sorted, `.git` skipped), `source.go` (`Source` interface; `Git`: `ls-remote --tags`, `clone --depth 1 --branch`, URL `https://PATH` or `$TYGIN_PKG_GIT/PATH`, `GIT_TERMINAL_PROMPT=0`), `mvs.go` (`BuildList`: Go's MVS over every reached version's manifest, only the root's `replace`s, a replaced package's requirements from its directory's manifest, a dependency's manifest must name its path), `project.go` (`OpenProject`, `Resolve`: longest prefix among the project's own name, replaces, requires and lock entries; project files may import only required/replaced packages; lock missing/stale/hash mismatch are errors, the hash checked once per load), `ops.go` (`Init`, `Get`, `Tidy` (scans the manifest's tree for imports, skipping hidden dirs and nested projects), `Verify`; a version already locked must keep its hash and commit) |
| `internal/load` | loads a file and its `import`s (relative paths, once each, cycles and cross-file duplicate names are errors), merges them into one `Program` (imports first; `link` files resolved against their file's directory, a missing one is an error at its line); `Result.Render` renders a diagnostic against the file it points into. A file imported `as m` gets `File.Prefix` and its declarations are renamed `m.f` (see invariants). A package import (`pkgImport`: `pkg.LooksLikePackage` and a manifest found by walking up from the root file's directory, `l.project()` once per load, through `opt.ReadFile`) resolves through `pkg.Project.Resolve`; a cached file gets `Path` = `PATH@VERSION/sub/f.tgn` (also its `Pos.File`), `Disk`/`Abs` = the cache file, `Package` = `PATH@VERSION`, `mod` (its relative imports stay inside the package); a replaced or own-project file is an ordinary local file (`l.show`: relative to the working directory). `File.ReadOnly()` = std or package. Manifest/lock errors at a line are rendered with that file's source (`pkgErr`). No match and no relative file of that name: an error naming `tygin pkg get` |
| `internal/format` | `tygin fmt`: prints the AST back as canonical source, keeping comments. Must stay idempotent and AST-preserving (tested on every repository file) |
| `internal/lsp` | `tygin lsp`: hand-written JSON-RPC/LSP over stdio; incremental sync (UTF-16 ranges); debounced, serialized checks; diagnostics, formatting, hover (inferred types of locals from `check.Info`, else declarations), definition, completion (`complete.go`), references, rename + prepareRename, document/workspace symbols and quick-fix code actions. References and rename (`refs.go`, `refs_resolve.go`, `refs_ctx.go`, `navigate.go`) do not use the checker: each file's token stream (f-text holes included) is resolved lexically to *keys* (`top\|file\|name`, `field\|name`, `arg\|declkey\|name` for parameters and `f[n = e]` labels, `local\|file\|pos\|name`, `imp\|...` for implicit indices, `""` for built-ins) with scopes from braces, `;`, arm bodies, closures and quantifiers; qualified `m.f` goes through `File.Aliases`. A workspace is the current document's program plus every open document's program that shares a file with it. Rename edits the occurrences, reloads the program with the edits as an overlay (`ReadFile`) and requires the partition of occurrences by key to be unchanged (so clashes and captures are errors); it refuses built-ins, `main`, `Self`, extern fns without a symbol, fields declared by several types, and indices also read as `r.n`. `symbols.go` has the outline, `actions.go` the quick fixes (leak: `free(x);` after the block's last `;`; unknown name: nearest names; index bounds: `invariant` skeleton) |
| `internal/static` | static terms (`Var`, `IntC`, `BoolC`, `App`), light simplifying constructors, `Subst`, printing as Tygin source; `trigger.go` quantifier triggers (`Quant.Triggers`, `TriggerOK`, emitted as `:pattern`, invalid groups left out); `stability.go` `Solver.Seed` (random seeds + shuffled facts, no disk cache), `Version()` (part of the disk cache key), `DisableDiskCache`, `OnQuery`; `float.go` floats (sort `SFloat` = SMT datatype `TgF`, `FloatC`, `FBin`/`FCall`, the prelude and per-query rounding facts of `floatSupport`, model values `nan`/`inf`/`~x`); `bits.go` bitwise operators and `wrap_W` (their SMT encodings, `tg_band` facts); `bitvec.go` the bit-vector retry of unproved goals with `tg_band`/`tg_pow2`; `u64.go` `BigC` (constants above int64), `U64Max`, overflow-free folding `fold64`; `eval.go` evaluates a term in a counterexample model; `b2i.go` reads bools as ints (op `b2i`: `(tg_b2i b)`, `((_ map tg_b2i) a)`, `lowerB2I`, `b2iSupport`; check/boolint.go); `seg.go` encodes slices `a[i..j]` (`Seg`, op `seg`: a total lambda macro `tg_seg_i/b` declared per query by `segSupport`; `lowerSeg` rewrites reads of slices into reads of the array before a query, shifting a bound variable read through a slice so quantified spec fns over slices get triggers); `smt.go` keeps a pool of `z3 -in` processes (each query starts with `(reset)`, the options and `(push 1)`, so its answer and model never depend on what the process solved before, that is on scheduling: Z3 state that survives `pop` once decided whether a borderline quantified proof went through; the one-shot fallback also asks inside `(push 1)`, so Z3 uses the same incremental solver; idle processes are reused most-recent-first, at most one per CPU; `TestAnswerIndependentOfHistory` and `TestExamplesVerifyUncached` (skipped in `-short`) guard this), renames query vars canonically, and caches results in memory and on disk (`TYGIN_CACHE`, `off` to disable), with model parsing for counterexamples; an `unknown` answer is followed by `(get-info :reason-unknown)`, and `timeout`/`canceled` make it `Timeout` (else `Unknown`: given up at once), neither cached on disk; a query with slices that comes back `Unknown` (Z3 builds no model of an uninterpreted function of a lambda) is first asked again by `sliceModel` (seg.go: a weaker query with each slice a fresh array proposes lengths `0..6`, then the exact query with those lengths fixed and each slice a finite store chain `const(0)[k := a[lo + k]]`; up to 3 tries; slices whose bounds mention a quantifier's variable give up), whose model is a full counterexample (key `SliceModel` when an uninterpreted fn takes a slice); else, for a goal without slices, without the facts that still hold a slice: `Valid` stands, an `Invalid` model gets the `PartialModel` key |
| `internal/check` | `hints.go` handles proof hints (`assert e by { }`, `reveal f;`, opaque spec fns' definitions); `stability.go` is `fs.solve` and the `Observe` hook (`tygin check -stability`); `bits.go` handles the bitwise operators; `boolint.go` reads bools as ints in instances of generics (`coerceTo`, `boolIntKey`); `bounds.go` handles bounds on type parameters (call-site checks, archetype instances); `dyn.go` handles trait objects (`dyn Tr` types, object safety, packing, method tables, dispatch); `traits.go` handles traits (method templates, impls and their renaming, coherence, the refinement check, dispatch, bounds on generic types, default methods, supertraits); `genimpl.go` handles generic impls (patterns, matching, on-demand instances, overlap); `sig.go` elaborates signatures; `slots.go` elaborates record types and handles array contents inside records (slots, frozen slots, `enumSlots`, writes through fields, aliasing at calls); `group.go` elaborates all enums and records as one group (shells, indices, linearity, then fields) so they may refer to each other; `check.go` holds per-function state, `prove`, return matching and leak errors; `infer.go` handles expressions and statements, linearity, records and fields; `recover.go` holds error recovery (`recovering`, `TyErr`, poison, lenient); `enum.go` handles enums, field templates, constructors, `match`, and the n-way branch join shared with `if`; `generic.go` handles type-argument inference and instantiation; `passthru.go` infers which inputs a generic function's results are (indices through `T`); `gentype.go` handles generic enums/records and the locked type tables; `call.go` handles calls, built-ins, index unification and termination; `linarr.go` handles arrays of linear values: linear enums, records, texts, trait objects (element places, `replace`, `arr_new` of a payload-free variant, element tag tests, the borrowed-element `match` rule); `grow.go` handles growable arrays (`arr_empty`, `arr_push`, `arr_pop`); `scc.go` builds the recursive groups (SCCs of the call graph) and checks measures across them; `chan.go` handles `spawn` and channels; `opaque.go` drops contents clauses of generic instances whose contents are not tracked there; `hashagree.go` checks that `Hash` impls hash equal keys alike; `testing.go` checks `test fn` declarations and `expect`/`expect_eq`; `info.go` is the opt-in position table for tools (`CheckWithInfo`); `pos.go` formats cross-file line references in notes; `explain.go` explains failed proofs in user terms (measure values, failing loop paths); `hashspec.go` makes the standard hash a static function (`hash[Self = T](x)` in specs, a fact at each impl call); `fieldwrite.go` handles field assignment `x.f = v` (`AssignFieldS`) and writes into arrays inside array elements (`a[i].items[k] = v`); `ghost.go` handles `ghost let`, `ghost var` and `ghost x = e`; `text.go` handles owned texts, files, their built-ins and the built-in enums `line`/`opened`/`maybe_int`/`env` (and the generic `result`/`option`); `try.go` desugars `e?` into `match` (an early return in loops and statement branches) and checks it; `convert.go` handles `convert fn` (registration, the `Err` arm's conversion call); `method.go` desugars method calls `x.f(a)` into `f(x, a)` and reports ambiguous/unknown ones; `forin.go` desugars `for x in a`, checks `for x in l` over lists (`forList`) and builds the counter facts of `rev`/`step` ranges; `float.go` handles floats (their terms, mixed-operand errors, `to_float`/`to_int`/`is_nan`/math built-ins, `convFloat` in static expressions); `fixed.go` handles fixed-width ints (ranges, `fitsElem`, `to_u8`/`wrap_u8`, `arr_new[T = u8]`); `u64.go` handles `u64` (`TyU64`, its operators and overflow modes, `to_u64`/`wrap_u64`/`to_int`, literal typing, the mixing errors); `ffi.go` handles extern types (`TyHandle`) and the shape check of `extern fn` signatures; `fnval.go` handles function values (types, refinement, indirect calls); `closure.go` handles closures (type, kind `fn`/`own fn`/`once fn`, captures and moves, mutable captures, kind conversions, the body checked in an fstate of its own) and calls through fields; `gradual.go` handles `try_get`/`try_set`/`try_div` (built-in enum `maybe[T]`), runtime checks in checked/trusted fns (`proveCheck`), the trusted-fn contract skip and `assume` |
| `internal/cgen` | emits GNU C11 (statement expressions `({ ... })`); `GenerateDebug` (`-g`) adds `#line N "abs/path.tgn"` on its own line at each function, statement, block result and match arm (`gen.line`), and maps the code after each function back to `generated.c` (`resetMarker`); erases lemmas, asserts and indices; `runtime.go` is the green-thread runtime (C), included only when a program spawns or uses channels; `text.go` is texts and files (`tl_text`, `tl_file`), included only when used; `stack.go` runs main on a large stack; `testing.go` is the test dispatcher and `expect`/`expect_eq`; `float.go` is float literals, `tl_to_int`, float printing and the math wrappers, included only when used; `fixed.go` is the narrow storage types of fixed-width ints (`stype`, reads converted to `int64_t`) and `wrap_u8`; `ffi.go` emits extern fn prototypes (asm-labelled `tlx_` names), their `tl_` wrappers and extern types' drop functions; `gradual.go` emits runtime checks (`RTCheck` nodes, `tl_check_*`, exit 4) and the `try_` built-ins; `closure.go` emits function values (`tl_fn`, thunks), indirect calls and closures (inline or heap environments, `tl_cenv_N`/`tl_cdrop_N`); `dyn.go` emits trait objects (`tl_dyn`: box + table, the per-(trait, type) tables of thunks, `tl_dyn_drop`, calls through a table); `tls.go` is TLS through the system's OpenSSL (`tlsC`, included only when used; marker `TYGIN_TLS` makes the CLI add `-lssl -lcrypto`) |
| `internal/diag` | Rust-style diagnostics with source caret and notes. `Pos.File` is "" in the root file and the path in imported files |
| `examples/`, `apps/` | programs that must verify and run; library files of the apps that are imported live in `apps/lib/` (not run on their own) |
| `std/` | the standard library, Tygin code: `time` (`date(y, mo, d, h, mi, s)` record whose invariant `valid_date` is a real UTC moment; `date_from_unix`/`date_unix` proved inverse through the closed form `dty`, lemmas `dty_step`/`before_step`, `date_format`/`date_parse`; docs/language/time.md; `examples/time.tgn`), `tz` (IANA zones from TZif files: linear `zone(k)` record whose invariant `tsorted`/`offs_ok`/`foot_ok` is checked on load by `tz_sorted`/`tz_offs_check`/`foot_check` (checking functions with `ensures ok ==> P`), so `tz_offset` (offset within +-18h, `requires tz_time_ok(t)`), `tz_abbrev` and `date_in_zone` need no run-time checks; the zone also holds `abbs` (abbreviations packed in ints, `abbr_ok`, checked by `tz_abbs_check`) and a footer array of 18 ints (rules are 5 ints: kind 0 `Mm.w.d`, 1 `Jn`, 2 `n`, then the time); `instant_in_zone`/`tz_resolve` (`requires tz_local_ok(l)`) tries the offset at the start of the +-18h window and the one after every change in it (`tz_event`: listed transitions and the footer's rule instants of the nearby years) with `tz_try` (`tz_offset(l - o) == o`) giving `Unique`/`Ambiguous`, or a forward jump over `l` giving `Skipped`; parses v1 and the 64-bit block of v2+, the POSIX footer rules by `p_footer`; reads files with `read_text(file, max)`; docs/language/time.md; `examples/tz.tgn` with fixtures in `examples/data/`), collections `vec`, `map`, `set` (keys also texts and records), `deque`, `hashmap` (with the trait `Hash` in `hash`, impls for int, bool, text, option), whose lookups give the built-in `option` (docs/language/collections.md; `examples/collections.tgn`), `order` (generic `max`/`min`/`sort`), `mset`, `utf8` (UTF-8 over texts: per-position quantifier-free specs `utf8_width_bytes`/`utf8_cp_bytes` named by uninterpreted `utf8_width`/`utf8_cp` with defining axioms `utf8_width_def`/`utf8_cp_def`, so failed goals print as calls; `utf8_valid_from`/`utf8_count_from` defined by recursion on `n - i` through the axioms `utf8_valid_step`/`utf8_count_step`; `utf8_decode` -> `utf8_decoded(w, c)` (`Char(cp)`/`Invalid`), `utf8_next`, `utf8_check`, `utf8_count`, `utf8_append` (round trip and kept validity in its ensures, via the lemma `utf8_keep_valid`); no built-ins: literals are already UTF-8 bytes; docs/language/utf8.md; `examples/utf8.tgn`) and `json` (a linear `json(s)` enum with `jlist`/`jfields`, `json_parse` returning `result[json, json_error]`, printers, accessors; docs/language/json.md; `examples/json.tgn`). `std/std.go` embeds `*.tgn` (`std.FS`); `import "std/vec"` anywhere reads the embedded copy, or `$TYGIN_STD/vec.tgn` when set (`internal/load`: `readStd`, `File.Std`/`File.Disk`; diagnostics name `std/vec.tgn`; the LSP gives no definition link into an embedded file). Inside std, files import each other by plain names. New std files are picked up by `go build` (the embed pattern) and must be listed nowhere else |
| `tests/fail/` | programs that must be rejected (`tests/fail/lib/` holds files they import) |
| `tests/tls/` | TLS test fixtures (test CA, `server` for localhost/127.0.0.1, `other` for other.test, an unrelated `rogue_ca`; keys for tests only), remade by `gen.sh`; read by `examples/tls.tgn`, `tests/stdin/tls.tgn`, `tests/stress/tls_echo.tgn` (run from the repository root) |
| `tests/pkg/` | package projects run by `tests/run.sh` with an empty module cache: `app` requires `example.com/demo/geom` through a `replace` to `geom` |
| `DESIGN.md`, `ROADMAP.md` | the design and its reasons (by area); the agreed order of what is next (open work only) |
| `site/` | the web site generator (`go run ./site`, stdlib only): `markdown.go` (renders the docs' Markdown subset), `highlight.go` (Tygin and diagnostic highlighting), `main.go` (pages, nav taken from the groups of `docs/README.md`, links to `.tgn`/`.c` files become source pages, search index), `page.html`/`landing.html`, `static/` (CSS, JS). Output `site/dist` is git-ignored |
| `docs/` | user documentation: `README.md` (index), `getting-started.md`, `reference.md` (one-page cheat sheet of every keyword, built-in, std module, command and env var), `language/*.md` (one page per feature area), `tooling.md` (imports, fmt, lsp), `diagnostics.md`, `internals.md` |

## How the checker works (key invariants)

- Every int/bool value has a static index term; `int` alone means a fresh
  variable. Arithmetic builds terms; comparisons give `bool(term)`.
- Path facts live in `fstate.hyps`. An `if` assumes the condition per branch,
  then joins: types become `ite(c, a, b)` and branch-learned facts become
  `c ⇒ facts`. `&&`/`||` assume the left side while checking the right side.
- Obligations go through `fs.prove(goal, pos, msg, notes...)`. A failure
  is *recorded* in `fs.errs` (with a counterexample) and the goal is then
  assumed (`assumeIfConsistent`: not if it contradicts the facts), so
  checking goes on; `prove` returns whether it proved. `checkDecl`
  returns the errors sorted by position, at most `MaxErrors` (10, then
  `tooMany` stops; `fs.report` records any error). Structural errors are
  panics (`throw`/`errf`); `recovering` (`recover.go`) catches them around
  each block statement, block result and the body, so new error sites
  need no handling. It restores hyps/scope/loop/dead/erased, binds the
  statement's names to the poison type `TyErr`, makes linear values it
  mentions lenient (`fs.lenient`, `fs.mustUse`: no use-after-move/leak
  errors) and havocs vars it assigns to poison vars (`fs.poison`).
  `TyErr` is accepted silently everywhere (`wantInt`/`wantBool` give a
  poison var; call args become `poisonLike(param)`; `matchTy`/`joinTy`
  accept it). Touching poison bumps `fs.taint`; a structural error after
  the taint moved in its statement is dropped as a cascade, and `prove`
  skips goals that reach a poison var through the facts
  (`dependsOnPoison`). Unknown names (once per name) and linearity errors
  are `fs.report`ed in place. `parallel` collects a slice per declaration.
  A `let` whose value reported an error (`fs.errCount` moved) binds a
  lenient value (`lenientAfter`): a failed call's result is not also
  reported as leaked.
- Partial signatures (`sig.go`): top-level declarations are elaborated
  with `elabSigPartial`; each `requires`/`ensures`/`decreases` clause runs
  under `Sig.clause`, which catches its error into `Sig.Partial` (errs,
  dropped, not thrown) so the program goes on to bodies (duplicate names
  and the like still stop before bodies). A parameter's type is
  elaborated by `elabParam` under `Sig.clause` too (and `resolveType` per
  parameter/result through `tryFail`): on error the parameter is
  `ParamSig{Ty: TyErr, Borrow: written '&'}`, its statics/hyps are rolled
  back, `Partial.types` is set (later clause errors are dropped silently)
  and a failed result type makes `RetTy` `TyErr`; `call` borrows a linear
  variable for a `TyErr` `&` parameter and otherwise infers the argument
  (`argMatch` accepts anything). Callers neither prove nor assume a
  dropped clause. A dropped `requires` poisons the statics it names
  (`poisonClause`: `s.Names`, or a named param's index/contents vars) in
  the body (`checkDecl` `markPoison`); a dropped `ensures` poisons every
  var a call makes (`fs.vars[mark:]` in `call`: results, written
  contents); a dropped measure drops all of `Sig.Dec` (no termination
  check); `refinesSig` skips a partial sig. `elabSig` (instances, fn
  types, trait specs) throws the first clause error as before. An
  unknown `result` in a function with named results gets a note
  (`resultNamedNote`). At a call, a single named result displays as
  `f(...)` like an unnamed one (`singleNamedResult`).
- Signatures: unbound names in param types become implicit universals
  (`Sig.Statics`, `Sig.Names`). Unbound names in result types become
  existentials (`Sig.RetVars`). Params named `x: int` or `nat` get a static
  var named `x`, so `requires i < n` refers to values.
- Calls: callee statics are solved by unifying `Var` patterns against argument
  indices, or given explicitly with `f[n = e](...)`. Other index equalities
  and `requires` become obligations. `ensures` is assumed afterwards with
  fresh result vars.
- Termination (`scc.go`): before bodies are checked, `buildGroups` builds
  the syntactic call graph of `prog.Decls` (a generic template is one
  node; `spawn`'s call is not an edge) and its SCCs (`sccs` from
  `group.go`), stored read-only in `c.groups` by decl index. Instances
  share their template's `Sig.Index`, so they share its group. At a call
  inside a recursive group (`sameGroup`), when caller and callee both
  have `decreases`, prove `dec_caller >= 0 && dec_callee(args) <
  dec_caller` (`terminates`; skipped for `spawn`). A group where some
  members have `decreases` and some don't is an error naming the
  missing one; a group with none is partial. Lemmas must have
  `decreases` if recursive (also mutually), and may call only earlier
  lemmas or lemmas of their own group. A measure is a tuple
  (`Decreases []Expr`, `Sig.Dec []static.Term`): `lexDecreases` proves
  `OR_i (a'_i < a_i && a_i >= 0 && a'_j == a_j for j < i)`; loops use
  the same (`loopStmt`). Members of a mutually recursive group must
  have tuples of equal length (`mismatchedMeasures`; no padding).
  Explanations (`whyNoDescent`, `whyNoProgress`) print tuples of values.
- Linearity: `fstate.consumed` maps binding to the position where it was
  consumed. Using a variable by value moves it. `&T` params borrow. Both `if`
  branches must consume the same pre-existing bindings. A value can't be both
  moved and borrowed in one call. Leaks are checked at block end and for
  owned params at function end (`leakErr`).
- Runtime use of a static array length `n` is rewritten to `len(a)`
  (`VarE.LenOf`).
- Division uses C truncation semantics in SMT (`TruncDiv`/`TruncMod`), with
  a divisor `!= 0` obligation. They are the static ops `/` and `%`:
  `String()` prints them as written, `SMT()` expands them over `div`.
  Terms print as Tygin source (precedence-aware `wrap`, `if c { a } else
  { b }` for `ite`, `x == true` simplified away), so messages never show
  SMT spellings.
- Failure explanations (`explain.go`): `fs.proveWhy(goal, .., &failure{shown,
  explain})` replaces the printed goal and adds notes from the
  counterexample (`static.Eval` evaluates int/bool terms in it). A loop's
  measure step names the measure's start/end values, and the paths
  (`loopCtx.paths`, recorded by `fs.branches` with each `branch.path`)
  on which it fails, by re-asking the solver per path; recursive calls
  name the measure on entry and for the call.
- Records (`type T(i..) requires Inv { fields }`): linear, indexed. Field
  types may mention indices (`price: int(p)`), and construction infers
  indices from fields. The invariant is proved at construction and assumed for
  params and results. **Only functions in `impl T { }` (FnDecl.Owner) may
  construct `T { ... }` or destructure `let T { f, g: x } = v;`.** Field reads
  `v.f` borrow and are allowed anywhere.
- Field assignment (`fieldwrite.go`; `syntax.AssignFieldS{Place
  *FieldE, Val}`, parsed when the left of `=` is a field read):
  `assignField` checks the place with `placeRoot` (writable root), the
  record with `borrowAny(fe.X)`, rejects linear fields (would drop the
  old value) and a value that used up the root (`notUsedUpBy`, also
  added to `a[i] = v` and `r.f[i] = v`, which wrote into freed memory
  before). It runs `fillFields` with only some record params solvable:
  for an element place (`fe.X` an `IndexE`) or a *local* (`fe.X` a
  `VarE` whose binding is not `borrowed`: a `let`, a `var`, a by-value
  param) the params the field's type mentions and no other field's does
  (`soleParams`; they get the value's index), for any other place (a
  `&` param, a field of a field) none (so an indexed field must keep its
  value; holes are free), then `proveFields` (u8/nat ranges) and, for an
  element or a local whose indices may change, the invariant at the new
  indices. A local is rebound (`root.ty`; each changed index a fresh
  `o.p` equal to the value), like array contents after `a[i] = v`: owned
  records with indices are in `fs.mutables()` (`reindexable`), so
  branches join them (`ite` indices), and loops `havocFields` the params
  carried only by the fields the body assigns (`fieldWritesIn`, a
  syntactic `x.f = v` scan; poison recovery treats such a var as
  reassigned). An element is fresh per read, so nothing is kept. A `&`
  record param's own fields are assignable: C passes a borrowed record
  by pointer (below), holes are fresh at each read, and indexed fields
  keep their value, so callers need no new facts. The root counts as
  written (`computeWrites`, `assignedIn`, `fs.wrote`). cgen: `g.lvalue`
  (`gradual.go`; a checked index takes `&ca.data[ci]` after its test)
  and `{ __typeof__(lv) *pl = &(lv); *pl = v; }`.
- Borrowed records in C: a `&R` parameter of a record type is a pointer
  `tl_rec_R *` (`syntax.RType.Ref`, set by `syntax.RefRT` in both
  `surfRT`s' `TRef` case and for `Borrow` params of `dynLayout`;
  `ctype` adds the `*`; `mangle` ignores it). Every function, instance,
  impl method, closure (`rt.Elems` of its fn type), `tlfv_` thunk and
  `tl_fnconv_` thunk takes the pointer; `g.param` binds such a param's
  name to `(*v_x_N)`, so the body reads and writes the caller's record
  unchanged. At a call `g.paramRTs` (a direct call's `g.fdecls` entry,
  `CallE.Indirect.Elems`, `CallE.Dyn.Method.Params` after Self) and
  `g.refArg` pass `&(lvalue)` (`g.lvalue`: a variable, field path or
  element; the checker allows only places for `&` record args). A dyn
  thunk for a non-`Consume` method at a record type passes the box
  itself (`(T *)p`). Extern fns take no records and spawned fns no
  borrows, so neither changes.
- Linear fields: record fields and payloads may hold arrays
  (`arr(int, n)`, length over the owner's indices, or a hole for
  `arr(int)`), linear enums and other records. Construction moves parts
  in; `let T { .. }` (which must name every linear field) and an owned
  `match` move them out, and each is leak-checked. `v.f.g` is a *place*
  (`fieldPlace`): it borrows without moving, so a linear field works where
  a borrow does (`&` args, `len`, `a[i]` reads, `match`, which then binds
  borrowed parts), and by value it is "cannot move the field". Parts
  bound by a borrowed `match` (`binding.view`) are read-only
  (`readOnly`/`fieldTarget`: no `x[i] = v`, no passing to a `&` param
  that `c.writes`). An int/bool/simple-enum array field's contents are a slot of the
  record (see "Contents through records"; in payloads a slot of the
  enum value, see "Contents through payloads"), and its length is `>= 0` at each read. A borrowed `match` on a field rejects
  using up the field's root variable in the arms. `recoverStatic` finds
  lengths in record fields too (`VarE.LenOf = "p.items"`). `free(r)` frees
  any record with everything it holds.
- Type groups (`group.go`): non-generic enums and records are elaborated
  together: `enumShell` (variants, global names) for all, then
  `enumParams`/`recShell` (indices, invariants), then `linearity`, then
  `enumBody`/`recBody`. `linearity` works on syntax: an enum is linear if
  it is on a cycle of type references (Tarjan `sccs`), or a payload holds
  an array, a record, a channel, a linear enum or a linear generic
  instance (fixpoint); records that contain records in a cycle are an
  error. Linearity is fixed before fields because field types (and
  generic instances made while resolving them) copy `Lin`.
- Field templates (`FieldDef`): record fields and variant payloads are
  types over the owner's indices. Unconstrained parts (`int`, `nat`,
  `State`) are `Holes`, which get fresh vars at each read and are solved
  by the value at construction (`fillFields`).
- Enums (`enum State { A, B }`): without index params an enum is
  *tag-indexed*: `State(s)` has tag `s`, variants are static constants
  (`EnumC`), `s: State` gives a static `s` like `x: int`, and an enum
  name can be an index sort (`type order(s: State, p)`, `[s: State]`),
  which adds the range `0 <= s < k`. With params (`enum reply(ok: bool)
  { Done(v: int) where ok, ... }`) each variant's `where` is proved at
  construction (unsolved indices are solved from payload fields or
  `i == e`/`b`/`!b` conjuncts, then from the expected type
  (`fs.wantIdx`), else `V[i = e](...)`) and the invariant is
  the disjunction of `where`s. Payloads are scalars, enums (any, in any
  order), arrays or records, and `<` works only for simple enums
  (tag-indexed, no payloads); `==`/`print` also work structurally (below). An index may be declared `n: nat`
  (adds `n >= 0` to `EnumDef.Inv`; enums only).
- Variant-own indices (`VariantDef.Locals`): unbound names in payload
  types (`m` in `Cons(tail: list(m)) where n == m + 1`) are per-variant
  vars. Construction solves them like the enum's params (fields, then
  `solveWhere`); `match` gives each variant fresh copies (`vmaps`,
  `fieldTyIn`) and assumes `tag == V => where`. `tyInvariants` drops the
  `where` disjunction when any variant has locals (an existential would be
  weaker but hard for Z3). The fresh copies (`fs.localVar`) display as
  the field carrying them (`cur.tail.n`, then `t.n` once an arm binds
  `t`; `localName`), else keep `m` with an `fs.explain` note that `prove`
  prints when the goal mentions them.
- Recursive / linear enums: a payload naming the enum itself
  (`selfField`), any cycle of types, or a linear payload sets `EnumDef.Linear` (and
  `EnumDecl.Linear` for cgen), and every `TyEnum` carries `Lin`, which
  `isLinear` reads. Other enums stay copyable. Linear enums are moved,
  leak-checked, `free`d, and borrowed with `&E` like arrays. `match` on an
  owned one moves it (`MatchE.Owned`: cgen frees the node in each arm with
  a payload), binds fields owned, leak-checks them at arm end, and rejects
  `_` arms and `_` for linear fields. `match` on a borrowed binding does not
  move it and binds linear fields as borrowed (read-only). Lemma
  params cannot hold linear enums (arrays, records, `var`s and channel messages can). A generic enum may name
  itself only as `E[T, ...]` with its own params (`checkSelfRefs`);
  `instType` rewrites that to the instance key before resolving fields.
  In C a linear enum is `struct tl_node_E *` (forward-declared), nullary
  variants are static nodes `tl_nil_E_k`, and `tl_drop_E` frees a value,
  looping on its last field of the same enum. Every record gets
  `tl_drop_rec_R` (frees its arrays, nodes and records; `free(r)`). cgen
  defines enums and records in one dependency order (by-value members
  first; linear enums are pointers, typedef'd up front), then all drop
  prototypes, then their bodies, so mutually recursive types free each
  other.
- Structural `==` and print (`check/structural.go`, `cgen/structural.go`):
  `==`/`!=`, `print`/`println`, f-text holes and `expect_eq` accept records
  and enums with payloads when every field has the operation
  (`checker.structural`/`fieldSat`: int, nat, bool, float, text, arrays and
  records/enums of these; `str` is Show-only; unit, files, conns, channels
  and fns have neither; self-reference is assumed fine; archetype fields
  need the bound). `c.satisfies` uses the same rule, so such types satisfy
  `Eq`/`Show` (`Copy` unchanged). `<`/`<=`/`>`/`>=` work on records whose
  fields all have `Ord` (`fieldSat` with "Ord": int, nat, float, text,
  simple enums, such records; no bool, str, arrays, payload enums;
  `structOrder`, `BinE.StructOrd`, cgen `tl_cmp_rec_<R>` gives -1/0/1 field
  by field in declaration order), so such records satisfy `Ord`. Texts
  have `==`/`<` too (`textCompare`: `StructEq`/`StructOrd` on a text;
  cgen `tl_eq_text`/`tl_cmp_text`, bytes, a proper prefix first; the
  static result is a fresh bool, `==` implies equal lengths) and satisfy
  `Eq`/`Ord`/`Show` (not `Copy`). Operands go through
  `fs.placeArg` (also `printArg`): a linear variable is `borrowAny`'d, a
  linear field/element is a place (`fs.placeOK` lets `infer` skip its
  "cannot move" error for that one expression), any other linear
  temporary is "would be leaked" (a nullary variant is a static node and
  fine). `structEq` sets `BinE.StructEq` (cgen then calls `tl_eq_<T>`
  rather than comparing tags; `x == V` tag tests still go through
  `tagTest`), the result is a fresh bool, plus `res => tags equal` for
  tag-indexed enums. cgen queues functions on use (`gen.need`, emitted by
  `structuralC` after all bodies, appended to `g.types`): `tl_eq_<T>` and
  `tl_show_<T>` take values (linear enums as pointers) and loop on the
  last field of the enum's own type, like `tl_drop_E`. Show writes into a
  `tl_sb` buffer; print/f-text/`expect_eq` build a `char *` from it
  (`showString`) and free it. Format: `V(a, b)`, `rec { f: v, g: w }`,
  `[1, 2]`, quoted escaped strs/texts, floats via `tl_float_fmt`.
- `match`: the tag of an indexed enum is a fresh var tied to each
  variant's `where`. Every variant without an arm must be *proved*
  unreachable (that is the exhaustiveness check, so `requires`/indices can
  make arms unnecessary). Arms are joined like `if` (`fs.branches`) and
  compile to a C `switch` with `__builtin_unreachable()` as the default.
- A type written without its indices (`r: reply`, `o: &order`) means
  "some indices": universals in params, existentials in results.
- Arrays hold int, bool, str, float, a fixed width, an enum, a record
  (`Elem{RRec, R}`) or a text (`textItem` = `Elem{RArr, "text"}`;
  `elemRT` gives its runtime type), written without indices
  (`TyArr.Elem` is an `Elem{Kind, Name}`; `arrElemOf` for arrays,
  `elemOf` for channels, which rejects records and texts). Each read
  gets fresh indices plus the type's invariant (`elemValue`: a record's
  every `Params` entry fresh, slots too, plus `tyInvariants`, shared
  with channel `received`; a text a length `>= 0` and fresh bytes).
- Growable arrays (`grow.go`): `arr_empty[T = E](cap)` (element type
  from the static arg via `explicitTypeArg`/`arrElemOf`, which also
  accepts a generic type's instance substituted for `T` in an instance,
  `arr_empty[T = K]` at `K = option[int]`; `cap >= 0`
  proved) is `TyArr{E, 0, fresh}`;
  `arr_push(a, x)` infers `x` first, then moves `a` (`growArr`: owned,
  not a text), `fitsElem`, gives length `n + 1` and contents `store(d,
  n, x)`; `arr_pop(a)` proves `n > 0` and gives `TyTup{last, TyArr{n -
  1, same Data}}` (`select(d, n - 1)` for tracked elements, else
  `elemValue`). This is the only way to build an array of records or
  texts (no value fills every slot), and every element of an `arr(E,
  n)` exists. cgen: every array struct is `{ len, data, cap }`
  (`tl_arr_int`, `tl_arr_bool` and the generated ones); `cap` 0 means
  exactly `len` (all other constructors leave it 0 by positional
  initialisers), `arr_push` reallocs to `len ? 2 * len : 4` when `len >=
  cap`, `arr_pop` keeps the buffer. `tlrt_anyarr` still matches the
  `{len, data}` prefix. `group.go` rejects a record holding an array of
  itself (directly, through other records or a generic record's type
  argument): C defines the element struct before the array struct.
- Arrays of linear values (`linarr.go`; `c.linElem`: linear enums,
  records, texts, trait objects): `arr(slot, n)`, `arr(order, n)`,
  `arr(text, n)`, `arr(dyn Shape, n)` (a trait object element is
  `Elem{REnum, "dyn Tr"}`: `arrElemOf` registers it with `dynDef`,
  `elemOfRT` maps `RDyn` back to it and `elemRT` gives `RDyn`; cgen's
  `arrDrop` calls `tl_dyn_drop` per element).
  `a[i]` is a *place* (`fs.index`): `fieldPlace`, `borrowAny` (so `&`
  args), `match` (a borrowed match; `inElem`) and `a[i] == V`
  (`elemTagTest`, array variables only) use it in place; `infer0` of an
  `IndexE` with a linear result is "cannot move an element out".
  `rootVar` walks through `IndexE`, and call places use `placePath`
  (`"[]"` for an element), so `f(a[0], a)` is caught by `noOverlap` (if
  `f` may write `a`) and by the moved-and-borrowed check. `a[i] = v` is
  rejected (`linStoreErr`, also in `writeField`). `replace(a, i, v)`:
  `a` owned, a `&` param or a field place not `view` (`fieldTarget`),
  bounds proved, `v` moved (so `replace(a, i, a[j])` is a move error),
  root not used up by `v`, then the root is appended to `fs.wrote` and
  the result is `elemValue` (owned). On copyable elements `replace` is
  `a[i] = v` returning the old value (`replaceCopy`: the old element is
  read after `v`, the store recorded in the array's or slot's contents,
  invariants re-proved), so generic code over `T: type` (`map_put`,
  `vec_replace`) works at `int`; texts are rejected (immutable).
  `computeWrites` counts `replace`
  args, and `call` appends every written place's root to `fs.wrote`
  (even without contents). A borrowed `match` on an element place
  rejects a root in `fs.wrote[mark:]` after the arms
  (`matchElemWrites`) and a used-up root. `arr_new(n, V)` with a linear
  value needs a `VarE`/`CallE` with a nullary `Ctor` (`arrNewLinear`);
  cgen fills every slot with the static node `tl_nil_E_k`, which
  `tl_drop_E` returns on. No contents (`Data` nil), so loops and joins
  need nothing new. `replace` takes any value `fitsElem` accepts
  (`elemWant` passes the enum/record name as `want`). `for x in a`
  (`forin.go`) and `slice` (`sliceRef`) reject linear elements. A
  write into an array inside an element (`a[i].items[k] = v`;
  `writeElemField`, `fieldwrite.go`) reads the element once
  (`borrowAny`, fresh indices + invariant), walks the fields
  (`fieldTy`, setting each `FieldE.RT`), stores into the slot of a
  stand-in binding and `reprove`s it; nothing is kept (the next read is
  fresh). The array's root must be writable (`placeRoot`: a var not
  `view`, `fieldTarget` for field paths, recursively through
  elements). A *call* that may write `a[i].items` (or
  `a[i].inner`'s arrays) uses a stand-in too: `fieldPlace` records the
  element type each `a[i].f` argument read (`fs.elemReads`), and
  `writableArg`/`writtenArgs` take it through `elemStandIn` (root
  writable by `placeRoot`, slot required), give its slot the callee's
  `Post` and `reprove` it after the `ensures`; nothing is kept. A call
  that writes through a `&` record param given `a[i]` is fine (the
  callee re-proves the invariant; C passes `&a.data[i]`). cgen: `replace` copies the array struct (the buffer
  is shared) and swaps the element; `free`/`dropOf` use `arrDrop`, which
  drops each element (`tl_drop_E`, `tl_drop_rec_R`, a text's buffer)
  before freeing the buffer. Structural `==`/print of records holding
  such arrays works as for any array field.
- Arrays of arrays (`rows.go`): `arr(arr(int), n)` has elements
  `rowItem(inner)` = `Elem{RArr, "arr(int)"}` (the inner `Elem` in the
  `rowInner` registry, `innerOf`; `textItem` is the row of bytes, so
  texts are rows too). `arrElemOf` takes a lengthless `TArr` whose
  element is any array element but a fn (linear ones too: rows of texts,
  records, linear enums, trait objects, rows; a row element is a place
  like any `linElem`, and cgen's `arrDropAt` drops nested elements with
  depth-suffixed loop names); `elemOfRT` and
  `elemTypeArg` map both ways (so `vec[arr(int)]` instances work). Rows
  are linear elements (all of `linarr.go` applies). Their tracked
  contents depend on the row (`c.rows2D`): rows whose own contents are
  an int array (ints, fixed widths, u64, simple enums, and rows of texts,
  `textItem`'s contents being the texts' lengths; not texts' bytes) are
  **two-dimensional** (`dataSort` gives `static.SArr2Int`, `(Array Int
  (Array Int Int))`; `Sort.Is2D`, `ElemOf`/`ArrayOf` map to and from
  `SArrInt`): entry `i` is row `i`'s contents with its length at entry
  `-1` (`rowLenTerm`, printed `len(g[i])`; models hide `-1` in rows).
  Other rows keep **lengths only** (`SArrInt`, entry `i` = `len(a[i])`,
  each row read has fresh contents via `rowValue`). `readElem` gives a
  row `TyArr{inner, n, select(D, i)}` (n a fresh `len(g[i])` var equal
  to `rowLenTerm`) or `rowValue`; `elemIdx` of a `TyArr` is `rowEntry`
  (`store(data, -1, len)` for an int row, else the length);
  `fs.stored(a, vt)` gives a term of the right sort (`arr_push`,
  `replace`). `index` keeps the index of each 2-D row read in
  `fs.rowIdx`, and `storeIntoRow(ie, f, keep)` writes row `i` of the
  place `ie = g[i]` back as `f(row)` (a variable, rebound with `named`,
  or a record slot via `setSlots`, returning a `rowPlace` to
  `reprove`): used by `g[i][j] = v` (AssignIdxS), `replace(g[i], j, v)`
  (`replaceInRow`; `rowWrite` checks the root is not `view` and logs
  it) and `writtenArgs` for a row lent to a param with a `Post`
  (`store(post, -1, old len)`). `replace(g, i, r)` calls `storeRow`;
  record slots (`recSlots`' `addRows` with `rowsSort`, the syntactic
  twin of `rows2D`; `RecDef.Rows`) and generic instances carry the 2-D
  term. Writes through an element (`deepPlace`) change no length, so
  `computeWrites(.., true)` (`c.dataWrites`, `writesData`) skips them
  and decides whether lengths may change, `c.writes` counts them. A 2-D
  `&` param gets a `Post` when `writes` (sig.go), and `writtenArgs`
  assumes `keepLens(post, pre, n)` (`forall k :: 0 <= k < n ==>
  len(post[k]) == len(pre[k])`, guarded: unguarded, failing goals timed
  out) when not `writesData`; a `&` record written only deeply gets
  `recPost(.., rowsOnly)` (Post for its 2-D slots only; `PostIdx`
  entries may be nil). Loop havoc and `poisonAfter` add
  `rowWritesIn` (deep writes) and `havocRows` (fresh 2-D contents with
  `keepLens`, record invariants assumed) for roots not in `assignedIn`.
  Static: `sym.rows` marks an array of rows, `sym.grid` (set by
  `gridSym` outside generic instances (`inInstanceOf`, `RecDef.instance`),
  and by `dataSym` for 2-D lemma/spec params and ghosts) lets `conv` use
  the 2-D term as contents (`g`, `g[i]`, `g[i][j]`, `old(g)[i][j]`,
  `p.rows[i][j]`); otherwise `noRows` throws the opaque `rowsStatic`.
  `rowLenStatic` gives `len(g[i])` for both kinds. `specSort` takes
  `arr(arr(int))`/`arr(arr(Color))` (`SArr2Int`); `fs.contents` counts
  `s[i]` of 2-D static contents. cgen: `arrDrop` frees each row's buffer
  (any `RArr` element).
- Generics (`fn f[T: type](...)`): monomorphization at the AST level.
  A generic decl is never elaborated itself. Each call infers type
  arguments from the argument types (`bindTypeArgs`; `T`, `&T`,
  `arr(T, n)`) or takes them explicitly (`f[T = int]`). Type arguments
  are index-free (int, nat, bool, str, unit, enum, record, text or
  `arr(T)` without a length: in an instance (`isInstance`) an array type
  without a length is any length, a fresh universal in params
  (`lenless`) and an existential in results).
  `instantiate` clones the decl (`syntax.Instantiate`), names it
  `f[int]`, elaborates it, and queues it in `c.pending`. `Check` checks
  queued instances and appends them to `prog.Decls`, and cgen skips
  templates and emits instances as `ti_f_N` (`FnDecl.CName`, `CallE.CName`).
  So proofs and linearity are checked per instance, and an unused generic
  body is never checked. Errors get a note `in 'f[int]', needed at ...`.
- Bounds (`bounds.go`): `[T: Ord + Show]` parses to `StaticParam{Sort:
  "type", Bounds}` (`syntax.BoundNames`: Eq, Ord, Copy, Show; reserved as
  type names, as is `Self`, `noBoundName`). A lone trait `[T: Hash]` in a
  function's brackets parses as an index sort and `registerTraits` moves
  it to `TypeParams`; in a generic type's brackets every non-index sort
  is a bound. Unknown bound names are errors there.
  `capsOf` normalizes: Ord => Eq; only `Copy` makes the archetype
  copyable (texts and records also satisfy Eq/Ord/Show, records
  traits), so a `T: Ord` value is linear in the declaration's own
  check; traits go to `caps.traits`. `archLinear`/`archElem`/`archNote`
  add the note "'T' is only 'Ord' here, so its values must be used
  exactly once; add '+ Copy' to the bound (T: Ord + Copy) ... or take
  '&T'" to linearity errors on an archetype value (leaks, use after
  move, branch mismatch, temporaries, element moves/stores, `for x in
  a`); the LSP quick fix (`actions.go` `copyRe`, `addCopyBound`, keyed
  by `check.ArchCopyNote`) inserts ` + Copy` after the parameter's
  bounds. Generic code meant for linear types takes `&T` (copied at a
  copyable `T`) and drops with `free`. `genericCall`
  calls `checkBounds` (`satisfies` per type argument, with a "why" note)
  before `instantiate`. A generic with any bound (`bounded`) gets an
  *archetype* instance: `archetypes` registers per type parameter an
  `EnumDef{Arch: archInfo}` named `T@f` (no variants, no params, `Linear`
  unless Copy; `tyInvariants` nil), and `instantiateAs(.., root)` queues
  `f[T@f]` (`Sig.ArchRoot`; any instance whose key mentions `@` is
  `Sig.Arch`). Hooks: `==`/`!=` (Eq), `enumOrder` for `<`.. (Ord; also
  orders simple enums by tag), `print` (Show), `match` (never), `free`
  (always: `free(x)` drops a value of any type, a copyable one is a
  no-op, cgen `copyable`),
  `wantInt` note, `leakErr`/`usedUpErr` notes; each calls `needCap` or
  `archOf`. Arch instances are not appended to `prog.Decls` (nor `@`
  enum/record instances to `prog.Enums/Types`); their errors are cleaned
  (`archClean`/`archDisplay`: `T@f` shows as `T`, also in `tyString`,
  `shape`), and a concrete instance's error with the same position and
  position as an arch one is dropped (the same mistake at one type).
  Unbounded generics get no archetype. In an instance, or a trait's
  method or impl (`d.CName != "" || d.Trait != ""`), `elabSig` turns
  `&T` on a copied type (`c.copied`: scalars, non-linear enums) into `T`,
  and `genericCall` lets an argument for a `&T` parameter be copied
  (`borrowIn(.., copyOK)`), so `hash(5)` works for `x: &Self`.
- Traits (`traits.go`): `registerTraits` (before types) checks names
  (not a type, a built-in bound or `Self`; method names global,
  `c.methodOf`) and makes each method a template `m[Self: Tr]` with no
  body; `registerTraitMethods` puts them in `c.generics` (index -1, not
  in `prog.Decls`; `passSummaries` skips body-less generics).
  `registerImpls` (after spec fns, before signatures) checks each impl
  method (`d.For != nil`): known trait, a type from `implType` (no nat,
  arrays, refs), a method of the trait (`qualifiedMethod`: `fn hash` in
  `impl m.Hash` is `m.hash`), one impl per (trait, `implKey`) found by
  the position of its type (`c.impls`), every method present; it
  substitutes `Self`, renames the decl `m[T]` with `CName` `tm_..`, and
  keeps `Owner` only for records. Then `computeWrites` runs (keyed by
  `baseName`, so a method's impls and its template share one write set:
  the union), and after signatures `implSpecs` elaborates the trait's
  method at each impl's type (`c.implSpec`). `checkDecl` skips templates
  and starts an impl method with `implFits`: `refinesSig` (fnval.go, the
  function-value check, with trait wording) proves trait `requires` =>
  impl `requires` and impl `ensures` => trait `ensures`. `satisfies`
  holds for a trait when an impl exists or the archetype has the bound
  (`satisfiesTrait`). `genericCall` and `fnInstanceValue` dispatch after
  `checkBounds`: `traitImpl` gives the impl's Sig (e.CName = its CName)
  unless Self is an archetype, which instantiates the template (a
  body-less instance with the trait's contract; never compiled). The
  call graph (`buildGroups`) has an edge from a method call to every
  impl (`callTargets`). `instType` checks generic types' bounds
  (`checkTypeBounds`) for every written instance. Loader/rename: trait
  and method names are top-level names (`topNames`, `duplicates`); impl
  method names are not renamed, `Self` never is, bounds are.
- Contents specs in generics (`opaque.go`): in an instance of a generic
  function (`d.InstPos` set: `inInstanceOf`) or record (`RecDef.instance`,
  set in `recShell`), each top-level `&&` conjunct of a `requires`/
  `ensures` (`elabSig`), record invariant (`recInv`), loop invariant
  (`loopStmt`, `trackedClauses`) and `assert` is converted under
  `keepTracked`/`tryTracked`: a `fail` with `opaque` set drops it
  (neither proved nor assumed); any other error is reported. `opaque`
  comes from `throwIf` at the conversion sites: a `sym` with `opaque`
  (an array without `Data`: `fs.look`, `elabSig` params, `old x` of an
  untracked borrowed array, record fields from `opaqueFields` in
  `fieldSyms`, which now returns those leaves even without slots) or
  `opaqueVal` (an archetype enum value, `enumSym`), and every float in
  a static expression. Outside instances the same errors are plain.
  `Sig.EnsPos` lists the positions of the kept user `ensures` (the
  last `len(EnsPos)` of `Ens`; `passThrough` and `checkReturn` use it,
  never `len(d.Ensures)`), and `Sig.Dropped` makes `call` explain an
  unknown result as dropped contents specs. Sound: a dropped `ensures`
  or invariant gives fewer facts; a dropped `requires`/invariant asks
  less, but the same instance's body gets the same fewer facts.
- Hash/Eq agreement (`hashagree.go`): `hashAgreement` (after
  `buildGroups`) checks every impl of the trait `Hash` declared in
  `std/hash.tgn` (`Pos.File`, name `Hash` or `m.Hash`): no parameter
  type `holdsFloat` (records/enums through their fields), and its body
  and everything it may call (user fns, generic templates, every impl
  of a trait method via `callTargets`, visited once) calls only
  `pureBuiltins` (no input, clocks, random, files, sockets, channels),
  no extern fn, no function value (`x.f(..)` or an unknown name), and
  has no `select`. Errors name the call path.
- The hash as a static function (`hashspec.go`): `c.hashName`/
  `c.hashTrait` (set after `registerTraits` by `stdHashMethod`) name the
  std Hash method. For a key type with static values (`hashKey`: int,
  nat/fixed as `int`, bool, simple tagged enums, never archetypes) the
  hash is the UF `tg_hash@<key>` (displayed `hash[Self = T]`, arg sort
  int or bool). `call` assumes `result == UF(arg)` after a direct call
  of an impl (`hashFact`, from the substituted param and result types;
  sound by hashagree's determinism and `==` being term equality there).
  In static expressions `hash[Self = T](x)` converts through
  `sym.call` (`constSym` returns it for the method's name; `conv`'s
  CallE case); erased `infer` routes it to `staticOnly` (and `pure`
  allows it). A `T` that is an archetype is `throwIf(opaque)`; `x` is
  converted first, so untracked contents drop the clause. A spec fn or
  lemma argument whose contents sort differs from the parameter's is
  also opaque, except bool for int in an instance (below).
- Bools as ints in instances (`check/boolint.go`, `static/b2i.go`): in
  an instance of a generic, a static expression reads a bool where an
  int is expected as 0/1 and `arr(bool)` contents where `arr(int)`
  contents are expected as their int view (`coerceTo` -> `static.B2I`,
  op `b2i`): spec fn args (`specCall`), lemma contents args
  (`contentsArg`), `convAt`, the index and value of `a[i]`/`a[i := v]`,
  and the sides of `==`/`!=`. The mode travels with the lookup:
  `look(boolIntKey)` answers true in `fs.look` of an instance, in
  `elabSig`'s names when `inInstanceOf(d)` (`withBoolInt`) and in
  `recInv` of an instance record; ordinary code keeps the sort error.
  Injective, so sound like any instance clause (proved by the body,
  assumed by callers, same form). SMT: scalar `(tg_b2i b)`, contents
  `((_ map tg_b2i) a)` (Z3's array map: keeps models; a lambda made
  failing proofs `unknown`), `tg_b2i` declared by `b2iSupport`; `Check`
  first lowers `select(b2i(a), i)` to `b2i(select(a, i))` (`lowerB2I`).
  Prints as its argument; `Eval` passes it through. So the hash map's
  `hashmap_dom`/`hashmap_at` hold at bool keys and values.
- Lengths of text/array values in collections: `len(x)` of a non-array
  in a static expression is an opaque error (so a clause about
  `len(o.value)` or `len(m.vals[i])` is dropped at an int or record
  `V`). `vec_push`/`vec_pop`/`vec_try_pop`/`vec_replace`, `map_put`/
  `map_take`/`map_take_entry`/`map_remove` (through `map_put_new`,
  `map_insert_at`/`map_remove_at`, whose loop invariants carry
  `len(b[q])`), `hashmap_insert`/`_put`/`_take`/`_take_entry`/`_remove`
  (through `hashmap_add`/`hashmap_remove_entry`) state the values'
  lengths (rows' lengths are tracked in instances; contents are not:
  `sym.grid` is off there, DESIGN.md says why). A map/hashmap length
  clause guards on `m.keys[i] == k`, so text/record keys drop it; the
  user forms are `forall i :: .. r.keys[i] == k ==> len(r.vals[i]) ==
  len(v)` (plus an `exists` form in the hash map, which users cannot
  derive from `dom`) and `forall i :: .. m.keys[i] != k ==> exists j ::
  .. len(r.vals[j]) == len(m.vals[i])`. `map_put_new`'s key and value
  facts are separate conjuncts (a `&&` with an untracked value equality
  dropped the key facts too).
- The hash map (`std/hashmap.tgn`): `hashmap[K: Hash + Eq, V](n, c)`
  keeps dense entries `keys: arr(K, n)`, `vals: arr(V, n)` (pushed by
  inserts; a removal moves the last entry into the hole with
  `replace`/`arr_pop`), with `hs: arr(int, n)` (each key's hash) and
  `pos: arr(int, n)` (each entry's slot), behind `slots: arr(int, c)`
  (0 empty, -1 removed mark, i + 1 entry i; `n < c`). The invariant is
  `0 <= n < c <= 2^40` and three conjuncts guarded by `hashmap_private()
  ==> ..` (a nullary uninterpreted spec fn, true by the axiom
  `hashmap_private_def`, which only the file calls, at the start of
  every function that reads the invariant): `hashmap_table_ok(hs, pos,
  slots, n, c)` (an uninterpreted spec fn with the defining axiom
  `hashmap_table_def`, called only in the file: slots and entries
  correspond one to one, and every slot before an entry's slot on its
  probe sequence, over `hash_slot_of(hs[i], c)` and `hashmap_dist`, is
  nonzero), `forall i :: hs[i] == hash[Self = K](keys[i])` and
  `hashmap_distinct(keys, n)` (uninterpreted, `hashmap_distinct_def`;
  both dropped at untracked keys). Outside the file the guard is
  unknown, so a query satisfies those facts by taking it false: with
  them, two maps in one query timed out on wrong claims (Z3 makes every
  two arrays passed to an uninterpreted function (`table_ok`, `dom`,
  `at`) shared and compares them by extensionality, each comparison a
  fresh index that the hash `forall` and a one-to-one `forall` (which
  has finite models only for small `n`) turn into new terms; 13k
  `array-ext-ax` in 3 s). `tests/fail/hashmap_two_*.tgn` guard it. `hash_slot_of` is
  uninterpreted with `hash_slot_of_def`, called only in `hash_slot`,
  so `%` stays out of other queries. The table work needs only hashes,
  so it is in non-generic functions (`hashmap_free_slot`,
  `hashmap_link` (grows via `hashmap_table`, then links entry n),
  `hashmap_table`, `hashmap_unlink`), checked once per program instead
  of per instance and per bounded archetype; the generic ones
  (`hashmap_add`, `hashmap_remove_entry`, `hashmap_find`, ...) only move
  keys/values and (de)construct. Hiding the table behind the predicate
  keeps users' queries quantifier-light (a wrong claim gets a
  counterexample). The public contracts speak of the uninterpreted
  `hashmap_dom(keys, n)` (key set, `arr(bool)`) and
  `hashmap_at(keys, vals, n)` (values), linked by the axioms
  `hashmap_dom_def` / `hashmap_at_def` (requires `hashmap_distinct`) and the
  lemmas `hashmap_dom_add` / `hashmap_dom_del` (extensionality steps
  for an added entry and for swap-with-last), so sizes are exact
  (`(p == n) == dom(m)[k]`) wherever dom is kept. Keys go in by value
  and lookups take `&K` (`m.keys[e] == k` compares in place: `placeArg`
  restores the outer `placeOK` after a nested comparison in the index).
- Default methods (`traits.go`): a trait method with a body (the parser
  allows `{`/`=` in a trait; `decreases` only with a body) keeps it in
  `traitDef.defaults`, its template gets `Body`/`Decreases` nil.
  `desugarTry`/`addTextPrelude` walk trait methods too
  (`withTraitMethods`). `addDefaults` (start of `registerImpls`) appends
  to `prog.Decls`, per impl block (grouped by `For.TPos()`) lacking the
  method, a clone with the block's `Trait`/`For`/`ImplParams`/`Owner`,
  processed like a written method; `c.defaultCopies` marks them
  (`implSpecs` and `implInstance` skip their refinement: same
  contract). `checkDefaults` checks each default once as a root
  archetype instance of a generic `m@default[Self: Tr]` (index -1; `For`
  set so `checkDecl` does not skip it); errors of the concrete copies go
  through the instance dedupe (`archSeen`) with a `noteDefault` note.
  `guard` drops an error equal (position, message) to one already
  reported (a trait's signature elaborated per copy).
- Supertraits (`TraitDecl.Supers`, parsed `trait A: B + Eq {`):
  `checkSupers` (known trait or built-in bound, no cycle);
  `boundClosure` expands bounds transitively and `newArch` builds an
  archetype's caps from it, so `T: Sub` has Super's methods (and
  `Eq`/`Copy` from a built-in super). `implSupers` (end of
  `registerImpls`) requires `satisfies(ty, super)` for every concrete
  impl (`needSupers`); generic impls in `checkGenericImpls`.
- Generic impls (`genimpl.go`; `impl[T: B] Tr for g[T]`: parser
  `ImplBlock.TypeParams`, copied to each method's `FnDecl.ImplParams`;
  rename treats them as type parameters): `registerGenImpl` requires
  `For` to be a generic type applied to arguments mentioning every
  parameter, makes the method `Instantiate(d, Self: For)` with
  `TypeParams = ImplParams`, named `m[g[T]]`, kept in `prog.Decls[i]`
  (a template: `checkProgram` skips it, cgen too; one call-graph node,
  `callTargets` includes it), and records a `genImpl` (`pattern`,
  `params`, `label` naming archetypes `T@implN`) in `c.genImpls[tr]`.
  `matchPat` matches a pattern against a resolved type through
  `instanceOf` (an instance's `Generic`/`TypeArgs`); `genImplFor` finds
  the impl, `genImplBounds` checks bindings against bounds
  (`satisfiesTrait` uses both). `traitImpl(d, self, pos)` calls
  `implInstance` (under `c.mu`, like `instantiateAs`): `Instantiate` with
  the bindings, name `m[key]`, `tm_` CName, `elabSig` with the template's
  index (shared group), `c.implSpec` for `implFits` (read under
  `c.mu.RLock`), registered in `c.insts` too (a template instance at the
  same archetype key returns it: recursion in the root check knows the
  impl's own contract) and queued in `c.pending`. `checkGenericImpls`
  (after bounded generics) makes archetypes, resolves Self, checks
  supertraits and queues each method as a root instance. `coherence`
  rejects generic/generic overlaps (`unifyPats`: first-order unification
  with renamed variables and an occurs check) and concrete impls a
  pattern matches, ignoring bounds.
- Trait objects (`dyn.go`; `cgen/dyn.go`): `dyn Tr` resolves (in
  `resolveType`, so anywhere a type is resolved) to an `EnumDef` named
  `"dyn Tr"` made by `dynDef` (`Dyn` = the trait, no variants, no
  indices, `Linear`), after `objectSafe` checked every method of
  `dynTraits(tr)` (the trait and its trait supertraits, `boundClosure`
  minus built-in bounds): first parameter `Self`/`&Self`, no other
  `Self`, no type parameters. So a value is a `TyEnum{Lin: true}` and
  every enum rule applies (moves, leaks, `free`, borrows, payloads,
  fields, `var`, type arguments: `option[dyn Tr]`); the operations an
  opaque value lacks are rejected where enums would allow them:
  `tyInvariants`/`enumSym` give nothing (no variants would be `false`),
  `match` (`dynMatchErr`), `structural` (no Eq/Show, so `==`, print,
  f-text, `expect_eq`; `needStruct` words it), `satisfies` (no built-in
  bound), `msgOf`,
  lemma params, `impl Tr for dyn Tr` for a trait in `dynTraits`
  (`dynImplType`). `satisfiesTrait` holds for the traits in
  `dynTraits`. A method call with Self = dyn goes through `genericCall`
  like an archetype's: `traitImpl` finds no impl, the body-less template
  is instantiated (the trait's contract; `checkProgram` never appends
  such an instance to `prog.Decls`) and `dynCall` sets `CallE.Dyn` (slot
  in `dynLayout`, rejects `spawn`); `fnInstanceValue` rejects it as a
  value. `dynLayout(tr)` (memoized under `c.dynMu`) lists the methods of
  `dynTraits(tr)` in declaration order, each instantiated at Self = dyn
  for its C shape (`syntax.DynMethod`: param/result `RType`s after Self,
  `Consume` for `Self` by value). `dynPack` (`call` sees a `CallE` named
  `dyn Tr`) infers (moves) the value, rejects a trait object and
  untypeable values, requires `satisfiesTrait` for each of `dynTraits`,
  and records per table entry the impl's `CName` from `traitImpl`
  (`""` for an archetype: that instance is never compiled) in
  `CallE.DynPack`. `rtOf` gives `RDyn{Name: trait}`. cgen: `tl_dyn {
  void *box; void (*const *vt)(void); }` (prelude), `vtable` emits once
  per (trait, type key) into `g.thunks` a drop entry `tlvd_` (load, free
  the box, `dropRT` the value) and per method `tlvm_K_i(void *p, args)`
  (load the value, free the box if `Consume`, call the impl), and the
  table `tlvt_K`; packing mallocs the box; a call casts `vt[slot]` to
  `RET (*)(void *, P..)`; `free`/`dropOf` call `tl_dyn_drop`. The LSP
  treats `dyn` as a built-in word, so `Shape` in `dyn Shape` is a use
  of the trait.
- Indices through `T` (`passthru.go`): before bodies are checked,
  `passSummaries` analyses every generic body (syntactically, a
  deterministic fixpoint over recursion) for what each result can be: a
  parameter, a payload/field of one, or a constructor of these, under
  guards (`match` on a parameter: tag (in)equalities; an `if` whose
  condition is over parameters/literals: the condition). Unknown paths
  become "anything under this guard". `instantiate` turns the summary into
  `Ens` clauses before the user's (`Sig.Inferred` counts them) for results
  whose declared type mentions a type parameter. They are verified by the
  instance's body like any `ensures`, so a wrong summary is an error,
  never unsound. Dropping a guard or a constructor part only weakens a
  claim; dropping an alternative would not, so then the whole result
  gets no fact.
- Generic types (`gentype.go`): `enum option[T: type]` / `type pair[A:
  type, B: type]` are templates (`c.genEnums`, `c.genRecs`, variant names
  in `c.genVariants`). `resolveType` rewrites `option[int]` (`TNamed.TypeArgs`)
  to the instance name `option[int]` (a TNamed with no TypeArgs) and
  `instType` creates it: clone (`syntax.InstantiateEnum/Type`), resolve
  nested uses, `elabEnumAs(.., instance)` without global variant entries,
  then `putNew` into the locked `c.enums`/`c.recs` tables. Signatures,
  fields and annotations are resolved *in place* because cgen reads them.
  A field or payload whose declared type is a type parameter has its
  holes promoted to trailing indices of the instance (`promote`,
  `EnumDef.Extra`/`RecDef.Extra`): `Some(3)` is `option[int](Some, 3)`.
  They are never written (`namedType` fills them from `bare`), and a
  variant without the field leaves them free (`constructPre`). Every
  hole is promoted, contents too (a text's bytes, a held enum's slots:
  nothing writes them in place); an array or record held as `T` has
  slots already (`enumSlots`/`recSlots` run on the instance's resolved
  fields, so `Some(a)` of `option[arr(int)]` keeps `a`); passthru's
  `tyEq` states a text's or array's length only (`hasIndex` counts
  arrays). `checkTypeArg` accepts int/nat/bool/str/float, enums, records,
  `text`, function types (`fnTypeArg`) and `arr(T)` without a length (`typeArg` maps a `TyArr` of
  `textElem` to `text`, any other to `arr(T)`; `satisfies` gives texts
  and arrays no bound; an instance using `T = arr(int)` as an array
  element is an array of arrays, one with `T = arr(text)` is
  `arrElemOf`'s rows error, positioned at the `T` by `syntax.atPos`);
  linearity of an instance comes from its fields (`enumBody`'s
  `isLinear`; `group.go`'s `linTE` for uses inside a type group).
  Constructors bind T from the payload (`bindTypeArgs`, `bindNamed`) or
  from `fs.want`, the expected enum instance passed by `inferWant` through
  results, arguments, lets, assignments and fields. In static
  expressions `o.value` names a promoted *scalar* payload (`enumSym` ->
  `payloadIdx`: a field whose template type is a type parameter and
  whose instance type is int/bool/float/simple enum with its index one
  of the promoted params; `sym.payload`, tagged enums too), so
  `ensures o != None ==> o.value == m.vals[i]` works; a T-typed field
  without one (record, archetype, two variants naming different
  payloads alike) is in `sym.opaqueIdx`, which `conv` throws as opaque
  (dropped in instances, an error elsewhere); array and text payloads
  go through `sym.fields` (`payloadSyms`, tried first in `convField`).
- Expected indices (`expect`, `fs.wantIdx`): `inferExpect` carries the
  expected enum's indices with `fs.want` where the context fixes them:
  the function's result type (`expectTy`, minus indices over
  `Sig.RetVars`) and `let`/`var` annotations (`annotExpect`: every index
  written as a static expression), passed on through blocks, `if`,
  `match` and `select` (`fs.expected()`). `constructPre` uses them only
  for indices still unsolved after the fields and `solveWhere`, then
  proves the `where` with them, so `PFail(e)` in a `-> pval(i, n)` body
  needs no `[i = i, n = n]`. Arguments, fields and assignments pass no
  indices (`inferWant` clears them). Instances are appended
  to `prog.Enums/Types`; cgen orders enums by dependency and makes names
  C-safe with `cid`.
- Loops (`loop.go`): a `var` binding is `mutable`, and its `ty` is the
  type of its *current* value (SSA style), so `x = e` sets `b.ty`.
  `fs.branches` snapshots vars before each path and joins the results with
  `ite`. `while` proves the invariants on entry, havocs every var assigned
  in the body (`assignedIn`, `havoc` via `elemValue`) and assumes the
  invariants. It then checks the body under the condition, re-proves the
  invariants and the `decreases` step, and drops the body's facts and
  types, keeping `!cond`. The body may not change the consumed state of
  outside linear values (`loopLinear`; a var array used up and refilled
  in one iteration is fine). A var reassigned in the body (`reassignedIn`)
  that holds an array gets a fresh length and contents at the head.
- `for i in lo..hi invariant I { body }` (`syntax.ForS`, `forLoop`):
  lo and hi are inferred once, then `i` is bound (`binding.counter`:
  immutable, `assign` says so) in a scope around the body and
  `loopStmt`, shared with `while`, runs with a `forCtr`: entry proves
  `I` with `i = lo`; the head makes `i` fresh with `lo <= i <= max(lo,
  hi)`; the condition is `i < hi`; `l.end` (body end and `continue`)
  proves `I` with `i` set to `i + 1`; no measure proof (it is `hi - i`,
  always shrinking); the normal exit assumes `i == max(lo, hi)`. `l.end`
  converts invariants in the loop's outer scope (`l.scope`), so a name
  shadowed in the body at a `continue` still means the outer one. cgen
  emits `{ lo_N = lo; hi_N = hi; for (i = lo_N; i < hi_N; i++) { ... } }`.
  `in` is not a keyword (the parser checks the identifier), `..` is a
  token. `rev` and `step k` (contextual identifiers after `hi`, in that
  order; `ForS.Rev/Step`): `k` is inferred after lo/hi and proved `> 0`;
  `rangeBounds` (`forin.go`) gives the `forCtr` its start (`lo`, or
  `hi - 1` with rev), head fact (`lo <= i && (i == lo || i < hi + k)`,
  or `i <= hi - 1 && (i == hi - 1 || i > lo - 1 - k)`, plus `(i - lo) %
  k == 0` / `(hi - 1 - i) % k == 0` only for a literal `k > 1`),
  condition (`i < hi` / `i >= lo`), next value (`i + k` / `i - k`) and
  note texts; `exact` (the `i == max(lo, hi)` exit) only for plain
  ranges, else the exit is `!cond`. cgen: `if (lo < hi) for (i = start;
  ; i = i +/- k) { body; cont:; if (distance-left <= k) break; }` with
  the distance computed in `uint64_t`, so no counter overflow.
- `for x in a` / `for i, x in a` (`ForS.Iter`, `Elem`, `ElemPos`; parsed
  when no `..` follows the first expression): `desugarFors`
  (`forin.go`, run first in `desugarTry`'s per-decl loop, so it covers
  closures and generic templates before cloning) sets `Lo = 0`, `Hi =
  len(clone(a))`, names a missing index `index of x` (unwritable; its
  `recordBind` is skipped) and prepends `let x = clone(a)[i];` to the
  body; Lo != nil marks it done. `forIn` (start of `forLoop`) requires
  `a` to be a place (`placeExpr`: var or field path), an array/text
  (`TyArr`) whose elements are not linear (`linElem`), and its root not
  in `reassignedIn(body)` (len was read once). Writes into `a` in the
  body are fine (x was read first); using `a` up is `loopLinear`'s
  error. fmt prints `Iter` (never sees the desugaring).
- `for x in l` / `for i, x in l` over a list (`forList`, forin.go):
  `forIn` sends a linear enum there (the type decides, so this rewrite
  is at check time). `listShape`: two variants, one without fields, one
  with exactly two fields, one of the enum's own type (tail) and one not
  (the element); else "is not shaped like one". Rejects `rev`/`step`
  and a root in `reassignedIn(body)`. The first time it drops
  desugarFors' `let x = l[i];` and replaces `ForS.Body` with `match
  x?rest { Nil => { break; } Cons(x, x?tail) => { x?rest = x?tail;
  ExprS(user body) } }` and sets `ForS.Cursor` (a second check of the
  node reuses it; afterwards it reports a non-unit user body by its
  `RT`). The cursor `x?rest` is a hidden borrowed, lent, mutable binding
  of the iterated place's type (`borrowAny(s.Iter)`, so `l` is never
  moved); its `loan` is the root's `loan` when the root is lent, else
  the root itself. `binding.loan` (nil: lent for the whole call)
  flows through borrowed `match`es and `var`s like `lent`; `assign`
  rejects setting a borrowing var to a source whose loan is set and
  differs from the var's ("'x' points into 'l', which a 'for' loop
  borrows only while it runs"), so nothing into an owned `l` outlives
  the loop. It runs `loopStmt` with a `forCtr` (`i` from 0, `cond`
  true, `next` i + 1, so `continue` steps it and the Nil arm's `break`
  is the only normal exit). `listLength` asks the solver whether a
  declared int index `n` has `Nil ==> n == 0` and `Cons ==> n ==
  tail.n + 1` (`variantFacts`, `fs.valid`); then the head fact is `i +
  x?rest.n == n0 && x?rest.n >= 0` (`n0` = l's index at the start;
  true of every list by induction, not proved per loop), which gives
  `i < n0` in the body and `i == n0` at the break. Without it the loop
  is partial (an error in a lemma). The element binds as a borrowed
  match field (`view`, read-only if linear). cgen: `{ T cur = l; for
  (int64_t i = 0; ; i++) { body; cont:; } } brk:;`. A hidden index
  (`index of x`, `hiddenIndex`) gets the note "the next iteration takes
  the next element".
- `break`/`continue` (`fs.jump`, `fs.loop` = `loopCtx`): `checkJumps`
  first rejects them outside loops, inside expressions and before dead
  code. A `break` records `exitState` (the facts `fs.hyps[l.mark:]` and
  every var's type), a `continue` proves the invariant and the measure
  step; both check body-local linear values are used up and
  `loopLinear`, then assume `false` and set `fs.dead`. `fs.branches`
  skips dead paths in the consumption check (and `block` skips leak
  checks when dead). After the loop a fresh `exit` var in `0..k` picks
  the normal exit (`!cond`) or break `i` (its facts), and var types are
  joined with `ite(exit == i, ...)`. cgen emits `goto tl_brk_N` /
  `goto tl_cont_N` (a `match` is a C `switch`).
- Var arrays: `var a = arr_new(..)` is linear and mutable. `a = e` needs
  `a` already consumed (after `e` is checked, so `a = grow(a)` works),
  then un-consumes it (`fs.refilled` keeps the position). `fs.branches`
  compares whole consumed sets, so refilling on one path only is caught.
- List vars (`loop.go`): `var cur = l` with a linear enum works like a
  var array (`varElem`; leak on reassign, `fs.refilled`, `loopLinear`),
  and `havoc` gives it fresh indices named `cur.n` plus `tyInvariants`.
  `var p = l` from a *lent* borrowed binding (`binding.lent`: a `&`
  param, a field of a borrowed match on a lent binding, or another such
  var; `borrowedSource`) makes a borrowing var: `borrowed` and `lent`,
  reassignable only from lent bindings, never moved. Sound because what a
  `&` param reaches lives for the whole call. `cur.n` in static positions
  is `conv`'s `FieldE` case (`sym.idx` from `enumSym`); at runtime it is
  an error. `x == V` / `x != V` for a non-simple enum var and a
  payload-free variant is `fs.tagTest`: borrows `x`, gives a fresh bool
  `is` with `is ⇒ facts(V)` and `!is ⇒ ∨ facts(W)` (`variantFacts`:
  `where` plus payload invariants, also used by `match` for its tag);
  cgen emits `->tag` for boxed enums.
- Record vars (`loop.go`): `varElem` accepts `TyRec`, so `var v =
  vec_new(0); v = vec_push(v, x);` works like a var array (leak on
  reassign, `fs.refilled`, `loopLinear`). `havoc` of a *reassigned*
  record var gives every index fresh (`v.n`, `v.c`) plus fresh slots and
  `tyInvariants`; one only written through fields gets fresh slots.
  `varElem` accepts `TyChan` too: an endpoint `var` is linear like an
  array (`kindWord` "channel endpoint", close-first note on reassign),
  `shape` keeps counted and uncounted apart (`sender[int](_)`), and
  `havoc` gives a counted one a fresh `len(tx) >= 0`, so `tx = put(tx,
  x)` runs in a loop with `len(tx)` in the invariant.
  `recSym` (`slots.go`) is a record's static meaning: `fields` (slot
  contents) and `idx` (declared indices by name, not `Extra`), so `v.n`
  works in static positions through `conv`'s `FieldE` case
  (`convField` returns false for a one-part path that names an index)
  and in `assert` through `infer`'s `FieldE` case (there a real field of
  the same name wins; in `conv` the index does), and at runtime `fieldPlace` says "'v.n' is an index
  of 'v'". `named` renames fresh record indices and slots made by a
  `let`/`var`/assignment to `v.n`, `v.data`. A var cannot borrow a
  record (no `borrowedSource` for records: "cannot move borrowed").
- Stacks (`cgen/stack.go`): C `main` runs `tf_main` via `swapcontext` on
  an `mmap(MAP_NORESERVE)` stack of `TYGIN_STACK` bytes (default 1G,
  guard page, SIGSEGV handler on a sigaltstack prints "stack overflow");
  the runtime gives the main task that size and spawned tasks
  `TYGIN_TASK_STACK` (64M; `tlrt_spawn_on`). gcc/clang `-O2` turn tail
  calls and `1 + f(t)` accumulations into loops (owned `match` frees the
  node before the arm, so arms can end in tail calls); `Cons(h, f(t))` is
  not a tail call (about 32 bytes of stack per element). Under ASan
  (`TL_ASAN`, `TL_ASAN_DO`) every stack switch, main's and the
  runtime's, is announced with `__sanitizer_start/finish_switch_fiber`
  (a task resumed on another worker re-reads `tlrt_me()` and records
  that worker's stack in `abot`/`asize`); without it the fast unwinder
  gives mallocs on our stacks empty traces and LeakSanitizer drops
  their leaks.
- Overflow mode: `fs.noOverflow` runs after each runtime `+ - * / % <<` and
  unary `-` (not in lemmas, or when `fs.erased > 0`: asserts and lemma
  args). It assumes int64 ranges for the operands and for `runtimeInts` of
  every binding in scope, proves the result's range, and then keeps that
  range as a fact. The mode is per operation, by the file its position is
  in (`checker.overflowModeAt`): `check.CheckOverflow` (`--check-overflow`)
  means error everywhere, `check.NoCheckOverflow` (`--no-check-overflow`)
  off everywhere, `check.WarnOverflow` (`--warn-overflow`) warn
  everywhere (the CLI and `tygin lsp` reject more than one of the three:
  `overflowFlagsClash`), else the file's header line `overflow
  off|warn|check` (`Program.Overflow`, parsed with `import`/`link` as a
  contextual word, merged by the loader into `Program.OverflowFiles`
  keyed by `Pos.File`; a program from `syntax.Parse` alone uses its own
  `Overflow` for file ""; printed back by fmt), else **check**, the
  default: a failed proof is an error. In warn mode `fs.warning` makes
  it a `diag.Error{Warning: true}` (assumed afterwards like an error,
  not counted towards `MaxErrors`). `check.Check` and `CheckWithInfo`
  return errors only; `CheckWarn` and `Info.Warnings` return the
  (de-duplicated, `diag.Split`) warnings, which cmd/tygin prints (three
  in full, then a count, never failing) and the LSP publishes with
  severity 2. The repository writes no `overflow check` lines (the
  default; deleted when it became one, DESIGN.md says why; only
  `tests/fail/overflow_check_header.tgn` keeps one); 18 `examples/`
  files and the docs/skill blocks whose arithmetic is unbounded on
  purpose say `overflow off`, as do `tests/fail` cases where overflow is
  beside the point. `tests/warn/*.tgn` (header `// warn: TEXT` that
  `tygin check` must print, optional `// flags:` on line 2 and `// not:
  TEXT`) say `overflow warn` or use `--warn-overflow`;
  `tests/fail/overflow_default.tgn` is the header-less error.
- Fixed-width integers (`check/fixed.go`, `cgen/fixed.go`,
  `syntax/fixed.go`): `u8 u16 u32 i8 i16 i32` parse (in type position
  only, not keywords; `u8(..)` is a parse error) to `syntax.TNat{Fixed}`,
  so every place that handles `nat` handles them, with `natRange` giving
  the range instead of `>= 0`: param `Hyps`, result `Ens`, field
  `FieldDef.Hyps` (+ `Fixed` for messages), `checkAnnot`, `var`
  (`binding.nat` is the `*TNat`: proved on assignment, assumed at loop
  havoc). Values are plain `TyInt`, so arithmetic is mathematical and
  mixes with int; `TyInt.Fixed` only remembers the width a value was
  received as (param, result, field, element via `index`/`elemValue`,
  `to_W`/`wrap_W`, a read of a fixed-width `var`; kept by `substTy` and
  an `if` join of equal widths; arithmetic gives ""), so `varStmt`
  makes a plain `var m = px[0]` a `u8` (`binding.nat`, with
  `natInferred` for the message "'m' is a u8 (from its initial value)").
  Arrays carry the width
  in `Elem{RInt, Name: "u8"}` (`elemOf`, `elemName`, `fixedElem`): reads
  (`index`, `elemValue`, `try_get`) assume the range; writes (`a[i] =
  v`, `writeField`, `try_set`, `arr_new`, scalar `send`) go through
  `fitsElem`, which proves it. `arr_new` takes the width from
  `arr_new[T = u8]` (`arrNewWidth`; static args are read before
  `arity`) or from `fs.want == "arr(u8)"` (`annotWant` of an annotated
  `let`, `wantOf(TyArr)` for args/results). Generic inference
  (`bindTypeArgs`' `record`) lets a scalar `int` agree with a `TNat`
  binding (explicit `T = u8` or from `arr(u8)`); `explicitTypeArg` reads
  `T = u8`; `elemTypeArg` gives `TNat`. `to_u8(x)` proves the range and
  is `x`; `wrap_u8(x)` is the static term `static.Wrap` (`x mod 256`,
  `(x + 128) mod 256 - 128` for i8; prints as `wrap_u8(x)`). Both are
  pure: `pure` allows them in asserts, lemmas may call them (no proof in
  erased code), and `conv` maps them (`fixedStatic`: `to_W(x)` is `x`).
  cgen: a scalar is
  `int64_t` everywhere (ctype ignores `RType.Name` on `RInt`; `mangle`
  gives `i`, so tuples and fn types are unchanged); `stype` gives the
  narrow C type for array elements (`tl_arr_wu8`, `mangle` "aw"+name),
  record and payload fields (`g.narrow` for payloads, `narrowField`
  for records) and extern fn params/results. Every read of narrow
  storage converts to `int64_t` (`IndexE`, `FieldE`, `let T { .. }`,
  match binds), so no arithmetic runs in a narrow or unsigned C type;
  `wrap_u8` is `(int64_t)(uint8_t)(x)`.
- u64 (`check/u64.go`, `static/u64.go`; `syntax.TU64`, `RU64`, C
  `uint64_t`, mangle `U`, `tl_arr_U`): a value kind of its own,
  `TyU64{Idx}` with a math-int term in `0..2^64-1` (the range is a
  hyp/ens/elem fact like a `u8`'s; `u64Elem` is an SArrInt element,
  `slotElem` tracks it in records). Never mixed with `TyInt` at run
  time (`u64Operand`, `matchTy`/`argMatch`/`assign` notes); erased code
  (`binary` under `fs.erased`) treats it as an int. Literals:
  `IntE.Wide` (2^63..2^64-1, bits in `Val`, `static.Big` in `conv`) is
  always u64; a constant int with a non-negative term is accepted where
  a u64 is expected (`asU64`, `coerceU64` sets the RT), `fs.want ==
  "u64"` types small literals, and `binary` infers a literal operand
  after the other with `wantOf(other)`. `u64Binary`: `== != < <= > >=`
  on terms; `+ - * <<` through `u64Result` (check/warn: prove the range
  with `prove`/`fs.warning`, then assume it; off: the term is
  `Wrap("wrap_u64", math)`); BinE nodes under `wrap_u64(e)` are marked
  in `fs.wrapping` (`markWrapping`, through `+ - * <<` only) and skip
  the check; `/ %` prove the divisor, `& | ^` use `BitBin`, `~x` is
  `U64Max - x`, shifts prove the amount (int or u64) in `0..63`. Unary
  `-` is an error. `to_u64(int)` proves `>= 0`, `to_int(u64)` (float.go
  dispatches) proves `<= 2^63 - 1`. Indices may be u64 (`wantIndex`).
  `std/hash` has `impl Hash for u64` (low 63 bits; `hashKey`). cgen:
  wide/u64 literals `UINT64_C(..)`, shifts on `uint64_t`, print/f-text
  via `PRIu64`, `to_int` a cast, `tl_expect_u64`. `u64(e)` is `TU64{Idx}`
  (parser, clone, rename, fmt; params/results/tuple parts/`checkAnnot`/
  record fields mirror `int(e)` and add `u64Range`). `parse_u64(t)`
  (prelude `maybe_u64 { NotU64, IsU64(value: u64) }`; `tl_parse_u64`:
  digits only, `UINT64_MAX` limit, no sign) and `u64_to_text(x)`
  (`tl_u64_to_text`, 1..20 bytes) are text built-ins (`textBuiltin`);
  `to_float(u)` is `float.go`'s `to_float` on the term.
- Bitwise operators (`check/bits.go`, `static/bits.go`): `& | ^ << >>`
  are binary ops (`syntax.Precedence`, shared with the formatter: Rust's
  order, `|` 4 < `^` 5 < `&` 6 < `<< >>` 7 < `+ -` 8 < `* / %` 9, above
  comparisons 3), `~` is unary; `&` and `|` are infix only after an
  operand, so borrows (types) and closures (operand start) never clash
  (the LSP's `endsOperand` makes the same split). Hex/binary literals
  (`0xff`, `0b1010`) are lexed to decimal `Text` with `Raw` kept for
  fmt. `binary` sends them to `bitBinary` (bools get `bitBoolNote`,
  floats `floatBinary`'s error); shifts prove `0 <= k < 64`; `<<` goes
  through `noOverflow`, the rest only assume int64 under
  `--check-overflow` (`inRange`; not in the default check mode). Terms: `static.BitBin`/`BitNot`
  (constant-folded, also by `rebuild`), App ops `& | ^ ~ << >>`. SMT
  (`bitSMT`): no bit-vectors (int2bv timed out at 10 s on `0 <= x & y
  <= y`); `~x = -x - 1`; shifts `x * 2^k` / `div x 2^k` (literal `k`,
  else the define-fun `tg_pow2`); `x & m` with a literal `m` is exact
  (`maskSMT`: per run of ones `mod x 2^j - mod x 2^i`; negative `m` is
  `x - (x & ~m)`); `|`/`^` are `x + y - (x&y)` / `x + y - 2(x&y)`; `&`
  of two non-literals is the UF `tg_band` (operands sorted), and
  `Check` adds `bitSupport`: its declaration and `bandFacts` for every
  pair applied in the query (not under a quantifier binding its
  operands): signs, `r <= x` / `r <= y`, `x & x`, 0/-1, int64 closure
  of `&`, `|`, `^`. `Eval` computes them in int64. Bit-vector retry
  (`static/bitvec.go`): `Check` asks a query that `needsBits` (tg_band
  or tg_pow2 in it) and was not proved again (`bitRetry`): the goal,
  `skolem`ized (positive `forall`s get fresh `.skN` vars), and the
  hyps in its cone (sharing vars transitively) that `bvOK` accepts
  (ints, bools, `+ - *`, div/mod, bit ops, wrap_W, ite, comparisons,
  connectives; others are dropped and make a sat answer unusable) are
  encoded (`bvEnc.enc`) over `(_ BitVec W)`, W = `bwidth` + 1 so no
  subterm overflows, under conditions C (`e.conds`: every int var in
  `-2^63 .. 2^64 - 1`, non-literal shift amounts in 0..63, non-literal
  divisors nonzero), asserted in the BV query. Unsat: Valid if the
  integer query `hyps ⊢ C` (else `hyps ⊢ goal || C`) is; otherwise
  Invalid with the model `{static.BitsRange}` (proveWhy prints
  `bitsRangeNote` instead of a counterexample). Sat with nothing
  dropped: the BV model (`bvValue`, signed) is a real counterexample.
  Else the main answer stands. The script goes through `answer`
  (canonical names, both caches). `check/bits.go`'s `bitOperands`
  assumes int64 for every non-literal operand of a runtime `& | ^ ~ <<
  >>` (not ghost/erased, not `overflow off`). cgen: `<<` on
  `uint64_t`, `>>` as `x < 0 ? ~(~x >> k) : x >> k` in a statement
  expression (`sx_N`, `sk_N`), so no UB or implementation-defined shift.
- Array contents: int/bool arrays carry `TyArr.Data` (an SMT array term).
  `a[i]` reads `select`, `a[i] = v` rebinds the array to `store`, and
  `arr_new` gives `const`. Which elements are tracked is `c.dataSort`
  (`types.go`): int (and fixed widths, text bytes), bool, and *simple
  enums* (`c.tagElem`: tag-indexed, no payloads, read from the
  declaration so it works on shells before payloads are elaborated),
  whose contents are an SMT int array of tags. `fs.readElem` builds a
  read (`TyEnum{E, [select]}` plus the tag range via `tyInvariants`,
  also for `arr_pop`); `elemIdx` is the stored term of a value (an
  int/bool index or a simple enum's tag) for `store`/`const`/`try_set`/
  `arr_push`/slot writes and `justValue`. In erased code
  `fs.tagsAsInts` lets `binary` compare a simple enum with an int (a
  ghost's or `old(a)`'s element is a `TyInt` from `staticOnly`).
  `c.markElems` gives an enum array's contents vars (params, `named`,
  call rebinding, havoc, record slots) the variant names, and
  `formatModel`'s `tagArray` shows `[1: Blue, others: Red]`. str,
  float, record, text and payload-enum arrays stay untracked (`Data`
  nil: fresh reads via `elemValue`). A borrowed array param has a universal for its
  contents on entry and, if `c.writes` says the function may write it
  (`computeWrites`, a syntactic fixed point), `ParamSig.Post`. The callee
  assumes `Post == final contents` before proving `ensures`, and the caller
  rebinds the argument to fresh contents. In `ensures` and in the body,
  `old(a)` is the entry contents (`"old a"` in `fs.look`). `slice(a, i, j)`
  (`text.go`, arrays and texts, `a` borrowed) gives contents `r`, a fresh
  var with the guarded `forall k :: 0 <= k < j - i ==> r[k] == a[i + k]`
  (`sliceData`; `r == a` when `i` is the literal 0). Keep the guard: an
  unguarded or lambda form makes the incremental z3 answer `unknown` at
  the timeout for failing proofs. cgen: `malloc` + `memcpy` for arrays. Arrays are in
  `fs.mutables()`, so joins and loop havoc cover them. Erased code
  (`fs.erased > 0`) cannot write arrays or assign vars, and a loop
  condition cannot write arrays (`fs.wrote`, a log of written bindings).
- Contents through records (`slots.go`): every int/bool/simple-enum array inside a
  record (own fields, and nested through record fields: `"book.limits"`,
  also through a generic record instance, which `recSlots` resolves
  early with `resolveType` so `r.m.keys` of `m: map[int, int]` is a slot)
  gets a *slot*, an extra trailing index (`RecDef.Slots/Paths`, counted
  in `Extra`; `recSlots` runs after `linearity`, before any field or
  payload is elaborated). `recBody` puts the slot in place of the data
  hole, so `p.items[i]` is `select(slot, i)`. Record invariants are
  elaborated after spec fns (`recInv`, `c.lateInv`) and see array fields
  by name (`fieldSyms`; `sym.fields` also gives `p.items`, `len(p.items)`
  and `old(p.items)` in static expressions). *Frozen* slots
  (`RecDef.Frozen`, also in `Slots`, not in `Paths`) hold what cannot
  change in place: the length of an `arr(int)` field (`"items.len"`,
  shown `len(items)`; `slotDisplay`/`subDisplay`) and the slots of an
  enum held by a field (`"p.Numbers.a"`, see "Contents through
  payloads"); only `Paths` get post-states, loop havoc and `writtenArgs`
  rebinding, so frozen ones survive writes and calls. A field naming a
  generic record or enum instance is instantiated early in `recSlots`
  (`earlyGeneric`/`earlyArgs`: every type it mentions must have its
  slots, made on demand; one still `slotBusy`/`slotsBusy` makes it late,
  in `recBody`, untracked through the field). Writes (`writeField`): the
  root must be owned or a `&` param, not `binding.view`; the path must
  have a slot (payload arrays are frozen or read-only); the root's slot is rebound (`setSlots`) and `reprove`
  proves the invariants of the root and of every record on the path
  (inner ones with shared fresh holes, assuming the state before the
  write). Hence every record satisfies its invariant between statements,
  which reads, calls and loop `havoc` (fresh slots plus invariant)
  assume. `computeWrites` covers `&T` record params (writes through
  `rootVar`), which get `ParamSig.PostIdx` and the invariant of
  `postRec` as an `ensures`; `writtenArgs` rebinds the caller's slots,
  and re-proves enclosing invariants after the `ensures` for a field
  argument. `noOverlap` rejects overlapping places (`a, a`; `v, v.f`)
  when the callee may write one; an argument may not write a binding an
  earlier one borrowed. `tyString` hides slots.
- Contents through payloads (`slots.go`: `enumSlots`): a payload is
  never written in place (a borrowed `match` binds `view` parts, an
  owned one moves them out), so every array in a payload gets slots of
  the enum (`EnumDef.Slots/Paths`, counted in `Extra`): its contents
  (`"Numbers.a"`, when `slotElem` tracks the element) and, for an array
  written without a length, its length (`"Numbers.a.len"`), plus the
  slots and frozen slots of a record payload (`"Ordered.o.items"`) and
  the slots of a non-recursive enum payload (skipped while that enum is
  `slotsBusy`: a cycle of enums keeps holes). `enumSlots` runs after
  `linearity` for the whole type group (shells marked `slotsPending`,
  made on demand by `namedType`/`earlyArgs`/`recSlots`), and in
  `elabEnumAs` for instances, before payloads are elaborated;
  `enumBody` puts them in place of the holes with `slotField` (shared
  with `recBody`, `takeSlot`). The slot vars display as the payload
  reads them (`a`, `len(a)`). So `Numbers(a)` solves them from `a`
  (`fillFields`), `match` gives them back through `fieldTyIn`, a
  variant without the array leaves them free, and joins/havoc/
  `elemValue`/`received` treat them like any index (fresh for array
  elements and channel messages). `selfField` gives a recursive
  field's extra indices holes (`declared = len(Params) - Extra`).
  Contracts name them by a static path (`payloadSyms`, called by
  `enumSym`, so every `sym` of an enum value has `fields`, and by
  `fieldSymsAt` for a record field holding an enum): `c.xs` (the field
  name, when one variant declares it; several give `sym.variants`, the
  "ambiguous" error), `c.Full.xs`, nested through record/enum payloads
  (`h.b.items`, depth-bounded), with `len(..)` and `[i]` through
  `convField`. `instSym` keeps only terms over the enum's params (a
  hole or variant-local is dropped: contents opaque, length unknown,
  "no index holds it"). For another variant the slot is unconstrained
  (sound: nothing ties it). In erased code `fs.payloadPath` routes `c.xs`,
  `c.xs[i]`, `len(c.xs)`, `==` and `ghost let` to `staticOnly`; at run
  time `fieldPlace` says the path "exists only in proofs". `named`
  shows new enum slots as `c.xs`, `len(c.xs)`.
- Specs (`spec.go`): `spec fn` decls are elaborated first, in order, into
  `c.specs`. A defined one is expanded by substitution (no self-calls); an
  uninterpreted one is a `static.UF`. Quantifiers are `static.Quant`. Both
  are allowed only where `fs.ghost || fs.erased > 0` (`staticOnly`).
  A spec fn may return `arr(int)`/`arr(bool)`. `c.specSort` also takes
  a simple enum (`c: Color`, an int tag) and `arr(Color)` (an int array,
  no tag range assumed) for spec fn and lemma parameters. `a[i := v]` (`syntax.UpdE`)
  is `static.Store`, erased-only; `==` on contents is SMT array equality
  (`fs.contents` routes such expressions to `staticOnly`). `a[i..j]`
  (`syntax.SliceE`, parsed in `postfix` when `..` follows the index; int,
  bool and simple-enum contents) is
  `static.Seg` (contents, the slice from index 0, 0/false outside;
  `conv` in sig.go), erased-only: `infer0` says to use `slice(a, i, j)`
  at run time, and `fs.contents` counts it. Its length is not part of
  the term: a `seq(T)` parameter (`syntax.TNamed{Name: "seq"}`, parsed
  from `seq(int)`; reserved type name; `c.seqSort`) of a spec fn is two
  solver params (`SpecDef.Params` flattened, `SpecDef.Seq` per declared
  one), of a lemma/axiom two universals (`TyData{Idx, Len}`, `len(s)`
  in its contract; `contentsArg` and `argMatch` pass and unify both),
  and an argument for it goes through `seqOf`/`lenOf` (sig.go: slice
  `j - i`, array/field/old(a) length, an update's base, a seq; else
  `seqArgErr`). `fs.look` of a `TyData` with `Len` gives `arrData` +
  `arrLen`, so `len(s)`, `s[k]`, `s[i..j]` work; ghosts of contents keep
  `lenOf` as `Len`. Anywhere else `seq` is `seqMisplaced`. Bounds
  (spec.go, `sliceGoals`): each slice whose array has a known length
  gets `0 <= i <= j <= n` under the guards on its way (`&&`/`==>` left
  sides, negated `||` left side, `if` conditions) and universally over
  enclosing quantifiers' vars; `fs.sliceBounds` proves them in
  `staticOnly`, `contentsArg`, `ghostValue` and at a loop head before
  each invariant is assumed; `Sig.Slices` (from `elabSig`'s requires and
  ensures) are proved by `sigSlices` at the start of `checkDecl` (also
  for axioms, which are otherwise skipped), an ensures one under
  `Ens`. Spec fn bodies have none. Encoding and measurements:
  `static/seg.go`. `proveWhy` notes say whether the solver ran out of
  time (`static.Timeout`, with the limit) or gave up at once
  (`static.Unknown`; a slice-specific note when the goal holds a slice),
  label a `PartialModel` counterexample, and add a note to a
  `SliceModel` one (an uninterpreted fn of a slice: known only through
  lemma calls).
- Lemmas over arrays: a lemma/axiom param `a: arr(int)` (no `&`, no
  length) is a universal static of an array sort with type `TyData{Idx}`
  (erased, copyable). `fs.look` maps it to `sym{term}`, so `a[i]` is a
  select. At a call, `contentsArg` converts the argument with `conv`
  (an array variable gives its current `TyArr.Data`; `old(a)`, updates
  and spec fns work too) without moving or borrowing it, then unifies
  as for ints. Enum contents are int arrays, so `arr(int)` lemmas and
  spec fns (`mset`, `perm`) take them as they are. The multiset library is Tygin code in `std/mset.tgn`
  (`mset` uninterpreted, two defining axioms, quantifier-free lemma
  ensures so wrong programs get counterexamples, not timeouts; bool
  arrays: `trues`/`bperm`/`swap_bool`, the count of trues; `swap[T:
  Ord + Copy]` is generic, so it swaps int and simple-enum arrays with
  contents facts, and floats without). In an instance of a generic a
  lemma-call statement whose arguments name untracked contents is
  skipped (`lemmaCall`, `opaque.go`).
- Ghost lets (`ghost.go`; `LetS.Ghost`, parsed when the identifier
  `ghost` precedes `let`): `ghostLet` (through `ghostValue`)
  runs `fs.pure` on the value, then checks it with `fs.erased++`;
  contents (`fs.contents(e, true)`: an int/bool/simple-enum array variable,
  `old(a)`, `p.items`, updates, array spec fns) are `conv`ed into
  `TyData` (the variable is `use`d, not moved), anything else is
  `infer`red and must be `TyInt`/`TyBool` (`ghostable`; a VarE naming a
  linear value or an untracked array is rejected up front, before
  `infer` could move it). Contents get a fresh var named like the ghost
  `== term` (`named`'s `TyData` case), so messages say `s`. The
  binding has `binding.ghost`: `infer0`'s VarE case and `staticOnly`
  (`ghostIn`) throw `ghostAtRuntime` outside erased code, `assign`
  rejects it, a closure capture of it is erased (not in `cc.list`).
  Snapshots are free: writes rebind `TyArr.Data`, never the ghost's
  term. cgen skips it; `?` inside is rejected (`try.go`); hover shows
  `ghost s: arr(int)` (`Entry.Ghost`; `staticOnly` records uses via
  `recordUses`); the LSP's `resolve` skips `ghost` before `let`/`var`
  and in `ghost x =` (not a symbol, so rename/references ignore it).
- Proof hints (`hints.go`, `static/trigger.go`): `assert e by { .. }`
  (`AssertS.By`, `by` contextual, `;` optional after the block) infers
  `e` first, then `proofSteps` allows only lemma/axiom calls
  (`fs.lemmaCall`), asserts, ghost lets and `reveal`s, runs `fs.block`,
  proves `e`, truncates `fs.hyps` to before the block and assumes `e`
  (`assumeIfConsistent` if it failed). `reveal f;` (`syntax.RevealS{Fn
  *VarE}`, contextual before a name and `;`) assumes
  `SpecDef.definition()`: `forall p.. {f(p..)} :: f(p..) == body` (a
  plain equality without params); it is a path fact, so a `by` block
  scopes it. `opaque spec fn` (`FnDecl.Opaque`, contextual before
  `spec`) makes `SpecDef.apply` give the UF (`uf`) despite a body.
  Triggers `forall i {a[i]} {f(i)} :: ..` (`QuantE.Triggers`, one
  group per multi-pattern) are converted in `quant`'s scope by
  `trigger` (spec.go): a call that did not become a UF is "replaced by
  its body"; `static.TriggerOK` requires reads/UF applications built
  from select/store/UF/`+ - *`, each term naming a bound var and the
  group all of them (Z3 prints warnings, which would corrupt the pooled
  answer, for others). `Subst` and `lowerB2I` map triggers, `lowerSeg`
  drops them when it shifts a var, `shiftVar`/`replaceSegs` drop them;
  `Quant.SMT` skips any group no longer valid (sound: triggers only
  steer). walkers (check `walkExpr`, rename `walk`, clone, jump, try,
  format, LSP binders: a trigger sees the bound vars) cover them.
- Proof stability (`cmd/tygin/stability.go`, `static/stability.go`,
  `check/stability.go`): `-stability N` reloads and checks the file N
  times with `Solver.Seed = k` (k > 0: `smt.random_seed`/
  `sat.random_seed` k in the process options, facts shuffled by
  `shuffled`, disk cache off), collecting `check.Observe` (pos, msg,
  goal, answer, time, from `fs.solve` in `proveWhy`/`proveCheck`) keyed
  by pos+msg+goal; differing answers are brittle (exit 1), max >= 1 s or
  >= 0.2 s and 5x the min is slow. The disk cache key includes
  `Solver.Version()`. `TestQueriesDeterministic` (check package) checks
  every query text twice (`OnQuery`) for map-order independence.
- Ghost vars (`VarS.Ghost`: `ghost var x = e;`; `AssignS.Ghost`: `ghost
  x = e;`, parsed when `ghost` precedes an identifier and `=`; `ghost
  s[i] = v` is a parse error naming `s[i := v]`): `ghostVar` checks the
  value like a ghost let and binds `ghost` and `mutable` (plus `nat` for
  a `nat`/`u8`.. annotation), so `fs.mutables` covers it: `fs.branches`
  joins it (`joinTy`'s `TyData` case: `ite` of contents), `assignedIn`
  sees the `AssignS` and `havoc` gives a fresh value (`TyData`: a fresh
  array var) under the loop's invariants; `break` exit states and
  `continue` treat it like any var. `ghostAssign` requires a ghost
  `mutable` binding (a runtime var or a ghost let is an error), checks
  the value erased (allowed outside erased code: it is a statement),
  the same shape and contents sort (`ghostSort`), proves the `nat`
  range, rebinds through `named` and bumps `fs.assigns`. `assign`
  rejects a plain `x = e` to a ghost var. cgen skips both statements;
  `try.go` marks `?` in them (`ghostTry`).
- Concurrency (`chan.go`, `cgen/runtime.go`): `TyChan{Elem, Arr, Send, Count}` is linear
  (must be `close`d; `leakErr` says so). `TyChan.Lin` marks record or
  linear-enum messages (`Elem{RRec, R}` / `Elem{REnum, E}`; `msgOf`
  rejects indices: `sender[part(3)]`, and files/endpoints): `moves()`
  (`Arr || Lin`) selects the array rules below, `msgFits` checks a sent
  value, and `received` gives a record fresh vars for every `Params`
  entry (slots too) plus `tyInvariants`, a linear enum `elemValue`.
  cgen copies the struct/pointer into the ring buffer and passes
  `tlrt_chan_new` a drop function (`msgDrop`: `tlrt_drop_arr`, or a
  `tlrt_dropmsg_<mangle>` wrapper of `tl_drop_rec_R`/`tl_drop_E`
  emitted with the spawn trampolines) that the runtime calls on
  messages nobody can receive (`c->drop`, NULL for scalars). `spawn f(x)` (`SpawnS`) checks the
  call normally with `fs.spawning` set, and `checkSpawned` rejects borrowed
  params and non-unit results. Messages are scalar `Elem`s, arrays of
  them when `Arr` (`sender[arr(int)]`, `channel[T = arr(int)]`, length left
  out), records or linear enums when `Lin`: `send` moves the value
  (`sendValue`), `recv` gives an owned `TyArr` with a fresh length `>= 0`
  and fresh contents (`received`), or a record/enum with fresh indices,
  and `tlrt_chan_close` drops messages still buffered. `select` (`SelectE`,
  `selectE`) evaluates every operation first (endpoints borrowed, scalar
  messages and the `after(ms)` timeout computed), then joins the arms with
  `fs.branches` under a fresh `select arm` index; a recv arm binds its
  message (arrays, records and linear enums must be named and used up in
  the arm), and such a value sent in an arm must be a name, moved only in
  that arm's branch. A
  `closed(ep)` arm borrows an endpoint of either direction and binds
  nothing (cgen: op kind `TLRT_RCLOSED`/`TLRT_SCLOSED`). `walkExpr`
  visits select arms (loop havoc depends on it). cgen moves
  spawn args into a heap struct with a trampoline (`g.spawns`, placed after
  the prototypes) and, when `g.threads`, appends `runtimeC` and makes C
  `main` call `tlrt_run`; runtime names use `tlrt_` so they never clash with
  user `tf_<name>` functions. The CLI adds `-pthread` when the C source
  contains `TYGIN_RUNTIME`. Runtime protocol: every wait is `tlrt_select`
  (plain send/recv are one-op selects); a waiter node per op sits on the
  channel's queue, the task's `tlrt_sel.fired` is claimed by one CAS, and
  the claimer hands the message over before waking the task, so wakeups
  are never retried or lost. The scan over ready ops starts at a random
  index (`tlrt_rand`, per-worker xorshift); lock order stays by address.
  Op kinds: `TLRT_RECV`, `TLRT_SEND`, `TLRT_RCLOSED` (no senders and
  empty), `TLRT_SCLOSED` (no receiver), `| TLRT_PLAIN` for plain
  send/recv. `tlrt_chan_close` wakes, under the channel lock, the
  `closeq` waiters and the *plain* waiters (`tlrt_wq_release`): a plain
  send drops its message (frees an array), a plain recv fires `TLRT_DEAD`
  and exits with status 3; non-plain arms that can never go ahead stay
  queued and never fire. A blocked task passes the locks to release
  after the switch (`tlrt_block(locks, n, chan_wait)`). Timers (a heap)
  and fd waits (`tlrt_wait_fd(fd, POLLIN|POLLOUT)`; with epoll an fd's
  registration is the union of its waiters' events) go through a lazily
  started poller thread (epoll, else poll(2)) under `tlrt_io.mu`, always
  taken after channel locks; `tlrt_run` stops and joins it at the end.
  Live and channel-blocked counts share one atomic word (`tlrt_counts`),
  so the deadlock check is exact, and tasks waiting on timers/fds/output
  don't count as blocked. I/O built-ins (`print*`, `println_*`,
  `read_int`, `read_byte`, `sleep_ms`) are `ioPlain` (stdio/nanosleep)
  without the runtime and runtime versions with it: stdout goes through
  two buffers (`tlrt_out`), the task that fills one becomes the flusher
  and writes with `tlrt_write_all` (poll for room, `PIPE_BUF` writes,
  park on POLLOUT), and every exit path calls `tlrt_out_final`. Runtime
  error exits (deadlock, a dead plain recv, bad `read_int` input) go
  through `tlrt_fatal`: one atomic claim (two workers can see the same
  deadlock; later callers park), and `_exit` under ASan, since an
  interrupted program's stuck tasks still own their values.
  `println(x)` is one call (`tl_println_int`, ...) so task lines don't
  mix. `tests/stdin/X.tgn` runs with `X.in` on stdin and must print
  `X.out`; `tests/stress/X.code` gives a stress program's exit status.
- Counted channels (`chan.go`): `TyChan.Count` (nil = uncounted) is the
  number of messages an endpoint has left. `channel[T = int, n = k](cap)`
  (static arg, proved `>= 0`) gives both ends count `k`; `sender[int](k)`
  in a signature binds or uses `k` like `arr(int, n)` (`chanType` gets
  `look`/`implicit`), and a bare `sender[int]` is *uncounted*, never "some
  count". `sameChan` keeps counted and uncounted apart (an uncounted
  sender may close owing messages), in calls (`call` has a `TyChan` case
  that unifies counts), `matchTy` and `joinTy` (`ite` counts).
  `send`/`recv` prove `count > 0` and `setCount` rebinds the *same*
  binding to a fresh `len(tx)` var `== count - 1` (no `var` needed, like
  array contents after a write); `clone[n = j](tx)` proves `0 <= j <=
  count` and splits; `close(tx)` proves `count == 0`, `close(rx)` is free.
  A failed count proof poisons the count (`poisonCount`) to avoid
  cascades. Counted endpoints are in `fs.mutables()` (joins, loop havoc
  with `count >= 0`); `assignedIn` counts `send/recv/clone` targets
  (`chanOpTarget`). `len(tx)` reads the count (`sym.chanLeft` in `conv`;
  `chanLen` in `assert` only, rejected at run time), and `tyInvariants`
  adds `count >= 0`. `&sender[int](k)` is rejected in `elabSig`.
  `select`: a counted `recv` arm *assumes* `count > 0` (a message came)
  and decrements; a `send` arm proves `count > 0` up front and decrements
  in its arm; `closed(rx)` on a counted receiver assumes `count == 0`.
  Soundness: with linearity, `n = sent + Σ open sender counts`, so a recv
  with count `> 0` always has a buffered message or an open sender; the
  runtime's exit-3 path cannot fire. Counts are erased: cgen and the
  runtime are unchanged (the checker clears `StaticArgs`).
- Arguments and environment (`text.go`): `arg_count()` is the one static var `argcVar` (ID `argc`, shared by all calls, `>= 1` assumed at each call; `conv` maps it too, so invariants and asserts may use it). `arg(i)` proves `0 <= i < argc` and gives a fresh owned text; `get_env` returns the `env` prelude enum. cgen: `tl_argc`/`tl_argv` globals in `stackC`, set by both C `main`s; `tygin run f.tgn -- args` passes them (`tests/run.sh`: header `// args:`).
- Texts and files (`text.go`, `cgen/text.go`): `text(n)` is
  `TyArr{Elem: textElem (RByte), Len: n, Data}`, so linearity, borrows,
  `var`, fields, payloads, joins, havoc and channels (`sender[text]` is
  `TyChan{Arr: true, Elem: textElem}`) are the array rules; contents are
  an SArrInt with bytes 0..255 (assumed at each read by `textByte`).
  `text`/`file` are reserved TNamed names handled by `namedType` ->
  `textType`; `tyInvariants` gives `len >= 0` for texts written as
  named types. Texts are immutable (`t[i] = v` is rejected). `file` is
  `TyFile{}`, linear (`leakErr` -> `textLeak`: "file 'f' is never
  closed"), borrowed by reads/writes, used up by `close_file`. Built-ins
  that can fail return enums declared in Tygin source (`textPrelude`):
  `line { Eof, Line(t: text) }`, `opened { OpenFailed(code: int),
  Opened(f: file) }`, `maybe_int { NotInt, IsInt(value: int) }`, `env { Unset, Set(value: text) }`;
  `addTextPrelude` adds each (Pos.File `<builtin>`) only to programs
  that call its built-ins or mention its names, and reports a user type
  or variant of the same name. `print`, paths and `write_text` take a str
  or a borrowed text (`printArg`). In C a text is `tl_text {len, data}`
  with `data[len] == 0` and a buffer of at least `tl_text_cap(len)`
  bytes (so `append_byte`/`append_text` grow in place); `g.text` adds
  the support code after `ioPlain`/`runtimeC`. With tasks, files are
  opened `O_NONBLOCK` and EAGAIN parks on `tlrt_wait_fd`; `read_line`
  takes whole lines from `tlrt_in`. File writes are buffered in
  `tl_file.wbuf` (8 KiB, lazily allocated; `tl_flush`, `flush(f)`;
  `tl_close_file` flushes first; `werr` sticks once a write failed).
  Linearity means every file is closed on every path, so only runtime
  error exits (`tlrt_fatal`, exit 4, stack overflow) lose buffered bytes.
- Sockets and directories (`net.go`, `cgen/net.go`): `conn` and
  `listener` are `TyFile{Kind: "conn"/"listener"}` (`handleNames`,
  `isHandleName`; reserved type names like `file`); `sameHandle`
  compares kinds in `matchTy`/`joinTy`/calls, `handleArg(e, fn, owned,
  kinds...)` checks built-in args, `fileRef` takes a file or a conn
  (`read_line_from`, `write_text`). `netPrelude` adds `listened`,
  `accepted`, `connected`, `chunk(max: int) { Closed, Data(t: text(n))
  where 1 <= n && n <= max }` (`read_text` builds `chunk(max)` directly
  and assumes `tyInvariants`), `listing` and `entries(n: nat)` (a linear
  list; `preludeDeps` adds it with `listing`) to `textPrelude` in
  `init`; also `timed_chunk(max)` (`TimedOut`, `TimedClosed`,
  `TimedData(t)`, from `read_text_within`), `bound` and `datagram(max)`
  (`Datagram(t: text(n), host: text, port: int) where 0 <= n <= max`).
  `udp` is a fourth `TyFile` kind (`bind_udp`, `send_to`, `recv_from`,
  `close_udp`, `local_port`; `fileRef` rejects it, so `write_text` does
  too); `wait_readable(h, ms)` takes a conn, listener or udp. Ports are proved in `0..65535` (`listen_tcp`) / `1..65535`
  (`connect_tcp`). In C all three are `tl_file *` (`kind` TL_FILE,
  TL_CONN, TL_LISTENER, TL_UDP; `RType{RFile, Name: kind}`); conn writes are
  unbuffered `send(MSG_NOSIGNAL)`; `netC` (after `textC`, when `g.net`)
  has `tl_listen_tcp`/`tl_accept`/`tl_connect_tcp` (connect waits for
  POLLOUT, then `SO_ERROR`), `tl_read_text`, `tl_list_dir` (sorted
  C array; cgen builds the `entries` list back to front with
  `g.variant`, which takes several payload values). With tasks sockets
  are `O_NONBLOCK` and every EAGAIN/EINPROGRESS parks on
  `tlrt_wait_fd`. The epoll poller updates an fd's registration
  (`tlrt_fd_take`, then `epoll_ctl`, then `tlrt_fd_wake_all`) before
  waking its waiters, since a woken task may close the fd at once.
  Read timeouts: `tl_read_text_until(f, max, at, &t)` (1 data, 0
  closed, 2 timed out; a deadline in `TL_MONO_NS()` ns, `INT64_MAX`
  none) polls with timeout 0 before each read, then waits with
  `TL_WAIT_FD_UNTIL(fd, ev, at)`: without tasks poll(2) with the time
  left (`tl_wait_plain_until`), with tasks `tlrt_wait_fd_until`, where
  the `tlrt_fdwait` (its `sel` field) and a `tlrt_timer` share one
  `tlrt_sel`; the poller's `tlrt_fd_wake_all` and its timer pass both
  `tlrt_claim` it (idx 0 fd, idx 1 timer), so the task wakes once, then
  unlinks the other under `tlrt_io.mu` (a timed-out task also drops the
  fd's epoll registration if nobody else waits, and the poller ignores
  events for fds without waiters, since the fd may be closed). `tests/stress/timed_wait.tgn`
  races them.
- TLS (`check/net.go`, `cgen/tls.go`; system OpenSSL): a TLS conn is a
  `conn` (`TyFile{Kind: "conn"}`, C `tl_file` with `ssl` set; a TLS
  listener has `sslctx`), so every conn built-in works on it. The
  prelude enums gained a bool index: `listened(tls) { ListenFailed,
  CertFailed(reason: text) where tls, Listening }`, `connected(tls) {
  ConnectFailed, TlsFailed(reason: text) where tls, Connected }`;
  `listen_tcp`/`connect_tcp` give `tls = false` (`indexedEnum`), so
  their matches need no arm for the new variants; `connect_tls(host,
  port)`, `connect_tls_ca(host, port, ca)` and `listen_tls(host, port,
  cert, key)` give `true`. cgen: `g.tls` defines `TL_TLS` before
  `textC`, whose prototypes and hooks (`tl_file_fill`, `tl_write_raw`,
  `tl_close_file`; in `netC` `tl_accept`, `tl_read_text_until`,
  `tl_wait_readable`) route a TLS `tl_file` to `tlsC` (appended after
  `netC`). `tl_connect_tls` handshakes before returning (verify peer,
  `SSL_set1_host` + SNI, or `X509_VERIFY_PARAM_set1_ip_asc` for an
  address; `""` checks `localhost`; system store in one shared lazily
  CAS'd `SSL_CTX`, a CA file gets its own); `tl_listen_tls` loads the
  chain and key first (no session cache, no tickets); `accept` makes an
  accept-state SSL and the handshake runs at the first read/write in
  the serving task. TLS sockets are always `O_NONBLOCK`; every call
  clears OpenSSL's per-thread error queue first and reads it before the
  task can park, `SSL_ERROR_WANT_READ/WRITE` waits with
  `TL_WAIT_FD`/`TL_WAIT_FD_UNTIL` (`tl_tls_wait`). Our own BIO
  (`tl_bio_method`, made once by CAS) sends with `MSG_NOSIGNAL`.
  `tl_tls_readable` uses `SSL_pending`/`SSL_peek_ex` so a non-data
  record does not count. Reasons (`tl_tls_why`): the verify result,
  else a system errno, else the queue's first reason string. The CLI
  turns a compile failure mentioning `openssl/ssl.h`/`-lssl` into
  "TLS needs the OpenSSL development files". `tests/stress/run.sh` links
  `-lssl -lcrypto` for such programs and gives TSan `tsan.supp`
  (`called_from_lib` libcrypto/libssl: OpenSSL is uninstrumented).
- Interpolated texts (`syntax/fmtlit.go`): the lexer makes one `FmtLit`
  token for `f"..."` (an `f` directly before `"`; `scanFmt`/`holeEnd`
  find the end, nesting braces and strings inside holes). The parser
  builds a `CallE{Name: "$fmt", Fmt: parts, Args: hole exprs}`, so every
  pass that walks call args (clone, rename, `walkExpr`, info, LSP) sees
  the holes; each hole is parsed by a sub-parser over re-lexed text with
  positions shifted into the file. `{{`/`}}` and escapes are decoded into
  `FmtPart.Lit`; `Spec` is `[<]width[.prec]` (`ValidFmtSpec`). The
  checker (`fmtText`) borrows holes via `printArg`, accepts int,
  bool, float, str, text, simple enums, records and payload enums (structural), rejects `.prec` on non-floats,
  and returns a fresh owned text (length `>= 0`, unknown). `print`,
  `println` and `write_text` accept an f-text as a temporary
  (`isFmt`; `strOrTextOut`), and cgen frees it after the call; any other
  temporary text stays a "would be leaked" error. cgen (`fmtText`)
  appends pieces with `tl_fmt_lit`/`tl_fmt_put` (padding), floats with a
  precision use `snprintf("%.Nf")`. The formatter re-prints holes from the
  AST with `fmtLit` (re-escaping `{`/`}`).
- Floats (`float.go`, `static/float.go`, `cgen/float.go`): `TyFloat{Idx}`
  carries a term of sort `static.SFloat` (SMT datatype `TgF = tgf_num(Real)
  | tgf_inf(Bool) | tgf_nan`, both zeros `tgf_num(0)`), or nil for "some
  float" (signature-less templates: field and payload reads, so fresh per
  read; `fs.fval` gives a fresh var, `fs.bind` materializes one so a name
  is one value). `RFloat` at runtime (C `double`; mangled `f`); works
  wherever scalars do (vars, joins: `ite` of both values or nil, havoc via
  `elemValue` (fresh), fields, payloads, `arr(float, n)` elements fresh,
  type arguments, channel messages). Params `x: float` get a static var
  `x` like ints (`addStatic`), results an existential, tuple parts fresh;
  `matchTy`/`argMatch`/`substTy`/`poisonLike`/`look`/`named` handle the
  term. `binary` sends any operator with a float operand to
  `floatBinary`: both sides must be floats (else "ints and floats do not
  mix implicitly"); `static.FBin` builds `f+ f- f* f/ f< f<= f> f>= f==`
  (`!=` is `!f==`; literals fold in Go float64, IEEE), `f/` carries a
  third bool: the sign of `x / 0` (a fresh bool per runtime division,
  `FloatDivZero` UF in `conv`). `%` and bit operators are rejected. No
  `noOverflow`, no division obligation (IEEE). `conv` handles float
  literals, names, unary `-`, binary operators (`convFloat`: mixed sorts
  get "write the literal as a float: 0.0") and `static.FloatCalls`
  (`sqrt fabs floor ceil round to_float to_int is_nan is_finite`, also
  allowed in erased code: `pure`); `wantSort` gives `floatStatic` ("a
  float cannot be an index, a length or a measure") for a float where an
  int/bool is needed. SMT (`floatSupport`, only for queries that mention
  `SFloat`): the prelude (`tgf_lt/le/eq` IEEE, `tgf_add/mul/div/sqrt/neg`
  with NaN/inf rules, exact `tgf_f_fabs/floor/ceil/round/to_int`) and per
  query, for each `tgf_round` argument `a` (exact real result of `+ - * /`
  and `to_float`): not NaN, finite iff `|a| < 2^1024 - 2^970` (else inf
  with `a`'s sign), `tgf_double`, within `|a| 2^-53 + 2^-1074`
  (`tgf_close`), exact for integers up to 2^53, a fixed point at every
  double in the query (literals, float vars) and, for the first
  `roundLimit` linear applications, monotone and fixed points between
  pairs; an application over a product/quotient of two unknowns
  (`linearRound` false) gets no error bound, exactness or pair facts
  (they made Z3's nonlinear arithmetic time out on chains);
  `tgf_rsqrt` facts likewise. Model values print `nan`, `inf`, `-inf`,
  or the nearest double, `~` in front when the real is not a double
  (`floatValue`). Built-ins
  (`floatBuiltins`, added to `builtins`): `to_float(i)`, `to_int(x)`
  (exact: `tgf_f_to_int`; C `tl_to_int` truncates, saturates, NaN
  is 0), `is_nan`/`is_finite` (C `__builtin_isnan`/`__builtin_isfinite`),
  `sqrt`/`floor`/`ceil`/`fabs`/`round` (terms), `pow`/`exp`/`log`/`sin`/`cos`/`tan`/`atan2` (fresh), `pi`
  (the literal `math.Pi`; `tl_sqrt` ... over math.h, `mathArity`; the `TYGIN_LIBM` marker makes
  the CLI link `-lm`; the CLI always passes `-ffp-contract=off`, so no FMA), `parse_float` (borrows a text; prelude enum
  `maybe_float { NotFloat, IsFloat(value: float) }`, strict decimal in
  `tl_parse_float`) and `float_to_text` (owned text, `tl_float_fmt`).
  `stdlib.go` (check and cgen): `now_ms` (`>= 0`), `wall_time_s`,
  `file_info(path)` (prelude enums `file_stat { InfoFailed(code), Info(size: nat, kind: file_kind, mtime_s) }` and
  `file_kind`, registered in stdlib.go's `init` into `textPrelude`/`preludeUsers`/`preludeVariants`/`preludeDeps`; C `tl_file_info` is `stat(2)`),
  `file_exists` (`access`),
  `random_int(lo, hi)` (proves `lo < hi`, result in `[lo, hi)`),
  `random_float` (assumed in `[0.0, 1.0)`), `seed_random`; the C generator is one atomic
  splitmix64 state seeded from /dev/urandom on first use, so it is
  safe with and without tasks. These names are reserved: an `extern fn`
  uses `c_pow = "pow"`. The lexer reads `1.5`,
  `1e-3`, `2.0E+10` (a digit must follow `.`, so `0..n` stays a range;
  a letter right after a number is "malformed number"); `FloatE.Text`
  keeps the spelling for `fmt`, cgen prints the shortest round-trip
  literal. `print` uses `tl_float_fmt`: shortest round-trip `%.*g`,
  fixed below 1e16, `.0` on integral values, `inf`/`-inf`/`nan`.
- Tuples: `TyTup{Elems}`, linear when a part is (`isLinear`). Results
  (`-> (a: T, b: U)` or `-> (T, U)`), parameters (`p: (int(a), arr(int,
  n))`) and parts of either may be tuples: `tupleType` (`sig.go`)
  elaborates each part with written indices through `implicit`
  (universals in params, existentials in results) and unwritten ones as
  fresh vars named `p.0` (added to `Statics`/`RetVars`), facts (nat
  ranges, lengths `>= 0`, `tyInvariants`) to `Hyps`/`Ens`; the param's
  `sym` is `tupSym` (no runtime `n` recovery from a tuple part).
  A `&` part or a borrowed tuple is an error (`&(..)`: "not a place").
  `call`'s `argMatch` unifies
  part by part; `bindTypeArgs` has a `TTuple` case. Built with `(x, y)`
  (nested freely); a `let` may hold one (`named` names parts `q.0`),
  and so may a `var` (`tuples.go`; `varElem`): reassigned whole, linear
  like a var array when a part is (`kindWord` "tuple"), `havoc` gives
  each part fresh (`havocTuple`, parts named `t.0`). Part paths `t.0`,
  `t.1.0` parse to `FieldE{Field: "0"}` (the parser takes an `IntLit`
  without `_` after `.`, and splits a `FloatLit` `0.1`; `tuplePart`):
  `look` gives a `TyTup` binding `tupSym` (`sym.tup`, parts as syms),
  `conv`'s `FieldE` case tries `tupPartStatic` first and `len(t.1)` reads
  an array part's length; `infer` runs `tupleRead` first (erased:
  `staticOnly`; at run time a copy of a copyable part that leaves the
  tuple alive, a linear part is "cannot move 't.0' out of the tuple");
  cgen prints a `FieldE` on an `RTup` as `.fN`. `let (a, (b, c)) = e;`: the parser's
  `tuplePat` gives `LetTupS.Sub[i]` for a nested part, whose `Names[i]`
  is the generated `TupName` (`tuple?L_C`) and whose `Sub[i].Val` is a
  `VarE` of it; `letTup`, cgen, passthru, `boundBy`, clone and rename
  recurse (`AllNames`, `Pattern` for fmt). A linear tuple left over is
  `leakErr`'s "tuple 'p' ... is never used up" (a `_` part: "would be
  lost"); `paramLeakErr` adds the `&` hint only for non-tuples. cgen: one
  `tl_tup_<mangle>` struct per shape (inner shapes typedef'd first).
- Qualified imports (`import "lib/ints" as ints`): the checker knows
  nothing about them. The parser turns `ints.max` into the identifier
  `ints.max` (never after a `.`, so `v.f` stays a field read), and the
  loader renames the imported file's declarations and its references to
  them to `prefix.name` (`syntax.Rename`; locals shadow variants, type
  parameters shadow types), rewrites other aliases of that file to its
  prefix, and rejects `alias.x` when the file has no `x`, an unqualified
  use of a name only reachable through an alias, and a file imported both
  with and without `as`. The name of a call `x.f(args)` (`CallE.Method`)
  goes through `Rename`'s separate `method` function, which only
  prefixes the file's own names and reports nothing (it may be a field
  call). The prefix is the first alias (`ints2` if taken
  by another file). cgen passes every function, instance and variant name
  through `cid`, so dotted names become valid C identifiers; `print` of
  an enum shows the bare variant name.
- Function values (`fnval.go`): `syntax.TFn` (`fn(T, x: U) -> R requires
  .. ensures ..`; `p.ret` with `noClauses` keeps a declaration's own
  clauses off a result fn type, which then needs parentheses) resolves
  to `TyFn{*fnInfo}`: `key` is `format.TypeString` of a clone with
  param names `p1..`, results `r1..` (`result` -> `r1`), so types compare
  by spelling (`matchTy`, `joinTy`, `assign`, call args); `fnSig`
  elaborates the type lazily (once) as a synthetic `FnDecl` named `#fn`
  (`elabSig(.., -1)`; unnamed params `_k`, lengthless arrays `len_k`),
  after records' late invariants. A top-level name used as a value
  (`VarE.Fn`) goes through `fs.fnRef`: rejected in ghost/erased code and
  for lemmas, generics (need `f[T = int]`, `fnInstanceValue`, `CallE.FnValue`)
  and non-fns; it takes the expected type (want key -> `c.fnWants`) or
  `plainFnType` (indices and contract stripped), and `fs.refines` (`refinesSig`, shared with trait impls)
  proves type `requires` + param invariants => the function's `Hyps`, and
  its `Ens` => the type's result index and `Ens`. A call `f(x)` with a
  local `TyFn` binding (`fnValueCall`, `CallE.Indirect`) is checked
  against `fnSig` like a direct call (Index -1: never `sameGroup`, so
  termination is modulo values), then assumes the result's
  `tyInvariants` and array lengths `>= 0`. `writes()` is true for every
  `&` param of `#fn`; `computeWrites` treats a call of any local name
  (`syntax.DeclLocals`) as writing all its args, and loop havoc and
  `poisonAfter` do the same through `fnValueWritesIn` (rows.go: a
  local of fn type, a field call, a local declared in the body). Lemma params cannot be
  `TFn`; `spawn` of a value and static args on it are rejected.
  `linearity` ignores fn types (`StripFns`) for cycles, but `linTE`
  counts a linear fn type (`own`/`once`) as linear; `havoc` keeps a fn
  var's type. Kinds: `TFn.Kind` is "" (copyable), "own" or "once"
  (parsed from the contextual words `own`/`once` before `fn`, also in
  `isTypeStart` for `arr_empty[T = own fn..]`; printed as a prefix, so
  part of `key`; `syntax.FnKeyKind(key)`); `TyFn.kind()`/`lin()`,
  `isLinear` reads it, `fnRT` puts it in `RType.Name` (cgen: drops).
  An `own fn` call borrows the binding (`use` only); a `once fn` call
  (`fnValueCall`) consumes it and rejects a borrowed one, and
  `fieldFnCall` rejects it in a field. `&fn(..)` of a copyable kind is an
  `elabSig` error; `borrowIn` accepts linear `TyFn`; `free` takes one;
  `leakErr` names it. Elements and messages: `Elem{RFn, key}`
  (`elemOfTy` for a value, `elemValue` looks the key up in `c.fnWants`,
  `elemRT` gives `RFn` with the kind, `linElem` by kind), so copyable
  ones are like ints (`arr_new(n, f)`, `msgOf`: scalar message) and
  linear ones like records (`arrElemOf`, `arr_empty`/`arr_push`, places,
  `replace`; `TyChan.Lin`);   `elemTypeArgOf` reads `T = fn(..)` for
  `arr_empty`/`channel` (any fn type). Type arguments: `fnTypeArg`
  gives the plain form (names dropped) of a plain type, and for one
  with indices or a contract a clone with `TFn.ArgKey = fnKey(..)`,
  which `syntax.TypeString` prints, so instance names
  (`option[fn(p1: int) -> int requires p1 > 0]`) carry the contract and
  the instance's fields keep the full type (calls through a payload use
  its contract); `fnType` clears `ArgKey` on its `syn` (the shape and
  kind come from the clauses). Used by `typeArg` (TyFn),
  `explicitTypeArg`, `instType` (after `checkTypeArg`) and
  `elemTypeArgFor` (array/channel elements, by `fnWants`). A function
  value in a static expression is `opaqueVal` (`sig.go`), so an
  instance drops `vec_get`'s `ensures r == v.data[i]` at a fn `T`;
  cgen's `cid` keeps 48 characters of a long name plus a 64-bit hash; `typeArgWant` passes a fn type argument's key as the want
  of a `T` payload or parameter; `satisfies` gives a plain `fn` Copy only.
  Kind conversions: `inferExpect` (want a fn key, value a TyFn whose key
  differs only by kind, `fnConverts`) sets `Node.FnConv` and returns the
  wanted type; cgen's `expr` wraps it (`fnConv`: a `struct tl_fnbox
  {drop, in}` in env[0], thunk `tl_fnconv_N` per signature and kinds
  that calls `in`, and for `once` frees the box (dropping an `own`
  `in`) after the call; drops `tl_fnbox_free`/`tl_fnbox_drop`);
  `elemWant`/`enumName` give a pushed or sent closure its type. Generic inference (`bindTypeArgs` TFn case) runs fn-typed params
  last with want from `fnWantIn`. `x.f(args)` parses to a `CallE` with
  `Field` set, `Name` "" and `Method` "f"; when it stays a field call
  (see "Method calls") `fieldFnCall` checks it (the field must be a
  `TyFn`; `call` names it `x.f` in messages while checking). cgen (`closure.go`):
  a value is `tl_fn` = `{ void (*code)(void); uint64_t env[4]; }`; code
  takes `const tl_fn *self` first; a named function's value is
  `{tlfv_<cname>, {0}}`, a thunk ignoring `self` (`fnValue`, by
  `g.fdecls`); an indirect call copies the value to `fv_N` and casts
  `fv_N.code` with `fnPtr(rt)` (which prepends `const tl_fn *`);
  `mangle` gives `p`. Linear values: `tl_fn_drop(f)` (prelude) calls the
  function at the head of `*(void **)env[0]` if `env[0]` is not 0;
  `dropOf`/`dropRT`/`arrDrop`/`free`/`msgDrop` call it for linear kinds.
- Closures (`closure.go`): `syntax.ClosureE` `|x: int, y| body` or
  `|x: int| -> R requires .. ensures .. { body }` (`||` for none; the
  lexer has `|`). Type: the want's `TyFn` when there is one and the
  closure has no clauses (`closureFits` compares written param/result
  types without indices); else `fnType` of its annotations (every param
  typed, unnamed unless clauses or `paramsNamed`; result inferred by
  `surfaceOf` when not written; clauses may not name outer locals,
  `closedClauses`; the want's kind is kept). Kind (`closureCtx.kind`):
  the want's, else "auto", decided after the body: "" if every capture
  is `inlineCap` (one word, copyable) and there are at most
  `maxCaptures`, else "own" (the type is rebuilt with `Kind`; `once` is
  never inferred). `ClosureE.Kind` tells cgen. `closureSig` substitutes fresh
  vars for the type's statics/Post (nested closures of one type must not
  share them), renames params, sets `Index`/`Dec` to the enclosing
  function's (so calls in the body are its calls: `terminates`, with
  `fs.fnName()` for the note), and copies `Names`, `Owner`,
  `Checked`/`Trusted`. `checkClosure` is `checkDecl` on a new fstate
  whose `vars`/`hyps` (and poison/explains) are copies of the outer's,
  with `fs.clo` set: `lookupBinding` falls back to `clo.capture`, which
  looks the name up in the outer fstate and makes an immutable
  `binding.captured` copy with the outer type (so its facts); a name
  that is not capturable (`captureErr`: channels always; for kind "" any
  non-`inlineCap` value; a borrowed linear value for the others) is
  reported at its first mention and bound as `TyErr`. A linear capture
  (`cc.src`, the outer binding) must be alive in the outer fstate; in
  "own"/"auto" mode it is bound `borrowed`+`lent`+`view` (read-only:
  `readOnlyErr` and `borrowNote` name the closure), in "once" mode
  owned, and the body's end reports one not used up. After the body
  the outer bindings are consumed at the closure (moved in).
  `lookupOwn` (scope plus existing captures) is for shadow checks and
  `lenientIn`, `visible` for `closedClauses`. More than `maxCaptures` (4)
  is an error for kind ""; `ClosureE.Captures` (name, RT, Move, Mut) is the
  env order. Mutable captures (`cc.mut`, `mutCaptures`: names the body
  assigns without declaring): `mutErr` requires an outer `var`, scalar
  (`inlineCap`) and kind own/once (kind "" and "auto" are errors: the
  copy, not the outer var, would change) or linear (moved in: any kind
  but ""); a scalar binding is `mutable` with the outer `nat`, havocked
  (`fs.havoc(b, true)`) since earlier calls changed it. Linear state
  (`cc.state`): in an own/auto closure a linear capture in `cc.mut` or
  `cc.writes` (`writtenCaptures`: `assignedIn` plus arguments of calls
  that may write them, `writeSets`, and of calls through values) is
  owned (not `view`), havocked (`havoc(b, cc.mut[name])`: contents,
  plus length/indices when reassigned), and must be alive at the body's
  end and at each `ReturnS` (`stateKept`, also called by
  `earlyReturn`). A closure that `keepsState` (scalar or linear) and
  ends up kind "own" gets `reentryErr` when a parameter type
  `holdsLinFn` (an `own`/`once` fn, a `dyn`, or a record/enum/array/
  tuple/channel/instance holding one): only through its arguments could
  a call reach the closure again (captures predate it, no globals), and
  a reentrant call would change state under the outer call (the scalar
  case was unsound before: `c.f(c)` with the closure in `c`'s field).
  cgen binds an `own fn`'s mutable or state capture (`Capture.Mut`) to
  `ce->cI` in place (a `once fn`'s is a local copy). Errors go
  to the outer fstate's `report`. `?` in a closure: `desugarClosures`
  (innermost first, before the function's own pass) desugars a body
  whose written result is result/option (`ds.ret`: loops and statement
  branches too, `ReturnS` returns from `tl_clo_N`; `checkClosure` sets
  `in.params`, `assumePosts` and skips end checks when dead), else marks
  each `?`. In a `once fn`, `tryCheck` also reports owned captures,
  capturing first what the body names later (`onceOwned`). walkExpr
  descends into closure bodies (call graph, writes, `?`); checkJumps
  does not (the closure checks its own). In erased code (`fs.erased >
  0`) `recoverStatic` gives a static name as is (an assert in a closure
  about the outer `n`). cgen: a closure is `tl_clo_N(const tl_fn *self,
  params)` emitted into `g.closures` (with `g.env`/`g.loops` reset,
  captures copied out of `self->env` into locals), placed after the
  prototypes, spawn trampolines and thunks; building it memcpy's each
  captured local into `env[i]`. A linear closure with captures gets
  `struct tl_cenv_N { void (*drop)(void *); T c0; ... }` and
  `tl_cdrop_N` (drops the `Move` captures, frees the struct) in
  `g.closures`; building it mallocs the struct into `env[0]`; the body
  copies `ce->cI` into locals, and a `once` body then frees the struct
  (it owns the captures; its call used the value up).
- Errors and `?` (`try.go`): `result[T, E]` (`Ok(value)`, `Err(error)`)
  and `option[T]` (`None`, `Some(value)`) are generic prelude enums in
  `textPrelude`, added by `addTextPrelude` like `line` when a program
  mentions the type (signatures, fields, payloads, `let`/`var`
  annotations, static type args) or a variant name it does not declare
  itself; a user type of that name wins (no prelude copy), and a user
  variant `Ok`/`None`/... next to a used prelude enum is a clash error.
  `syntax.TryE{X, Bad}` is the postfix `?` (lexer token `?`, parsed in
  `postfix`; fmt prints it back, so the sugar stays in the source AST).
  `desugarTry` runs right after the prelude, before anything walks
  bodies (scc, passthru, computeWrites, generic registration): in a `fn`
  whose single result is written `result[..]`/`option[..]` (`tryKind`),
  `tail` walks tail positions (the body block, block results, branches
  of a tail `if`/`match`/`select`); `block` finds the first statement
  with a `?`, `hoist`s every unconditionally evaluated `?` of it
  (post-order, left to right; not into `if`/`match` arms, `&&`/`||`/`==>`
  right sides, nested blocks, select ops) into a `tryBind`, and makes
  that statement plus the rest of the block the `Ok(name)` arm of a
  `MatchE{Try: &TryInfo{Kind, Pos}}` whose other arm is `Err(error?) =>
  Err(error?)` (`None => None`). Generated names end in `?` (`f?`,
  `f?2`, `error?`), so they never clash; `recordBind`/`recordUse` skip
  them and cgen's `local` maps them to C (`localC`). Loop bodies
  (`loopBody`) and the branches of a statement `if`/`match`/`select`/
  block (`ExprS`, `stmtBranches`) are walked with `stmtMode`, in which
  `wrap` makes the Err arm `{ ReturnS{Err(error?)} }`: `syntax.ReturnS`
  has no syntax, `fs.earlyReturn` infers its value, `assumePosts`
  (borrowed arrays/records' `Post`), runs `checkReturn` (notes say "the
  early return of the '?' on line N" via `fs.early`), then assumes
  false and sets `fs.dead` like `break` (`fs.params` keeps the params;
  checkDecl skips its end checks if the body ends dead). cgen emits
  `return v;` (GNU C allows it in a statement expression). passthru
  gives no summary for a body with a `ReturnS`; `tryCheck` notes values
  bound before the loop (`outsideLoop`). `ds.ret` (a fn, or a closure
  with a written result/option type) allows this.
  Loop conditions/invariants/measures (`inLoop`), `assert`, clauses and
  non-`fn` decls set `TryE.Bad`; any other `?`
  left over gets `misplacedTry`, and `infer0`/`conv`/`pure` throw
  `Bad`. In `fs.match`, `tryCheck` (after the scrutinee is inferred,
  before the arms) checks the scrutinee is the same generic
  (`def.Generic == Kind`), that `result`'s last type argument (E) equals
  the function's (`syntax.TypeString`), and reports every owned linear
  binding still alive (`mustUse`) as "'x' would leak if this '?' returns
  early" and makes it lenient (no implicit drops). Facts: the Ok arm is
  an ordinary arm, so `tag == Ok` and passthru indices flow. When E
  differs, `convertErr` (`convert.go`) looks up `c.converts["E1 ->
  E2"]` (filled by `registerConverts` right after `desugarTry`: `convert
  fn` (`FnDecl.Convert`, contextual before `fn`), one by-value
  index-free param, one index-free result, no `requires`/type params,
  one per pair) and rewrites the Err arm's `Err(error?)` (also inside
  the `ReturnS`) to `Err(conv(error?))` in place (idempotent); without
  one it is the old error with a `convert fn` note. `buildGroups` adds
  an edge from every decl with a result `?` match to every conversion.
- Method calls (`method.go`): the parser gives every `x.f(args)` a
  `CallE.Method` (`f`) next to `Field`. `desugarMethods` runs first in
  `checkProgram` (before the prelude scan, `desugarTry`, scc, writes,
  passthru, generics; over bodies, clauses, closures' clauses, record
  invariants and `where`s): unless some record of the program declares
  a field named `f` of `TFn` type, of any kind (`own fn`/`once fn` too;
  `fieldNames(prog, true)`, stored in
  `c.fnFields`), the call becomes `CallE{Name: Method, Args: [x,
  args...]}` with `Field` nil and `Method` kept (cgen and every pass see
  a plain call; `fmt` prints the parsed `Field` form). A remaining field
  call whose `Method` is also a function (`isFunctionName`) is the error
  "'x.f(...)' is ambiguous" (`methodCheck`); an unknown method name gets
  `unknownMethod` (notes: a non-fn field of that name, a qualified
  `m.f`); a wrong arity notes the receiver (`argCount`). The LSP applies
  the same rule lexically (`fileAn.methodCall`, `rootAn.fnFields`): `f`
  in `x.f(` resolves like a call name (local, own top-level, plain
  import) unless it is a fn-typed field name or `x` is an import alias.
- Tool info (`check.CheckWithInfo`): `checker.info` is nil for `Check`,
  so every hook (`recordBind` in `letBind` and for params, `recordUse` in
  `use`) returns at once. With it, entries (`name: type` plus short path
  facts about the type's indices) are keyed by `diag.Pos` and added under
  `Info.mu`, since bodies are checked in parallel; the first entry per
  position and declaration wins (generic instances add one each).
- FFI (`check/ffi.go`, `cgen/ffi.go`): `extern fn f(..) -> T requires
  P ensures Q = "sym"` is a `FnDecl` with `Kind == KFn`, `Extern`,
  `CSym` (the written symbol, else the name as parsed, so qualified
  renaming does not change it) and `Body == nil`. `checkExtern` allows
  only params int/nat/u8..i32/bool/float/str, `text(n)`/`&text(n)`,
  `arr(int|u8..i32|bool|float, n)` owned or `&`, extern types owned or `&`, and
  results int/nat/u8..i32/bool/float/str/unit/extern type (float is `double`,
  u8 is `uint8_t`, i32 `int32_t`, ...: `stype`); no type params, no `decreases`,
  not `main`; the parser rejects bodies and `extern` inside `impl`.
  The signature is elaborated as usual (calls prove `requires`, assume
  `ensures`); `checkDecl` skips it like an axiom, so the contract is
  trusted. It has no body, so it is never in a recursive group and
  `computeWrites` finds no writes (C must not write borrowed arrays).
- Gradual verification (`check/gradual.go`, `cgen/gradual.go`):
  `checked fn` / `trusted fn` set `FnDecl.Checked`/`Trusted` (the parser
  reads `checked`/`trusted` as identifiers before `fn` only; not on
  lemma/axiom/spec/extern, not both); `fstate.checked` is set for both,
  `fstate.trusted` for trusted. `proveCheck(goal, pos, msg, &node.RTCheck)`
  replaces `prove` for the guards of the operation itself: `boundsCheck`
  (`IndexE`, `AssignIdxS` incl. `writeField`, `replace`'s `CallE`), the
  divisor (`BinE`) and `match` coverage (`MatchE`). In a checked/trusted
  fn outside erased code (`fs.erased == 0`, not ghost) a goal the solver
  does not prove sets the flag and is assumed (the C test stops the
  program first); elsewhere it is `prove`. The flag only ever goes from
  false to true (a node checked on several paths keeps its test). cgen
  emits for flagged nodes a test calling `tl_check_index/div/match(at,
  ...)` (`at` = `path:line:col`, root file from `GenerateFile`), which
  flush stdout, print `tygin: runtime check failed at ...` and exit 4
  (through `tlrt_fatal` with the runtime); `checkSupport` is added only
  when `g.checks`. A trusted fn skips **only its own contract**:
  `checkReturn` sets `fs.contract` around the result-type index
  equalities and `sig.Ens`, and there `proveWhy` returns false at once
  (not reported, not assumed; callers assume `ensures` as always).
  Every other obligation (callee `requires`, record invariants, enum
  `where`s, loop invariants, asserts, counted channels, slice/length
  bounds, termination) is proved as in a checked fn: anything else
  could break verified code outside it. `assume e;` (`AssertS.Assume`,
  a keyword; `assumeStmt`, rejected outside trusted fns) is the only
  other unproved fact. Other errors in checked and trusted fns get a
  note naming the rule (`gradualNote`). `try_get(a, i)` borrows (no linear elements) and
  returns `maybe[T]` (`maybeValue`: `instType` of the prelude generic
  enum `maybe[T: type] { Nothing, Just(value: T) }` from `textPrelude`,
  then `(tag == Just) == (0 <= i < n)`, and for int/bool arrays `in ⇒
  value == a[i]` through `justValue`, the promoted payload index).
  `try_set(a, i, v)` takes an array variable or `&` param (not a field,
  text or linear-element array), rebinds contents to `ite(in, store,
  data)`, appends to `fs.wrote`, returns `bool(in)`; `computeWrites` and
  `assignedIn` count it as a write of its first argument. `try_div`:
  `Just ⇒ b != 0 && value == a / b`, `b == 0 ⇒ Nothing` (C also gives
  `Nothing` for `INT64_MIN / -1`). cgen: `gradualCall`.
  Erased code cannot call it: `pure` and `conv` (via `c.externFns` in
  `constSym`, `sym.extern`) give FFI-specific errors. `extern type h
  drop "f"` (`Program.Externs`, `c.externs`) is `TyHandle{Name}`
  (`namedType` -> `handleType`): linear, borrowable (`&h`, field
  places), freed by `free` (cgen calls the drop), allowed in record
  fields and payloads (makes an enum linear in `group.go`), rejected as
  a channel message, type argument, `var` or lemma param. cgen: a
  handle is `void *` (`RHandle`); each extern fn gets `extern RET
  tlx_f(CPARAMS) TL_SYM("sym")` (an asm label with
  `__USER_LABEL_PREFIX__`, so no clash with headers) and a static
  wrapper `tf_f` with the Tygin signature that passes arrays/texts as
  `data, len`; `dropOf`/`free` call `tlx_drop_<type>`. `link "m"` /
  `link "x.c"` (`Program.Links`, header only, `link` is contextual)
  are added by `cmd/tygin` to the cc command (files after the
  generated C, then `-lname`, then `--ldflags`).
- Tests (`check/testing.go`, `cgen/testing.go`, `cmd/tygin/test.go`):
  `test fn name() { }` (`FnDecl.Test`; `test` is a keyword only before
  `fn`, like `checked`) is an ordinary `KFn` for the checker (verified,
  linearity), restricted by `checkTestDecl` (no params, result,
  contract, type params) and uncallable (`testNotCallable`: calls,
  `spawn`, function values). `Generate*` skip it like a lemma (no
  prototype, no body). `GenerateTests` (used by `tygin test`) compiles
  the tests and emits `tl_testmain`, run in place of `tf_main` (in
  `mainPlain` and the task main): it runs the root-file test named by
  `argv[1]` (`Pos.File == ""`; imported tests are verified, not run).
  The CLI starts the one binary once per test (isolation: crash, exit 3
  deadlock, timeout), prints `ok`/`FAIL name` and the output of failures,
  and exits 1 on any failure; `main` is optional. `expect(cond)` and
  `expect_eq(got, want)` (int/bool/float/str/simple enum) are built-ins
  that prove and assume nothing; a failure goes through
  `tl_expect_stop` (`test 'name' failed at file:line:col: expected W,
  got G`, exit 1; `tlrt_fatal` with tasks).
- Benchmarks (`cgen/bench.go`, `cmd/tygin/bench.go`): `bench fn name() { }`
  parses (`bench` before `fn`, like `test`) to a `FnDecl` with `Test` and
  `Bench` both set, so the checker, `testNotCallable` and the generators
  treat it as a test; `tygin test` and `testMain` skip `Bench`.
  `GenerateBench` emits `tl_testmain` as `benchMain`: argv[1] is the name,
  argv[2] the budget in ms; `tl_bench_run` (`benchC`) warms up, then
  doubles-ish `n` (predicted from the last batch, 1.2x to 100x) until a
  batch of `n` calls takes the budget, and prints `TYGIN-BENCH name n ns`
  on stderr, which the CLI turns into the `name n ns/op` table (the
  benchmark's own stdout shows with `-v`). `black_box(x)` (in `testBuiltins`
  of both packages) is a fresh unconstrained int/bool (or the same float)
  for the checker and an empty `asm volatile` with a `+m` operand in C.
  `tests/bench_check.sh` (`make bench-check`) is the toolchain benchmark:
  `tygin check` per file with `TYGIN_CACHE=off`.
- Packages (`internal/pkg`, `internal/load`, docs/packages.md): loading
  never fetches and never runs git; only `tygin pkg get`/`tidy` do
  (through `pkg.Source`). The checker and cgen know nothing of packages:
  a package file is an imported file whose `Pos.File` is
  `PATH@VERSION/file.tgn` (so overflow headers, qualified renaming and
  diagnostics work as before). cmd/tygin's `setLineFix` rewrites `-g`
  `#line` paths of package files to their cache files; the LSP's
  `fileURI` uses `File.Disk` (definition and related locations into the
  cache), and rename/references edits skip `ReadOnly()` files (rename of
  a name declared in a package is refused). The lock's hash is checked
  for every package a load imports; `tygin pkg get` re-checks versions
  already locked (a moved tag is an error).
- Notes that cite another place use `lineRef`/`posRef` (`pos.go`): "line
  N" in the same file, `path:N` in another, "line N of the main file"
  for the root.

## Language cheatsheet

```tygin
import "lib/ints"   // file start only: all declarations of lib/ints.tgn (relative to this file)
import "lib/stock" as stock   // qualified: stock.item, stock.take(it, 3), stock.Low
import "std/vec" as v   // 'std/...' is the standard library built into tygin (any file, any directory; $TYGIN_STD overrides)
overflow off   // file header: no overflow checks here (default: every runtime + - * / % << proved to fit in int64, an error if not; 'overflow warn': warnings)
import "github.com/u/geom/shapes" as geom   // a versioned package: tygin.pkg 'require github.com/u/geom v1.2.0' + tygin.lock; 'tygin pkg get github.com/u/geom'
fn get(a: &arr(int, n), i: int) -> int requires 0 <= i && i < n { a[i] }
fn fact(n: nat) -> (r: int) ensures r >= 1 decreases n { if n == 0 { 1 } else { n * fact(n - 1) } }
fn ack(m: nat, n: nat) -> int decreases m, n { if m == 0 { n + 1 } else if n == 0 { ack(m - 1, 1) } else { ack(m - 1, ack(m, n - 1)) } }   // lexicographic tuple
fn is_even(n: nat) -> bool decreases n { if n == 0 { true } else { is_odd(n - 1) } }   // is_odd likewise: mutual, each call shrinks
lemma l(a: nat, b: nat, c: nat) requires a <= b ensures a * c <= b * c decreases c { if c > 0 { l(a, b, c - 1) } }
axiom ax(a: int, b: int) requires a >= 0 && b >= 0 ensures a * b >= 0
enum State { Created, Paid, Shipped }
type order(s: State, p) requires p >= 0 { id: int, state: State(s), price: int(p) }
impl order { fn new_order(id: int, price: nat) -> order(Created, price) = order { id: id, state: Created, price: price } }
fn name(s: State) -> str = match s { Created => "new", Paid => "paid", _ => "other" }
enum reply(ok: bool) { Fail(code: int) where !ok, Done(value: int) where ok }
fn div(a: int, b: int) -> reply(b != 0) = if b == 0 { Fail(1) } else { Done(a / b) }
fn div_nz(a: int, b: int) -> int requires b != 0 = match div(a, b) { Done(v) => v }  // no Fail arm needed
fn sum(a: &text(i), b: &text(j)) -> result[int, perr] { let x = number(a)?; let y = number(b)?; Ok(x + y) }  // result/option built in; '?' returns the Err
fn span(r: (int(lo), int(hi))) -> int(hi - lo) requires lo <= hi { let (a, b) = r; b - a }   // tuple params; nested: let ((a, b), c) = e; linear if a part is
var st = (0, 1); for i in 0..n invariant st.0 >= 0 && st.1 >= 1 { st = (st.1, st.0 + st.1); } println(st.0);   // tuple var (whole); t.0 / len(t.1): a part
var g = arr_empty[T = arr(int)](h); g = arr_push(g, arr_new(w, 0)); g[i][j] = v; len(g[i]); free(replace(g, i, r)); free(g);   // rows: lengths and (int rows) contents tracked
ensures forall i, j :: 0 <= i && i < h && 0 <= j && j < w ==> t[j][i] == g[i][j]   // rows' contents in contracts; old(g)[i][j]; spec fn rect(g: arr(arr(int)), h: int, w: int)
fn head_or(o: option[arr(int)], d: int) -> int = match o { None => d, Some(a) => { let h = if len(a) > 0 { a[0] } else { d }; free(a); h } }   // arrays as type arguments
convert fn from_perr(e: perr) -> app_error = Parse(e)   // '?' on result[_, perr] in a fn returning result[_, app_error] returns Err(from_perr(e))
println(r.area()); v = v.vec_push(x); a.free(); 5.twice().twice();   // method calls: x.f(a) is f(x, a) (x borrowed/moved as f's first param says)
fn sum(a: &arr(int, n)) -> int { var i = 0; var s = 0; while i < n invariant 0 <= i && i <= n decreases n - i { s = s + a[i]; i = i + 1; } s }
while i < n invariant 0 <= i && i <= n decreases n - i { if a[i] == x { break; } i = i + 1; }   // after: !(i < n) or a[i] == x
for i in 0..n invariant forall k :: 0 <= k && k < i ==> a[k] == 0 { a[i] = 0; }   // after (n >= 0): the invariant at i == n
for i in 0..n rev invariant forall k :: i < k && k < n ==> a[k] == 0 { a[i] = 0; }  // i = n-1 down to 0; also 'step 2', 'rev step 3'
for x in a { s = s + x; }   for i, x in a invariant m >= 0 { if x > m { m = x; } }   // x == a[i]; a borrowed, may be written
for x in l { s = s + x; }   for i, x in l invariant c == i { c = c + 1; }   // lists: l borrowed (owned or &); with list(n): i < n inside, i == n after, no decreases
for i in 0..n { let v = parse(t, i)?; ... }   // '?' in a loop returns the Err from the function (nothing owned alive)
var buf = arr_new(4, 0); ... if size == len(buf) { buf = grow(buf); } ... free(buf);   // var arrays stay linear
spawn work(slice(a, 0, n / 2), clone(tx));   // slice(a, i, j): owned copy arr(T, j - i), 0 <= i <= j <= n proved, r[k] == a[i + k]
fn last[T: type](a: &arr(T, n)) -> T requires n > 0 = a[n - 1]       // last(colors), last[T = int](xs)
fn sort_by[T: Copy](a: &arr(T, n), before: fn(T, T) -> bool) { ... before(a[j], a[j - 1]) ... }   // sort_by(xs, less); let m = max[T = int];
fn climb(step: fn(x: int) -> (r: int) ensures r > x, v: int) -> int = step(v)   // climb(grow, 0): grow proved to fit; type { on: fn(int) -> int }
let k = 10; let add = |x: int| x + k; climb(|x| x + k, 0); vec_map(v, |x| x * k);   // closures: copy k (and its facts); b.on(1) calls a field
let get = |i: int| -> int { if 0 <= i && i < len(a) { a[i] } else { 0 } };   // captures an array: own fn(int) -> int, a moved in; get(1); free(get) frees a
fn total(f: &own fn(int) -> int) -> int = f(0) + f(1)   fn finish(job: once fn() -> int) -> int = job()   // own: called via borrow; once: used up by its call
finish(|| { let n = len(b); free(b); n });   // a 'once fn' body owns (and must use up) what it captured
var n = 0; let next: own fn() -> int = || { n = n + 1; n };   // state: the closure's own copy of n (outer n stays 0)
var seen = vec_empty[T = int](); let log = |x: int| { seen = vec_push(seen, x); vec_len(seen) };   // linear state: moved in, changed per call (no own fn/dyn params then)
fn run(o: option[fn(x: int) -> int requires x > 0]) -> int = match o { Some(f) => f(1), None => 0 }   // contracted fn types as type arguments
let o: own fn(int) -> int = double; finish(z);   // fn -> own fn / once fn, own fn -> once fn: boxed; option[fn() -> int], vec[own fn(int) -> int]
let ops = arr_new(2, double); var hs = arr_empty[T = own fn(int) -> int](2); hs = arr_push(hs, |x| x + k);   // arrays of fns; channel[T = once fn() -> int](4) moves jobs
fn max[T: Ord + Copy](a: T, b: T) -> T = if b < a { a } else { b }     // bounds: Eq, Ord, Copy, Show; only Copy copies/drops a T (else &T + free)
trait Shape { fn area(s: &Self) -> int ensures result >= 0 }          // methods with contracts; Self = the implementing type
trait Sized2: Shape { fn n(s: &Self) -> int  fn per(s: &Self) -> int = area(s) + n(s) }   // supertrait; 'per' has a default body
impl[T: Hash] Hash for option[T] { fn hash(o: &option[T]) -> int = match o { None => 0, Some(v) => hash(v) } }  // generic impl (in std/hash)
let d = dyn Shape(rect_new(2, 3)); println(area(d)); free(d);   // trait object: any type with an impl, dispatched at run time; linear; fn f(d: &dyn Shape)
var shapes = arr_empty[T = dyn Shape](4); shapes = arr_push(shapes, dyn Shape(Square));   // a mixed array: area(shapes[i]) borrows in place; replace, free
impl Shape for rect { fn area(r: &rect(w, h)) -> int ensures result == w * h = r.w * r.h }  // requires less, ensures more (proved)
fn total[T: Shape + Eq](a: T, b: T) -> int = area(a) + area(b)        // area(r) on a rect calls rect's impl; impls for int, enums, option[int] too
enum box[T: Ord] { Empty, Full(v: T) }                                 // generic types take bounds: box[bool] is an error
type ranks(k) requires k > 0 && sorted(top, k) { top: arr(int, k) }   // invariant over a field's contents
fn bump_last(r: &ranks(k)) ensures r.top[k - 1] == old(r.top)[k - 1] + 1 { r.top[k - 1] = r.top[k - 1] + 1; }  // write in place, invariant re-proved
fn work(a: arr(int, n), out: sender[int]) { free(a); send(out, n); close(out); }   // spawn work(xs, clone(tx));
fn give(a: arr(int, n), out: &sender[arr(int)]) { send(out, a); }      // arrays move; recv(rx) gives arr(int, m), m >= 0
let (tx, rx) = channel[T = part, n = 4](4); ... let p = recv(rx); parts[p.k] = p.sum; free(p);   // records/lists move; fresh indices + invariant
fn wait(a: &receiver[int], stop: &receiver[bool]) -> int = select { x = recv(a) => x, _ = recv(stop) => 0, after(100) => -1 }  // fair among ready arms
fn drain(rx: &receiver[int]) -> int { var s = 0; var go = true; while go { select { x = recv(rx) => { s = s + x; } closed(rx) => { go = false; } } } s }  // closed(tx): receiver gone
fn sq(k: nat, out: sender[int](k)) { var i = 0; while i < k invariant 0 <= i && i <= k && len(out) == k - i decreases k - i { send(out, i); i = i + 1; } close(out); }
let (tx, rx) = channel[T = int, n = 6](2); spawn sq(3, clone[n = 3](tx)); spawn sq(3, tx);   // counted: recv(rx) proved 6 times, close(tx) needs len(tx) == 0
var tx = out; for i in 0..k invariant len(tx) == k - i { tx = put(tx, i); } close(tx);   // a var endpoint; put(tx: sender[int](k), x: int) -> sender[int](k - 1)
enum option[T: type] { None, Some(value: T) }                          // option[int]; None typed from context or None[T = int]
fn unwrap[T: type](o: option[T]) -> T requires o != None = match o { Some(v) => v }
fn word(t: &text(n)) -> option[text] = if n > 0 { Some(slice(t, 0, 1)) } else { None }   // records/texts as T: instance linear
fn step(i: int, n: int) -> pval(i, n) = PFail(Oops)   // indices not fixed by payload/where come from the expected type
spec fn sorted(a: arr(int), n: int) -> bool = forall i, j :: 0 <= i && i <= j && j < n ==> a[i] <= a[j]
spec fn ordered(s: seq(int)) -> bool = forall i, j :: 0 <= i && i <= j && j < len(s) ==> s[i] <= s[j]   // ordered(a[lo..hi]): a seq carries its length; slices proved 0 <= lo <= hi <= n
fn bump(a: &arr(int, n)) requires n > 0 ensures a[0] == old(a)[0] + 1 { a[0] = a[0] + 1; }   // old(a): contents on entry
fn set0(a: &arr(int, n)) requires n > 0 ensures a == old(a)[0 := 7] { a[0] = 7; }             // a[i := v]: erased update
lemma first_le(a: arr(int), n: int, i: int) requires sorted(a, n) && 0 <= i && i < n ensures a[0] <= a[i] { }  // first_le(xs, n, 2)
spec fn all_on(a: arr(Light), n: int) -> bool = forall i :: 0 <= i && i < n ==> a[i] != Off   // simple-enum arrays: contents are tags (writes, old, slots, perm, map/set keys)
import "std/mset"   // mset(a, n), perm(a, old(a), n), swap(a, i, j), mset_store(a, n, i, v), ...; bools: trues, bperm, swap_bool; seqs: perm_seq(a[lo..hi], old(a)[lo..hi]), mset_swap_seq(a[lo..hi], i - lo, j - lo), bperm_seq
ghost let s = a; a[0] = 9; mset_store(s, n, 0, 9); ghost let k = n + 1;   // erased names: a snapshot of contents, an int; asserts/invariants/lemma args only
ghost var steps = 0; for i in 0..n invariant steps == i { ghost steps = steps + 1; }   // an erased var: joined, havocked, assigned only by 'ghost x = e;'
assert a[0] <= a[3] by { sorted_le(a, 4, 0, 3); }   // proof hint: the block's facts (lemma calls, asserts, ghost lets, reveals) prove it, then are dropped
spec fn pos(a: arr(int), n: int) -> bool = forall i {a[i]} :: 0 <= i && i < n ==> a[i] > 0   // trigger: instantiate for each a[i] term (reads, opaque/uninterpreted spec fn calls)
opaque spec fn sorted(a: arr(int), n: int) -> bool = forall i, j {a[i], a[j]} :: ..   reveal sorted;   // uninterpreted until revealed (to the end of the path / by block)
requires sorted(a[lo..hi], hi - lo) ensures perm(a[lo..hi], old(a)[lo..hi], hi - lo)   // erased slices: a[lo + k] at k, length passed; mset_swap(a[lo..hi], hi - lo, p - lo, q - lo)
import "std/vec"    // vec[T](n, c): vec_new(fill), vec_push(v, x), vec_pop(v), vec_get(v, i), vec_set(v, i, x), vec_len(v); contents stated for int/bool/simple-enum elements
var v = vec_new(0); for i in 0..k invariant v.n == i { v = vec_push(v, i); } ... free(v);   // a var holds a record; v.n is its index n
import "std/map"    // map[K: Ord, V](n): map_new(k0, v0), map_empty[K = text, V = int](), map_insert(m, k, v), map_get(m, &k) -> option[V], map_has, map_remove, map_size, map_key(m, i); int keys: map_in_keys(m.keys, n, k) specs, sorted keys
let m2 = map_insert(m, 7, 70); let got = map_get_or(m2, 7, 0); assert got == 70;   // proved for int/simple-enum keys (unknown for float/text keys)
match map_get(m2, &7) { Some(v) => { assert v == 70; } None => {} }   // o.value: the value inside Some (int/bool/float/simple-enum payloads); also hashmap_get, vec_try_get
let (o, m3) = map_take(m2, 1); match o { Some(a) => { a[15] = 1; free(a); } None => {} }   // texts/arrays as values keep their length: len(o.value), len(m.vals[i]), len(v.data[i])
import "std/set"    // set[T: Ord](n): set_new(fill), set_empty[T = text](), set_add, set_has, set_remove, set_size, set_at;  deque.tgn: deque_push_back/front, deque_pop_front/back (any T: deque_empty[T = order]())
import "std/utf8"   // match utf8_decode(t, i) { Char(c) => .., Invalid => .. }; i = utf8_next(t, i); utf8_check(t) == utf8_valid(t, n); utf8_count; utf8_append(t, c) requires utf8_scalar(c)
var b = map_empty[K = int, V = order](); let (old, b2) = map_put(b, 7, o); ... let i = map_index(b, 7); b.vals[i].price = 5; let (x, b3) = map_take(b, 7);   // map values of any type
var w = map_empty[K = text, V = int](); w = map_insert(w, t, 1); let i = map_index(w, u); println(w.keys[0]);   // text (and record) keys: moved in, looked up by borrow; t < u, t == u compare bytes
a[i].price = p - 1;  a[i].items[0] = 5;  o.id = 7;  o.state = Paid;  fill(a[i].items, 0);   // field writes (invariant proved): an element or a local takes new indices (o: order(Paid, p)); a '&' record's unindexed fields too
import "std/hashmap"  // hashmap[K: Hash + Eq, V](n, c): hashmap_new(k0, v0), hashmap_empty[K = text, V = order](), hashmap_insert, hashmap_get, hashmap_get_or, hashmap_has, hashmap_remove; put/take/take_entry/index for linear values; impl Hash for your keys
assert hashmap_has(h, k);  // int/bool/simple-enum keys (bool values too): has == hashmap_dom(h.keys, h.n)[k]; insert: dom(r) == dom(m)[k := true]; get_or: hashmap_at(h.keys, h.vals, h.n)[k]; walk: for i in 0..hashmap_size(h) { h.keys[i] .. h.vals[i] }
ensures result == hash[Self = int](x)   // the hash of an int/bool/simple-enum key as a static function (equal keys hash alike; nothing else known)
enum list(n: nat) { Nil where n == 0, Cons(head: int, tail: list(m)) where n == m + 1 }  // linear, on the heap
fn length(l: &list(n)) -> int(n) decreases n = match l { Nil => 0, Cons(_, t) => 1 + length(t) }  // borrowed match
fn append(a: list(n), b: list(k)) -> list(n + k) decreases n = match a { Nil => b, Cons(h, t) => Cons(h, append(t, b)) }
var cur = l; while cur != Nil invariant cur.n + k == n decreases cur.n { match cur { Cons(h, t) => { k = k + 1; cur = t; } } } free(cur);
var p = l;   // with l: &list(n): a borrowing var, steps with 'p = t' through a borrowed match; never freed
type book(n, k) requires k > 0 { owner: str, members: roster(n), limits: arr(int, k) }  // owns a list and an array
fn last_limit(b: &book(n, k)) -> int = b.limits[k - 1]   // b.limits borrows; k is its length
enum tree { Node(v: int, kids: forest) }  enum forest { Nil, Cons(t: tree, rest: forest) }  // mutual recursion: linear
enum slot { Empty, Full(o: order) }  let book = arr_new(100, Empty);   // array of a linear enum: every slot the one shared Empty
let p = Numbers(arr_new(3, 7)); match p { Numbers(a) => { assert a[2] == 7; free(a); } Nothing => {} }   // payload arrays: contents (and an unwritten length) are indices of the value
fn first(c: &cell) -> int requires c == Full && len(c.xs) > 0 ensures result == c.xs[0] = match c { Full(xs) => xs[0] }   // payload arrays in contracts: c.xs, c.Full.xs, h.b.items, o.value
var lines = arr_empty[T = arr(text)](2); lines = arr_push(lines, words(3)); println(lines[0][1]); free(lines);   // rows of linear values: elements are places; free drops all
var os = arr_empty[T = order](8); os = arr_push(os, new_order(1, 30)); println(os[0].price); let (o, rest) = arr_pop(os);   // records/texts as elements: grow, read in place
var v = vec_empty[T = order](); v = vec_push(v, o); println(v.data[0].price); free(vec_replace(v, 0, new_order(2, 5)));   // vec of records/texts
match replace(book, i, Empty) { Empty => false, Full(o) => { free(replace(book, i, Full(pay(o)))); true } }   // swap out, change, put back
match book[i] { Empty => 0, Full(o) => o.price }   // a[i] borrows in place; book[i] == Empty, f(book[i]) for '&slot'; free(book) frees all
fn initial(t: &text(n)) -> int requires n > 0 = byte_at(t, 0)   // text(n): owned bytes, linear like arrays; t[i] too
println(f"{name}: {n:5} at {x:.2}, state {s}");   // f-text: owned text; print/println/write_text free the temporary
let s = concat(text_of("ab"), t);   // text(2 + n); also append_text(s, u), append_byte(s, b), slice(s, i, j), int_to_text(x)
test fn clamps() { expect_eq(clamp(15, 0, 10), 10); expect(mean(xs) > 2.5); }   // 'tygin test f.tgn': verified, then each test runs in a process; expect/expect_eq test at run time
bench fn sum_1000() { let n = black_box(1000); if n >= 0 { black_box(sum_to(n)); } }   // 'tygin bench f.tgn -time 200ms': ns/op; black_box(x) = opaque int/bool/float
println(order);  println(l == m);  println(f"{p}");   // records and payload enums: structural, borrowed: order { id: 3, price: 10 }, Cons(1, Nil)
match read_line() { Eof => 0, Line(t) => { let k = len(t); free(t); k } }   // line; parse_int(t): IsInt(v) | NotInt
match get_env("HOME") { Unset => 0, Set(v) => { let k = len(v); free(v); k } }   // env; arg_count(), and arg(i) when i < arg_count() (an owned text; arg 0 is the program)
fn mean(a: &arr(float, n)) -> float requires n > 0 { var s = 0.0; for i in 0..n invariant true { s = s + a[i]; } s / to_float(n) }   // floats: IEEE values
fn clamp(x: float, lo: float, hi: float) -> (r: float) requires lo <= hi && !is_nan(x) ensures lo <= r && r <= hi = if x < lo { lo } else if x > hi { hi } else { x }   // NaN: comparisons false
fn luma(r: u8, g: u8, b: u8) -> u8 = (r + g + b) / 3   // u8..i32: range proved when stored, known when received; arithmetic is on ints
fn low(x: int) -> u8 ensures result == wrap_u8(x) = x & 0xff   // & | ^ ~ << >> (Rust precedence: x & 1 == 0 is (x & 1) == 0); 0xff, 0b1010; shift amounts proved in 0..63
fn mix(h: u64, b: int) -> (r: u64) requires 0 <= b && b <= 255 ensures r == wrap_u64((h ^ to_u64(b)) * 1099511628211) = wrap_u64((h ^ to_u64(b)) * 1099511628211)   // u64: own arithmetic, never mixed with int; to_int(u) proves u < 2^63; 0xcbf2_9ce4_8422_2325 is a u64 literal
var m = px[0]; for p in px { if p > m { m = p; } }   // px: &arr(u8, n): m is a u8 (each assignment proved to fit, range known after the loop)
let buf = arr_new[T = u8](n, 0); buf[0] = wrap_u8(x + 1); let b: u8 = to_u8(y);   // compact array; wrap on purpose; to_u8 proves the fit
match open_read(path) { OpenFailed(code) => code, Opened(f) => { read_line_from(f) ...; close_file(f); 0 } }  // file is linear
match open_write(path) { OpenFailed(c) => {}  Opened(f) => { write_text(f, "x\n"); flush(f); close_file(f); } }   // writes buffered; close_file flushes
match list_dir(dir) { ListFailed(code) => 0, Listed(l) => { free(l); 1 } }   // l: entries(n), linear list of sorted names (NoEntry | Entry(name, rest))
match listen_tcp("127.0.0.1", 0) { ListenFailed(c) => {}  Listening(l) => { let p = local_port(l); match accept(l) { AcceptFailed(c) => {}  Accepted(c) => { spawn serve(c); } } close_listener(l); } }
fn serve(c: conn) { match read_text(c, 512) { Closed => {}  Data(t) => { write_text(c, t); free(t); } } close_conn(c); }   // Data(t): 1 <= len(t) <= 512; connect_tcp(host, port) -> Connected(c) | ConnectFailed(code)
match connect_tls("example.com", 443) { ConnectFailed(e) => {}  TlsFailed(why) => { free(why); }  Connected(c) => { close_conn(c); } }   // a TLS conn is a conn; listen_tls(host, port, cert, key): CertFailed(why)
link "glue.c"  link "m"   // file start, with imports: a C file (relative to this file) or a library (-lm)
extern fn isqrt(x: int) -> (r: int) requires x >= 0 ensures 0 <= r && r <= x = "tg_isqrt"   // requires proved, ensures trusted
extern type session drop "session_close"   extern fn session_send(c: &session, x: int) -> bool   // linear void* handle; free(c) calls session_close
match try_get(a, i) { Just(v) => v, Nothing => 0 }   // maybe[T]; try_set(a, i, v) -> bool (written iff in bounds); try_div(a, b) -> maybe[int]
checked fn total(a: &arr(int, n), k: int) -> int { var s = 0; var i = 0; while i < k { s = s + a[i]; i = i + 1; } s }   // a[i] unproved: tested at run time (exit 4)
trusted fn isqrt(x: nat) -> (r: int) ensures r * r <= x { ... }   // checked fn whose own ensures/result indices are not proved (callers trust them); 'assume e;' only here
```

Built-ins: `arr_new(n, v)`, `arr_empty[T = E](cap)`, `arr_push(a, x)`, `arr_pop(a)` (growable arrays, any element type), `replace(a, i, v)` (swap: arrays of linear enums, records, texts, trait objects, and of copyable values), `try_get(a, i)`, `try_set(a, i, v)`, `try_div(a, b)` (checked: no proof needed), `free(a)` (arrays, records, linear enums, extern handles, trait objects and linear function values; any copyable value or a `T` value too: a no-op when copyable, so generic code drops any value), `len(a)`, `slice(a, i, j)` (arrays and texts), `print(x)`, `println(x?)`,
`read_int()`, `read_byte()` (`-1..255`, -1 at EOF), `sleep_ms(ms)`; fixed widths: `to_u8(x)`, `wrap_u8(x)` (and `_u16 _u32 _i8 _i16 _i32`; also in specs), `arr_new[T = u8](n, v)`; u64: `to_u64(x)`, `wrap_u64(x)`, `to_int(u)`, `arr_new[T = u64](n, v)`; floats: `to_float(i)`, `to_int(x)`
(truncating, saturating, NaN is 0), `is_nan(x)`, `is_finite(x)`, `sqrt(x)`, `floor(x)`, `ceil(x)`, `fabs(x)`, `pow(x, y)`, `exp`, `log`, `sin`, `cos`, `tan`, `atan2(y, x)`, `round`, `pi()`,
`parse_float(t)` (`IsFloat(v)` | `NotFloat`), `float_to_text(x)`; clocks and random: `now_ms()`, `wall_time_s()`,
`random_int(lo, hi)` (needs `lo < hi`; result in `[lo, hi)`), `random_float()`, `seed_random(s)`, `abort(msg)` (exit 4, assumes false after it; `check/stdlib.go`, `tl_abort`); allocation sizes go through `tl_bytes` (overflow = exit 2 "array too large"); texts: `text_of(s)`, `concat(a, b)`,
`append_text(a, b)`, `append_byte(t, b)`, `slice(t, i, j)`, `byte_at(t, i)`, `text_eq`, `text_cmp`, `int_to_text(x)`, `text_to_bytes(t)`, `bytes_to_text(a)`, `bytes_to_ints(a)`, `ints_to_bytes(a)` (borrow, copy, equal contents; the last proves every element in 0..255),
`parse_int(t)`, `parse_u64(t)` (`IsU64(v)` | `NotU64`), `u64_to_text(x)`, `read_line()`, `f"..{x:5}.."` (interpolated owned text); files: `open_read(path)`, `open_write(path)`, `read_line_from(f)`, `write_text(f, x)`,
`close_file(f)`, `flush(f)`, `remove_file(path)`, `file_info(path)`, `file_exists(path)`, `process_id()`; directories: `list_dir(path)` (`Listed(e: entries(n))` | `ListFailed(code)`), `make_dir(path)`, `remove_dir(path)`;
sockets: `listen_tcp(host, port)`, `local_port(l)`, `accept(l)`, `connect_tcp(host, port)`, `read_text(c, max)` (`Data(t)` | `Closed`), `read_text_within(c, max, ms)` (`TimedData(t)` | `TimedClosed` | `TimedOut`), `wait_readable(h, ms)`, `read_line_from(c)`, `write_text(c, x)`, `close_conn(c)`, `close_listener(l)`; TLS: `connect_tls(host, port)`, `connect_tls_ca(host, port, ca)` (`Connected(c)` | `ConnectFailed(code)` | `TlsFailed(reason)`), `listen_tls(host, port, cert, key)` (`Listening(l)` | `ListenFailed(code)` | `CertFailed(reason)`); UDP: `bind_udp(host, port)` (`Bound(u)` | `BindFailed(code)`), `send_to(u, host, port, x)`, `recv_from(u, max)` (`Datagram(t, host, port)` | `RecvFailed(code)`), `close_udp(u)`; program: `arg_count()`, `arg(i)` (owned text, `0 <= i < arg_count()`), `get_env(name)` (`Unset` | `Set(value)`); and for tasks `channel[T = int](cap)`
(or `T = arr(int)`, `T = text`), `send(tx, v)` (dropped if the receiver is closed), `recv(rx)` (exit 3 if no
sender is left and it is empty), `clone(tx)`, `close(e)`; counted: `channel[T = int, n = k](cap)`,
`clone[n = j](tx)`, `len(tx)` (static only); tests: `expect(b)`, `expect_eq(a, b)` (runtime, exit 1; in `test fn`s);
statements `spawn f(args);`, `for i in lo..hi [rev] [step k] invariant I { }`, `for x in a { }`, `for i, x in a { }`; expression `select { x = recv(rx) => e,
send(tx, v) => e, closed(rx) => e, closed(tx) => e, after(ms) => e }`; closures `|x: int| e`, `|x| e` (typed by the expected fn type), `|x: int| -> R requires .. ensures .. { .. }`, `|| e`. Comments: `//` and `/* */`. Number literals allow `_`; float literals `1.5`, `2.0e10`, `1e-3`.
`docs/reference.md` is the user-facing one-page list of all of these (keep it in step).

## Known gaps

- Tuples cannot be borrowed (`&(..)`, or a `&` part: a tuple is not a
  place, and there is no borrowed `let (..)`), compared, printed,
  captured by closures, or be fields, payloads, array elements, channel
  messages or type arguments. A tuple `var` changes only as a whole (no
  `t.0 = v`), `t.0` reads only copyable parts at run time, part paths go
  two levels deep at most (`t.0.1`; `t.0.1.2` is a malformed number),
  and an array length inside a tuple parameter is static only (`len(a)`
  after `let`). Indices through `T` do not follow a tuple taken apart from a
  parameter in a generic body (`swap[A, B](p: (A, B))` gives no facts).
- Arrays as type arguments: an array held by a generic payload is
  read-only in place (a generic record's array field is a slot and
  writable).
  `map[K, arr(int)]` holds arrays through `map_put`/`map_take`/
  `map_index` only (the copying `map_insert`/`map_get` need `V: Copy`).
- Arrays of arrays: the rows' contents are tracked only for rows of
  ints, fixed widths, u64s, simple enums and texts (their lengths);
  rows of bools, floats, strs, payload enums, records and rows are
  known by their lengths only (each read of such a row is unknown: lend
  it to a `&` parameter), and a text's bytes in an `arr(text)` are not
  tracked. In a generic instance (`vec[arr(int)]`) the rows' contents
  are not contents in static expressions (such clauses are dropped),
  and a non-generic function cannot name `v.data[i][j]` of a
  `vec[arr(int)]` statically either (reads at run time are tracked).
  A loop or callee that writes into rows forgets the contents of every
  row (lengths kept), like a write anywhere in a plain array. Spec fns
  and lemmas take `arr(arr(int))` but not slices of it (`g[a..b]`), nor
  `[i := r]` updates of rows. No rows of function values. `for x in g[i]` is not allowed (iterate `for j in
  0..len(g[i])`), `g` itself is not contents in static expressions
  (only `len(g[i])`), and a channel message cannot be an array of
  arrays.
- `==`/`print` on records and enums with payloads: `<` only on records
  (field by field; not on payload enums, nor on records with bool, str,
  array or payload-enum fields), `str` fields cannot be compared (texts
  can), and a bare array (not a text) cannot be compared or printed
  whole (only inside a record or enum), and the static result is an
  unknown bool (only tags of tag-indexed enums are related; equal texts
  have equal lengths). A generic taking `T: Eq`/`T: Ord` by value must
  use each value exactly once (only `Copy` copies), so to work with
  linear types it takes `&T` or frees what it drops.

- Overflow checking is an error by default (`check` mode); a file opts
  out with `overflow warn` (warnings, three printed in full, then a
  count; they never fail) or `overflow off`, a run with `--warn-overflow`
  or `--no-check-overflow`. A header line is per file: an imported
  library's own line decides for the operations in it, unless the
  command line overrides all files. Code written for the old warning
  default needs `overflow warn` (or bounds) to check again.
- u64: no `to_u8` of a u64 (go through
  `to_int`), `~` in specs is int's (`-x - 1`;
  write `18446744073709551615 - x`), and no `i64` (int is it).
- Fixed-width ints: arithmetic on a `u8` gives an
  int (`var s = b + 1` is a plain int), `arr_new` without `[T = u8]` or an expected
  `arr(u8, ..)` type makes an `arr(int)`, and an `arr(u8)` is not an
  `arr(int)` (convert with `bytes_to_ints`/`ints_to_bytes`, copies;
  `text_to_bytes`/`bytes_to_text` for texts: `check/bytesconv.go`). In static expressions
  `to_u8(x)` is just `x` (nothing proved there). Texts stay
  `text(n)`, not `arr(u8, n)`.
- Bitwise operators: identities between unknowns (`(x ^ y) ^ y == x`)
  are proved by the bit-vector retry only for int64/u64 values (a
  lemma or ghost code must bound its ints) and only with the facts in
  the goal's cone that have no arrays, quantifiers, spec fns or floats;
  a goal with a quantifier other than a positive `forall`, an array
  read or a spec fn is not retried (its counterexample may still be
  spurious), and products nested past 512 bits are not either. A
  retry that times out keeps the main answer. No
  compound assignment (`x = x | m;`), no `>>>` (logical shift), and no
  bit operations on bools.
- Contents are tracked only for int, bool and simple-enum arrays (and
  arrays of rows: their lengths, and the contents of int rows);
  str/float/payload-enum/record/text reads are fresh. In a lemma or
  spec fn an `arr(Color)` is an int array with no tag range (state it
  in `requires`); a counterexample shows enum contents by variant name
  only where the contents var was marked (lemma params show tags). Arrays of records and texts start empty
  (`arr_empty`) and grow with `arr_push`: there is no `arr_from(n, f)`
  and no in-place swap of two elements. A record cannot hold an array
  of itself (put the recursion in an enum: `enum tree { Node(v: int,
  kids: arr(tree)) }`). An element of a linear-enum array is read-only
  in place: change it by `replace`. A record element is written in
  place (`a[i].price = v`, `a[i].items[k] = v`), but nothing is known
  about it afterwards (each read is fresh), so `a[i].items[k]` with `k`
  past what the invariant promises needs a check. Field assignment
  changes the type only of a local variable written directly (`o.price
  = v`): a `&` record's indexed fields and a field of a field
  (`b.o.price = v`) keep their value, and a loop that assigns a field
  forgets the indices only that field carries (invariants restate
  them). Unindexed scalar fields stay holes, fresh at each read, so
  `o.id = 7; assert o.id == 7` is not provable; `a[i] == V` works only when `a` is a variable; a borrowed
  `match` on `a[i]` may not change `a` at all in its arms, even at
  another index. Lemmas/axioms take array *contents*
  (`arr(int)`), not arrays. Ghosts (`ghost let`, `ghost var`) hold
  only ints, bools and int/bool/simple-enum contents; a ghost var's contents change
  as a whole (`ghost s = s[i := v];`). Multisets
  (`std/mset.tgn`) are for int and simple-enum (`mset`) and bool
  (`trues`) arrays, not str/payload-enum arrays (untracked). Slices `a[i..j]` passed as plain
  contents (`mset`, `perm`: `arr(int)` params) need their length
  written (`j - i`); only `seq(T)` params of spec fns, lemmas and axioms
  take it along (no seq results, `ghost let` keeps a length but has no
  seq type). Slice bounds in a `requires` are proved under the whole
  precondition (not left to right). Counterexamples for an uninterpreted
  spec fn of a slice show slices of at most 6 elements, and none when a
  slice's bounds are a quantifier's variable (then: "gave up", or a
  counterexample without those facts for a goal without slices).
- Fields and payloads cannot hold channels (so records sent over
  channels never hold endpoints or files). Arrays inside records are
  written in place only when their contents are tracked: not inside an
  enum payload (tracked there, but read-only: change it by an owned
  `match` and a new value), nor through a borrowed `match`. A payload's
  arrays are named in contracts by a path (`c.xs`, `c.Full.xs`) that
  does not test the variant (write `c == Full` beside it; an indexed
  enum's tag is not static, use a `where`), reaches only what the
  value's indices hold (no length for `Boxed(b: box)` without an index),
  and at run time is not allowed (match instead); an enum field without an index for its variant may
  be any variant at each read (its payload contents are still known
  per variant). A record's invariant must
  hold after every single write (temporarily breaking it needs taking
  the record apart in its impl). Writes into str/enum arrays in records
  are allowed (nothing tracked). A record can recurse only through an enum. Generic types
  take int/nat/bool/str/float/enum/record/text type arguments (an
  instance holding a linear one is linear: `option[list]`,
  `option[text]`, `result[order, E]`, `vec[order]`, `option[arr(int)]`,
  `vec[arr(int)]`). A text, array or record
  held through `T` keeps its length/indices and contents (promoted
  holes and slots), but an array there is read-only in place. Channels carry records and linear
  enums (as messages written without indices: `sender[part]`,
  not `sender[part(3)]`), but not arrays of records or texts, and the
  receiver learns only the invariant.
  `channel[T = pair[int, bool]]` parses only when the first type
  argument is a built-in type (`T = option[State]` would be an index
  expression; use a signature `sender[option[State]]` there).
- `var` holds scalars, arrays, linear enums, records, function values
  (linear `own fn`/`once fn` ones like arrays), tuples and channel
  endpoints, not files; a record `var` cannot borrow (no `var w = v` from `v: &vec[int]`).
  A borrowing list `var` starts only from a `&` parameter (or a field of
  matching one, or the element of a `for x in l`; one from an owned
  list's loop stays inside that loop) and only walks forward. `==` on a linear enum is only the
  variant test `x == V` with a payload-free `V`.
  `break` and `continue` are statements only (not inside expressions), and
  a `break` cannot use up an outside linear value (free it after the loop).
  `for` steps by a positive amount (`step k`, down with `rev`);
  `for x in a` needs a named array (a variable or field) with copyable
  elements (not linear enums); `for x in l` walks only list-shaped enums
  (one empty variant, one element + rest variant: no trees, no several
  element fields), only forward, without taking nodes apart (an owned
  walk that frees as it goes needs a `var`), and invariants name the
  rest of the list only through the counter `i` (no name for the rest
  itself; without a length index the loop is partial); and with a
  computed step the counter's congruence modulo `k` is not known. Its
  invariants are proved at the first value (`lo`, `hi - 1` with `rev`)
  even when the range is empty, and after a plain range they are known
  at `max(lo, hi)` (after `rev`/`step` only `!cond` and the head facts);
  vars it assigns are havocked even when it runs no iteration.
- Traits: no associated types. Trait objects (`dyn Tr`) need
  object-safe traits (each method takes `Self` once, first), are always
  boxed and linear (even holding an int), are array elements only
  through `arr_empty`/`arr_push` (no fill value), cannot be channel
  messages, are never packed
  again (no upcast from `dyn Sub` to `dyn Super`: pack the value as the
  one you need), have no `==`/print/match, a method called through one
  cannot be a function value or spawned, and calls through them are
  outside the termination measure check (like function values). A generic impl is for a generic type applied to
  its parameters (no blanket `impl[T] Tr for T`), overlap ignores
  bounds (no specialization), and inside a generic impl's own check a
  call at an archetype type knows only the trait's contract (except the
  method's own recursion). A default body is checked against the trait
  only; an error a copy finds at another type is reported with a note.
  Every method takes a `Self`
  argument (no `fn zero() -> Self`), method names are global, and a
  trait's contract cannot speak about `Self` values (only ints and
  bools). A trait method's impls share one write set and are all edges
  of the call graph, so one impl that writes (or recurses) makes every
  call of that method count as writing (or as in its group).
- Function values are called only through a local name or a field
  (`f(x)`, `b.on_click(x)`; not `f(1)(2)` or `(|x| x)(1)`; an element
  `a[i]` of an `own fn` array through a `&own fn` parameter), are type
  arguments (with a contract: an instance of its own, named with
  positional `p1`/`r1` names in messages), and a value of one function type never converts to
  another; between kinds only `fn` -> `own`/`once` and `own` -> `once`
  (boxed; a `&own fn` parameter takes no `fn`). A copyable `fn` closure
  captures at most four word-sized copyable values; anything more makes
  it an `own fn`, whose body reads its linear captures or changes them
  as state (alive at every return), and keeps scalar state in copies of
  `var`s (when given an `own fn` type); nothing is known about state at
  a call, and a closure with state takes no `own fn`/`once fn`/`dyn`
  parameters (no reentry), or a `once fn`
  (only where expected). Closures cannot capture channel endpoints or
  borrowed values. A closure's own `requires`/`ensures` mention only its
  parameters (its type is closed), so captured facts help the body but
  never callers. `?` in a closure needs its result type written. A call through a value may write every
  borrowed argument; a type without `ensures` tells nothing about the
  result. `decreases` proves termination modulo the values called. A
  result fn type with clauses needs parentheses: `-> (fn(int) -> int
  ensures result > 0)`.
- Type arguments carry no indices; indices flow through `T` only when a
  result is (syntactically) one of the inputs, a payload/field of one, or
  built from them (`passthru.go`). Computed results (`x + 1`), array
  reads and `var`s give no fact. Generic bodies (functions and types) are
  checked only when instantiated, except functions with a bound, which
  are also checked once against their bounds. Only `Copy` lets the
  declaration's own check copy or drop a `T` (Eq/Ord/Show and traits
  do not), so a generic that copies needs `T: Ord + Copy` and then
  rejects texts and records at the call; a bounded declaration
  cannot use a `T` value in static expressions (`requires x < y` over
  `T`) or `match` on it, and its `T: type` parameters are treated as
  linear.
- Collections (`std/vec|map|set|deque|hashmap.tgn`) are library code with
  prefixed names (`vec_push`, `map_insert`: one plain-import
  namespace, no methods). `vec[T]` holds any array element (records,
  texts and linear enums too: `vec_empty`, `vec_push`, `vec_pop`,
  `vec_replace`, reads in place through `v.data[i]`, an `arr(T, n)` of
  exactly the elements); the copying functions (`vec_get`, `vec_set`,
  `vec_new(fill)`, ...) need `T: Copy`. `deque[T: type](n, f)` (two
  stacks, `f` elements in the reversed front half) and `map` values
  (`vals: arr(V, n)`, moved by `map_put`/`map_take`, found by
  `map_index`) hold any type too. `map[K: Ord, V](n)` keeps `keys:
  arr(K, n)` and `vals: arr(V, n)` of exactly its entries (no capacity
  index), so keys may be texts and records (`Ord` by bytes / field by
  field): moved in by `map_insert`/`map_put` (freed when equal to a
  stored one), lookups and removals take `k: &K` (a plain `K` at a
  copyable `K`, so `map_has(m, 7)`), `map_take_entry` gives the stored
  key back; `map_key`/`set_at` need `Copy`. Entries go in and out at an
  index by carrying elements with `replace` (`map_insert_at`/
  `map_remove_at`, O(n), contents stated for tracked elements). Hash
  maps take the same kinds of keys (with `Hash + Eq`: texts, records)
  and values (any type) with the same moves (`hashmap_put`,
  `hashmap_take`, `hashmap_take_entry`, `hashmap_index` for in-place
  `m.vals[i]`; `hashmap_get`/`_get_or`/`_val` need `V: Copy`,
  `hashmap_key` `K: Copy`); an index is valid until the next removal
  (swap-with-last). Contents specs hold only where contents are tracked: maps and
  sets state sortedness (the type's invariant) and membership
  (`map_in_keys`) for int and simple-enum keys, int/bool/simple-enum
  values; with float, text or record keys those clauses are dropped (`opaque.go`) and
  only sizes are proved. `map_get`/`hashmap_get`/`vec_try_get` state
  the value inside `Some` (`o.value`) only for int/bool/float/simple-enum
  values; for text and array values the collections state only lengths
  (`len(o.value)`, `len(m.vals[i])`), for records nothing. `vec`'s generic functions state contents (the `vec_*_int`
  copies are gone). The
  hash map proves equal keys hash alike (`hashagree.go`) and, for int,
  bool and simple-enum keys, its key set, values and exact size changes
  (`hashmap_dom`, `hashmap_at`; int/bool/simple-enum values; bools read
  as 0/1, `boolint.go`), so
  record/text/option keys keep only size bounds (`n <= p <= n +
  1`, and `(o != None) == (p == n)` from `hashmap_put`/`_take`), and a key type holding a
  float cannot implement `Hash` at all. A program's own proofs do not
  see that a hash map's keys are distinct (`m.keys[i] != m.keys[j]`) or
  its table (the guarded `hashmap_private()` part of the invariant);
  `hashmap_dom`/`hashmap_at` say what they need. `hash[Self = T](x)` in specs
  exists only for int, bool and simple enums, and says nothing about
  the value. Contents
  dropping is per top-level conjunct, in contracts, record invariants,
  loop invariants and asserts only (not lemma calls or `ghost let`s),
  and silently drops a template's clause about a concrete untracked
  array too.
  `vec_empty`, `deque_empty`, `map_empty[K, V]()`, `set_empty[T]()`,
  `hashmap_empty[K, V]()` need no value (`map_new(k0, v0)`,
  `set_new(fill)`, `hashmap_new(k0, v0)` drop theirs). A `vec`'s capacity is at most 2^48, a
  map's (and so a set's) and a deque's length 2^48 (`map_room`,
  `deque_room`) and a hash map's 2^40. Every `std/*.tgn` file is in the
  default `check` mode, so an overflow in library code is an error, never a warning
  in a user's program (`tests/warn/std_all.tgn`); a full collection at
  its maximum would stop with `abort` in `vec_grown`/`map_room`/
  `deque_room`, unreachable in practice. `std/time` bounds `days_from_civil`'s
  day (`d <= 31`) and `time_num`'s digit count (`k <= 4`); `std/json`'s
  pretty printer takes a nesting level `<= 2^32` (`json_deeper`) and
  list lengths count with `json_succ`. Lookups return the built-in
  `option` (a program's own `option` replaces it for the libraries too).
  In a `checked fn` library preconditions (`vec_get`'s `i < n`) are
  still proved; `v.data[i]` is runtime-checked against the capacity
  only.
- Floats: rounding is known only by facts (error bound, monotone, fixed
  points at the doubles a query names, exact small integers), so
  `x / 2.0 < x` or `w + 1.0 < 11.0` from `w < 10.0` are not proved, and
  a counterexample may pick a real that is not a double (`~0.333..`) or
  a rounding the hardware would not do. A product of two unknown floats
  gets only range facts (no error bound), and long chains of such
  products can still run into the solver's timeout. The sign of a zero is not
  modelled (`x / 0.0` has an unknown sign each time). Float fields,
  payloads and array elements carry no facts (fresh per read; no float
  contents), and `spec fn`s and quantifiers do not take floats (lemmas do).
  `pow`/`exp`/`log`/trigonometry give fresh values. The C side must be
  IEEE binary64 round-to-nearest per operation (x86-64 SSE2; no x87, no
  `-ffast-math`, `-ffp-contract=off`). No `%` on floats, no float
  literals for inf/NaN, no facts about float values of libm functions,
  and no float hex/`inf`/`nan` parsing. Random numbers come from one shared
  atomic state: with several tasks drawing, a seed fixes the stream
  but not which task gets which number.
- The disk proof cache is keyed by the canonical query and the solver's
  version; set `TYGIN_CACHE=off` to force fresh proofs when debugging
  the solver bridge.
- Proof hints: triggers are only array reads and uninterpreted/opaque
  spec fn calls (with `+ - *` inside; no comparisons, `if`, `/`, `%`,
  bit operators, defined spec fns), and are dropped silently where
  slices are lowered; a `reveal` lasts to the end of its path (scope it
  with `assert .. by`), opaque definitions are not visible inside other
  spec fns' bodies, and an `assert .. by` block cannot hold runtime
  statements, `ghost var`s or `assume`. `-stability` perturbs seeds and
  fact order only (not the solver version itself), keys obligations by
  position, message and goal text (instances of one generic at one
  position collapse to the worst), and its times include the machine's
  load.
- Recovery is per statement: after a structural error the rest of that
  statement is not checked (errors inside it are lost until it is fixed),
  errors after touching a poisoned value are dropped even when they are
  independent, and a linear value mentioned by a failed statement is
  never reported as leaked, nor is a `let` bound to a call that failed
  a check (until the call is fixed). A poisoned `let` is an int in static
  expressions, so using a poisoned bool in an invariant drops the whole
  loop statement. A clause with an error is dropped whole (all of a
  `decreases` tuple), and the goals it could affect are not reported, so
  real errors near it may show only once it is fixed; errors in
  parameter or result types still stop the check before bodies.
- The embedded standard library has no per-file definition link in the
  LSP (the client cannot open it; set `TYGIN_STD` to get one), and a
  user directory named `std` cannot be imported by a relative path
  `std/...` from the root (the path always means the library).
- Packages: versions are `vX.Y.Z` tags only (no pre-releases,
  branches or commits, no major-version suffixes), a package is a whole
  repository (manifest at its root), private repositories work only as
  far as `git clone` does without prompts, `tidy` sees only `.tgn` files
  under the manifest's directory, and the LSP has no command to fetch.
  Only the root manifest's `replace` lines apply.
- Plain imports share one namespace; `as` imports are qualified but a
  file has one prefix and cannot be imported both ways. Qualified imports
  are not transitive (`m.n.f` does not exist).
- Hover info comes from the last check of a document; while the text is
  being edited, entries are matched by position and name, so they may be
  missing until the next check. Completion of locals is by declaration
  and position, not by block scope. References and rename resolve names
  lexically without types: a field name declared by several types, an
  import alias, and the built-in prelude enums cannot be renamed, and
  `x.f` is a field by name only. Quick fixes are offered only where the
  edit is certain (see docs/tooling.md).
- For uncounted channels closing is a runtime matter, not proved: a
  plain `recv` with no senders left stops the program (status 3), and a
  select arm that can never go ahead (send to a closed receiver, recv
  with no senders) just never fires (the deadlock check catches it only
  if every task is stuck). Counted channels rule out the status-3 recv,
  but not deadlock or a sender task that never runs to its sends.
  Counted endpoints cannot be borrowed (keep one in a `var` and pass it
  through a helper that returns it: `tx = put(tx, x)`). Counts are not
  runtime values. Fields and payloads still cannot hold endpoints.
  Fair select is random, not round-robin; priority needs a nested
  `select` under `after(0)`. Language-level I/O is stdin
  (`read_int`/`read_byte`/`read_line`), stdout (`print`), files
  opened by path, directories and TCP sockets (no seek, permissions or owners,
  binary reads, connected UDP sockets or multicast; TLS without client
  certificates, ALPN, session resumption, version/cipher choice or a
  handshake timeout for `connect_tls`, untested on macOS; a read error looks like
  EOF/`Closed`; regular-file reads and writes in tasks run on the worker
  since the kernel reports them always ready; name resolution blocks
  the worker; buffered file bytes are lost on runtime error exits;
  channels cannot carry a `conn`, so a connection reaches a task only
  through `spawn`). An f-text has an unknown length and unknown bytes, only
  `print`/`println`/`write_text` take one as a temporary (bind it with
  `let` elsewhere), a hole is one expression (no `{x:?}`, no nested
  f-text temporaries, no records/arrays/payload enums) and specs are only
  width, `<` and a float precision. Texts are bytes: `len`/`slice`/`byte_at`
  count bytes, and UTF-8 is `std/utf8` (decoding forward only, no
  normalization or case mapping, no `\u{..}` escapes, and validity is
  proved kept by `utf8_append` only, not by `slice`/`concat`); only `text_of` literals
  and `append_byte` results have known contents, and an `arr(text, n)`
  knows only each element's length `>= 0`. stdout stays blocking (shared with
  other processes), so a pipe filled by another process between the
  readiness check and the write can still block a worker; output still
  being written by a flusher when the program stops on an error may be
  cut. kqueue is not used, macOS gets poll(2). Tasks are not preempted:
  a loop that never waits keeps its worker.
- `std/time`: dates cover years 1..9999 (Unix `-62135596800 <= t <
  253402300800`); time zones are fixed UTC offsets (`-840..840` minutes,
  `date_from_unix_at`, `date_format_at`, `time_parse_unix`); `std/tz` reads
  the system tz database (offsets up to +-18h; abbreviations of 1..7
  bytes of letters, digits, `+`, `-` (a longer footer abbreviation makes
  the footer ignored, a longer or odd one in the file is `BadData`);
  `instant_in_zone` reports at most the two earliest instants of a
  wall-clock time in odd files with several changes within a day; a
  rule-less or daylight-saving-without-rules footer makes
  the last transition's offset last forever, transition times beyond
  +-2^40 s are clamped), no leap seconds, and the text round trip of
  offsets is tested rather than proved (text contents are not tracked).
- Measures in one group must be tuples of the same length (no
  padding). The call graph
  is syntactic, so a call in a branch that never runs still joins a
  group. Calls out of a group are not compared: a terminating group may
  still call a partial function or run a loop without `decreases`.
- FFI: extern fn contracts are trusted (nothing checks the C side,
  including that it does not write borrowed arrays or keep borrowed
  handles). No callbacks into Tygin, no variadic functions, no C structs
  by value (wrap in glue), no facts about float results, and results cannot be arrays,
  texts or records. Extern handles have no indices, cannot be messages,
  `var`s or type arguments, and are always "live" (a C `NULL` must be
  handled by the C side). A blocking C call blocks its worker thread;
  C writes to stdout bypass Tygin's task output buffer.
- `?` works only in a `fn` whose result is written `result[..]` /
  `option[..]`, with the same error type or one `convert fn` between
  the two (no chaining of conversions), and only in
  statements of the body, tail branches, loop bodies and branches of
  statement `if`/`match`es: not in branches whose value is used, loop
  conditions/invariants, `&&`/`||` right sides
  or erased code. Its
  operands run before the rest of their statement (hoisted). No owned
  linear value may be alive at a `?` (no automatic drops). The
  desugared `match` is one statement for error recovery, so a
  structural error in a `?` operand hides errors in the rest of the
  function.
- Method calls: `x.f(..)` is decided by the name `f` program-wide (a
  field of function type anywhere makes it a field call), not by `x`'s
  type; a name that is both is an error. Functions of a file imported
  with `as` cannot be called as methods (`m.f(x)`), static/type
  arguments cannot be written (`x.f[T = int]()` parses as an index), and
  there is no lookup by receiver type (`v.push` for `vec_push`).
- Gradual verification: only array indices, divisors and `match`
  coverage become runtime checks in a checked fn; callee `requires`,
  `slice`/`byte_at`/`arg` bounds, `arr_new` lengths, invariants and
  `ensures` must still be proved (overflow too). `try_set`
  does not write fields; `try_get`/`try_set` reject arrays of linear
  enums. A trusted fn's unproved contract is not reported (no warnings).
- The formatter does not wrap long expressions other than chains of one
  binary operator, and moves comments inside an expression to the end of
  its line.

## Roadmap

`ROADMAP.md` holds the agreed order of what is next (open work only;
finished items are deleted, git history records them). `DESIGN.md` explains the design and why;
keep both in step with features.

## Git history

Squash the work of a branch (or of a background agent / worktree) into
**one commit** before it lands on `master`, so a scoped task is a single
entry in the history: `git merge --squash BRANCH` then one `git commit`,
or `git rebase -i` to fold the branch's commits. No merge commits and no
"fix typo" / "address review" follow-ups; the message names the whole
task (what and why, the body lists the parts).

## Style

- `.tgn` files in `examples/` and `apps/` are kept `tygin fmt`-clean
  (`tests/run.sh` runs `tygin fmt -check` on them); format code blocks in
  docs the same way.
- Go code is gofmt'd and dependency-free (stdlib only). Run `go vet ./...`.
- Diagnostics must be readable: say what failed in user terms, add a `Note`
  with the fix, and keep counterexamples in the user's variable names.
- Keep the generated C free of runtime checks: safety comes from proofs,
  except where the program asks: checked fns, trusted fns and the
  checked operations (`try_get`, `try_set`, `try_div`).
