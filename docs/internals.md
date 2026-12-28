# Internals

```
source ─▶ load   (parse the file and its imports, merge into one program)
       ─▶ syntax (lexer, parser, AST)
       ─▶ check  (signature elaboration ─▶ body checking ─▶ SMT obligations)
       ─▶ cgen   (erase indices and proofs ─▶ GNU C11)
       ─▶ cc -O2 ─▶ native binary
```

| Package | Files | Role |
|---|---|---|
| `internal/syntax` | `lexer.go`, `block.go`, `fmtlit.go`, `parser.go`, `ast.go`, `clone.go`, `rename.go`, `notdecl.go` | Tokens, recursive-descent parser, AST. `block.go` lexes `"""` literals (indentation, joins, a position for each byte of an `f"""` text), `fmtlit.go` the f-text holes. The checker writes runtime types into `Node.RT`. `clone.go` copies generic functions; `rename.go` renames a file's top-level names for qualified imports; `notdecl.go` words the error for a token that starts no declaration |
| `internal/static` | `term.go`, `smt.go` | Static terms (`Var`, `IntC`, `BoolC`, `EnumC`, `App`) with simplifying constructors, and the Z3 bridge: a pool of solver processes (the most recently used idle one is reused, so a small program starts one process, not one per query; every query starts with `(reset)` and is asked inside `(push 1)`, so its answer and counterexample are those of a fresh process whatever it solved before: without the reset, state left by earlier queries decided whether a borderline quantified proof went through, which made results depend on parallel scheduling; the one-shot fallback also asks inside `(push 1)`, keeping Z3 in the same incremental mode), canonical query renaming, and in-memory and on-disk caches |
| | `called.go` | The spec fn call a term stands for, remembered for printing |
| | `float.go`, `interval.go`, `relevance.go` | The float model (the datatype, `round`, the macros for rounded operations and the facts generated per application in a query); interval facts: range and error of float expressions over inputs with constant bounds, under those bounds as premises; relevance filtering: when the path facts that share no symbol with a goal hold many roundings, the goal is first asked from the connected facts alone, and the whole query is asked unless that proves it |
| `internal/check` | `sig.go` | Signatures, records, static expressions (`conv`) |
| | `check.go` | Driver, per-function state, `prove`, return matching |
| | `infer.go` | Expressions, statements, linearity, records |
| | `view.go` | Views: `a[i..j]` lent to a `&` parameter: the range, its contents, what stays after a write, two views of one array, parts of an owned array |
| | `localborrow.go` | Borrowed locals, `let t = &place;`, and the errors for writes to what they name |
| | `held.go` | An operand that assigns the variable another operand names a place of |
| | `enum.go` | Enums, field templates, constructors, `match`, branch joins |
| | `slots.go`, `untracked.go` | Hidden indices of records and enums (array contents, float fields, scalar payloads) and the paths by which contracts name them; `untracked.go` words the error for a path that no index holds |
| | `generic.go` | Type-argument inference and instantiation |
| | `genspec.go` | Generic spec fns, lemmas and axioms: type arguments from the sorts of the arguments, one instance per sort |
| | `bounds.go` | Bounds on type parameters: checks at the call, and the archetype instance that checks a bounded generic once |
| | `traits.go` | Traits: method templates `m[Self: Tr]`, impls (renamed `m[T]`, one per trait and type), the check that an impl refines the trait's contract, static dispatch at calls, bounds on generic types (those met before the impls are registered, in fields and spec fns, wait in `lateImpls`) |
| | `overload.go` | Methods that share a name: the call's candidates (`CallE.Overloads`, from the loader) narrowed to the one whose receiver fits the first argument's type, read off the expression without checking it (`receiverType`); `calleeNames`/`callWrites` give the passes before types every candidate |
| | `fieldvis.go` | Private record fields: a field without `pub` used outside its record's file and `impl` blocks, at field reads and writes, in contracts (by declared types) and in invariants and ghost values (by `receiverType`) |
| | `assoc.go` | Associated types: impls' bindings (collected before types are elaborated, validated after), the syntactic check of projections (`T.Item`, `(T as Tr).Item`) and their bounds, resolution at substitution time (`project`: an impl's binding, or a shared projection archetype `I.Item@f`), projection bounds and equality constraints (`I: Iter[Item = int]`) at calls |
| | `derive.go`, `gentext.go` | `derive Json for T`: writes the impl as source before anything is checked (`expandDerives`), and the errors for what cannot be derived; `gentext.go` is that source, with holes for the user's types and names so that none can clash, and the source `tygin emit-derive` prints. Functions with `FnDecl.Derived` are left out of the editor's tables |
| | `exectest.go` | A `requires` clause as a test at run time: sums in i128, a `forall` as a loop function with an `ensures`; the reason when there is no such test |
| | `dyn.go` | Trait objects (`dyn Tr`, `dyn Tr[Item = int]`): an opaque linear enum per trait and fixed associated types, object safety, packing (`dyn Tr(x)`), method tables, calls that go through a table |
| | `operators.go` | Operators on extern structs: the `operator` lines, the function for the operands' types, generic functions matched at the use, the call an operator stands for (`BinE.Call`), and the recursion an operator would hide |
| | `real.go` | `real(x)` and the proof-only type `real`: exact values of ints and floats, their operators and errors (the terms are in `internal/static/real.go`) |
| | `fieldpaths.go` | Which fields of a `&` record, and of the elements of its arrays, a function or a loop may write, so that the others are kept |
| | `keptelems.go` | Which elements of an array of rows or records a loop or a function may write (by the index: the counter, a parameter, a fixed one), so that the others are kept |
| | `structarr.go` | Elements of arrays of extern structs and of records: the struct's sort, which values it determines (`partsKnown`), `a[k].x` in contracts, writes through an element, a whole struct in `same_value` (the solver side is `internal/static/struct.go`) |
| | `freenames.go` | The names a closure body takes from around it, with those it assigns: what the closure captures, before its body is checked |
| | `loopinfer.go`, `loopcand.go` | Inferred loop invariants: `checkDecl` checks a declaration, and again with candidates if a proof after a loop head failed (`declPass` is one such pass); `loopcand.go` makes the candidates of a loop and reads off the body what one iteration can add to a var (`stepOf`) |
| | `kept.go` | What a loop head, a closure's next call or a caller keeps because the syntactic write analyses found no write to it, proved unchanged at the end of the iteration (of a parallel loop too), call or function; after many `if`s one join at a time (`keptGoal`) |
| | `tuples.go` | Tuples as places: part reads and writes (`t.0 = v`), tuple stand-ins for writes through parts, loop havoc of written parts, `&(..)` parameters and their post-states, parts of record fields and payloads |
| | `tuparr.go` | Arrays of tuples: the element type (`RTup`, named by its type text), the struct sort of scalar tuples, reads, writes of parts, calls that write an element, channel messages of tuples |
| | `valueeq.go` | Structural `==`, `<` and whole-value `same_value` on records and enums as terms over their tracked parts (`valWalk`), and the contract form between named values (`valueView`) |
| | `samevalue.go` | `same_value(a, b)`, the `==` of proofs that holds for NaN, and the note that suggests it |
| | `u64.go`, `i128.go` | The integer types with a C type of their own: conversions, operators and their range proofs, literals taking the type, wrapping |
| | `consts.go` | Constants: evaluates every `const` (exact ints, IEEE floats) and, before anything else is checked, puts a literal in place of each use (`syntax.SubstConsts`); rejects other uses of a constant's name |
| | `passthru.go` | Indices through type parameters: the pass-through summaries of generic bodies, stated as `ensures` of each instance |
| | `names.go` | What an error about an unknown name asks for (`diag.Ask`, answered by `internal/load/hint.go`), and the `signature:` note of a call with wrong arguments |
| | `call.go` | Calls, built-ins, index unification, termination |
| | `linarr.go` | Arrays of linear enums: `a[i]` as a borrowed place, `replace(a, i, v)`, `arr_new` with a variant without fields, `a[i] == V`, and the rule that a borrowed `match` on an element may not change its array |
| | `parallel.go`, `reduce.go`, `effects.go` | `parallel for`: the bounds and disjointness of `owns`, which places the body may touch, the state at the start of an iteration and after the loop; `reduce.go` its `reduce` clauses (the share in the body, the overflow of any grouping, the facts after the loop); `effects.go` follows the calls of every parallel loop once all bodies are checked and rejects what does more than compute |
| | `scc.go` | Recursive groups: SCCs of the syntactic call graph (generic templates as one node, `spawn` not an edge), missing `decreases` in a group, the measure check at calls inside a group |
| | `text.go` | Owned texts (`text(n)` is an array of bytes, `TyArr` with `Elem` `RByte`), files (`TyFile`), their built-ins, and the built-in enums `line`, `opened` and `maybe_int` (and the generic `result` and `option`), parsed from Tygin source and added to programs that use them |
| | `textbytes.go` | That the bytes of texts are in 0..255, said of the texts in scope when a goal has failed, and the goal asked again |
| | `net.go` | TCP and TLS sockets (`conn` and `listener` are `TyFile` with a `Kind`; a TLS conn is a conn), `flush`, directories, and their built-in enums (`listened(tls)`, `accepted`, `connected(tls)`, `chunk(max)`, `listing`, `entries(n)`; `CertFailed`/`TlsFailed` are `where tls`, so plain TCP matches need no arm for them) |
| | `process.go` | child processes and signals: `process` is a `TyFile` kind used up only by `wait_process`; the modes are the simple enum `stdio`, whose tag gives `spawned(pi, po, pe)` its indices, so each stream's `pipe_end(on)` needs one arm; `watch_signals` returns a `receiver[signal]` (SigKill proved absent) |
| | `binio.go` | `read_bytes`, `write_bytes`, `seek_file`, `file_pos`, `file_size`, `lock_file`, `try_lock_file`, `unlock_file` and the enum `bytes_read(max)`; `builtinWrites` names the built-ins that write an array argument |
| | `try.go` | The `?` operator: before checking, rewrites each `e?` in tail position into a `match` whose `Ok` arm holds the rest of the function, and every other one into a `match` whose `Err` arm returns at once (with `&&`/`||` as an `if`), marks a `?` it cannot rewrite with its error, and checks error types and live linear values at each `?` |
| | `ffi.go` | Foreign functions: extern types (`TyHandle`), the shape check of `extern fn` signatures (only types with a fixed C form); their bodies are skipped, so `ensures` is trusted |
| | `rows.go` | Arrays of arrays: what is tracked of a row, writes through a row (`storeIntoRow`), the frame that keeps the rows' lengths (`keepLens`), `len(a[i])` in contracts (the solver side is `internal/static/rowsort.go`) |
| | `cstruct.go` | Extern structs: records with `TyRec.Copy` (copyable, built anywhere) whose int, bool and float fields are slots (`s.x` in contracts), field types limited to C members |
| | `callback.go` | Callbacks: the shape check of function-typed extern fn parameters, and the rule that their arguments name top-level functions without `requires` |
| | `callcheck.go` | Preconditions tested at run time in checked fns: `proveReq` splits a callee's `requires` into conjuncts and turns each failed one that is a plain condition over the arguments into a `syntax.CheckTerm` (`rtCond`, bounded to fit `__int128`) on `CallE.ReqChecks`; `builtinCheck` does the same for `slice`, `byte_at`, `arg`, `append_byte` and `arr_new` |
| | `gradual.go` | Gradual verification: `try_get`/`try_set`/`try_div` (the built-in generic enum `maybe[T]`), `proveCheck` (in checked and trusted fns a failed index, divisor, `match` or shift-amount proof marks the node `RTCheck`/`RTShift` for a runtime test), `proveOverflow` (the same for overflow, `RTOverflow`, where overflow is an error), `proveGuard` (`proveCheck` for what guards memory: with `--hardened`, `Options.Hardened`, the node is marked `RTProved` although it is proved), the trusted-fn skip of its own contract in `proveWhy` (`fs.contract`, set by `checkReturn`), `assume` |
| | `float.go` | Floats (`TyFloat`, no index; `W32` for an `f32`): operators on floats, int/float and f32/float mixing errors, floats rejected in static expressions, `to_float`/`to_f32`/`to_int` and the math built-ins |
| | `floatslot.go` | Float fields and payloads as slots of a float sort, and every other unindexed scalar field (`scalarFieldSlot`) and enum field (variant, scalar and float payloads) as slots too (made by `recSlots`/`enumSlots` in `slots.go`): the write `r.x = v` through locals, `&` parameters, fields of fields and array elements, and which float slots a loop may write (`floatWritesIn`, the rest kept by `havocKeep`) |
| | `stop.go` | `abort`, `todo` and `exit`: their type from the context (`expect.ty`, or `TyNever`), the dead path after them (`deadKind`), the join of branches where some are dead (`joinArms`) |
| | `recover.go` | Error recovery: statement-level recovery from structural errors, the poison type `TyErr`, lenient linear values, poison variables |
| | `goal.go` | How a failed goal is printed: spec fn calls as calls, the values one name had told apart (`b.n#1`), a callee's result under the caller's name, long notes cut |
| | `lend.go` | What a `&` parameter accepts that names no place: a str lent as a text (`Node.AsText`, wrapped by cgen), with the reasons that this is sound |
| | `temp.go` | Temporaries: linear values made where they are only borrowed (`Node.Temp`, freed by what borrows them in `cgen/temp.go`), which types may go that way (`notMemory`), and the error for the others |
| | `howto.go` | Notes that state a fix as code in the program's names: binding a value first, an owned copy, the field that gives an index, a loop's measure (proved before it is suggested) |
| | `vacuous.go` | Warnings for contracts that can never hold: one query per function and record with a `requires` (instances grouped by declaration), then the conflicting conjuncts for the message |
| | `info.go` | Opt-in table of local types and facts by position, and of the inferred loop invariants, for the language server and `check -v` (`CheckWithInfo`) |
| | `audit.go` | `tygin audit` (`CheckAudit`): after the bodies are checked, collects the runtime-check marks, trusted fns, `assume`s, reachable axioms, extern fns, functions with `ensures` not proved to terminate and the dropped clauses of instances (`Sig.Dropped`, `Sig.ReqDropped`, `RecDef.InvDropped`); `cmd/tygin/audit.go` adds the overflow modes, names, text, JSON and baselines |
| `internal/cgen` | `cgen.go`, `order.go`, `temp.go`, `stack.go`, `trace.go`, `runtime.go`, `text.go`, `binio.go`, `float.go`, `ffi.go`, `gradual.go` | C code generation; `order.go` keeps left-to-right evaluation: an operand or argument is bound to an `__auto_type` temporary only when a later one may conflict with it (both may have effects, or one may write what the other reads; fns are found pure once per program); `temp.go` keeps a value made where it is only borrowed in a variable around the call, comparison or read, and frees it after; `binio.go` bytes, seek and size on the same `tl_file`; `gradual.go` the runtime checks of checked and trusted fns and the `try_` built-ins (`tl_check_*`, exit status 4, through `tlrt_fatal` with tasks; overflow through `__builtin_*_overflow`; a call with `ReqChecks` binds its arguments to temporaries and tests each condition in `__int128`); `stack.go` is main's large stack, `trace.go` the line of addresses that a program prints when it stops (`cmd/tygin/trace.go` reads it), `runtime.go` the green-thread runtime, `text.go` texts and files (`tl_text`, `tl_file` with a buffered writer; included only when used, with stdin, stdout and fd waits through the runtime in programs with tasks), `net.go` sockets and directories on the same `tl_file` (non-blocking with tasks, parking on the poller), `process.go` child processes (`posix_spawnp`, pipes as `tl_file`s of kind `TL_PIPE`, `tl_wait_process` on a pidfd through the poller or by polling) and `watch_signals` (a self-pipe written by the handler, read by a thread of its own that sends to the watchers; the `tlrt_hold` hook keeps the deadlock check quiet while one is open), `tls.go` TLS through the system's OpenSSL (a `tl_file` with an `SSL`; hooks under `TL_TLS` in `text.go`/`net.go`; our own BIO sending with `MSG_NOSIGNAL`; included only when used, the marker `TYGIN_TLS` makes the CLI link `-lssl -lcrypto`), `float.go` float literals, `tl_to_int`, float printing and math (included only when used; `-lm` when a math built-in is called), `ffi.go` extern fns (a `tlx_` prototype bound to the C symbol by an asm label, and a `tf_` wrapper that converts the arguments) and the drop functions of extern types; `callback.go` callback pointer types (`tlcb_t_`) and the C-ABI trampolines (`tlcb_`) that call a Tygin function for C; `dyn.go` trait objects (`tl_dyn`, per-type tables of thunks); `parallel.go` parallel loops: a C function per body (with reductions, over blocks, each filling one partial that the caller combines in a fixed tree), and the thread pool (marker `TYGIN_PARALLEL`: `-pthread`) |
| `internal/mutate` | `mutate.go` | The changes that `tygin mutate` tries, as edits of the source text (`BinE.OpPos`, `FnDecl.BodyPos` and the tokens say where); `gap.go`: results that no case of a contract is about. `cmd/tygin/mutate.go` loads and checks each changed program (`check.CheckMutant`, in `check/mutation.go`: one error ends a declaration) and runs the tests |
| `internal/diag` | `diag.go` | Diagnostics and their rendering; the goal, counterexample and verdict of a failed proof are fields. `Pos.File` is empty in the root file and names the file in imported ones |
| `internal/names` | `names.go`, `words.go`, `builtins.go` | The nearest names to an unknown one: candidates scored by word (synonyms, the module's noun, the receiver's type, the number of arguments) and by letters; the signatures of the built-ins |
| `internal/load` | `load.go`, `resolve.go`, `hint.go`, `stdindex.go` | Reads a file and its `import`s (once each, cycles rejected); `resolve.go` gives every top-level name one spelling (a prefix for files imported with `as`, and for a name two files declare; `Owner.name` for a method name several types or traits share, whose calls get the candidates the file sees), rewrites each file's uses to the declaration it sees (own names and the `pub` names of its direct imports) and reports private, unimported, ambiguous and shadowing names; then merges everything into one `syntax.Program` (imports first, `link` files resolved against their file's directory, a file's `checked` line marking its plain fns checked) and renders diagnostics against the right file |
| `internal/format` | `format.go` | The formatter: prints the AST back as canonical source, using `Program.Comments`, `Items` and `Layout` (comments, source order, end positions, parentheses), which the parser keeps for tools and the checker ignores |
| `internal/lsp` | `lsp.go`, `complete.go`, `refs*.go`, `navigate.go`, `symbols.go`, `actions.go` | The language server: JSON-RPC over stdio, incremental sync, debounced serialized checks, diagnostics, formatting, hover, definition, completion, references and rename (lexical name resolution, rename validated by re-resolving the edited program), outline, workspace symbols, quick fixes |
| `cmd/tygin` | `main.go`, `init.go`, ... | The command line; a subcommand per file |
| the repository's root | `skill.go` | Embeds `.claude/skills/tygin/` for `tygin init`: the only copy of the skill, which a package in a subdirectory could not embed; and `apps/stockroom/` for `tygin init -service` |
| `evals` | `task.go`, `grade.go`, `audit.go`, `session.go`, `report.go`, `causes.go` | The eval suite, outside the compiler: `claude -p` sessions on the tasks of `evals/tasks`, graded by hidden files; see [evals/README.md](../evals/README.md) |

## The checker in one page

- **Indices**: each int or bool value has a static term, built by
  arithmetic on values and joined with `ite` at `if` and `match`.
- **Facts**: the path facts in `fstate.hyps` are passed as hypotheses to
  every proof obligation (`fs.prove`), which asks Z3 whether
  `hyps ⇒ goal` is valid and turns a model into a counterexample.
- **Signatures**: unbound names in parameter types become universals and
  those in result types existentials. At a call, universals are solved by
  unification with the argument indices, and the remaining equalities and
  `requires` become obligations.
- **Linearity**: `fstate.consumed` records where each linear binding was
  used up. Branch joins compare consumption across paths, and scope exits
  report leaks.
- **Errors**: a failed proof obligation is recorded in `fstate.errs` and
  then assumed (unless the facts refute it), so checking goes on, up to
  10 per declaration (`fs.report`). Structural errors are Go panics
  carrying a `diag.Error` (`errf`/`throw`); `recovering` (`recover.go`)
  catches them around every block statement, every block result and the
  body, so a new error site needs no handling of its own. Recovery puts
  back the facts, scope, loop and flags of the statement's start, gives
  the names it binds the poison type `TyErr`, makes the linear values it
  mentions *lenient* (no use-after-move or leak errors), and havocs the
  vars it assigns to fresh *poison* variables. `TyErr` is accepted
  everywhere: `wantInt`/`wantBool` turn it into a poison variable,
  `matchTy` and `joinTy` accept it, and a call argument of that type
  becomes a value of the parameter's shape with poison indices. Every
  touch of a poisoned value bumps `fs.taint`; a structural error raised
  after the taint moved inside the statement is a consequence and is
  dropped, and so is a failed proof whose goal reaches a poison variable
  through the path facts (`dependsOnPoison`). Unknown names and linearity
  errors are reported in place without a panic. Each declaration's
  errors are sorted by position.
- **Generics**: the pass-through analysis (`passthru.go`) runs once over
  the generic bodies before any body is checked, and each instance's
  signature gets its result as extra `ensures`, which the instance's body
  then proves. Payloads and fields typed by a type parameter become extra
  indices of the type's instances (`promote`). A generic with a bound
  (`T: Ord`) is also instantiated with *archetypes* (`bounds.go`):
  placeholder enums `T@f` without variants that allow only what the
  bounds say (copyable only with `Copy`); that instance is checked but
  never compiled.
- **Traits** (`traits.go`): a trait's method is a body-less generic
  template with one parameter, `Self`. A call infers `Self`, checks the
  bound, and then calls the impl for that type directly (its C name is
  set on the call); on an archetype it instantiates the template, whose
  contract is the trait's. Each impl method starts its body check by
  proving that it refines the trait's method at its type (`refinesSig`,
  shared with function values).
- **Associated types** (`assoc.go`): every substitution of type
  arguments (`c.inst`, generic type instances) resolves the projections
  whose base it substituted: a concrete base by its impl's binding, an
  archetype by one more archetype named from it (`I.Item@f`, one per
  base, trait and name), unless an equality constraint (`I: Iter[Item
  = int]`, `archInfo.eqs`) fixes it to a type; `checkEqs` checks the
  constraints at calls and `eqInfer` binds type parameters only they
  name. So instances hold no projections, and a bounded generic's own
  check treats `I.Item` like a bounded `T`.
- **Trait objects** (`dyn.go`): `dyn Tr` is an opaque linear enum
  without variants, like an archetype; a method call on one
  instantiates the body-less template (the trait's contract) and is
  marked for the code generator, which calls through the object's table
  (`cgen/dyn.go`: a box plus a table of thunks per trait and type). A
  trait with associated types gets one such type per set of fixed
  types, named canonically (`dyn Iter[Item = int]`, `EnumDef.DynFixed`),
  through which `project` resolves `Self.Item`; packing takes them from
  the packed type's impl.
- **Parallelism**: signatures are elaborated sequentially, and then bodies
  are checked on `Jobs` workers. Shared state written while checking is
  limited to the variable counter (atomic) and generic instantiation (under
  `checker.mu`). Instances are checked in rounds, sorted by name, and their
  C names come from a hash of the key, so the output is deterministic.

## Code generation

- Indices, static parameters, lemmas, axioms and asserts are erased.
- A function `f` becomes C `tf_f`; everything the generator and the
  runtime add is named `tl_`, `tlrt_`, `tlx_`, `tlv`.. or `ti_`/`tm_`,
  so a user function such as `drop_pair` or `main_entry` never meets a
  generated `tl_drop_pair` or the runtime's `tl_main_entry`.
- Every other user name gets a prefix too, so it may be a C keyword or a
  macro of a C header (`short`, `errno`, `linux`): locals are `v_x_1`,
  record fields and payloads `f_x`. Only an extern struct's fields keep
  their names, unless C could not read them (`fieldC`, `cReserved`).
- Arrays are `{ len, data }` structs, records are structs, tuples are
  generated structs, and enums are a tag plus a union. A linear
  (recursive) enum is a pointer to such a node on the heap; payload-free
  variants are shared static nodes, an owned `match` frees the node, and
  `free` calls a generated `tl_drop_E` that walks the value. Each record
  gets a `tl_drop_rec_R` that frees what its fields own. Types are
  defined in dependency order of what they hold by value (a linear enum
  is a pointer, typedef'd before every definition), and all drop
  functions are declared before they are defined, so mutually recursive
  types free each other.
- A borrowed record (a `&R` parameter of a function, a function type, a
  closure or a trait object's method) is passed as a pointer
  `tl_rec_R *`, and the body uses the parameter as `(*p)`, so writes to
  its fields (`r.id = v`) reach the caller; a call passes the address
  of the place (`&o`, `&(*p)`, `&a.data[i]`, `&o.inner`). Everything
  else is passed by value (arrays are `{ len, data }` structs sharing
  their buffer).
- Expressions use GNU statement expressions `({ ... })`, so blocks and
  `let`s nest freely.
- There are no runtime checks: bounds, division and exhaustiveness are all
  proved, except where the program asks (`gradual.go`): the `try_`
  built-ins, and in checked and trusted fns the nodes whose proof failed
  (`RTCheck` on `IndexE`, `AssignIdxS`, `BinE`, `replace`'s `CallE` and
  `MatchE`; `RTConv` on a conversion `CallE`; `RTFit` on a value stored
  into a fixed-width element, var or field), which test and call
  `tl_check_*` (message, exit status 4). In a
  [hardened build](tooling.md#hardened-builds) the checker also marks
  proved nodes, `RTProved` (`ReqCheck.Proved`), which `order.go` does not
  count as effects.
- C `main` runs the program's `main` on a large stack (`stack.go`): an
  `mmap(MAP_NORESERVE)` region of `TYGIN_STACK` bytes (default 1 GiB)
  with a guard page, entered with `makecontext`/`swapcontext`. A SIGSEGV
  handler on an alternate signal stack reports a guard-page hit as
  "stack overflow". With tasks, the runtime gives the main task the same
  size and spawned tasks `TYGIN_TASK_STACK`, and each worker thread has a
  signal stack for the same report (not under ASan, which has its own). Tail calls are left to the C
  compiler, which turns them into jumps at `-O2`, except in functions that
  take structs by value (arrays, records, function values): on arm64 it
  cannot, so the C assigns the parameters and jumps itself (`tail.go`; not
  with `-g`, nor for a call that lends another record than it was lent).

## The fuzzer

`tests/fuzz` looks for holes in the checker: facts that it proves and a
run refutes. A seed gives one program (`gen.go`), in one of six shapes (a
function, one with `&` parameters, an `own fn`, a `once fn`, a closure
inside a closure, a spawned task), some of them `checked`. Its state is a
few vars of different kinds, its body random statements that write them in
every way the language has, through views `a[i..j]` too, and at some points
(probes) it prints them, also through borrowed locals. Tests of a variant
(`rs == Ok`) stand around some, followed by a `match` without the arms that
cannot run.

The oracle needs nothing from the compiler but `check -json` (`run.go`):

1. The program is verified, built with ASan and UBSan and run. It must
   exit cleanly, without a leak. It is built and run twice, plain and with
   `--hardened`: a [hardened](tooling.md#hardened-builds) test that fails is
   a hole, also where the sanitizers see nothing (an index past a view but
   inside its array), and both must print the same.
2. At each probe, one or two of the states that the run printed are put
   back as a claim that they never happen:
   `assert !((len(a) == 2) && (a[0] == 1) && (n == 3));`. The run refutes
   each claim, so the checker must report every one. One that it proves
   is a hole: it used a fact from before a write, or took a path that
   runs for dead.

Some loops (`bareLoop`) count in vars without an invariant, and any
statement in them may move those vars, so what the checker infers about
them is put to the same test. And since a claim is a proof that fails, the
check of the claims runs the inference on every loop of the program.

The checker assumes an assert it could not prove, so claims that are not
reported are asked again without the ones that were. A failing program is
made smaller (`shrink.go`) and saved twice: with the false facts, and as
it was run. C that does not compile and a checker that crashes are
failures too; a program that the checker rejects is only counted.

```sh
make fuzz N=500 JOBS=4 TIME=10m          # go run ./tests/fuzz -h: all flags
go run ./tests/fuzz -seed 1234 -n 1 -v   # one program again
go run ./tests/fuzz -tygin ./old-tygin   # another compiler
```

`go test ./tests/fuzz` runs a few fixed seeds, and the `fuzz` workflow new
ones every night. A new kind of value or statement belongs in
the generator: state in `kinds`, statements in `compound` (`gen.go`),
declarations in `prelude.tgn`. Run with `-keep` afterwards and look at the
rejected programs: each is a mistake of the generator or an imprecision
of the checker.

The write analyses are syntactic, so a new kind of expression or statement
must be taught to them. `internal/check/kinds_test.go` fails until it is
listed there and `walkExpr` and `freeNames` look into all of its fields.
