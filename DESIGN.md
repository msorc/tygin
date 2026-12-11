# Tygin design notes

## Pipeline

```
source ─▶ syntax (lexer, parser, AST)
       ─▶ check  (signature elaboration ─▶ body checking ─▶ SMT obligations)
       ─▶ cgen   (erase indices/proofs ─▶ GNU C11)
       ─▶ cc -O2 ─▶ native binary
```

| Package | Role |
|---|---|
| `internal/syntax` | Tokens, AST and recursive-descent parser. The checker annotates nodes with runtime types (`RT`). |
| `internal/static` | Static term language (int/bool, + − × div mod, comparisons, ite) and the Z3 bridge over SMT-LIB 2, with result caching and model parsing. |
| `internal/check` | Elaborates signatures, then checks bodies. It tracks path facts, linear ownership and termination. |
| `internal/cgen` | Emits C. Lemma calls, `assert`, static parameters and proofs produce no code. |
| `internal/diag` | Rust/Elm-style diagnostics. |

## Core ideas

1. **Indices are SMT terms.** Every int and bool value has a static index
   (`x: int` becomes `int(x)`). Arithmetic on values builds index terms,
   and conditions become path facts. At a join, `if` produces `ite(c, a, b)`,
   and the facts learned inside each branch survive as implications
   `c ⇒ facts`. Z3 discharges nonlinear arithmetic obligations that
   would otherwise need explicit proof terms.
2. **Program variables appear in types directly.** `fn f(n: nat, a: &arr(int, n))`
   works with no separate `{n:nat}` binder and no singleton-type plumbing.
   Unbound names in parameter types become implicit universals, and unbound
   names in return types become existentials.
3. **Static lengths can be used at runtime.** If `n` is the length of a live
   array `a`, then using `n` in code compiles to `a.len`.
4. **Linearity is checked by flow, not with views.** Owned arrays are moved
   when used by value. `&arr` borrows them. Both branches of an `if` must
   consume the same resources, the right side of `&&`/`||` cannot consume
   anything, and an argument cannot be moved and borrowed in the same call.
5. **Proofs look like code.** Lemmas are ordinary functions restricted to
   ints and bools. They can only call earlier lemmas, themselves, or lemmas they
   are mutually recursive with; every lemma on a cycle needs `decreases`
   and each call on it must shrink the measure, which rules out circular
   proofs.
6. **Termination.** Declarations that call each other form recursive
   groups (strongly connected components of the call graph, computed
   from the source before bodies are checked; a generic function and all
   its instances are one member, and `spawn` is not a call). At every
   call inside a group the checker proves `measure_caller ≥ 0 ∧
   measure_callee(args) < measure_caller`. An endless call chain would
   end up inside one group, where the measures would decrease forever
   while staying ≥ 0, so recursion through a group terminates. Either
   all members of a group have `decreases` or none do; a group without
   any is allowed but may be partial, and its `ensures` are partial
   correctness facts. Lemmas cannot be partial.

## Soundness notes and known gaps (milestone 1)

- **Integer overflow:** static arithmetic uses mathematical integers, while
  runtime uses `int64_t`. With `--check-overflow`, every runtime operation
  is proved to stay in range. The proof assumes that operands, named ints,
  array lengths and int fields in scope are int64, which is true at
  runtime, so a checked result is exact.
- **Termination:** proved only for recursion inside a group whose
  members all have `decreases` (and loops with `decreases`). `ensures` of
  a group member is assumed at calls inside the group: with measures this
  is induction on them, without it is partial correctness. A function
  with `decreases` may still call a partial function or loop forever in
  a loop without one. Measures are single ints; lexicographic measures
  are not supported. Lemma cycles must have measures, so a lemma never
  uses its own `ensures` without a smaller measure.
- **Division:** C truncating division is modeled exactly
  (`TruncDiv`/`TruncMod`), and divisors are proven non-zero.
- **Array contents** are tracked for `int` and `bool` arrays as SMT arrays
  (`select`/`store`). A call keeps the caller's facts about a borrowed
  array unless the callee may write it, which is found by a fixed-point
  analysis over the call graph. `str` and enum elements are untracked,
  and so are elements of a linear enum, which are borrowed in place
  (`a[i]`) and swapped with `replace(a, i, v)`, never copied.
- **Mutable locals** (`var`) hold scalars and arrays, not records or
  channels. A `var` array is linear: it gets a new array only after the
  old one was freed or moved.
- **More than one error per function:** a failed proof is reported and then
  assumed, so later obligations are checked "as if it were fixed" (as
  Boogie and Dafny do). A goal the facts refute is not assumed, since that
  would make the rest vacuous. This only affects which errors are shown:
  a declaration with any error is rejected. A structural error (types,
  names, arity, linearity) skips the rest of its statement; what the
  statement would have bound gets the poison type `TyErr`, which every
  check accepts, the linear values it mentions are exempt from linearity
  errors, and the vars it assigns become arbitrary poison values. Errors
  that depend on poison (a structural error after touching a poisoned
  value, a proof whose goal is tied to a poison variable by the facts)
  are not reported. Recovery never makes a program pass: it only chooses
  which of its errors to show.
- GNU statement expressions are used in the C output, so gcc or clang is required.

## Records (milestone 2)

`type T(i, ...) requires Inv { field: type, ... }` declares a linear
record indexed by static terms. Field types may mention the indices
(`price: int(p)`), so building a record infers its indices from its
fields. The invariant is proved at every construction and assumed for
every record parameter and result. Only functions inside `impl T` may
construct or destructure a `T`. This abstraction boundary is what makes
an index like "state = PAID" trustworthy, while linearity stops a value
from being copied or silently dropped. Records compile to plain C
structs passed by value, and tuples to generated structs.

Fields may own linear values: arrays (whose length can be one of the
record's indices, `items: arr(int, n)`), linear enums and other records.
Construction moves them in and destructuring moves them out. A field
read `v.f` is a borrow, never a move. Because nothing but the record can
reach an array inside it, the array's contents are one more index of the
record (a hidden "slot", nested for records inside records): `v.f[i]`
reads it, `v.f[i] = x` (through an owned record or a `&` parameter)
rebinds it, invariants may mention it, and a function that may write a
`&T` parameter has post-state slots, like `&arr` parameters. Soundness
rests on three rules: the invariant of the record and of every record on
the path is proved right after each write (so it holds between all
statements, and can be assumed by reads, calls and loops); a call never
gets two overlapping places when it may write one (`f(v, v.f)`,
`f(a, a)`); and parts reached through a borrowed `match`, a generic
record field or an enum payload (whose contents are fresh per read) stay
read-only. `free(r)` drops a record with everything it holds, through a
generated `tl_drop_rec_R`.

## Sum types (milestone 3)

`enum State { Created, Paid, Shipped }` declares a copyable sum type.
An enum without index parameters is indexed by its tag: `State(s)` is a
`State` whose variant is `s`, variant names are static constants
(`order(Paid, p)`), and an enum can serve as the sort of an index
(`type order(s: State, p)`), which brings the fact `0 <= s < 3` with it.
Statically a tag is just an int, so Z3 needs no datatype theory.
Counterexamples still print variant names.

`enum reply(ok: bool) { Fail(code: int) where !ok, Done(value: int) where ok }`
declares an indexed enum. A variant's `where` clause is proved when the
variant is built, and the disjunction of all clauses is the enum's
invariant. Payload fields are templates over the indices, just like record
fields (`Many(count: int(n))`). Indices are inferred from payload fields
or from `where` conjuncts such as `i == e`, `b` and `!b`, or written out
as `V[i = e](...)`.

`match` checks exhaustiveness by proof, not by syntax. For every variant
without an arm, the checker proves that the variant's tag is impossible
under the current path facts. `requires s != Shipped` or a result type
like `reply(b != 0)` can therefore make arms unnecessary, with no `_`
fallback and no runtime check. Arms join like `if` branches: types become
nested `ite`, facts become `tag == j ⇒ facts`, and every arm must consume
the same linear values. In C, an enum is a tag plus a union of payload
structs, and `match` is a `switch` whose default is
`__builtin_unreachable()`.

## Generics (milestone 3)

`fn last[T: type](a: &arr(T, n)) -> T requires n > 0 = a[n - 1]`
declares a generic function. Generics are monomorphized at the AST level.
At each call, the type arguments are inferred from the argument types
(from parameters typed `T`, `&T` or `arr(T, n)`) or given explicitly as
`last[T = int](a)`. The declaration is then cloned with the parameters
substituted, and the clone is checked like any hand-written function and
compiled to its own C function. There is no generic type theory to get
right: proofs, linearity and capabilities like `==` are verified for each
concrete type separately. `dup[T](x: T) -> (T, T) = (x, x)` is fine for
ints and rejected for a linear record. The costs are C++-template
style: an unused generic body is never checked, and errors point into the
generic body, with a note naming the instance and the call that needed it.
Type arguments carry no indices (`T = int`, never `int(5)`), but indices
still flow through `T`. Each generic body is analysed once, before any
body is checked, for which inputs each result can be and when (a
parameter, a payload or field of one, or a constructor of these, under
`match` and `if` guards over parameters), and every instance gets that as
an extra `ensures`: `unwrap_or[int]` ensures `(o == Some && result ==
o.value) || (o == None && result == d)`. The analysis is not trusted: the
clause is verified by the instance's body like any postcondition, and
anything it does not understand gives no fact, so the worst case is the
old behaviour ("some int"). Payloads and fields of type `T` keep their
index as an extra, never-written index of the instance, so `Some(3)` is
an `option[int]` holding an `int(3)`.

Enums and records can be generic too (`enum option[T: type] { None,
Some(value: T) }`). A use like `option[int]` instantiates a copy named
`option[int]`, and that name is itself a valid type name, so instances
nest and can be type arguments. Constructors infer the arguments from the
payload, or from the expected type that results, annotations, parameters
and assignments pass down (`fs.want`).

## Texts and files

`str` stays a copyable literal; owned strings are a separate type,
`text(n)`, indexed by its length like an array. Internally a text *is*
an array of bytes (`TyArr` with element kind `RByte`), so every rule
that makes arrays safe (linearity, `&` borrows, `var` refills, joins,
loop havoc, fields and payloads, moving over channels) applies without
new code, and its contents are an int array whose reads are known to be
bytes. What differs is the surface: texts are immutable, built by
`concat`/`append_*`/`slice`/`int_to_text`, read by `byte_at`/`t[i]`,
and printed or used as paths while borrowed. `text_of("abc")` knows the
length and bytes of a literal statically, so `assert t[0] == 97` holds.

A `file` is a linear handle with no indices: closing it is the only way
to use it up, so a forgotten close is a compile error like a leaked
array. Operations that can fail return enums the program must match on
(`opened`, `line`, `maybe_int`), so a failed open or the end of the
input is handled where it happens, and the generated C has no runtime
checks besides the OS calls whose results become those values. The
enums are written in Tygin and added only to programs that use them,
which keeps their names free elsewhere. In C a text keeps a 0 after its
bytes (for `open`) and a capacity derived from its length, so appending
to a text that is used up grows it in place. In task programs, file
descriptors are non-blocking and a would-block read or write parks the
task on the runtime's poller; regular files are always ready, so they
can still hold a worker for a disk access.

## Roadmap

1. **Generics by monomorphization**: done for functions and for enums and
   records (`enum option[T: type]`, `type pair[A: type, B: type]`).
   Instances are created on demand (also while bodies are checked in
   parallel, so the type tables are locked) and are named by their key
   (`option[int]`). A bare `None` takes its type arguments from the
   expected type. Generic enums may be recursive (`stack[T]` inside
   `stack[T]`). Indices flow through type parameters (inferred
   pass-through postconditions, verified per instance).
2. **Sum types**: done, including recursive enums such as
   `enum list(n: nat) { Nil where n == 0, Cons(head: int, tail: list(m)) where n == m + 1 }`.
   A payload holding the enum itself (or another linear enum) makes the
   enum linear: values are heap nodes, used up exactly once. Names in a
   payload type that are not enum indices (`m`) are the variant's own
   indices, solved from the payload when a value is built and fresh in each
   `match` arm, so indices flow through the recursion and `decreases n`
   proves termination. An owned `match` moves the fields out and frees
   the node; matching a `&list(n)` borrows the fields; `free(l)` frees a
   whole value iteratively. Loops over lists are done: a `var` holds an
   owned list (refilled only after the old one is used up, with fresh
   indices at the loop head) or borrows one lent by a `&` parameter;
   `cur != Nil` tests the variant without moving, and `cur.n` names an
   index in invariants and `decreases`. `main` runs on a lazily committed
   1 GiB stack (`TYGIN_STACK`), and the C compiler turns tail calls into
   jumps, so lists of millions of elements work with recursion too. Enums
   and records are elaborated as one group, so types may be mutually
   recursive (`tree`/`forest`); every enum on a cycle of types is linear,
   and payloads and fields may hold arrays, records and linear enums
   (`apps/portfolio.tygin`). Writes through fields are done too: the
   contents of int/bool arrays inside records are hidden record indices,
   so `p.items[i] = x` works in place, invariants may state contents
   (`requires sorted(items, n)`, `examples/records_mut.tygin`) and are
   re-proved after each write, and calls reject overlapping places.
   Arrays of linear enums are done too (`arr(slot, n)` with `enum slot {
   Empty, Full(o: order) }`, `apps/order_book.tygin`): an element is a
   place like a field (`a[i]` borrows: borrowed `match`, `a[i] == V`, `&`
   arguments), `replace(a, i, v)` is the only way in or out (it writes
   the array, so a borrowed `match` on an element rejects arms that write
   or use up the array), `arr_new` fills only with a payload-free variant
   (one shared static node), and `free` drops every element. Elements
   carry fresh indices at each read, so nothing about them is tracked.
   Next: tracking contents through enum payloads and generic records;
   records directly as elements (with a constructor that does not copy).
3. **`while` loops with invariants**: done. `var` locals are tracked in SSA
   style, the loop head havocs the assigned vars and assumes the invariant,
   and `decreases` proves termination. `break` and `continue` are done
   too: a jump records its path's state, the rest of the path assumes
   false, and after the loop a fresh "exit" index picks the normal exit
   (invariant and `!cond`) or one of the breaks. `var` arrays are done:
   linear, refilled only after the old array is used up, and havocked
   (length and contents) by a loop that reassigns them. Counted `for i
   in lo..hi` loops are done: checked by the same code as `var i = lo;
   while i < hi invariant lo <= i <= max(lo, hi) && I decreases hi - i`
   with `i` immutable in the body and stepped by the loop (also at
   `continue`), the bounds evaluated once, and a C `for` loop.
4. **Green threads**: done. An M:N scheduler in a small C runtime (one
   worker per core, per-worker deques with stealing, `ucontext` tasks on
   lazily committed `mmap` stacks with guard pages). Tasks start with
   `spawn f(args)`, which takes no borrows. Channels are linear
   `sender[T]`/`receiver[T]` endpoints (`channel`, `send`, `recv`,
   `clone`, `close`), and an array moved into a task is owned by that
   task, so linearity rules out data races statically. A global deadlock
   (every task waiting) is reported at runtime. Also done: a poller
   thread (epoll on Linux, poll(2) elsewhere) so that `read_int` and
   `sleep_ms` park the task rather than its worker; `select` over recv,
   send and `after(ms)` arms, joined like `match` arms, with a protocol in
   which whoever completes an operation claims the select with one CAS and
   hands the message over (no retries, no lost wakeups); and arrays as
   messages (`sender[arr(int)]`): send moves, recv gives an owned array
   of a fresh length, and arrays left in a channel are freed with it;
   records and linear enums move the same way (`sender[part]`, written
   without indices: recv gives fresh ones plus the invariant), copied by
   value into the ring buffer, with a per-channel drop function for
   messages nobody can receive.
   Also done: closing is observable (`closed(rx)` / `closed(tx)` select
   arms; a plain send with no receiver drops its message, and a plain
   recv with no sender and no message stops the program with status 3),
   a fair select (the scan starts at a random arm; `after(0)` still fires
   only when nothing else is ready), and a poller for any fd in either
   direction, used by `read_int`/`read_byte` and by `print`, whose
   buffered output is written by a task that parks while the pipe is
   full. Also done: counted channels. `channel[T = int, n = k](cap)`
   gives `sender[int](k)`/`receiver[int](k)`; `send`/`recv` prove the
   count is positive and rebind the endpoint to `k - 1` in place (loops
   havoc it, so invariants state `len(tx)`), `clone[n = j](tx)` splits
   it, and a sender closes only at 0. With linearity, the counts of the
   open senders plus the messages sent stay `n`, so a `recv` on a
   counted receiver never meets the runtime's "no senders left" case.
   A `select` `recv` arm assumes the count was positive, since a message
   came. Deadlock freedom is still not claimed. Also done: owned texts and files
   (see "Texts and files"). Next: sockets, kqueue.
5. **Faster checking**: done. There is a pool of persistent Z3 processes
   with push/pop, parallel per-function checking, and a disk cache of
   canonicalized obligations, so re-checking only sends what changed.
6. **Tooling**: done. `import "path"` splits a program into files
   (transitive, loaded once, cycles and names declared in two files are
   errors; one shared namespace), and `import "path" as m` keeps a file's
   names behind `m.` (the loader renames them, so the checker and code
   generator see ordinary names). `tygin fmt` prints the AST back in a
   canonical style, keeping comments, and is idempotent and
   AST-preserving on every file in the repository. `tygin lsp` publishes
   diagnostics with counterexamples (debounced, one check at a time),
   syncs incrementally, and offers formatting, hover (the inferred index
   type of a local and the facts known there, from an opt-in table the
   checker fills, or a declaration), go-to-definition and completion.
   Next: references and rename, and versioned packages.
7. **Specifications**: done. Array contents in contracts, `old(a)`,
   `forall`/`exists`, `==>`, and `spec fn` (defined or uninterpreted),
   used by a verified insertion sort and binary search. Lemmas and axioms
   over array contents (`a: arr(int)`; a call passes an array's current
   contents, or `old(a)`, or an update `a[i := v]`), spec fns returning
   contents, and a multiset library (`apps/lib/mset.tygin`: `mset(a, n)`
   as an `arr(int)` of counts, defined by two recursion axioms, with
   swap/store/extensionality lemmas proved by induction) with which
   `examples/permutation.tygin` proves an insertion sort sorted and a
   permutation of its input. Next: ghost lets to name contents mid-body,
   multisets of `bool`/enum arrays, and sequence slices. (`slice(a, i,
   j)` copies a range of an array or text; its contents are a fresh
   array `r` with the guarded fact `forall k :: 0 <= k < j - i ==> r[k]
   == a[i + k]`, whose trigger is `r[k]`. The guard keeps failing
   proofs fast: unguarded, or as a lambda, the incremental solver
   answers `unknown` at the timeout instead of a counterexample.)
