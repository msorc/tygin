# Limitations

What Tygin does not do yet, by area. Each item says what is missing and,
where there is one, the way around it. [ROADMAP.md](../ROADMAP.md) lists
the work that is planned.

## Values and types

- **Constants** ([Basics](language/basics.md#constants)) are scalars and
  `str`s: no constant arrays, enum values, extern structs or texts (write
  a function without parameters: `fn origin() -> vec3 = ...`), no calls
  of functions or spec fns in their values, no `if`, and no `const`
  inside a function or an `impl`. Messages show a goal with the
  constant's value, not its name. There is no global variable.
- **Tuples** ([Records](language/records.md)): a linear part cannot be
  overwritten in place (`t.1 = arr_new(..)`: take the tuple apart, or
  `replace` an element), and an element of an array of tuples is known
  only when every part is a scalar (ints, fixed widths, u64, i128,
  bools, floats, simple enums); others are read fresh at each read, like
  records. `arr_new` builds an array of tuples of plain ints, not of
  fixed-width parts (`arr((u8, int), n)`: start from `arr_empty` and
  `arr_push`). Indices through `T` do not follow a tuple taken apart
  from a parameter in a generic body (`swap[A, B](p: (A, B))` gives no
  facts). An `ensures` cannot name a field of a record inside a borrowed
  tuple (`p.0.count`), so a caller forgets the ones the function writes:
  borrow the record itself (`f(t.0)`) to state them.
- **`==`, `<` and `print` on records and enums**
  ([Records](language/records.md)): `<` works only on records (field by
  field; not on payload enums, nor on records with bool, str, array or
  payload-enum fields), `str` fields cannot be compared (texts can), and
  a bare array (not a text) cannot be compared or printed whole (only
  inside a record or enum). The checker knows a structural comparison
  through the tracked parts only ([Records](language/records.md#structural-equality-and-order)):
  a part no term holds (a `str` in the elements of an array, a text in a variant, the
  tail of a recursive enum, an indexed enum like `reply(ok)`) leaves the
  result partly unknown in code and makes `==` on that type an error in
  a contract (dropped in a generic's instance). The order of two texts
  is unknown beyond whether they are equal.
- **`var`** ([Loops](language/loops.md)) holds scalars, arrays, linear
  enums, records, function values, tuples and channel endpoints, not
  files; a record `var` cannot borrow (no `var w = v` from
  `v: &vec[int]`). A borrowing list `var` starts only from a `&`
  parameter (or a field of matching one, or the element of a
  `for x in l`; one from an owned list's loop stays inside that loop) and
  only walks forward. `==` on a linear enum compares structurally,
  like on records (see "`==`, `<` and `print` on records and enums").

## Contracts

- **Contracts that can never hold** are warned about for functions and
  records, if the solver proves the contradiction quickly. Not examined:
  the contracts of function types and closures, the `where` of enum
  variants, a generic without bounds that is never used, and a trait
  method with neither an impl nor a default. A contract that holds but
  says too little is not reported either.

## Integers and floats

See [Integers](language/overflow.md) and [Floats](language/floats.md).

- **Overflow** checking is an error by default; a file opts out with
  `overflow warn` (warnings, three printed in full, then a count; they
  never fail) or `overflow off`, a run with `--warn-overflow` or
  `--no-check-overflow`. A header line is per file: an imported
  library's own line decides for the operations in it, unless the
  command line overrides all files.
- **u64**: no `to_u8` of a u64 (go through `to_int`), `~` in specs is
  int's (`-x - 1`; write `18446744073709551615 - x`), and no `i64` (int
  is it).
- **i128**: no bit operators or shifts (`>>>` neither), no literals above `2^64 - 1`
  (write a product), no parsing from text, not an index or a shift
  amount (convert with `to_int`), and not captured by a copyable `fn`
  closure. There is no 256-bit integer. It needs gcc or clang for a
  64-bit target.
- **Fixed-width ints**: arithmetic on a `u8` gives an int
  (`var s = b + 1` is a plain int), `arr_new` without `[T = u8]` or an
  expected `arr(u8, ..)` type makes an `arr(int)`, and an `arr(u8)` is
  not an `arr(int)` (convert with `bytes_to_ints`/`ints_to_bytes`, which
  copy; `text_to_bytes`/`bytes_to_text` for texts). In static
  expressions `to_u8(x)` is just `x` (nothing proved there). Texts stay
  `text(n)`, not `arr(u8, n)`. A value alone says `int` to a
  generic, whatever its width (so `max(px[0], x)` mixes a `u8` and an
  int): `let o = Some(b)` of a `u8` is an `option[int]`. Where the
  result's type is known (a function's result, an annotation, a part of
  a result tuple) it gives the width; otherwise write `let o: option[u8]
  = Some(b);`.
- **Bitwise operators**: identities between unknowns (`(x ^ y) ^ y ==
  x`) are proved only for int64/u64 values (a lemma or ghost code must
  bound its ints) and only with the facts that have no arrays,
  quantifiers, spec fns or floats; a goal with a quantifier other than a
  positive `forall`, an array read or a spec fn is not tried that way
  (its counterexample may be spurious), and neither are products nested
  past 512 bits. No bit operations on bools.
- **Floats**: rounding is known only by facts (error bound, monotone,
  fixed points at the doubles a proof names, exact small integers), so
  `x / 2.0 < x` or `w + 1.0 < 11.0` from `w < 10.0` are not proved, and
  a counterexample may pick a real that is not a double (`~0.333..`) or
  a rounding the hardware would not do. A product of two unknown floats
  gets only range facts (no error bound) unless the goal or a fact in
  scope mentions a `real`, and long chains of such
  products can still run into the solver's timeout, unless every input
  has constant bounds ([bounded
  inputs](language/floats.md#bounded-inputs): bounds inside a `forall`
  do not count, and the error is the worst case of the inputs). The sign of a zero
  is not modelled: `x / 0.0` with the zero written there has the sign of
  `x`, but a zero reached through a name (`1.0 / z`) gives an infinity
  of unknown sign, and `0.0` and `-0.0` are one value to
  `same_value`. A fact `forall k :: r[k] == a[k] + b[k]` names each sum
  but gives no rounding facts about one: before using what `a[3] + b[3]`
  is known to be, write `assert r[3] == a[3] + b[3];`. An extern struct
  with a `str` field, read from an array, is known by its
  invariant only (`a[i].x` is fresh per read). Float fields and
  payloads are tracked (of the fields a function writes through `&`, the
  caller knows what its `ensures` says), and what a generic's contract says of a field of type
  `T` counts only in the instances where `T` has a static value. A quantifier
  over floats ranges over all reals, so facts that need `x` to be a double
  (an exact difference, the largest float) take a lemma with a parameter.
  [Reals](language/floats.md#exact-values-real) have no division, no
  `sqrt` and no arrays, and error bounds over long formulas need to be
  split into lemmas by hand where the inputs are not bounded by
  constants or the bound is relative to the result. `std/map` with `float` or `f32` keys and
  `std/set` with float elements do not verify: NaN has no place in an
  order (float values are fine, and a float cannot be a `std/hashmap`
  key).
  `pow`/`exp`/`log`/`tan` give unknown values, and `sin`/`cos`/`atan2`
  unknown values in a known range (no identities between them). The
  subtraction fact (`a != b` gives `a - b != 0.0`) covers only a `-`:
  not `a + (-b)` written with `+`, a product, or a difference computed
  further. The C compiler must give IEEE binary64 round-to-nearest per
  operation (x86-64 SSE2; no x87, no `-ffast-math`; tygin passes
  `-ffp-contract=off`), with subnormals on (no flush-to-zero, which a
  linked C library may switch on). Of a float `%` (C's `fmod`) the
  checker knows the facts `fmod` guarantees (NaN cases, magnitude below
  both operands', sign of the dividend), not its exact value unless both
  operands are literals. Infinity and NaN are the built-ins `inf()` and
  `nan()`, not literals, and cannot define a `const`; `parse_float` has
  no `nan(...)` payloads and turns down a number that overflows (`1e400`).
- **f32**: everything above holds for `f32` with binary32's bounds.
  Literals need the suffix (`2.0f32`; a plain `2.0` next to an f32 is a
  `float` and an error, not taken from the context), the checker relates
  f32 and double roundings only through `to_float`/`to_f32` (a double
  operation on widened f32s gets the double facts only), there is no
  f32 `random_float` or `pi()` (convert with `to_f32`), and no
  half-precision or other widths.
- **Random numbers** come from one shared state: with several tasks
  drawing, a seed fixes the stream but not which task gets which number.

## Arrays

See [Arrays](language/arrays.md) and [Specifications](language/specs.md).

- **Contents** are tracked only for int (fixed widths, u64 and i128 too), bool,
  float, f32, simple-enum, scalar-tuple, [extern struct](language/ffi.md#arrays-of-extern-structs)
  and [record](language/arrays.md#known-fields-of-elements)
  arrays, and arrays of such arrays. A
  record counts when every field is a scalar, a simple enum, a text, an array
  tracked itself (or of texts) or such a record
  without indices, and each index is the value of exactly one field; its
  invariant is not known under a `forall` or of `old(a)[k]`. Reads of str,
  payload-enum, text and other record arrays are unknown values. In
  a lemma or spec fn an `arr(Color)` is an int array with no tag range
  (state it in `requires`).
- **Views** ([`f(a[i..j])`](language/arrays.md#lending-a-part-aij)) live for
  one call: none can be a result, a field, a closure's capture or a task's
  argument, so there is no borrowing iterator. Two views of rows or of
  element records are compared by their ranges only (`copy(g[0][0..2],
  g[1][0..2])` is an error), and a call cannot write two parts of an array
  that sits in a record inside an array (`f(v[0].items[0..2],
  v[0].items[2..4])`): use two calls.
- **Borrowed locals** (`let t = &place;`) are read-only, last until the end
  of their block, and freeze the whole variable the place starts from, not
  only that field or element. Channel endpoints, tasks and function values
  cannot be borrowed by a local.
- Arrays of records and texts start empty (`arr_empty`) and grow with
  `arr_push`: there is no `arr_from(n, f)` and no in-place swap of two
  elements. A record cannot hold an array of itself (put the recursion
  in an enum: `enum tree { Node(v: int, kids: arr(tree)) }`).
- An element of a linear-enum array is read-only in place: change it by
  `replace`. A record element is written in place (`a[i].price = v`,
  `a[i].items[k] = v`) and known field by field. A field without a static
  value (a `str`, the text in an `option[text]`, the variant of an indexed
  enum) is not known, and whole elements that hold one cannot be compared in
  a contract: `same_value(a[i], x)` is an error (in an instance of a generic it is
  about the known fields, or dropped where that would claim more: under `!`,
  in an `==` or a condition, and in the contract of a trait's method). A `match
  a[i]` after `if a[i] == V` on an array of enums needs all
  arms (name the element first: `let e = &a[i];`). A borrowed `match` on
  `a[i]` may not change `a` at all in its arms, even at another index.
- **Arrays of arrays**: the rows' contents are tracked when an array of
  their elements would be, and for rows of texts (the texts' lengths) and of
  rows (up to nine arrays deep); rows of strs and payload enums
  are known by their lengths only (lend such a row to a `&`
  parameter to work on it),
  and a text's bytes in an `arr(text)` are not tracked. A generic spec fn
  whose `T` would be an array drops its clause: `hashmap_put` says only the
  length of an array value, `vec` and `map_insert_at` its contents. A loop
  or callee that writes into rows keeps the others only when it is plain
  from the syntax which ones it writes: `g[i][j] = v` with `i` the counter
  of the `for`, a parameter that the function does not change, or an index
  that the loop does not (and sums of them with literals, but not `g[i +
  1]` of the counter). Rows in a field of an array's records lose their
  lengths when their cells are written (`len(a[k].g[j])` after `a[i].g[j][c]
  = v`): state them. In an `arr(int)` a loop keeps no element
  without an invariant. Spec fns and
  lemmas take `arr(arr(T))` but not
  slices of it (`g[a..b]`). No rows of
  function values, no `for x in g[i]` (iterate `for j in 0..len(g[i])`),
  and a
  channel message cannot be an array of arrays.
- **Arrays as type arguments**: an array held by a generic payload is
  read-only in place (a generic record's array field is writable).
  `map[K, arr(int)]` holds arrays through `map_put`/`map_take`/
  `map_index` only (the copying `map_insert`/`map_get` need `V: Copy`).

## Proofs

See [Proofs](language/proofs.md) and [Specifications](language/specs.md).

- Lemmas and axioms take array *contents* (`arr(int)`), not arrays.
  Ghosts (`ghost let`, `ghost var`) hold only ints, bools and
  int/bool/simple-enum contents; a ghost var's contents change as a
  whole (`ghost s = s[i := v];`). Multisets (`std/mset`) are for int and
  simple-enum (`mset`) and bool (`trues`) arrays; `std/perm` takes floats
  and extern structs too, without `seq` forms for slices.
- Slices `a[i..j]` passed as plain contents (`mset`, `perm`: `arr(int)`
  params) need their length written (`j - i`); only `seq(T)` params of
  spec fns, lemmas and axioms take it along (no seq results; `ghost let`
  keeps a length but has no seq type). Slice bounds in a `requires` are
  proved under the whole precondition (not left to right).
  Counterexamples for an uninterpreted spec fn of a slice show slices of
  at most 6 elements, and none when a slice's bounds are a quantifier's
  variable.
- **Proof hints**: triggers are only array reads and uninterpreted or
  opaque spec fn calls (with `+ - *` inside; no comparisons, `if`, `/`,
  `%`, bit operators or defined spec fns), and are dropped silently
  around slices; a `reveal` lasts to the end of its path (scope it with
  `assert .. by`), opaque definitions are not visible inside other spec
  fns' bodies, and an `assert .. by` block cannot hold runtime
  statements, `ghost var`s or `assume`.
- `tygin check -stability` perturbs seeds and fact order only (not the
  solver version), keys obligations by position, message and goal text
  (instances of one generic at one position collapse to the worst), and
  its times include the machine's load.
- **Termination**: measures in one recursive group must be tuples of the
  same length (no padding). The call graph is syntactic, so a call in a
  branch that never runs still joins a group. Calls out of a group are
  not compared: a terminating group may still call a partial function or
  run a loop without `decreases`.
- **Error recovery** is per statement: after a structural error the rest
  of that statement is not checked, errors after touching a value that
  already failed are dropped even when they are independent, and a
  linear value mentioned by a failed statement is never reported as
  leaked, nor is a `let` bound to a call that failed a check (until the
  call is fixed). Using a failed bool `let` in an invariant drops the
  whole loop statement. A clause with an error is dropped whole (all of
  a `decreases` tuple), and the goals it could affect are not reported,
  so errors near it may show only once it is fixed; errors in parameter
  or result types stop the check before bodies.
- The proof cache on disk is keyed by the query and the solver's
  version; `TYGIN_CACHE=off` forces fresh proofs.

## Records and enums

See [Records](language/records.md), [Enums](language/enums.md) and
[Recursive enums](language/recursive-types.md).

- Fields and payloads cannot hold channels or task handles (so records
  sent over channels never hold endpoints; one holding a file can be
  sent, though a bare `file` cannot).
- Arrays inside records are written in place only when their contents
  are tracked: not inside an enum payload (tracked there, but read-only:
  change it by an owned `match` and a new value), nor through a borrowed
  `match`. Writes into str/enum arrays in records are allowed (nothing
  tracked).
- What a payload holds is named in contracts by a path (`r.at`, `c.xs`,
  `c.Full.xs`, `o.value.n`) that does not test the variant (write `c ==
  Full` beside it; an indexed enum's tag is not static, use a `where`),
  and is not allowed at run time (match instead). It reaches only what
  the value records. Not recorded: the indices (and so the variant) of
  an indexed enum in a field written without them (`r: reply`), and the
  inner values of a recursive enum (`l.tail.head`). The range of a
  `nat` or `u8` payload is known in the `match` arm, not from the path
  (`r.code <= 255` in a contract has to be stated). A test `x == V` of an
  indexed enum tells only the `where` clauses: if those of two variants
  can hold together, a `match` after it still needs both arms. An enum field
  without an index for its variant keeps its variant and payloads
  between reads in a function; a callee that takes the record learns
  which variant only from a contract.
- Field assignment changes the type only of a local variable written
  directly (`o.price = v`): a `&` record's indexed fields and a field of
  a field (`b.o.price = v`) keep their value, and a loop that assigns a
  field forgets the indices only that field carries (invariants restate
  them). Unindexed scalar fields and enum fields are known (`o.id = 7;
  assert o.id == 7`), but a function that
  writes a field of a `&` record tells its callers only what its
  `ensures` says. `==` and `<` on whole records and payload enums are
  known through the tracked parts only (see "`==`, `<` and `print` on
  records and enums" above).
- A record's invariant must hold after every single write (temporarily
  breaking it needs taking the record apart in its impl). A record can
  recurse only through an enum.

## Loops

See [Loops](language/loops.md).

- `break` and `continue` are statements only (not inside expressions),
  and a `break` cannot use up an outside linear value (free it after the
  loop).
- [Inferred loop invariants](language/loops.md#what-you-need-not-write)
  are bounds of `int` vars that the body assigns: not of fields, ghost
  vars, `u64`, `i128` or floats, not of sums, array contents or lengths, and
  no relation between two vars unless one of them counts the iterations or
  is copied from the other. A counter that also moves in a nested loop gets
  only its start value as a bound, and a step that is not a constant
  (`i = i + k`) none from the number of iterations. A function that needs
  inference is checked about three times. A candidate the solver cannot
  decide within its short limit is not used.
- `for` steps by a positive amount (`step k`, down with `rev`), and with
  a computed step the counter's congruence modulo `k` is not known. Its
  invariants are proved at the first value (`lo`, `hi - 1` with `rev`)
  even when the range is empty; after a plain range they are known at
  `max(lo, hi)` (after `rev`/`step` only the negated condition and the
  counter's bounds); vars it assigns are unknown afterwards even when it
  runs no iteration.
- `for x in a` needs a named array (a variable or field) with copyable
  elements. `for x in l` walks only list-shaped enums (one empty variant,
  one element + rest variant: no trees, no several element fields), only
  forward, without taking nodes apart (an owned walk that frees as it
  goes needs a `var`); invariants name the rest of the list only through
  the counter `i`, and without a length index the loop does not prove
  termination.
- `for x in it` over an [iterator](language/iterators.md) needs a named
  iterator (a variable or field), walks forward only (no `rev`, `step`
  or `parallel for`), and calls `left(it)` once: an impl whose `left`
  is too small ends the loop early. Its invariants speak about the
  iterator through its fields and the counter `i`.

- [Parallel loops](language/parallel.md) reduce only ints, u64s, floats
  and bools with `+ * min max & | ^ && ||` (give each iteration an
  element of an array and combine them afterwards for anything else);
  after an int `+` reduction only bounds that the loop's `ensures` give
  the share are known, after a float one nothing; they have no `rev`, `step`,
  `break` or lists, and stand neither directly inside each other nor in a
  closure. An iteration cannot lend part of an array (`fill(a[lo..hi])`),
  own part of a row of an array of arrays, or read what others own.
  Afterwards nothing is known about the cells between the parts. Calls
  through function values and trait objects are rejected even if they only
  compute. When several iterations fail a runtime check of a `checked
  fn`, which one is reported may vary.

## Generics, traits and functions

See [Generics](language/generics.md), [Traits](language/traits.md) and
[Function values](language/functions.md).

- **Type arguments** carry no indices; indices flow through `T` only when
  a result is (syntactically) one of the inputs, a payload/field of one,
  or built from them. Computed results (`x + 1`), array reads and `var`s
  give no fact. Generic types take int/nat/fixed-width/bool/str/float/unit/enum/
  record/text/array/function/tuple type arguments; a text, array or record held
  through `T` keeps its length, indices and contents, but an array there
  is read-only in place.
- Generic bodies are checked only when instantiated, except functions
  with a bound, which are also checked once against their bounds. Only
  `Copy` lets a generic copy or drop a `T` value (Eq/Ord/Show and traits
  do not), so a generic that copies needs `T: Ord + Copy` and then
  rejects texts and records at the call; to work with linear types it
  takes `&T` or frees what it drops. A bounded declaration's contract clauses
  about `T` values (`requires x < y`) are left out of its own check and
  proved per instance; it cannot `match` on a `T` value, and its `T:
  type` parameters are treated as linear.
- **Traits**: a method name several traits share is told apart by the
  first argument's type; a static one needs `Trait.m()` and an expected
  type. Associated types (`type Item;`)
  are fixed (`I: Iter[Item = int]`) only on a function's or a generic
  impl's type parameters (not a generic type's, nor in an associated
  type's declared bounds), and have no defaults,
  parameters or indices (`type Item = int(n)`), are projected only from
  `Self` and type parameters (`countdown.Item` is not a type: write
  `int`), and bounds on them go only in a function's brackets, on a
  projection of one of its own type parameters (`[I: Iter, I.Item:
  Copy]`, not `I.Item.Key: Copy`); no associated constants. A
  static method (`fn zero() -> Self`) is called with `zero[Self =
  T]()`, from the expected type or as `T.zero()` for a type parameter,
  never with a dot on a concrete type (`int.zero()`) nor in
  specifications. A trait's contract about `Self` values binds the
  impls and concrete instances only: a bounded generic's own check
  leaves those clauses out, and an impl at a type where one cannot be
  stated (`result == 0` for a record, or `result == a` for a record
holding an array of records) is not held to it. A
  generic impl is for a generic type applied to its parameters (no
  blanket `impl[T] Tr for T`), overlap ignores bounds (no
  specialization), and inside a generic impl's own check a call at a
  parameter type knows only the trait's contract (except the method's
  own recursion). A default body is checked against the trait only; an
  error a copy finds at another type is reported with a note. A trait
  method's impls are treated together, so one impl that writes a
  borrowed argument (or recurses) makes every call of that method count
  as writing (or recursive).
- **Trait objects** (`dyn Tr`) need object-safe traits (each method
  takes `Self` once, first, and no `requires` names it; so no static
  methods, and associated types only fixed in the type, `dyn Iter[Item =
  int]`), are always boxed and linear (even holding an
  int), are array elements only through `arr_empty`/`arr_push`, cannot be
  channel messages, are never packed again (no upcast from `dyn Sub` to
  `dyn Super`: pack the value as the one you need), and have no
  `==`/print/match. A method called through one cannot be a function
  value or spawned, and such calls are outside the termination check.
- **Function values** are called only through a local name or a field
  (`f(x)`, `b.on_click(x)`; not `f(1)(2)` or `(|x| x)(1)`), and a value
  of one function type never converts to another; between kinds only
  `fn` -> `own`/`once` and `own` -> `once` (a `&own fn` parameter takes
  no `fn`). A call through a value may write every borrowed argument; a
  type without `ensures` tells nothing about the result. `decreases`
  proves termination modulo the values called. A result fn type with
  clauses needs parentheses: `-> (fn(int) -> int ensures result > 0)`.
- **Closures**: a copyable `fn` closure captures at most four word-sized
  copyable values (a tuple of them counts one per part); anything more
  makes it an `own fn`. Nothing is known
  about a closure's state at a call, and a closure with state takes no
  `own fn`/`once fn`/`dyn` parameters (no reentry). Closures cannot
  capture channel endpoints or borrowed values. A closure's own
  `requires`/`ensures` mention only its parameters, so captured facts
  help the body but never callers. `?` in a closure needs its result
  type written.
- **Method calls**: `x.f(..)` is decided by the name `f`: a function
  `f` the file sees makes it a method call, else a field of function
  type `f` of any record makes it a field call; a visible function that
  is also such a field is an error. Only when several methods (of
  `impl` blocks or traits) share the name does `x`'s type choose among
  them, and only from what can be read off `x` without checking it (a
  local, a field, a literal, a call with a written result type).
  Functions of a file imported with `as` cannot be called as methods,
  type arguments cannot be written (`x.f[T = int]()` parses as an
  index), names are not derived from the receiver (`v.push` for
  `vec_push`), and a shared method name cannot be passed as a function
  value or renamed by the language server.

## Errors

See [Error handling](language/errors.md).

- `?` works only in a `fn` whose result is written `result[..]` or
  `option[..]`, with the same error type or one `convert fn` between the
  two (no chaining of conversions), and not in loop invariants or other
  erased code. Its operands run before the rest of their statement, and
  so does an `if`, `match`, block, `&&` or `||` with a `?` in a part
  that may not run; next to other operands, a bare `None` or `Ok(..)` in
  a branch of one then needs its type (`None[T = int]`). No owned linear
  value may be alive at a `?` unless a `defer` or `errdefer` uses it up
  (nothing is dropped implicitly).
- `std/errors` adds context to an error only as a text; `err_text` takes
  errors that are copied, not enums that hold texts or arrays. The text
  given to `err_context_text` is made also when there is no error.
- `defer` and `errdefer` are scoped to their block, not the function:
  a deferred expression runs when its own block is left. It must have
  type `unit`, so a fallible close (`close_file`) is written out, e.g.
  `defer if !close_file(f) { .. }`. Its names may not be bound again
  later in the block (a `var` that is assigned is fine). A deferred
  value cannot be used up before the block ends; there is no way to
  cancel a `defer`.

## Gradual verification

See [Gradual verification](language/gradual.md).

- A [hardened build](tooling.md#hardened-builds) tests only what guards
  memory. It does not see a use after free, nor a wrong result, that a hole
  in the checker or a false contract lets through, and it has no test inside
  C code.
- In a checked fn, indices, divisors, `match` coverage, overflow (where
  it is an error), shift amounts, `slice`/`byte_at`/`arg`/`append_byte`
  bounds, `arr_new` lengths, the plain parts of callee `requires`,
  `to_u8`/`to_u64`/`to_int` conversions and fixed-width stores
  become runtime checks. Parts of a `requires` over array contents,
  quantifiers, spec fns or division, counted channels, fixed-width
  parts of tuples in arrays, invariants and
  `ensures` must still be proved; preconditions of calls through
  function values, trait objects and `spawn` too. A failed `requires`
  check names the part and the values of the parameters it mentions
  (ints, bools, `u64`, `i128`, lengths), not of fields or enums. `try_set` does not
  write fields; `try_get`/`try_set` reject arrays of linear enums. A
  trusted fn's unproved contract is not reported by `check`; `tygin
  audit` lists it.
- **`todo`, `abort` and `exit`** take their type from the context, and
  not every place gives one: an argument of a generic function, an operand
  of a comparison or a `print` needs `let x: T = todo(..);` first.
- `tygin audit` ([Tooling](tooling.md#audit)) does not count a wait
  (`recv`, input), C code or a task started by the statement `spawn
  f(x);` as a reason not to terminate, and counts every call through a
  function value or a trait object as one. A generic function without
  bounds that nothing uses is not checked, so it has no entries. Loop
  invariants and `assert`s dropped in an instance are not listed, only
  contracts and record invariants. A baseline compares the text of an
  entry, so renaming a variable in it makes it new.
- `tygin mutate` ([Tooling](tooling.md#what-contracts-leave-open)) finds
  what its small changes find: a list that is empty does not prove
  that a contract says everything. A change that breaks only a loop
  invariant counts as noticed, even if the `ensures` alone would allow it.
  There is no baseline of lines you have accepted. A result that no case of
  a contract is about is found only for ints compared with literals, and only
  where the end of the body gives them itself: not in a tuple that comes from a call.

## Standard library

See [Collections](language/collections.md),
[Dates and times](language/time.md), [UTF-8](language/utf8.md) and
[Geometry](language/geometry.md).

- **Iterators** (`std/iter`) own what they walk (no borrowing
  iterators: records hold no borrows; get the source back with
  `arr_iter_done`, `vec_iter_done`, ...). Generic consumers cannot state
  their results against `left(it)` (contracts cannot call trait
  methods), and the trait does not say that `left` shrinks. Adapters
  state only their own fields (`iter_enumerate`'s count, `iter_take`'s
  `k`), not what they wrap: `left` of an `iter_zip` is not known to be
  the smaller of the two.
- **Collections** are library code with prefixed names (`vec_push`,
  `map_insert`; names are not derived from the receiver). The copying functions
  (`vec_get`, `vec_set`, `vec_new(fill)`, `map_insert`/`map_get` on
  values, `map_key`, `set_at`, `hashmap_get`/`_get_or`/`_val`,
  `hashmap_key`, `slotmap_get`, `slotmap_set`) need `Copy`; the moving
  ones (`vec_push`, `vec_pop`, `vec_replace`, `map_put`, `map_take`,
  `map_take_entry`, `hashmap_put`, `hashmap_take`, `slotmap_insert`,
  `slotmap_take`, ...) take any type. `map_insert_at`/`map_remove_at`
  are O(n). A hash map index is valid until the next removal
  (swap-with-last).
- A `std/slotmap` handle says the type of its value, not its map: between
  two maps of one type a foreign handle may by chance name an unrelated
  value (never memory out of bounds). Wrap handles in an extern struct per
  map to keep them apart. A slot map
  has at most 2^32 slots, and a slot is retired after 2^31 - 1 values.
- What is proved depends on the element types: maps and sets state
  sortedness and membership only for int and simple-enum keys and
  int/bool/simple-enum values; with text or record keys only sizes are
  proved (float keys do not verify at all: [Integers and
  floats](#integers-and-floats)). `map_get`/`vec_try_get`/`slotmap_get` state
  the value inside `Some` for int, bool, float, extern struct and
  simple-enum values, and so does `hashmap_get`; for
  text and array values only lengths, for records nothing. A hash map
  states its key set, values and exact size changes (`hashmap_dom`,
  `hashmap_at`) only for int, bool and simple-enum keys; other keys get
  size bounds. A key type holding a float cannot implement `Hash`. A
  program's own proofs do not see that a hash map's keys are distinct;
  `hashmap_dom`/`hashmap_at` say what they need. `hash[Self = T](x)` in
  specs exists only for int, bool and simple enums, and says nothing
  about the value.
- Generic `spec fn`s, lemmas and axioms take type parameters without
  bounds and cannot be `opaque`; a generic lemma is proved only at the
  types that use it, so one that nothing calls is not proved. A spec
  over keys (`map_sorted_keys`, `hashmap_dom`, `std/mset`) is over ints
  still: an array is indexed by ints only. (`std/perm` counts elements
  of any type instead.)
- `std/order`'s `sort` promises floats in order only when none is a NaN
  (`no_nan(old(a), n)`), and is not stable (a heapsort: equal elements
  may change places, which matters only for records).
- Contract clauses about contents a generic instance does not track are
  dropped per top-level `&&` conjunct, in contracts, record invariants,
  loop invariants and asserts (not lemma calls or `ghost let`s), and
  this also drops a template's clause about a concrete untracked array.
- A `vec`'s capacity, a map's, set's and deque's length are at most
  2^48, a hash map's 2^40 (a full collection would stop with `abort`).
  Lookups return the built-in `option` (a program's own `option`
  replaces it for the libraries too). In a `checked fn` the plain parts
  of a library function's `requires` (`vec_get`'s `i < n`) are runtime
  checks like any callee's; parts over contents or quantifiers are
  still proved.
- A collection of tuples states nothing about the tuple a lookup copies
  out (`vec_get`, `vec_try_get`, `map_get` on a `vec[(int, bool)]`):
  read `v.data[i]` (known part by part) or state it with an invariant.
- `std/json`'s pretty printer takes a nesting level up to 2^32.
- **`derive`** ([JSON](language/json.md#records-and-enums)) knows the trait
  `Json` only. There are no default values for missing fields, only the form
  `{"Variant": {..}}` for a variant with fields, and only the first error is
  reported. A field cannot be a generic type of yours at a fixed width, a
  tuple or an array (`page[u8]`: use `page[int]`, or a record around it), and a
  field of type `T` is required even where `T` is an option. An impl is for
  named types, so `json_decode[T = arr(int)]` does not exist: decode a
  `vec[int]` or a record. The encoder of a recursive type is not proved to
  terminate.
- `std/map` verifies for values that are tuples of ints, bools, floats and
  simple enums, not for tuples with a fixed-width, text, record or other
  linear part (`map[text, (int, u8)]`): its loops lose track of such a tuple.
  Use a record.
- **`std/time`**: dates cover years 1..9999 (Unix
  `-62135596800 <= t < 253402300800`); fixed UTC offsets are `-840..840`
  minutes. `std/tz` reads the system tz database (offsets up to ±18h;
  abbreviations of 1..7 letters, digits, `+`, `-`; a longer footer
  abbreviation makes the footer ignored, a longer or odd one in the file
  is `BadData`); `instant_in_zone` reports at most the two earliest
  instants of a wall-clock time in odd files with several changes within
  a day; a footer without rules makes the last transition's offset last
  forever; transition times beyond ±2^40 s are clamped. No leap seconds,
  and the text round trip of offsets is tested rather than proved.
- **Geometry** (`std/vec2`, `std/vec3`, `std/mat3`, `std/mat4`,
  `std/quat` and their f32 twins `std/vec2f`, ...): contracts state each
  computed component (unless it is NaN), not properties that need the
  value of a product of unknown floats or of trigonometry. Not proved: that
  `vec3_normalize` and `quat_try_normalize` give length 1, what rotations
  and projections do beyond their fixed entries and bounds (nothing is
  stated of `vec2_rotate`), that `quat_mul` composes rotations, that
  `quat_slerp`, `quat_from_mat4`, `mat3_to_quat` and `quat_from_to`
  return the rotation they describe, `mat4_perspective`'s focal
  length and depth values (only their sign; rounding is not known to be
  symmetric under negation), anything about
  `mat4_determinant`, `mat4_adjugate` and `mat4_inverse` (test with
  `mat4_near`), the entries of `mat3_inverse` and `mat3_normal_matrix`
  (when they are `Some` is proved), and `identity * m == m` for a whole
  `mat3` or `mat4` of unknown entries (it is proved per column and for
  known entries; the 27 or 64 rounded products of a symbolic product time
  out). After a
  `mat4_mul`, a later proof about its operands or result carries all 16
  entry equations and takes seconds (proofs about unrelated values are
  first tried without them and stay fast): keep code that reasons about
  matrix entries in small functions. The f32 files are generated from
  the float ones (`TYGIN_UPDATE_STD=1 go test ./std`).
- **Intersection tests** (`std/geom`, `std/geomf`): proved are the box
  comparisons, that a hit's `t` is finite and `>= 0`, and the bounds of
  `u` and `v`. Not proved: that the point hit lies on the surface (up to
  rounding), that no hit is missed, that a closest point is the closest,
  and that `aabb3_from_points` contains each element of its array.
- **Spatial indexes** (`std/bvh`, `std/grid3` and their f32 twins): proved
  are the bounds of every item number, memory safety and termination for
  every input. Not proved, but tested against all items: that a query
  finds each item its test accepts, once. The tree splits at the median
  of the box centers, not by surface area, and both are rebuilt (or, for
  the tree, refitted) as a whole: no single item can be added or removed.
- **Exact predicates** (`std/predicates`) take `int` coordinates within
  limits (`insphere` only ±2^23). `std/predicates_float` takes floats of a
  size from 1e-45 to 1e45 (or 0) and gives signs only; its exact path,
  for values too close to zero for rounded arithmetic, is trusted and
  tested, not proved. Proved are the values (or signs) of the
  determinants, not their geometric meaning.
- **Texts are bytes**: `len`/`slice`/`byte_at` count bytes, and UTF-8 is
  `std/utf8` (decoding forward only, no normalization or case mapping, no
  `\u{..}` escapes, and validity is proved kept by `utf8_append` only,
  not by `slice`/`concat`). Only literals and `append_byte`
  results have known contents, and an `arr(text, n)` knows only each
  element's length. Contracts name the bytes of a
  [text field](language/records.md#the-bytes-of-a-text-field), but neither the
  bytes nor the length of a text that a variant holds (`Say(t: text)`).
- **A `str` lent as a text**
  ([Texts](language/text-and-files.md#a-str-where-a-text-is-borrowed)): the
  length of one that is not a literal is unknown and new at each reading,
  so `slice(s, 0, len(s))` is not proved; a `&T` parameter of a generic
  takes it as a `str`, so the key of a lookup in a `map` or `hashmap` with
  texts as keys is still made with `text_of`; and `==` does not compare
  one (`text_eq` does).
- **Text tools** (`std/text`, `std/path`, `std/args`;
  [Text tools](language/text-tools.md)): contracts give positions, counts and
  lengths, but not what the pieces of a split hold (that a join undoes a
  split is tested, not proved). No regular expressions, case mapping for
  ASCII only, splitting copies. `std/args` has no subcommands and no
  combined letters (`-vx`), and a name that was never declared is found
  at run time (`abort`), not by the checker.
- **Service libraries** (`std/hex`, `std/base64`, `std/sha256`, `std/url`,
  `std/csv`, `std/log`, `std/metrics`; [Service libraries](language/service-libraries.md)):
  that the digests of `std/sha256` are right, that printing a URL or a CSV
  row and reading it gives it back, and what the fields hold is tested,
  not proved. No hardware SHA (about 200 MB/s), keys are not wiped, no
  other hashes. URLs are not normalized. A log
  line longer than 4096 bytes can be parted in a full pipe, and log times
  have whole seconds. Of metrics it is proved that names are allowed and that
  labels hold no line end; the numbers in the page are tested. One task owns a
  registry and the others send to it; a plain `fn` handler captures the `id`
  of a metric, not the metric. No summaries, no exemplars, no pushing.
- **HTTP** (`std/http`, `std/http_server`, `std/http_client`;
  [HTTP](language/http.md)): HTTP/1.1 only, no HTTP/2, WebSocket,
  compression, multipart forms, cookies or range requests. That the parser
  follows RFC 9112 is tested, not proved. The client knows no proxies, and
  a session keeps one connection, for one task (no pool for several tasks). Request bodies are read whole before
  the handler runs. A handler does not learn the address of the client
  (there is no built-in for it), and a failed run-time check or an `abort`
  in one stops the program. State lives in one task, so its handler runs for
  one request at a time.
- **SQLite** (`std/sqlite`; [SQLite](language/sqlite.md)): SQL is not
  parsed at compile time, so a mistake in it, the number of columns told to
  `sql_query` and the types of columns are checked when the program runs.
  A connection can be freed before its statements (harmless: it closes with
  the last of them), because `free` takes no precondition. A query holds
  its worker thread while it runs and cannot be interrupted; only waiting
  for a lock parks the task. No custom functions, backup, incremental
  blobs, statement cache or rows derived into records.
- **PostgreSQL** (`std/postgres`; [PostgreSQL](language/postgres.md)): no
  `COPY`, `LISTEN`/`NOTIFY`, pool, cancelling from outside, Unix sockets or
  channel binding. A result is fetched whole, up to `max_result` bytes. After
  a time limit the connection is of no more use. SQL, the number of columns
  and their types are checked when the program runs. That the module follows
  the protocol is tested, not proved, and passwords are not wiped from
  memory. The name lookup of the host is not bounded by `connect_ms`.
- **Numbers as bytes** (`std/bytes`): a float read back is proved equal,
  or NaN for NaN; that every bit of a NaN and the sign of zero survive
  is tested, not proved. `put_i64..`/`get_i64..` state the value under
  `in_int64(x)`, because proofs see an `int` parameter as unbounded.
  What a file holds is never known to the checker.
- A `"..."` string stays on one line; a text over several lines is a
  `"""` literal, which has no raw form (a backslash is `\\` there too) and
  whose `f"""` holes still open and close on one line. Adjacent literals
  are not joined (`"a" "b"` is an error, so a forgotten comma is caught).
- An **f-text** has an unknown length and unknown bytes, a hole is one
  expression (no `{x:?}`) and specs are only width, `<` and a float
  precision.
- A linear value that is made where it is only borrowed is freed after that
  only if it is made of [memory](language/arrays.md#values-without-a-name).
  One that holds a file, a connection, an endpoint, a task, an `own fn`, a
  `dyn` value or a handle from C needs a name, and so does one that `let t =
  &..;`, `for x in ..` or a borrowed `match` looks at, or that is held while a
  later `?` may return.

## Concurrency and I/O

See [Concurrency](language/concurrency.md),
[Texts and files](language/text-and-files.md),
[Networking](language/network.md) and
[Processes and signals](language/processes.md).

- For uncounted channels closing is a runtime matter, not proved: a
  plain `recv` with no senders left stops the program (status 3), and a
  `select` arm that can never go ahead (send to a closed receiver, recv
  with no senders) just never fires (the deadlock check catches it only
  if every task is stuck). Counted channels rule out the status-3 recv,
  but not deadlock or a sender task that never runs to its sends.
  Counted endpoints cannot be borrowed (keep one in a `var` and pass it
  through a helper that returns it: `tx = put(tx, x)`). Counts are not
  runtime values.
- Channels carry records and linear enums written without indices
  (`sender[part]`, not `sender[part(3)]`), but not arrays of records or
  texts, nor a `conn` (a connection reaches a task only through
  `spawn`); the receiver learns only the invariant.
  `channel[T = pair[int, bool]]` parses only when the first type
  argument is a built-in type (use a signature `sender[option[State]]`
  otherwise).
- Fair `select` is random, not round-robin; priority needs a nested
  `select` under `after(0)`. Tasks are not preempted: a loop that never
  waits keeps its worker unless it calls `yield_now()`. Only `main` stays
  on one thread; a spawned task cannot be tied to a thread.
- Join handles (`task[T]`): `join` knows what the spawned call's
  `ensures` says only while the handle is the one `spawn` made in that
  function; through a `task[T]` parameter or result, a `var` after a
  loop, or a join of branches that spawned different calls it knows
  only `T` (fresh indices, the invariant). A handle cannot be borrowed,
  held in a record, array or channel, captured by a closure, or waited
  on in a `select` arm (send the result over a channel to wait with a
  timeout). There is no `detach`, and a task's result cannot be a trait
  object, a file or an endpoint.
- No preemptive cancellation: a task cannot be stopped or interrupted from outside.
  Workers stop cooperatively (a `done` receiver checked with `select`;
  [Cancellation](language/concurrency.md#cancellation)), and one blocked
  in a plain `recv`, `send` or `join` does not notice.
- I/O is stdin, stdout, files opened by path, directories, TCP, TLS,
  Unix domain stream and UDP sockets: no `chown`, no byte-range locks
  (only whole-file `flock`, which a waiting task polls), no connected UDP
  sockets or multicast, no Unix datagram sockets, abstract (Linux
  `@name`) socket names or passing file descriptors (but a server can start
  with its listening sockets, `listen_inherited`; without TLS on them). Socket options are
  `set_nodelay` and `set_keepalive` only (no keepalive timing, buffer
  sizes or linger). TLS has no session resumption, version/cipher
  choice, client certificate details beyond `tls_peer_verified` (no
  subject or chain), revocation checks, or handshake timeout on the
  server side (a server bounds it with `read_text_within`/
  `wait_readable`). A read error looks like
  EOF/`Closed`, except to `read_bytes`.
- Regular-file reads and writes in tasks run on the worker (the kernel
  reports them always ready); name resolution blocks the worker; a
  blocking C call blocks its worker. stdout stays blocking (shared with
  other processes), so a pipe filled by another process can still block
  a worker. Buffered file bytes are lost on runtime error exits, and
  output being written when the program stops on an error may be cut.
- Child processes: no pseudo-terminals, process groups, sessions,
  resource limits or user changes; stdin/stdout/stderr only (no other
  descriptors passed on, no stderr merged into stdout); the program is
  looked up in this program's `PATH`; an environment replaces this
  program's whole (no adding one variable to it). On Linux
  before 5.3 (no pidfd) a task's `wait_process` polls every few
  milliseconds. Sockets are made close-on-exec just after they are
  created, so a child started by another thread at that instant may
  inherit one.
- Platforms: Linux, macOS on Apple Silicon (tested on macOS 26) and Windows.
  Intel Macs are untested, and Linux needs glibc (musl has no
  `makecontext`).
  [Cross builds](tooling.md#building-for-another-platform) for Linux on
  arm64 are tested under qemu; those for macOS are only known to link. TLS
  and SQLite need the target's own libraries. On macOS `errno`
  codes are its own, and libm may round a result such as
  `atan2f(0, -1)` the other way.
- [Traces](tooling.md#traces): none on Windows, in a program built with `zig
  cc`, or for a deadlock (which task would it be of?). On macOS `tygin build` gives the
  names of functions without lines.
- Windows: x86-64 only, and with a C compiler that has the mingw-w64
  libraries (`zig`, llvm-mingw), not Microsoft's. [Programs
  there](tooling.md#programs-for-windows) have no
  sockets, TLS, `std/sqlite`, `std/postgres`, child processes, signals, or permission bits
  and owners of files (`tygin build` refuses those). A write to a
  pipe that is full holds up its worker thread, so with `TYGIN_WORKERS=1` all
  tasks. A program that writes to a pipe whose reader is gone runs on.
  Named pipes read in a task block too. `std/tz` finds no time zones unless
  `TZDIR` names a directory with them, and `std/path` splits at `/` only.
  A proof near the solver's time limit may pass on one system and not on
  another: `z3.exe` is built by another compiler and can take another way.
- Signals: only SIGHUP, SIGINT, SIGQUIT, SIGTERM, SIGUSR1 and SIGUSR2
  can be watched, only in programs with tasks, 16 buffered per
  receiver (more are dropped); a signal ignored when the program
  started is caught all the same once watched. While a watcher is open
  the deadlock check does not fire. No `raise` of a signal to the
  program itself (a child's `kill $PPID` does it).

## Calling C

See [Calling C](language/ffi.md).

- `extern fn` contracts are trusted (nothing checks the C side, including
  that it writes only the borrowed arrays its `writes` clause names, stays
  within their length and does not keep what it borrows). C always gets
  an array with its length, so a bare out-parameter (`int *w`) needs
  glue, and `writes` takes arrays only, not extern structs or texts. No
  variadic functions, no unions, no pointers into C memory, and results
  cannot be arrays, texts or records. Extern handles have no indices,
  cannot be messages, `var`s or type arguments, and are always live (a C
  `NULL` must be handled by the C side). C writes to stdout bypass
  Tygin's task output buffer.
- **[Operators](language/ffi.md#operators-on-extern-structs)** are for
  extern structs: records, enums and arrays have none. They are
  `+ - * / %` and the unary `-`; there is no `a[i]`, `<` or `==` of your
  own. They work in code, not
  in contracts, where a struct's fields are named (`r.x == a.x + b.x`).
- An `extern struct`'s members are trusted to match the C declaration
  (order and types); it cannot hold arrays, unions or pointers other
  than `str`, a generic one takes no index parameters, and its `str` fields carry no facts (each read is some
  `str`).
- Callbacks are top-level functions only (no closures: a C function
  pointer has no environment), without `requires`, taking and returning
  only scalars, extern structs and (as user data) a borrowed handle. A
  callback that C calls from a thread of its own runs outside the task
  runtime: in a program with tasks it must not wait (channels, `spawn`,
  I/O), and nothing checks this. Termination is proved modulo
  callbacks, as for any function value.

## Modules, packages and tools

See [Tooling](tooling.md) and [Packages](packages.md).

- Visibility has two levels: private to the file, or `pub` to the files
  that import it. There is no level for the files of one library or
  package, so a helper two files of a library share is `pub` to their
  users too. Record fields are private to their file or `pub`; enum
  payloads have no visibility of their own (they go with the enum, and
  `match` reads them anywhere). Two imported files that both make a name visible need one of
  them imported with `as`. `as` imports are qualified, but a file has
  one prefix and cannot be imported both ways. Qualified imports are not
  transitive (`m.n.f` does not exist). A user directory
  named `std` cannot be imported by a relative path `std/...` from the
  root (the path always means the library).
- Packages: versions are `vX.Y.Z` tags only (no pre-releases, branches
  or commits, no major-version suffixes), a package is a whole
  repository (manifest at its root), private repositories work only as
  far as `git clone` does without prompts, `tidy` sees only `.tgn` files
  under the manifest's directory, only the root manifest's `replace`
  lines apply, and the language server has no command to fetch.
- Language server: hover comes from the last check of a document, so it
  may be missing while the text is being edited; completion of locals is
  by declaration and position, not by block scope. References and
  rename resolve names without types: a field name declared by several
  types, an import alias and the built-in enums cannot be renamed, and
  `x.f` is a field by name only. The embedded standard library has no
  definition link (set `TYGIN_STD` to get one).
- The formatter does not wrap long expressions other than chains of one
  binary operator and chains of method calls, and moves comments inside an expression to the end of
  its line.
