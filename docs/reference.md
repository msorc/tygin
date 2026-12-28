# Language reference

A one-page list of everything in Tygin: keywords, types, operators,
declarations, statements, built-in functions, built-in enums, the
standard library, the `tygin` command and its environment. Each entry is
one line; the linked pages explain the rules and show examples.

## Keywords

Reserved words (cannot name anything):

`fn` `lemma` `axiom` `spec` `let` `var` `if` `else` `match` `where`
`while` `for` `break` `continue` `invariant` `decreases` `requires`
`ensures` `assert` `assume` `forall` `exists` `true` `false` `type`
`impl` `enum` `extern` `import` `pub` `spawn` `select` `int` `nat`
`bool` `float` `str` `arr`

Contextual words, special only in their position (elsewhere they are
ordinary names):

| Word | Where | Meaning |
|---|---|---|
| `as` | `import "lib/x" as x` | qualified import ([Tooling](tooling.md#qualified-imports)) |
| `overflow` | `overflow off`, `overflow warn`, `overflow check` at the top of a file | the file's overflow mode ([Overflow](language/overflow.md#overflow-checking)) |
| `link` | `link "m"`, `link "glue.c"` at the top of a file | add a C library or C file to the build ([Calling C](language/ffi.md#linking-link)) |
| `operator` | `operator + = vec3_add` at the top level | an operator on extern structs ([Calling C](language/ffi.md#operators-on-extern-structs)) |
| `derive`, `as`, `strict` | `derive Json for order { max_qty as "maxQty", strict }` at the top level | JSON for a record or an enum ([JSON](language/json.md#records-and-enums)) |
| `const` | `const MAX = 64` at the top level | a name for a value known at compile time ([Basics](language/basics.md#constants)) |
| `drop` | `extern type h drop "c_free"` | the C function `free(h)` calls ([Calling C](language/ffi.md)) |
| `writes` | `extern fn fill(a: &arr(u8, n)) writes a` | the borrowed arrays a C function may change ([Calling C](language/ffi.md#c-that-fills-an-array-writes)) |
| `struct` | `extern struct s { x: f32 }` | a C struct passed by value ([Calling C](language/ffi.md#extern-struct)) |
| `trait` | `trait Name: Super { fn m(x: &Self) -> int }` | a user-defined bound, with optional supertraits ([Traits](language/traits.md)) |
| `for` (in `impl`) | `impl Hash for point { ... }`, `impl[T: Hash] Hash for option[T]` | an impl of a trait for a type, or a generic impl ([Traits](language/traits.md#generic-impls)) |
| `dyn` | `dyn Shape` (a type), `dyn Shape(x)` (packs `x`) | a trait object: some type with an impl, methods dispatched at run time ([Traits](language/traits.md#trait-objects)) |
| `test` | `test fn name() { ... }`, `test fn name() -> result[unit, E] { ... }` | a test (that can use `?`) run by `tygin test` ([Testing](tooling.md#testing)) |
| `bench` | `bench fn name() { ... }` | a benchmark run by `tygin bench` ([Benchmarks](tooling.md#benchmarks)) |
| `checked` | `checked fn f(...)`; `checked` alone at the top of a file | unproved indices, divisors, `match` coverage, overflow, shift amounts, built-in bounds, plain callee `requires`, `to_` conversions and fixed-width stores become runtime checks; the file line makes every `fn` of the file checked ([Gradual](language/gradual.md)) |
| `trusted` | `trusted fn f(...)` | a checked fn whose own contract is not proved; may use `assume` ([Gradual](language/gradual.md)) |
| `convert` | `convert fn f(e: E1) -> E2 = ..` | the conversion `?` applies from errors of type `E1` to `E2` ([Errors](language/errors.md#converting-errors)) |
| `defer`, `errdefer` | `defer free(a);`, `errdefer free(v);` in a block | run the expression at every exit of the block (`errdefer`: only at the early return of a `?`) ([Errors](language/errors.md#cleanup-with-defer-and-errdefer)) |
| `ghost` | `ghost let s = a;`, `ghost var k = 0;`, `ghost k = k + 1;` | a proof-only name or var and its assignment, erased ([Proofs](language/proofs.md#ghost-lets)) |
| `opaque`, `reveal` | `opaque spec fn f(..) = ..`, `reveal f;` | a spec fn known only where revealed ([Specs](language/specs.md#opaque-spec-fns)) |
| `by` | `assert P by { .. }` | proof steps whose facts are dropped after `P` ([Specs](language/specs.md#assert-by)) |
| `parallel` | `parallel for i in 0..n owns a[i] { .. }` | a loop whose iterations run on every core ([Parallel loops](language/parallel.md)) |
| `owns` | in the header of a `parallel for` | the elements or ranges an iteration may touch ([Parallel loops](language/parallel.md#owns)) |
| `reduce`, `with` | `parallel for i in 0..n reduce s with + { s += a[i]; }` | a var each iteration adds its share to: `+ * min max & \| ^ && \|\|`; the same result with any number of threads ([Reductions](language/parallel.md#reductions)) |
| `parallel` | `extern fn f(x: float) -> float parallel` | the C function may be called in parallel loops ([Calling C](language/ffi.md#c-in-parallel-loops-parallel)) |
| `in`, `rev`, `step` | `for i in lo..hi rev step 2` | loop ranges ([Loops](language/loops.md#for)) |
| `result` | in `ensures` | the function's result, when it has no name |
| `old` | `old(a)` in `ensures` and bodies | an array's contents on entry ([Specs](language/specs.md#calls-and-olda)) |
| `Self` | in a trait | the type an impl is for |
| `type` (in a trait or impl) | `type Item;`, `type Item = int;` | an associated type ([Traits](language/traits.md#associated-types)) |
| `as` (in a type) | `(T as Iter).Item` | an associated type of a named trait ([Traits](language/traits.md#associated-types)) |
| `own`, `once` | `own fn(T) -> V`, `once fn() -> V` | linear function values ([Functions](language/functions.md#linear-closures-own-fn-and-once-fn)) |
| `seq`, `real`, `unit` | `seq(int)`, `real` in proofs; `unit` | contents with a length, exact reals; the empty type ([Specs](language/specs.md#slices-aij-and-seqt), [Floats](language/floats.md#exact-values-real)) |
| `after`, `closed` | `select` arms | a timeout; an endpoint at its end ([Concurrency](language/concurrency.md#select)) |
| `return` | nowhere | not part of Tygin: the result is the last expression (the parser says so) |

Comments are `// ...` and `/* ... */`.

## Literals

| Form | Type |
|---|---|
| `42`, `-7`, `1_000_000` | `int(42)`: the literal's value is its index |
| `0xff`, `0x811c_9dc5`, `0o644`, `0b1010` | hex, octal and binary ints (the formatter keeps the spelling; at most `0x7fff_ffff_ffff_ffff`; above it, up to `0xffff_ffff_ffff_ffff`, a `u64`, or an `i128` where one is expected) |
| `1.5`, `2.0e10`, `1e-3` | `float` ([Floats](language/floats.md)) |
| `1.5f32`, `2f32`, `1e-3f32` | `f32`, read straight into the nearest f32 ([f32](language/floats.md#f32-32-bit-floats)) |
| `true`, `false` | `bool(true)`, `bool(false)` |
| `"text\n"` (escapes `\n \t \r \" \\`) | `str`, an immutable literal |
| `"""{"a": 1}"""`, or `"""` and a line break, lines, and `"""` alone on its line | `str` over several lines, with quotes and the same escapes; the whitespace before the closing quotes is removed from each line and the last line break is not part of the value ([Strings over several lines](language/text-and-files.md#strings-over-several-lines)) |
| `f"{name}: {x:.2} {n:5} {s:<8} {{}}"`, `f"""..."""` | an owned `text` ([Formatting](language/text-and-files.md#formatting-f)) |
| `()` | `unit` |

## Types

| Type | Meaning | Page |
|---|---|---|
| `int`, `int(e)` | 64-bit integer; with an index, one whose value is `e` | [Indexed types](language/indexed-types.md) |
| `nat` | an `int` that is `>= 0` | [Basics](language/basics.md) |
| `u8` `u16` `u32` `i8` `i16` `i32` | an `int` in that range, stored compactly | [Integers](language/overflow.md) |
| `u64` | unsigned 64-bit integer, its own arithmetic (never mixed with `int`) | [u64](language/overflow.md#u64-unsigned-64-bit-integers) |
| `i128` | signed 128-bit integer (never mixed with `int`): exact products of ints | [i128](language/overflow.md#i128-signed-128-bit-integers) |
| `bool`, `bool(e)` | a boolean; with an index, one equal to `e` | [Indexed types](language/indexed-types.md) |
| `float` | IEEE double; contracts may compare floats (NaN, infinities and rounding as IEEE) | [Floats](language/floats.md) |
| `f32` | IEEE single (C `float`), its own type (never mixed with `float`); the same model with binary32 rounding | [f32](language/floats.md#f32-32-bit-floats) |
| `real` | an exact real number, in proofs only (parameters and results of spec fns, lemmas, axioms) | [Floats](language/floats.md#exact-values-real) |
| `str` | string literal, copyable | [Basics](language/basics.md) |
| `unit` | no value (`()`); as a payload, `result[unit, E]` with `Ok(())` | [Basics](language/basics.md) |
| `arr(T, n)`, `arr(T)` | linear array of `n` elements of `T` (int, bool, float, f32, str, a fixed-width int, an enum, also a linear one, a record or `text`); without a length: any length | [Arrays](language/arrays.md) |
| `&T` | a borrow (parameters, function types) | [Arrays](language/arrays.md#borrowing) |
| `text(n)`, `text` | linear owned byte string of length `n` | [Texts](language/text-and-files.md) |
| `file`, `conn`, `listener`, `udp` | linear I/O handles | [Files](language/text-and-files.md#files), [Network](language/network.md) |
| `process` | a child process: linear, used up by `wait_process` | [Processes](language/processes.md) |
| `sender[T]`, `receiver[T]` | linear channel endpoints | [Concurrency](language/concurrency.md) |
| `sender[T](k)`, `receiver[T](k)` | counted endpoints: `k` messages left | [Counted channels](language/concurrency.md#counted-channels) |
| `task[T]` | linear handle of a task started by `spawn f(x)`; joined exactly once | [Join handles](language/concurrency.md#join-handles) |
| `E`, `E(s)`, `E(i, ..)` | an enum; a simple enum is indexed by its variant | [Enums](language/enums.md) |
| `R(i, ..)` | an indexed, linear record | [Records](language/records.md) |
| `G[A, B]` (`option[int]`, `result[text, E]`, `option[arr(int)]`) | an instance of a generic type; a type argument is a plain type, `text` or `arr(T)` | [Generics](language/generics.md) |
| `fn(T, U) -> V`, `fn(x: T) -> (r: V) requires .. ensures ..` | a function value, with an optional contract | [Function values](language/functions.md) |
| `fn(&text) -> bool`, `fn(&I.Item) -> bool` | a borrowed parameter; on a copied type `&` is a copy (`fn(&int) -> bool` is `fn(int) -> bool`), so one generic predicate type takes linear and copied items | [Function types](language/functions.md#function-types) |
| `own fn(T) -> V`, `&own fn(..)`, `once fn() -> V` | a linear function value (a closure owning its captures): called through a borrow any number of times, or used up by its one call | [Linear closures](language/functions.md#linear-closures-own-fn-and-once-fn) |
| `let f: own fn() -> int = \|\| { n = n + 1; n };`, `\|x: int\| { v = vec_push(v, x); 0 }` | an `own fn` may assign a captured scalar `var` (its own copy) and change the linear values it captured (write, or replace a `var`; alive at every return), kept between calls (nothing known about them at a call); its parameters then hold no `own fn`/`once fn`/`dyn` values | [State between calls](language/functions.md#state-between-calls) |
| a `fn` where `own fn`/`once fn` is expected, an `own fn` where `once fn` is | converted (boxed); never the other way | [Converting between kinds](language/functions.md#converting-between-kinds) |
| `option[fn() -> int]`, `vec[own fn(int) -> int]`, `keep[T = fn(int) -> int]`, `option[fn(x: int) -> int requires x > 0]` | function types as type arguments, with indices and contracts too (an instance of its own; calls through its values use the contract); `fn` is `Copy`, `own`/`once` make the instance linear | [Generics](language/functions.md#generics) |
| `(T, U)`, `(a: T, b: U)` | a tuple: a result, a parameter (`&(T, U)` borrows it), a `let` or a `var`, a record field, a payload, an array element (`arr((int, int), n)`, parts without indices), a type argument (`vec[(int, bool)]`, `arr_empty[T = (text, int)](k)`), a channel message or a task result; nests; linear if a part is (named parts in results only); `==`, `<` and print part by part | [Records](language/records.md#tuples) |
| `t.0`, `t.1.0.2`, `len(t.1)`, `a[k].0`, `r.f.1` | a part of a tuple: a copy of a copyable part at run time (a linear one is borrowed in place: `t.1[i]`, `f(t.1)`), its value in contracts and invariants (`old(p.0)` of a `&` tuple) | [Records](language/records.md#tuples) |
| `t.0 = v`, `a[i].1 = v`, `r.f.0 = v` | write a copyable part of a tuple in place (a linear part cannot be overwritten) | [Records](language/records.md#tuples) |
| `arr(arr(int), n)` | an array of rows of any lengths: `g[i][j]` reads and writes in place, `len(g[i])` is tracked, and so are the contents, as in an array of the elements alone (`g[i][j]`, `g[i][j].price`, `old(g)[i][j]` in contracts; spec fn and lemma parameters `g: arr(arr(int))`) | [Arrays](language/arrays.md#contents-of-rows) |
| `arr(arr(text), n)`, `arr(arr(order), n)` | rows of linear values: `g[i][j]` borrows in place, `replace(g[i], j, v)`, `free(g)` frees every element | [Arrays](language/arrays.md#rows-of-linear-values) |
| extern `h` | an opaque linear C handle (`extern type h drop "f"`) | [Calling C](language/ffi.md) |
| extern struct `s` | a C struct by value (`extern struct s { x: f32, n: i32 }`): copyable, built and read anywhere, its int, bool and float fields carry their values (`s.n` in contracts, `s.n = 3` through `&s`); elements of `arr(s, n)` are known field by field, `a[k].x` ([Arrays of extern structs](language/ffi.md#arrays-of-extern-structs)) | [Calling C](language/ffi.md#extern-struct) |
| `Self` | the impl's type, in a trait | [Traits](language/traits.md) |
| `dyn Tr` | a trait object: linear, a value of any type with an impl of the (object-safe) trait `Tr`; `&dyn Tr` borrows | [Traits](language/traits.md#trait-objects) |

A type written without its indices (`r: reply`, `a: arr(int)`) means
"some indices". In proofs only: `arr(int)`/`arr(bool)` as a lemma, axiom
or spec fn parameter is array *contents* ([Specs](language/specs.md));
so is `arr(Color)` for a simple enum (its tags, ints), and `seq(int)`
(`seq(bool)`, `seq(Color)`) is contents with their length, `len(s)`
([Slices](language/specs.md#slices-aij-and-seqt)). Contents are
tracked for int, bool, float, extern struct and simple-enum arrays ([Arrays](language/arrays.md)).

## Operators

From loosest to tightest:

| Operators | Meaning |
|---|---|
| `<==>` | both conditions are true or both are false: `==` on two bools that binds loosest, so its sides need no parentheses (`ensures r == Ok <==> n > 0 && n < 9`); both sides are evaluated ([Specifications](language/specs.md#quantifiers--and-)) |
| `==>` | implication; `a ==> b ==> c` is `a ==> (b ==> c)` |
| `\|\|` | or (the right side is checked knowing the left is false) |
| `&&` | and (the right side is checked knowing the left is true) |
| `==` `!=` `<` `<=` `>` `>=` | comparisons; `==`/`print` work structurally on records and enums ([Equality](language/enums.md#equality-and-printing)); `<` needs `Ord`; texts compare by bytes (`a == b`, `a < b`, borrowed), records with `<` field by field; the checker knows both through the tracked parts (`if a == b` gives `a.x == b.x`; [Records](language/records.md#structural-equality-and-order)) |
| `\|` | bitwise or (ints) |
| `^` | bitwise exclusive or |
| `&` | bitwise and (`x & 0xff` is exactly `x mod 256`; `0 <= x & m <= m` for `m >= 0`; identities such as `(x ^ y) ^ y == x` proved over 64 bits) |
| `<<` `>>` `>>>` | shifts: `x * 2^k`, `x / 2^k` rounded down (logical on `u64`), logical shift of the 64 bits (zeros in from the left; on `u64` the same as `>>`; not on `i128`); `k` proved in `0..63` ([Bitwise operators](language/overflow.md#bitwise-operators)) |
| `+` `-` | add, subtract |
| `*` `/` `%` | multiply, divide and remainder with C truncation; an int divisor is proved `!= 0`; on floats `%` is C's `fmod` (sign of `x`, NaN for an infinite `x` or a zero `y`, nothing to prove; [Floats](language/floats.md#operators)) |
| `+` `-` `*` `/` `%` on extern structs | a call of the function an `operator` line names (`v * 2.0` is `vec3_scale(v, 2.0)`); in code only ([Calling C](language/ffi.md#operators-on-extern-structs)) |
| `e?` | unwrap a `result`/`option`, or return its `Err`/`None` (an `Err` converted by a `convert fn` when the error types differ) ([Errors](language/errors.md)) |
| `-x`, `!b`, `~x` | negate, not, bitwise not (`~x == -x - 1`) |
| `a[i]`, `v.f`, `f(x)` | index (proved in bounds), field (borrows), call |
| `f(a[i..j])` | lends elements `i..j-1` of an array or text in place to a `&` parameter (`0 <= i <= j <= len(a)` proved; two views in a call that writes are proved apart) ([Lending a part](language/arrays.md#lending-a-part-aij)) |

The table goes from loosest to tightest. Comparisons do not chain (`a <
b && b < c`), nor does `<==>`; bitwise operators bind tighter than comparisons and looser
than arithmetic, as in Rust (`x & 1 == 0` is `(x & 1) == 0`).
Operands and call arguments are evaluated left to right (`&&` and `||`
skip their right side when the left decides;
[Basics](language/basics.md#blocks-let-and-if)). Compound assignment `x op= e;` with `+ - * / % & | ^ << >> >>>`
is sugar for `x = x op e;` on a `var`, an array element or a field (`a[i] += 1;`,
`a[i].price *= 2;`, `o.n <<= 1;`): the same proofs and overflow checks apply to
`x op e`. The place is read twice, so `a[f(i)] += 1;` is an error: bind `let k =
f(i);` first ([Loops](language/loops.md#compound-assignment)).
In static expressions (contracts, invariants, asserts) also:
`forall i, j :: P`, `exists k :: P` (ints; or `x: bool`, `float`, `f32`, `real`, an extern struct, a type parameter), `a[i := v]` (an array with one
element replaced), `a[i..j]` (the slice `a[i]`, ..., `a[j - 1]` from
index 0, proved `0 <= i <= j <= len(a)` where written), `old(a)`, `len(a)`, calls to `spec fn`s, and `hash[Self =
T](x)`, the hash of an int, bool or simple-enum `x` as a function
([Traits](language/traits.md#hashing)), and `o.value`, the payload of a
generic enum value (`Some(value: T)` of an `option[int]`) when it is an
int, bool, float or simple enum ([Collections](language/collections.md#the-value-inside-some)).
`real(x)` is the exact number an int or a finite float stands for, with
`+ - *` and comparisons that never round
([Exact values](language/floats.md#exact-values-real)).
`same_value(a, b)` is `a == b`, and for floats also true when both are NaN
([Float arrays](language/floats.md#float-arrays)); on two whole records
or enums it compares every tracked part so. `a == b`, `a != b` and `a <
b` (`<=`, `>`, `>=`) between two whole records or enums named in a
contract (a name, a field path, `old(..)`) are the field-by-field comparison of the run time
([Records](language/records.md#structural-equality-and-order)); a part
the checker does not track is an error there.
A `spec fn`, lemma or axiom parameter `s: seq(int)` takes contents with
their length (`len(s)`, `s[i..j]`): `sorted(a[lo..hi])` passes `hi - lo` along.

## Declarations

| Form | Meaning | Page |
|---|---|---|
| `import "lib/x"` / `import "std/vec"` / `import "lib/x" as x` | see the `pub` declarations of another file, plainly or qualified; not transitive | [Tooling](tooling.md#files-and-imports) |
| `pub fn`, `pub type`, `pub enum`, `pub trait`, `pub const`, `pub spec fn`, `pub extern fn`, ... | a declaration other files may name (without `pub`: private to its file); in `impl T { pub fn f(..) }` per function; variants and trait methods follow their enum or trait | [Tooling](tooling.md#visibility-pub) |
| `type t { pub id: int, balance: int }` | `pub` before a record field: other files that see `t` read and write it; a field without it is used only in `t`'s file and `impl t` blocks | [Records](language/records.md#private-fields) |
| `pub import "lib/x"` | also pass the `pub` names of `lib/x` on to this file's importers | [Tooling](tooling.md#visibility-pub) |
| `import "github.com/u/lib/file"` | a file of a versioned package (through `tygin.pkg` and `tygin.lock`) | [Packages](packages.md) |
| `link "m"` / `link "glue.c"` | link a C library or file | [Calling C](language/ffi.md) |
| `checked` (alone on a line) | every plain `fn` of this file is a `checked fn` (not trusted, extern or convert fns) | [Gradual](language/gradual.md#checked-files) |
| `overflow off` / `overflow warn` / `overflow check` | this file's int64 overflow mode: no checks / failures are warnings / failures are errors (the default, also without the line) | [Overflow](language/overflow.md#overflow-checking) |
| `const MAX = 64`, `const SEED: u64 = 7`, `const HALF = 0.5f32 * SCALE` | a constant: an int, fixed-width int, `u64`, `i128`, `bool`, `float`, `f32` or `str` usable in code, contracts and types (`arr(int, MAX)`); the name starts with a capital letter | [Basics](language/basics.md#constants) |
| `fn f(x: int, a: &arr(int, n)) -> T requires P ensures Q decreases m { body }` | a function; `= expr` for a one-expression body | [Basics](language/basics.md), [Indexed types](language/indexed-types.md) |
| `fn f[T: type](..)`, `fn f[T: Ord + Show](..)` | generic function, with bounds `Eq`, `Ord`, `Copy`, `Show` or a trait | [Generics](language/generics.md) |
| `decreases a, b` | lexicographic measure | [Proofs](language/proofs.md#lexicographic-measures) |
| `checked fn`, `trusted fn` | runtime checks where proofs fail (indices, divisors, `match`, overflow, built-in bounds, plain callee `requires`, conversions, fixed-width stores); unproved own contract | [Gradual](language/gradual.md) |
| `convert fn f(e: E1) -> E2 = ..` | how `?` turns an `Err(e)` of type `E1` into one of type `E2`; one per pair, no `requires` | [Errors](language/errors.md#converting-errors) |
| `test fn t() { .. }`, `test fn t() -> result[unit, E] { .. }` | a test; one that returns a `result` or an `option` can use `?` and fails on `Err` and `None` | [Testing](tooling.md#testing) |
| `bench fn b() { .. }` | a benchmark (same shape as a test) | [Benchmarks](tooling.md#benchmarks) |
| `lemma l(..) requires P ensures Q { .. }` | a proved, erased fact; called like a function | [Proofs](language/proofs.md#lemmas) |
| `axiom a(..) requires P ensures Q` | a trusted fact | [Proofs](language/proofs.md#axioms) |
| `spec fn sorted(a: arr(int), n: int) -> bool = ..` | a proof-only function; without `=`, uninterpreted | [Specs](language/specs.md#spec-fn) |
| `spec fn count[T: type](a: arr(T), n: int, x: T) -> int`, `lemma l[T: type](..)`, `axiom a[T: type](..)` | a specification for every type with static values (int, bool, float, f32, simple enums, extern structs), made and proved per type used | [Specs](language/specs.md#generic-spec-fns-and-lemmas) |
| `opaque spec fn f(..) -> T = ..` | uninterpreted except after `reveal f;` | [Specs](language/specs.md#opaque-spec-fns) |
| `enum E { A, B }` | a simple enum (tag-indexed) | [Enums](language/enums.md) |
| `enum E(i: bool, n: nat) { V(x: int) where P, .. }` | an indexed enum with payloads and `where` facts | [Enums](language/enums.md#indexed-enums) |
| `enum list(n: nat) { Nil where n == 0, Cons(h: int, t: list(m)) where n == m + 1 }` | a recursive (linear, heap) enum | [Recursive enums](language/recursive-types.md) |
| `enum parcel { Nothing, Numbers(a: arr(int)) }` | arrays in payloads (and in record payloads, `option`, ...): contents and a left-out length are known from the constructor to the `match` | [Enums](language/enums.md#arrays-in-payloads) |
| `ensures r == Full && len(r.xs) == k && r.xs[0] == v` | a payload array in a contract: `c.xs`, `c.Full.xs` (needed when several variants have `xs`), `h.b.items`, `o.value`; unconstrained for another variant; proofs only | [Enums](language/enums.md#payload-arrays-in-contracts) |
| `ensures r == At ==> r.at < n` | a scalar payload in a contract: ints, bools, floats, an enum payload's variant, the indices of a record payload (`o.value.n`) and the fields of an extern struct (`o.value.tri`); proofs only | [Enums](language/enums.md#payload-scalars) |
| `enum option[T: type] { .. }`, `type pair[A: type, B: type] { .. }` | generic types | [Generics](language/generics.md#generic-enums-and-records) |
| `type R(i, ..) requires Inv { f: T, .. }` | an indexed linear record with an invariant | [Records](language/records.md) |
| `type code(n) requires up(name, n) { name: text(n) }`, `w.name[0]`, `p.unit.code[k]` | the bytes of a text field in an invariant, a contract or an `assert`, like the elements of an `arr(int)` field; known until the variable gets another record | [Records](language/records.md#the-bytes-of-a-text-field) |
| `impl R { fn .. }` | functions that may build and take apart `R` | [Records](language/records.md#encapsulation-with-impl) |
| `trait Tr { fn m(x: &Self) -> int ensures .. }` | a trait | [Traits](language/traits.md) |
| `trait Tr { fn m(x: &Self) -> int = .. }` | a default method, used by impls that leave `m` out | [Traits](language/traits.md#default-methods) |
| `trait Tr { fn zero() -> Self }` | a static method (no `Self` parameter); called as `zero[Self = int]()`, with `Self` from the expected type (`let z: int = zero();`), or `T.zero()` for a type parameter `T` (or `Self`); not object safe | [Traits](language/traits.md#static-methods) |
| `trait Tr { type Item; type Key: Ord + Copy; .. }` | associated types: each impl binds them (`impl Tr for R { type Item = int; .. }`), with the trait's bounds; object safe only fixed (`dyn Tr[Item = int]`) | [Traits](language/traits.md#associated-types) |
| `T.Item`, `Self.Item`, `(T as Tr).Item` | the associated type of a type parameter (or `Self`) bounded by a trait declaring it: the impl's binding in each instance, a placeholder type in a bounded generic's own check; `as` picks the trait when two bounds declare the name | [Traits](language/traits.md#associated-types) |
| `fn f[I: Iter, I.Item: Ord + Copy](..)` | bounds on an associated type, checked at each call | [Traits](language/traits.md#associated-types) |
| `fn f[I: Iter[Item = int]](..)`, `[T: type, I: Iter[Item = vec[T]]]` | an equality constraint: `I.Item` is that type in the generic's own check, and each call checks the impl's binding; a type parameter named only there is inferred from it | [Traits](language/traits.md#fixing-an-associated-type) |
| `dyn Iter[Item = int]`, `dyn Iter(c)`, `dyn Iter[Item = int](c)` | a trait object fixing its trait's associated types (every one, supertraits' too); packing takes them from the packed type's impl, and written or expected ones must agree | [Traits](language/traits.md#trait-objects-with-associated-types) |
| `trait Sub: Tr + Eq { .. }` | supertraits: every impl's type also has them; `T: Sub` gives them | [Traits](language/traits.md#supertraits) |
| `impl Tr for R { fn m(..) .. }` | an impl, proved to refine the trait's contract | [Traits](language/traits.md) |
| `impl[T: Hash] Hash for option[T] { .. }` | a generic impl, instantiated per covered type; impls may not overlap | [Traits](language/traits.md#generic-impls) |
| `impl[A: Iter, B: Iter[Item = A.Item]] Iter for chained[A, B]` | an equality constraint on a generic impl: `B.Item` is `A.Item` in its own check, and a covered type has the trait only when the bindings agree (never chooses between impls) | [Traits](language/traits.md#fixing-an-associated-type) |
| `derive Json for R;`, `derive Json for R { f as "name", strict }`, `derive[T: Json] Json for R[T];` | an impl of `Json` (`std/json`) written by the compiler and checked like any other; in the file of the type | [JSON](language/json.md#records-and-enums) |
| `dyn Tr(x)` | packs `x` (its type has an impl of `Tr`) into a trait object; `m(d)` calls the packed type's impl; `free(d)` | [Traits](language/traits.md#trait-objects) |
| `extern fn f(x: int) -> int requires P ensures Q = "c_name"` | a C function with a trusted contract | [Calling C](language/ffi.md) |
| `extern fn f(a: &arr(u8, n)) writes a ensures Q` | C may change the contents of `a`: afterwards only `Q` is known of them; `old(a)` is the array before the call | [Calling C](language/ffi.md#c-that-fills-an-array-writes) |
| `extern fn f(x: float) -> float parallel` | trusted to be callable from several threads at once, to depend on its arguments alone and never to wait, so parallel loops may call it | [Calling C](language/ffi.md#c-in-parallel-loops-parallel) |
| `extern type h drop "c_free"` | an opaque linear C handle | [Calling C](language/ffi.md) |
| `extern struct s { f: T, .. }`, `extern struct s[T: type] { .. }` | a C struct passed by value, or [one per `T`](language/ffi.md#generic-extern-structs); fields int, nat, fixed widths, u64, i128, bool, float, f32, str or extern structs, in C's order | [Calling C](language/ffi.md#extern-struct) |
| `operator + = f` | `a + b` on the types of `f`'s parameters is `f(a, b)`: `+ - * / %`, unary `-` (one parameter); in the file of an extern struct that `f` takes; `f` may be generic | [Calling C](language/ffi.md#operators-on-extern-structs) |
| `extern fn f(cb: fn(int) -> bool) ..` | a callback parameter: a C function pointer; the argument is the name of a top-level fn without `requires` | [Calling C](language/ffi.md#callbacks-c-calling-tygin) |

## Statements and expressions

| Form | Meaning | Page |
|---|---|---|
| `let x = e;`, `let x: T = e;` | bind (an annotation can state indices or a fixed width) | [Basics](language/basics.md) |
| `let (a, b) = e;`, `let ((a, b), c) = e;` | take a tuple apart (nested patterns too) | [Records](language/records.md#tuples) |
| `let R { f, g: x } = r;` | take a record apart (inside `impl R`) | [Records](language/records.md) |
| `R { f: e, .. }` | build a record (inside `impl R`) | [Records](language/records.md) |
| `var x = e; x = e2;` | a mutable local: scalars, arrays, lists, records, channel endpoints | [Loops](language/loops.md#var) |
| `a[i] = v;`, `r.f[i] = v;` | write an element, also through fields (`a[i].items[k] = v` inside an element of an array of records); contracts name `a[k].f` for [most records](language/arrays.md#known-fields-of-elements) | [Arrays](language/arrays.md), [Records](language/records.md#writing-through-fields) |
| `x.f = v;` | assign a copyable field in place: `a[i].price = v` (an element: may change the indices only `f` carries; invariant proved), `o.price = v` (a local record: its type takes the new index), `r.id = v` (a `&` record: unindexed fields; the caller sees the write, and learns the value from the `ensures`); an unindexed scalar or enum field holds what was last written (`o.id = 7; assert o.id == 7`); a call may write inside an element (`fill(a[i].items, v)`) | [Records](language/records.md#assigning-fields) |
| `ghost let s = e;` | proof-only snapshot or value | [Proofs](language/proofs.md#ghost-lets) |
| `ghost var k = e; ghost k = e2;` | a proof-only var and its (erased) assignment | [Proofs](language/proofs.md#ghost-vars) |
| `assert P;` | proved, erased | [Proofs](language/proofs.md#assert) |
| `assert P by { lemma(..); .. }` | proved with the block's facts (lemma calls, asserts, ghost lets, reveals), which are dropped after it | [Specs](language/specs.md#assert-by) |
| `reveal f;` | the definition of the opaque spec fn `f` holds from here (in a `by` block: only there) | [Specs](language/specs.md#opaque-spec-fns) |
| `forall i, j {a[i], a[j]} :: P` | a quantifier with a trigger: the terms that instantiate it | [Specs](language/specs.md#triggers) |
| `assume P;` | trusted (in a `trusted fn` only) | [Gradual](language/gradual.md) |
| `if c { .. } else { .. }` | an expression; each branch knows `c` or `!c` | [Basics](language/basics.md) |
| `match e { V(x) => .., W => .., _ => .. }` | exhaustive: a missing arm must be proved unreachable | [Enums](language/enums.md#match) |
| `x == V`, `x != V` | is `x` the variant `V`, whatever its fields hold? Reads the tag only, also of linear enums, fields and `a[i]` | [Enums](language/enums.md#testing-the-variant) |
| `while c invariant I decreases m { .. }` | a loop (several `invariant`s allowed; the bounds of counters are [inferred](language/loops.md#what-you-need-not-write)) | [Loops](language/loops.md#while) |
| `for i in lo..hi invariant I { .. }` | a counted loop; `rev`, `step s` | [Loops](language/loops.md#for) |
| `parallel for i in lo..hi owns a[i], b[l..h] ensures P { .. }` | iterations on every core, each touching only the parts it owns (proved disjoint); `P` holds for every iteration afterwards; `old(a)` is `a` when the loop started | [Parallel loops](language/parallel.md) |
| `parallel for i in lo..hi reduce s with +, m with max ensures P { s += e; m = max(m, e2); }` | a reduction: in the body `s` is the iteration's share (from the identity), updated only as `s = s op e`; combined in fixed blocks and a fixed tree, so the result does not depend on the threads (float rounding may differ from the ordinary loop's); int/u64 `+` proved not to overflow for any grouping; afterwards bounds of the share in `P` bound the sum, `min`/`max`/`&&`/`\|\|` are exact, floats only typed | [Reductions](language/parallel.md#reductions) |
| `for x in a { .. }`, `for i, x in a { .. }` | over an array or text | [Loops](language/loops.md#over-arrays-for-x-in-a) |
| `for x in l { .. }`, `for i, x in l { .. }` | over a list (an enum with an empty variant and an element + rest variant), borrowed; `i < n` and termination from a length index | [Loops](language/loops.md#over-lists-for-x-in-l) |
| `for x in it { .. }`, `for i, x in it { .. }` | over an iterator (a type with an `impl Iter`): `for i in 0..left(it)` calling `next(it)`, items owned by the body, `it` borrowed | [Iterators](language/iterators.md#for-x-in-it) |
| `break;`, `continue;` | statements only | [Loops](language/loops.md#break-and-continue) |
| `defer e;`, `errdefer e;` | `e` (of type `unit`) runs when the block is left: at its end, a `break`/`continue` out of it and a `?`'s early return (`errdefer`: only the last); latest first, no run-time cost | [Errors](language/errors.md#cleanup-with-defer-and-errdefer) |
| `x.f(a, b)` | the method call `f(x, a, b)` (`x` passed as `f`'s first parameter says); a call through the field when some record has a field `f` of function type (`fn`, `own fn` or `once fn`) | [Basics](language/basics.md#method-calls) |
| `get(x)`, `x.get()` with `get` in several `impl` blocks or traits | the method whose receiver fits `x`'s type (`impl T` for a `T`, a trait's method when `x`'s type implements it) | [Basics](language/basics.md#methods-that-share-a-name) |
| `T.get(a)`, `Trait.get(a)`, `m.T.get(a)` | the method `get` of that type or trait, with every argument written (the receiver too) | [Basics](language/basics.md#methods-that-share-a-name) |
| `T.m(a)` | for `T` a type parameter of the enclosing function or impl, or `Self`: the static trait method call `m[Self = T](a)` | [Traits](language/traits.md#static-methods) |
| `f[n = e](..)`, `V[i = e](..)`, `f[T = int](..)`, `None[T = int]` | static and type arguments, when they cannot be inferred | [Indexed types](language/indexed-types.md), [Generics](language/generics.md) |
| `\|x\| x + k`, `\|x: int\| -> int requires x > 0 { .. }`, `\|\| 42` | a closure: a copyable `fn` holds at most four word-sized copies (a tuple of them: one per part); capturing more (arrays, records, function values, ...) makes it an `own fn` (or a `once fn` where expected), linear values moved in | [Function values](language/functions.md#closures) |
| `spawn f(args);` | start a task (`f` returns nothing) | [Concurrency](language/concurrency.md#spawn) |
| `spawn f(args)` | start a task and give its handle, a linear `task[T]` (`T` is `f`'s result type) for `join` | [Concurrency](language/concurrency.md#join-handles) |
| `select { x = recv(rx) => .., send(tx, v) => .., closed(rx) => .., after(ms) => .. }` | wait for the first ready operation | [Concurrency](language/concurrency.md#select) |

## Built-in functions

### Arrays

| Function | Meaning |
|---|---|
| `arr_new(n, v)` | `arr(T, n)` filled with `v` (`n >= 0` proved); `arr_new[T = u8](n, v)` for a fixed width; a payload-free variant of a linear enum fills every slot |
| `arr_empty[T = E](cap)` | an empty `arr(E, 0)` with room for `cap` (`cap >= 0` proved); how arrays of records, texts, arrays and linear function values start ([Growable arrays](language/arrays.md#growable-arrays)) |
| `arr_push(a, x)` | moves `a` and `x` in: `arr(T, n + 1)` with `x` at index `n` (the buffer doubles when full) |
| `arr_pop(a)` | `(x, rest)`: the last element, moved out, and `arr(T, n - 1)` (`n > 0` proved) |
| `len(a)` | the length (of arrays and texts; `len(tx)` of a counted endpoint in proofs) |
| `free(x)` | release an array, text, record, tuple (of values `free` takes), linear enum, extern handle, trait object, linear function value (`own fn`, `once fn`) or collection, with everything it owns; a copyable value (or a `T` in generic code) is dropped too (for a copyable one, nothing happens) |
| `slice(a, i, j)` | an owned copy of elements `i..j-1` (`0 <= i <= j <= n` proved), contents known; to lend the part without a copy, write `f(a[i..j])` |
| `replace(a, i, v)` | swap `v` into slot `i` of an array (of linear values: linear enums, records, texts; or of copyable ones, like `a[i] = v`); returns the old element |
| `try_get(a, i)` / `try_set(a, i, v)` / `try_div(a, b)` | runtime-tested: `maybe[T]` (`Just(v)`/`Nothing`), `bool`, `maybe[int]` ([Gradual](language/gradual.md)) |

### Console and process

| Function | Meaning |
|---|---|
| `print(x)`, `println(x)`, `println()` | print an int, bool, float, str, text, enum, record or tuple (structurally) |
| `read_int()` | an integer from stdin (status 1 if there is none) |
| `read_byte()` | `-1..255`, `-1` at the end |
| `read_line()` | `line`: `Line(t)` or `Eof` |
| `arg_count()`, `arg(i)` | the command line: `>= 1`; an owned text, `0 <= i < arg_count()` proved |
| `get_env(name)` | `env`: `Set(t)` or `Unset` |
| `process_id()` | `>= 1` |
| `sleep_ms(ms)` | wait (`ms >= 0` proved; parks only the task) |
| `now_ms()`, `now_ns()`, `wall_time_s()` | monotonic milliseconds and nanoseconds (`>= 0`), Unix seconds |
| `float_bits(x)`, `float_from_bits(b)`, `f32_bits(x)`, `f32_from_bits(b)` | the bits that store a float (a `u64`) or an f32 (a `u32`), and back ([Floats](language/floats.md#the-bits-of-a-float)) |
| `abort(msg)` | stop the program: prints `tygin: aborted at FILE:L:C: msg`, exit status 4; what follows is unreachable (the checker assumes false, owned values are no leak); fits where a value of any type is expected, as the next two |
| `todo(why)` | code not written yet: prints `tygin: todo at FILE:L:C: why`, exit status 4; `tygin check` counts them, `tygin audit` lists them |
| `exit(code)` | end the program with status `code` (`0 <= code && code <= 255` proved), after writing its output |
| `random_int(lo, hi)`, `random_float()`, `seed_random(s)` | uniform in `[lo, hi)` (`lo < hi` proved), in `[0, 1)`; fix the seed |
| `random_bytes(n)` | `text(n)` from the system's secure generator (`0 <= n` proved): tokens, keys; `seed_random` does not touch it |
| `hash_seed()` | `u64`, drawn once per run of the program and never 0: the key of the hashes in `std/hash` |

Pages: [Basics](language/basics.md#built-ins) ([abort, todo, exit](language/basics.md#ending-the-program-abort-todo-exit)), [Texts and files](language/text-and-files.md#arguments-and-environment), [Floats](language/floats.md#time-and-randomness).

### Texts

| Function | Result |
|---|---|
| `text_of(s)` | `text(k)` from a str (bytes known for a literal) |
| `concat(a, b)` | `text(n + m)`, both borrowed |
| `append_text(a, b)`, `append_byte(a, b)` | `text(n + m)`, `text(n + 1)`; use up `a`, grow in place |
| `byte_at(t, i)`, `t[i]` | `0..255`, `0 <= i < n` proved |
| `slice(t, i, j)` | `text(j - i)` |
| `text_eq(a, b)`, `text_cmp(a, b)` | `bool`; `-1`, `0`, `1` (also `a == b`, `a < b`) |
| `int_to_text(x)`, `u64_to_text(x)`, `float_to_text(x)`, `f32_to_text(x)` | owned digits |
| `parse_int(t)`, `parse_u64(t)`, `parse_float(t)`, `parse_f32(t)` | `maybe_int` (`IsInt(v)`/`NotInt`), `maybe_u64` (`IsU64(v)`/`NotU64`, digits only, up to `2^64 - 1`), `maybe_float` (`IsFloat(v)`/`NotFloat`: a decimal, a C99 hex float `0x1.8p3`, or `inf`/`infinity`/`nan` in any case, with an optional sign; not a number that overflows), `maybe_f32` (`IsF32(v)`/`NotF32`, the same syntax) |

A `str` may stand for any text that is only borrowed: `text_eq(t, "GET")`,
`concat("/", t)`, `f("x")` for a parameter `&text` ([rules](language/text-and-files.md#a-str-where-a-text-is-borrowed)).
A text, or another value made of memory, that a call makes where it is only
borrowed is freed after that: `text_eq(int_to_text(n), "7")`
([rules](language/arrays.md#values-without-a-name)).

Page: [Texts and files](language/text-and-files.md). Searching, splitting and
the like: [`std/text`](language/text-tools.md#texts-stdtext).

### Files and directories

| Function | Result |
|---|---|
| `open_read(path)`, `open_write(path)` | `opened`: `Opened(f)` or `OpenFailed(code)` |
| `open_append(path)`, `open_update(path)`, `open_new(path)` | `opened`: writes at the end; read and write without truncating; read and write a file that must not exist (`OpenFailed(17)` if it does); all create a missing file |
| `read_line_from(f)` | `line` (files and `conn`s) |
| `write_text(f, x)` | `bool`; buffered for files, whole for `conn`s; `x` is a str, text or `f"..."` |
| `write_bytes(f, a)`, `write_bytes(f, a, i, j)` | `bool`; an `arr(u8, n)` or its part `a[i..j]` (`0 <= i <= j <= n` proved), to a file or a `conn`; buffered like `write_text` |
| `read_bytes(f, a, i, j)` | `bytes_read(j - i)`: one read into `a[i..j]` (`0 <= i < j <= n` proved), from a file or a `conn`: `ReadSome(k)`, `ReadEnd` or `ReadFailed(code)` |
| `seek_file(f, pos)` | `bool`; `pos >= 0` proved, from the start of the file; flushes first |
| `file_pos(f)`, `file_size(f)` | `int`, `-1` if there is none (a pipe) |
| `flush(f)` | `bool` |
| `close_file(f)` | `bool`; flushes and uses up `f` |
| `remove_file(path)` | `bool` |
| `list_dir(path)` | `listing`: `Listed(e)` with a sorted linear list `entries(n)` (`Entry(name, rest)`/`NoEntry`), or `ListFailed(code)` |
| `make_dir(path)`, `remove_dir(path)` | `bool` |
| `file_info(path)` | `file_stat`: `Info(size, kind, mtime_s)` (`kind` is `RegularFile`, `Directory` or `OtherFile`) or `InfoFailed(code)` |
| `file_exists(path)` | `bool` |
| `file_perms(path)` | `perms`: `Perms(mode, uid, gid)` (`mode` the permission bits, `0..0o7777`) or `PermsFailed(code)` |
| `chmod(path, mode)` | `bool`; `0 <= mode <= 0o7777` proved |
| `lock_file(f, exclusive)`, `try_lock_file(f, exclusive)` | `bool`; `flock(2)` on the whole file, exclusive or shared; `lock_file` waits (a task sleeps and retries, its worker runs others), `try_lock_file` gives `false` if another holds it |
| `unlock_file(f)` | `bool`; flushes, then releases the lock (`close_file` releases it too) |

Page: [Texts and files](language/text-and-files.md#files).

### Network

| Function | Result |
|---|---|
| `listen_tcp(host, port)` | `listened`: `Listening(l)` / `ListenFailed(code)`; `port` in `0..65535` |
| `accept(l)` | `accepted`: `Accepted(c)` / `AcceptFailed(code)` |
| `connect_tcp(host, port)` | `connected`: `Connected(c)` / `ConnectFailed(code)`; `port` in `1..65535` |
| `connect_tcp_within(host, port, ms)` | the same, or `ConnectFailed(110)` (`ETIMEDOUT`, 60 on macOS) after `ms >= 0` milliseconds |
| `write_text_within(c, x, ms)` | `bool`: `write_text` to a conn with `ms >= 0` milliseconds for all of it; after a `false` the conn takes no more writes |
| `local_port(x)` | the bound port of a listener or conn |
| `read_text(c, max)` | `chunk(max)`: `Data(t)` with `1 <= len(t) <= max`, or `Closed` (a conn, or a `file` read as bytes until `Closed` at its end) |
| `read_text_within(c, max, ms)` | `timed_chunk(max)`: `TimedData(t)` with `1 <= len(t) <= max`, `TimedClosed`, or `TimedOut` after `ms >= 0` milliseconds |
| `wait_readable(h, ms)` | `bool`: `h` (conn, listener, udp) can be read or accepted from within `ms` ms |
| `bind_udp(host, port)` | `bound`: `Bound(u)` / `BindFailed(code)`; `port` in `0..65535` |
| `send_to(u, host, port, x)` | `bool`; one datagram, `port` in `1..65535` |
| `recv_from(u, max)` | `datagram(max)`: `Datagram(t, host, port)` with `0 <= len(t) <= max`, or `RecvFailed(code)` |
| `close_conn(c)`, `close_listener(l)`, `close_udp(u)` | `bool` |
| `connect_tls(host, port)` | `connected(true)`: `Connected(c)` (a TLS conn, certificate verified against the system's trust store and `host`) / `ConnectFailed(code)` / `TlsFailed(reason: text)` |
| `connect_tls_ca(host, port, ca)` | the same, trusting the CA PEM file `ca` instead |
| `listen_tls(host, port, cert, key)` | `listened(true)`: `Listening(l)` (accepted conns speak TLS) / `ListenFailed(code)` / `CertFailed(reason: text)`; links OpenSSL (`-lssl -lcrypto`) |
| `connect_tls_with(host, port, ca, cert, key, alpn, ms)` | `connected(true)`, with options: `ca` (`""`: the system's trust store), a client certificate `cert` and its `key` (`""`, `""`: none), `alpn` a comma-separated protocol list (`""`: none), `ms >= 0` bounds connect and handshake (`ConnectFailed(110)`, `ETIMEDOUT`, 60 on macOS; 0: no limit) |
| `listen_tls_with(host, port, cert, key, client_ca, require, alpn)` | `listened(true)`, with options: `client_ca` (`""`: no client certificates) asks for a client certificate verified against it, `require` (bool) refuses a client without one, `alpn` the server's protocols, preferred first |
| `start_tls(c, host, ca, cert, key, alpn, ms)` | `connected(true)`: TLS on the `conn` `c`, which is used up, for protocols that begin in plain text; the other arguments are those of `connect_tls_with`, and `ms` bounds the handshake |
| `tls_alpn(c)` | `negotiated`: `Protocol(name: text)` (the ALPN protocol chosen) or `NoProtocol`; completes an accepted conn's handshake first |
| `tls_peer_verified(c)` | `bool`: the peer showed a certificate that verified |
| `connect_unix(path)`, `listen_unix(path)` | `connected(false)`, `listened(false)`: a Unix domain stream socket at `path`, the same `conn`/`listener`; `listen_unix` replaces a stale socket file |
| `listen_inherited()` | `listened(false)`: the next listening socket (TCP or Unix) that the program was started with, as systemd passes them (`LISTEN_FDS`, `LISTEN_PID`); `ListenFailed(2)` when there is none, or no more |
| `set_nodelay(c, on)`, `set_keepalive(c, on)` | `bool`: sets `TCP_NODELAY` / `SO_KEEPALIVE` on a conn; `false` if the socket refuses (a Unix conn has no `TCP_NODELAY`). `listen_tcp` always sets `SO_REUSEADDR` |

Page: [Networking](language/network.md).

### Processes and signals

| Function | Result |
|---|---|
| `spawn_process(argv, stdin, stdout, stderr)` | `spawned(...)`: `Spawned(p, i, o, e)` / `SpawnFailed(code)`; `argv` an `&arr(str, n)` or `&arr(text, n)`, `n >= 1` proved; each stream `Inherit`, `Discard` or `Piped` (a piped one is `PipeEnd(f: file)`, the others `NoPipe`) |
| `spawn_process_with(argv, env, dir, stdin, stdout, stderr)` | the same, with an environment (`NAME=value` strs or texts; empty: this program's) and a working directory (`""`: this program's) |
| `wait_process(p)` | `int` in `-128..255`: the exit status, or `-s` after death by signal `s`; uses up `p` (parks the task) |
| `kill_process(p, sig)` | `bool`; `sig` a `signal` |
| `watch_signals(s, ...)` | `receiver[signal]`: one to six of `SigHup`, `SigInt`, `SigQuit`, `SigTerm`, `SigUsr1`, `SigUsr2` arrive as messages instead of taking their default action (not `SigKill`: proved) |

Page: [Processes and signals](language/processes.md).

### Floats

`to_float(i)`, `to_int(x)` (truncating, saturating, NaN is 0), `is_nan(x)`,
`is_finite(x)`, `sqrt`, `floor`, `ceil`, `fabs`, `round`, `pow(x, y)`,
`exp`, `log`, `sin`, `cos`, `tan`, `atan2(y, x)`, `pi()`, `inf()`
(+infinity; `-inf()`), `nan()`. In contracts,
floats compare as IEEE (`requires x >= 0.0 && !is_nan(y)`), and
`to_float`, `to_int`, `is_nan`, `is_finite`, `sqrt`, `floor`, `ceil`,
`fabs`, `round`, `pi`, `inf`, `nan` and `x % y` (C's `fmod`: its NaN
cases, `fabs(x % y) < fabs(y)`, `<= fabs(x)`, the sign of `x`) may be
used (`inf()` and `nan()` are exact; they cannot define a `const`). `pow`, `exp`, `log`, `tan` give no
facts; `sin(x)`, `cos(x)` are in -1..1 (NaN exactly for a non-finite
`x`) and `atan2(y, x)` in -pi..pi rounded to the width (NaN exactly for
a NaN argument). For finite `a`, `b`: `a - b == 0.0` exactly when `a ==
b` ([ranges](language/floats.md#ranges-of-sin-cos-and-atan2)). Float
fields and payloads carry their values: `r.x`, `old(p.x)`, `b.pos.x`,
`s.r` of a payload and `o.value` of an `option[float]` name them in
contracts and record invariants, and so do the elements of float arrays. Pages:
[Floats](language/floats.md#what-the-checker-knows-about-floats),
[float fields](language/floats.md#float-fields-and-payloads).

f32: `to_f32(x)` (a float or an int, rounded to the nearest f32),
`to_float(x)` of an f32 (exact), `to_int(x)`; the operators, `is_nan`,
`is_finite` and the math built-ins (not `pi()`) take f32s and return
f32s; `inf_f32()`, `nan_f32()` are the f32 infinity and NaN; in
contracts too (the same ranges and subtraction fact;
`atan2`'s bound is `to_f32(pi())`). Page: [f32](language/floats.md#f32-32-bit-floats).

### Fixed-width integers

`to_u8(x)` ... `to_i32(x)`: `x`, proved to fit; `wrap_u8(x)` ...
`wrap_i32(x)`: `x` reduced into the range on purpose (`x mod 256` for
`u8`). Both also work in static expressions (specs, invariants,
asserts). A `var` set from a fixed-width value keeps its type (`var m =
px[0];` is a `u8` for `px: &arr(u8, n)`).
Conversions copy a borrowed argument into a new owned value of the same
length and contents: `text_to_bytes(t)` (`text(n)` to `arr(u8, n)`),
`bytes_to_text(a)` (back), `bytes_to_ints(a)` (`arr(u8, n)` to
`arr(int, n)`), `ints_to_bytes(a)` (needs every element in `0..255`,
proved at the call). Page:
[Integers](language/overflow.md#fixed-width-integers).

### u64

`to_u64(x)`: an int as a `u64`, `x >= 0` proved; `wrap_u64(x)`: an
int's two's complement bits, or, around `u64` arithmetic, its
`+ - * <<` unchecked and the result modulo `2^64`; `to_int(u)`: a `u64`
as an int, `u <= 2^63 - 1` proved; `to_float(u)`, `u64_to_text(u)`,
`parse_u64(t)`; `u64(e)` is a u64 whose value is `e`. `+ - * <<` on u64 are checked in
`0 .. 2^64 - 1` by the overflow mode (with `overflow off` they wrap);
`/ % <` are unsigned, `>>` (and `>>>`) logical, unary `-` an error. Literals take
the type from the context (`let h: u64 = 5`); above `2^63 - 1` they are
always `u64`. `arr_new[T = u64](n, v)`, `vec[u64]`, `hashmap[u64, V]`.
Page: [u64](language/overflow.md#u64-unsigned-64-bit-integers).

### i128

`to_i128(x)`: an int or a `u64` as an `i128` (always fits); `to_int(w)`,
`to_u64(w)`: back, proved to fit; `to_float(w)`, `to_f32(w)`; `i128(e)`
is an i128 whose value is `e`. `+ - * / %` and unary `-` are checked in
`-2^127 .. 2^127 - 1` by the overflow mode (with `overflow off` they
wrap); no bit operators. Literals take the type from the context; above
`2^64 - 1` write a product. `arr_new[T = i128](n, v)`, `vec[i128]`,
`hashmap[i128, V]`; C's `__int128`.
Page: [i128](language/overflow.md#i128-signed-128-bit-integers).

### Channels and tasks

| Function | Meaning |
|---|---|
| `channel[T = int](cap)` | `(sender[int], receiver[int])`; `T` also `arr(int)`, `text`, a record, a tuple or a linear enum |
| `channel[T = int, n = k](cap)` | counted: both ends `(k)` |
| `send(tx, v)`, `recv(rx)` | put (moves linear values), take |
| `clone(tx)`, `clone[n = j](tx)` | another sender; split a count |
| `close(e)` | close an endpoint |
| `join(t)` | wait for the task `t: task[T]` (uses it up) and give its result, with what the spawned call's `ensures` says while `t` is the handle `spawn` made |
| `yield_now()` | let the other tasks queued on this worker run first (tasks are still not preempted) |

Page: [Concurrency](language/concurrency.md).

### Tests

`expect(b)`, `expect_eq(a, b)`: runtime checks in `test fn`s (and
anywhere at run time). Page: [Testing](tooling.md#testing).

`black_box(x)`: an int, bool or float (or f32) returned unchanged but opaque to the
checker (a fresh value) and to the C optimizer; keeps benchmarked work from
being deleted or folded. Page: [Benchmarks](tooling.md#benchmarks).

## Built-in enums

Each is added to a program only when it uses it, so the names are free
otherwise.

| Enum | Variants | From |
|---|---|---|
| `option[T]` | `None`, `Some(value: T)` | your code, `?` |
| `result[T, E]` | `Ok(value: T)`, `Err(error: E)` | your code, `?` |
| `maybe[T]` | `Nothing`, `Just(value: T)` | `try_get`, `try_div` |
| `line` | `Eof`, `Line(t: text)` | `read_line`, `read_line_from` |
| `opened` | `OpenFailed(code: int)`, `Opened(f: file)` | `open_read`, `open_write`, `open_append`, `open_update`, `open_new` |
| `maybe_int` | `NotInt`, `IsInt(value: int)` | `parse_int` |
| `maybe_float` | `NotFloat`, `IsFloat(value: float)` | `parse_float` |
| `maybe_u64` | `NotU64`, `IsU64(value: u64)` | `parse_u64` |
| `maybe_f32` | `NotF32`, `IsF32(value: f32)` | `parse_f32` |
| `env` | `Unset`, `Set(value: text)` | `get_env` |
| `listing`, `entries(n)` | `ListFailed(code)`, `Listed(e: entries)`; `NoEntry`, `Entry(name: text, rest: entries(m))` | `list_dir` |
| `listened(tls)` | `ListenFailed(code)`, `CertFailed(reason: text)` (only when `tls`), `Listening(l: listener)` | `listen_tcp`, `listen_unix`, `listen_inherited` (`tls` false), `listen_tls`, `listen_tls_with` |
| `accepted` | `AcceptFailed(code)`, `Accepted(c: conn)` | `accept` |
| `file_stat`, `file_kind` | `InfoFailed(code)`, `Info(size: nat, kind: file_kind, mtime_s: int)`; `RegularFile`, `Directory`, `OtherFile` | `file_info` |
| `perms` | `PermsFailed(code)`, `Perms(mode: nat, uid: nat, gid: nat)` | `file_perms` |
| `connected(tls)` | `ConnectFailed(code)`, `TlsFailed(reason: text)` (only when `tls`), `Connected(c: conn)` | `connect_tcp`, `connect_unix` (`tls` false), `connect_tls`, `connect_tls_ca`, `connect_tls_with`, `start_tls` |
| `negotiated` | `NoProtocol`, `Protocol(name: text)` | `tls_alpn` |
| `chunk(max)` | `Closed`, `Data(t: text(n))` with `1 <= n <= max` | `read_text` |
| `bytes_read(max)` | `ReadFailed(code)`, `ReadEnd`, `ReadSome(count: int(n))` with `1 <= n <= max` | `read_bytes` |
| `timed_chunk(max)` | `TimedOut`, `TimedClosed`, `TimedData(t: text(n))` with `1 <= n <= max` | `read_text_within` |
| `bound` | `BindFailed(code)`, `Bound(u: udp)` | `bind_udp` |
| `datagram(max)` | `RecvFailed(code)`, `Datagram(t: text(n), host: text, port: int)` with `0 <= n <= max` | `recv_from` |
| `stdio` | `Inherit`, `Discard`, `Piped` | `spawn_process`, `spawn_process_with` |
| `signal` | `SigHup`, `SigInt`, `SigQuit`, `SigKill`, `SigTerm`, `SigUsr1`, `SigUsr2` | `kill_process`, `watch_signals` |
| `pipe_end(on)` | `NoPipe` (only when `!on`), `PipeEnd(f: file)` (only when `on`) | `spawned`'s streams |
| `spawned(pi, po, pe)` | `SpawnFailed(code)`, `Spawned(proc: process, stdin: pipe_end(pi), stdout: pipe_end(po), stderr: pipe_end(pe))` | `spawn_process`, `spawn_process_with` |

Built-in bounds: `Eq` (`==`), `Ord` (`<` and the rest: also texts and
records whose fields have it), `Copy` (no linear parts), `Show` (`print`,
`f"{x}"`). Only `Copy` lets a generic copy or drop a `T`: with `T: Ord`
each value is used exactly once (`==`, `<`, `print` only borrow), so
write `T: Ord + Copy`, or take `&T` and `free` what is dropped; see
[Generics](language/generics.md#bounds).

## Standard library

`import "std/NAME"` (or `as` a prefix); the files are built into
`tygin` (`TYGIN_STD` overrides them). Each module's `pub` declarations
are its API; import every module whose names you write (imports are
not transitive: `std/iter` uses `std/vec`, but a file that writes
`vec_push` imports `std/vec`).

| Module | Main contents | Page |
|---|---|---|
| `std/vec` | `vec[T](n, c)` (also of records and texts): `vec_new`, `vec_with`, `vec_empty`, `vec_empty_with`, `vec_replace`, `vec_push`, `vec_pop`, `vec_try_pop`, `vec_get`, `vec_try_get`, `vec_set`, `vec_last`, `vec_len`, `vec_cap`, `vec_find`, `vec_clear`, `vec_map`, `vec_sort_by`; contents stated for int, bool and simple-enum elements | [Collections](language/collections.md#vec-growable-vectors) |
| `std/map` | `map[K: Ord, V](n)` (keys also texts and records, values of any type; lookups borrow the key): `map_new`, `map_empty`, `map_insert`, `map_remove`, `map_put`, `map_take`, `map_take_entry`, `map_index`, `map_get`, `map_get_or`, `map_has`, `map_size`, `map_key`, `map_val`, `map_find`; for int and simple-enum keys, specs over `map_in_keys(m.keys, n, k)` and the invariant `map_sorted_keys(keys, n)`; text and array values keep their lengths (`len(o.value)` after `map_take`/`map_put`) | [Collections](language/collections.md#map-ordered-maps) |
| `std/set` | `set[T: Ord](n)` (also of texts and records): `set_new`, `set_empty`, `set_add`, `set_remove`, `set_has`, `set_size`, `set_at`; for int elements, membership `map_in_keys(s.items.keys, n, x)` | [Collections](language/collections.md#set-ordered-sets) |
| `std/deque` | `deque[T](n, f)` (also of records and texts): `deque_new`, `deque_empty`, `deque_push_back`/`_front`, `deque_pop_front`/`_back`, `deque_get`, `deque_at`, `deque_front`, `deque_back`, `deque_len` | [Collections](language/collections.md#deque-double-ended-queues) |
| `std/hashmap` | `hashmap[K: Hash + Eq, V](n, c)` (keys also texts and records, values of any type; dense entries behind an index table; lookups borrow the key): `hashmap_new`, `hashmap_empty`, `hashmap_insert`, `hashmap_remove`, `hashmap_put`, `hashmap_take`, `hashmap_take_entry`, `hashmap_index`, `hashmap_find` (entry or `-1`), `hashmap_get`, `hashmap_get_or`, `hashmap_has`, `hashmap_size`, `hashmap_key`, `hashmap_val`; for int, bool and simple-enum keys `hashmap_dom(m.keys, n)` (the key set), `hashmap_at(..)` (int, bool, float, extern struct and simple-enum values, also inside `hashmap_get`'s `Some`) and exact sizes; text and array values keep their lengths (`len(o.value)` after `hashmap_take`/`hashmap_put`, `len(m.vals[i])`) | [Collections](language/collections.md#hashmap-hash-maps) |
| `std/slotmap` | `slotmap[T](n, c)`: `n` dense values of any type in `c` slots, named by `slotmap_handle[T] { slot, gen }` (copyable; stale once its value is removed): `slotmap_empty`, `slotmap_new`, `slotmap_insert`, `slotmap_has`, `slotmap_index`, `slotmap_at`, `slotmap_get`, `slotmap_set`, `slotmap_replace`, `slotmap_take`, `slotmap_remove`, `slotmap_take_at`, `slotmap_handle_at`, `slotmap_len`, `slotmap_clear`, `slotmap_none`, `slotmap_same`; spec fns `slotmap_in`, `slotmap_stale` over `m.gens` | [Collections](language/collections.md#slotmap-objects-named-by-handles) |
| `std/iter` | `trait Iter` (`type Item;`, `left(&Self) -> nat`, `next(&Self) -> option[Self.Item]`); sources `iter_range`, `iter_arr`, `iter_slice`, `iter_vec`, `iter_drain`, `iter_map_keys`, `iter_map_vals`, `iter_set` (and `arr_iter_done`, `vec_iter_done`, `map_keys_iter_done`, `map_vals_iter_done`, `set_iter_done`); adapters `iter_map`, `iter_filter` (`p: fn(&I.Item) -> bool`), `iter_filter_map`, `iter_take`, `iter_enumerate` (items `(int, I.Item)`), `iter_zip` (items `(A.Item, B.Item)`, stops at the shorter), `iter_chain` (`B: Iter[Item = A.Item]`); consumers `iter_count`, `iter_sum` (`option[int]`: `None` on overflow), `iter_fold`, `iter_collect`, `iter_any`, `iter_all` | [Iterators](language/iterators.md) |
| `std/default` | `trait Default` (`fn default() -> Self`, a static method), impls for `int`, `bool`, `float`, `str`, `text`, `unit`, `option[T]` and `vec[T]`, `arr_default[T: Default + Copy](n)` | [Traits](language/traits.md#static-methods) |
| `std/hash` | `trait Hash` (every impl is checked to hash equal keys alike: deterministic, no floats), impls for `int`, `u64`, `i128`, `bool`, `text` and `option[T]`, `hash_slot(h, c)` | [Traits](language/traits.md#hashing) |
| `std/order` | `max`, `min`, `clamp` (`Ord`, texts too), `index_of(a, &x)` (`Eq`), `is_sorted` (`Ord`), `max_of`, `min_of`, `sort` (`Ord + Copy`; heapsort, O(n log n), not stable; ensures `perm_of(a, old(a), n)` and `no_nan(old(a), n) ==> no_nan(a, n) && in_order(a, n)`: in order for ints and enums, for floats without a NaN); spec fns `in_order(a, n)`, `no_nan(a, n)` | [Generics](language/generics.md#bounds) |
| `std/perm` | `perm_of(a, b, n)` (the same elements in any order, for int, bool, float, f32, simple-enum and extern struct arrays), `perm_swap(a, i, j)`, lemmas `perm_swapped`, `perm_from` (each element of `a` is one of `b`), `perm_same`, and `perm_count(a, n, x)` | [Specs](language/specs.md#any-element-type-stdperm) |
| `std/mset` | `mset`, `perm`, `swap` and multiset lemmas; `trues`, `bperm`, `swap_bool` for bool arrays; seq forms `perm_seq`, `bperm_seq`, `mset_swap_seq` (no length: `perm_seq(a[lo..hi], old(a)[lo..hi])`) | [Specs](language/specs.md#multisets-and-permutations) |
| `std/tz` | `zone(k)` (linear), `tz_load(name)`, `tz_load_file(path)`, `tz_parse(&t)` (TZif v1-v4 with the POSIX footer, validated on load), `tz_offset(&z, t)` (seconds, +-18h), `tz_abbrev(&z, t)` (owned text: `CET`, `CEST`, `+0530`), `date_in_zone(&z, t)`, `instant_in_zone(&z, &date)` (`tz_local`: `Unique(t)`, `Ambiguous(first, second)`, `Skipped(before, after)`), `tz_count`, `tz_error`, specs `tz_time_ok`, `tz_local_ok`, `off_ok` | [Time zones](language/time.md#time-zones-and-daylight-saving) |
| `std/time` | `date(y, mo, d, h, mi, s)` (proved valid), `date_new`, `date_check`, `date_from_unix` (years 1..9999), `date_from_unix_at`, `date_unix_at`, `date_format_at`, `time_parse_unix` (fixed UTC offsets), `date_unix`, `date_weekday`, `date_add_days`, `date_add_seconds`, `date_format`, `date_parse`, `time_error`, `civil_from_days`, `days_from_civil`, specs `leap`, `dim`, `dty`, `unix_of` | [Dates and times](language/time.md) |
| `std/text` | `text_find(t, p)`, `text_find_from(t, p, from)` (`-1` or a position with `0 <= r <= n - m`), `text_contains`, `text_starts_with`, `text_ends_with`, `text_trim`, `text_split(t, sep)`, `text_words`, `text_lines` (all three `vec[text]`), `text_join(v, sep)`, `text_replace(t, p, by)`, `text_lower_ascii`, `text_upper_ascii`, `text_repeat(t, times)`, `text_copy(t)`, `text_is_space(b)`; specs `text_at(t, p, i)` (opaque), `text_space`, `text_lower`, `text_upper` | [Text tools](language/text-tools.md#texts-stdtext) |
| `std/path` | `path_join(a, b)`, `path_clean(p)`, `path_dir(p)`, `path_base(p)`, `path_ext(p)`, with the results of Go's `path` | [Text tools](language/text-tools.md#paths-stdpath) |
| `std/args` | `args_new(synopsis, about)`, `args_flag`, `args_option`, `args_parse(a)`, `args_parse_from(a, argv)` -> `result[args, args_error]`; `args_has(a, name)`, `args_value(a, name)` (`option[text]`), `args_value_or(a, name, fallback)`, `args_value_env(a, name, env, fallback)`, the positionals `a.rest`, `args_usage(a)`, `args_error_text(e)`; `args_error { problem, arg, usage }` with `args_problem` (`UnknownOption`, `MissingValue`, `UnexpectedValue`) | [Text tools](language/text-tools.md#arguments-stdargs) |
| `std/errors` | `err_text(r, what)`: the error of a `result[T, E]` as the text `what: error`; `err_context(r, what)`, `err_context_text(r, what)`: the same before an error that is a text, with a `str` or a `text` | [Error handling](language/errors.md#saying-where-an-error-happened) |
| `std/hex` | `hex_encode(t)` (`text(2 * n)`), `hex_decode(t)` -> `result[text, hex_error]` (`HexOddLength`, `HexBadDigit(at)`), `hex_digit(x)`, `hex_digit_value(b)`, `hex_error_text(e)`; spec `hex_value` | [Service libraries](language/service-libraries.md#hexadecimal-stdhex) |
| `std/base64` | `base64_encode(t)`, `base64_decode(t)` (`+/`, padded), `base64_url_encode(t)`, `base64_url_decode(t)` (`-_`, not padded), `base64_encode_with(t, url, pad)`, `base64_decode_with(t, url, pad)`; `base64_error` (`Base64BadLength`, `Base64BadByte(at)`, `Base64BadEnd(at)`), `base64_error_text(e)`; specs `base64_size(n, pad)` (the exact length), `base64_value`, `base64_of`, `base64_strict`, `base64_no_encoding`; lemma `base64_unique` | [Service libraries](language/service-libraries.md#base64-stdbase64) |
| `std/sha256` | `sha256(t)`, `sha256_hmac(key, t)` (`text(32)` of raw bytes), `sha256_equal(a, b)` (constant time); in pieces `sha256_new`, `sha256_update(s, t)`, `sha256_update_part(s, t, i, j)`, `sha256_final(s)` and `sha256_hmac_new(key)`, `sha256_hmac_update`, `sha256_hmac_final`; `sha256_pbkdf2(password, salt, rounds)`; `sha256_state`, `sha256_hmac_state`, `SHA256_SIZE` | [Service libraries](language/service-libraries.md#sha-256-and-hmac-stdsha256) |
| `std/scram` | the client of SCRAM-SHA-256: `scram_new(user)` -> `scram_client`, `scram_first(s)`, `scram_answer(s, password, server_first)`, `scram_verify(s, server_final)`; `scram_with_nonce(user, nonce)` for tests; `scram_error` (`ScramBadMessage`, `ScramBadNonce`, `ScramRounds(asked)`, `ScramRefused(why)`, `ScramWrongServer`), `scram_error_text(e)`; `SCRAM_MIN_ROUNDS`, `SCRAM_MAX_ROUNDS` | [Service libraries](language/service-libraries.md#passwords-over-a-network-stdscram) |
| `std/url` | `url_parse(t)`, `url_parse_ref(t)` -> `result[url, url_error]`; `url { scheme, authority, user, host, port, path, query, fragment }`; `url_text(u)`, `url_resolve(base, u)`, `url_host_name(u)`, `url_encode(t)`, `url_decode(t)`, `url_query_parse(t)` (`vec[url_param]`, `url_param { name, value }`), `url_query_text(v)`, `url_query_value(v, name)`, `url_param_new(name, value)`; `url_error` (`UrlNoScheme`, `UrlBadByte(part, at)`, `UrlBadEscape(at)`), `url_part` (`UrlScheme`, ..., `UrlFragment`), `url_error_text(e)`; specs `url_unreserved`, `url_encoded` | [Service libraries](language/service-libraries.md#urls-stdurl) |
| `std/csv` | `csv_file(f)`, `csv_text(t)` (a `csv_reader` with `r.width` and `r.sep`), `csv_next(r)` -> `csv_step` (`CsvEnd`, `CsvRow(row)`, `CsvFailed(error)`), `csv_row_text(row)`, `csv_row_text_with(row, sep)`; `csv_error` (`CsvStrayQuote(line)`, `CsvAfterQuote(line)`, `CsvOpenQuote(line)`, `CsvStrayReturn(line)`, `CsvWidth(line, got, want)`, `CsvNotRead(code)`), `csv_error_text(e)`; spec `csv_separator` | [Service libraries](language/service-libraries.md#csv-stdcsv) |
| `std/log` | `log_new(level)`, `log_named(l, name)`, `log_off()` (a copyable `log_handle`), `log_enabled(l, level)`, `log_level_of(t)`; a line: `log_debug(l, msg)`, `log_info`, `log_warn`, `log_error`, `log_start(l, level, msg)`, then `log_text(line, key, t)`, `log_str`, `log_int`, `log_float`, `log_bool`, then `log_end(line)`; `log_start_at`, `log_end_text` for tests; `log_value_onto(s, v)`; `log_level` (`LogDebug`, `LogInfo`, `LogWarn`, `LogError`); spec `log_printable` | [Service libraries](language/service-libraries.md#logs-stdlog) |
| `std/metrics` | `metrics_new()`, `metrics_with(limit)`; `counter_new(m, name, help)`, `gauge_new`, `histogram_new(m, name, help, bounds)` (`METRICS_SECONDS`); `counter_inc(m, c)`, `counter_add`, `gauge_set`, `gauge_add`, `histogram_observe`, and `counter_add_with(m, c, by, labels)`, `gauge_set_with`, `gauge_add_with`, `histogram_observe_with`; `label(name, value)`, `label_and`, `no_labels()`; `metrics_text(m)`, `METRICS_TYPE`; from other tasks `event_count`, `event_set`, `event_add`, `event_observe` (a `metric_event`), `metric_apply(m, e)`, `metrics_collect(m, events)`; specs `metric_name`, `label_name` | [Service libraries](language/service-libraries.md#metrics-stdmetrics) |
| `std/http` | `http_request { method, target, path, query, host, headers, body, .. }`, `http_response { status, headers, body, .. }`, `http_header { name, value }`, `http_error`; `http_text(status, t)`, `http_encode(status, x)`, `http_json(status, v)`, `http_bytes(status, type, t)`, `http_empty(status)`, `http_redirect(status, location)`, `http_stream(status, type, next)`; `http_request_new(method, target)`, `http_with_json(r, v)`, `http_with_body(r, type, t)`; on both `http_with_header(m, name, t)`, `http_add_header`, `http_get_header(m, name)`; `http_route(r, "GET /orders/{id}")`, `http_path_value(r, name)`, `http_path_int`, `http_query_value`, `http_query_int(r, name, other)`, `http_decode[T = order](r)`, `http_read_json(r)`, `http_require(o, what)`; `http_fail(status, message)`, `http_no_route(r)`, `http_error_response(e)`; `http_status_text(status)`, `http_date(unix_s)` | [HTTP](language/http.md) |
| `std/http_server` | `http_run(l, o, handler)`, `http_serve(l, o, stop, handler)` for a `fn`, `http_run_state`, `http_serve_state` for an `own fn` with state; `http_run_metrics(l, o, m, handler)`, `http_serve_metrics`, `http_run_state_metrics`, `http_serve_state_metrics` with `GET /metrics`; `http_options_new()` (`conns`, `limits`, `idle_ms`, `read_ms`, `write_ms`, `log`) | [HTTP](language/http.md#the-server) |
| `std/http_client` | `http_get(url)`, `http_send(r, o)`, `http_send_stream(r, next, o)` -> `result[http_response, http_failure]`; `http_session_new(o)`, `http_session_send(s, r)` keep the connection; `http_client_new()` (`connect_ms`, `total_ms`, `redirects`, `limits`, `ca`), `http_failure_text(e)` | [HTTP](language/http.md#the-client) |
| `std/http_wire` | reading and writing the bytes of HTTP/1.1: `http_parse_request(t)`, `http_parse_response(t, head)`, `http_request_text(r, chunked)`, `http_response_text(r, head, old, date)`, `http_wire_conn(c)`, `http_wire_text(t, step)`, `http_read_request`, `http_read_response`, `http_write_response`; `http_limits_new()`, `http_fault`, `http_fault_status(f)` | [HTTP](language/http.md#without-a-network) |
| `std/sqlite` | `sql_open(path, options)`, `sql_memory()` -> `result[sql_db, sql_error]`; `sql_defaults()` (`sql_options { read_only, create, busy_ms, foreign_keys, wal }`); `sql_exec(db, sql)`, `sql_prepare(db, sql)`, `sql_query(db, sql, cols)` -> `sql_stmt(d, cols)`, with a `text` for the SQL `sql_exec_dynamic`, `sql_prepare_dynamic`; `sql_bind_int(st, i, v)`, `_float`, `_bool`, `_text`, `_blob`, `_null`, `sql_param(st, ":name")`; `sql_step(st, db)`, `sql_run(st, db)`, `sql_reset(st)`; `sql_int(st, i)`, `sql_float`, `sql_bool`, `sql_text`, `sql_blob`, `sql_int_opt`, `sql_float_opt`, `sql_text_opt`, `sql_blob_opt`, `sql_column_kind` (`SqlNull`, `SqlInt`, `SqlFloat`, `SqlText`, `SqlBlob`), `sql_is_null`, `sql_columns(st)`; `sql_last_id(db)`, `sql_changes(db)`; `sql_begin(db)`, `sql_begin_read(db)` -> `sql_tx(d)`, `sql_commit(tx, db)`; `sql_error { code, message }`, `sql_error_text(e)`, `sql_err_text(r, what)`, `sql_is_duplicate(e)`, `sql_is_constraint`, `sql_is_busy`, the codes `SQL_UNIQUE`, ...; links SQLite (`-lsqlite3`) | [SQLite](language/sqlite.md) |
| `std/postgres` | `pg_open_url(url)`, `pg_open(options)` -> `result[pg_db, pg_error]`, `pg_is_broken(db)`; `pg_options_new(host, user, password, database)`, `pg_options_url(url)` (`pg_options { host, port, user, database, tls, connect_ms, query_ms, max_result, prepared }`), `pg_set_ca(o, path)`, `pg_set_cert(o, cert, key)`, `pg_set_app(o, name)`; `pg_exec(db, sql)`, `pg_prepare(db, sql)`, `pg_query(db, sql, cols)` -> `pg_stmt(d, cols)`, with a `text` for the SQL `pg_exec_dynamic`, `pg_prepare_dynamic`; `pg_bind_int(st, i, v)`, `_float`, `_bool`, `_text`, `_blob`, `_null`; `pg_step(st, db)`, `pg_run(st, db)`, `pg_reset(st)`; `pg_int(st, i)`, `pg_float`, `pg_bool`, `pg_text`, `pg_blob`, each also with `_opt`, `pg_is_null`, `pg_column_type(st, i)`, `pg_columns(st)`; `pg_begin(db)`, `pg_begin_read(db)`, `pg_begin_serializable(db)` -> `pg_tx(d)`, `pg_commit(tx, db)`, `pg_rollback(tx, db)`; `pg_error { code, message, detail, constraint }`, `pg_error_text(e)`, `pg_err_text(r, what)`, `pg_is_duplicate(e)`, `pg_is_constraint`, `pg_is_serialization`, `pg_is_busy`, `pg_is_timeout`, `pg_is_lost`, the codes `PG_TIMEOUT`, ...; links OpenSSL | [PostgreSQL](language/postgres.md) |
| `std/utf8` | `utf8_decode` (`utf8_decoded`: `Char(cp)` / `Invalid`), `utf8_char`, `utf8_width_at`, `utf8_next`, `utf8_check`, `utf8_count`, `utf8_append`, `utf8_encode`, `utf8_is_scalar`; specs `utf8_scalar`, `utf8_size`, `utf8_width`, `utf8_cp`, `utf8_valid`, `utf8_length`; lemma `utf8_keep_valid` | [UTF-8](language/utf8.md) |
| `std/bytes` | `put_T(b, at, x)`, `get_T(b, at)` (`arr(u8)`), `text_T(t, at)`, `next_T(t, p)` -> `(x, q)` (untrusted input; `q` is `-1` past the end) for `T` = `u16`, `u32`, `u64`, `i16`, `i32`, `i64` with `le`/`be`, and `f32le`, `f64le`; `next_u8`, `next_skip(t, p, k)`; specs `le16`, `le32`, `le64`, `be16`, `be32`, `be64`, `signed64`, `in_int64`, `skip_to` | [Texts and files](language/text-and-files.md#numbers-as-bytes-stdbytes) |
| `std/files` | `read_file(path, max)`, `read_file_bytes(path, max)`, `read_rest(f, max)` -> `result[.., file_error]` (`FileNotOpened(code)`, `FileTooBig`, `FileNotRead(code)`), `read_full(f, b, i, j)` -> `(k, code)` | [Texts and files](language/text-and-files.md#whole-files-stdfiles) |
| `std/json` | `json`, `json_parse`, `json_to_text`, `json_to_pretty`, `json_get`, `json_get_int`, ..., `json_object()`, `json_with(v, key, x)`, `json_free`; for records and enums the trait `Json` (`to_json`, `from_json`), `json_encode(x)`, `json_decode[T = order](t)`, `decode_error { path, why }`, `decode_error_text(e)`, and for impls by hand `json_field[T = int](fs, "id")`, `json_item`, `json_count`, `json_arr`, `json_rule`, `json_wrong`, `json_outside`, ... | [JSON](language/json.md) |
| `std/math`, `std/mathf` | `acos`, `asin`, `atan`, `hypot`, `cbrt`, `fmod`, `trunc`, `math_clamp` on floats, with ranges and NaN cases stated; `acosf`, ..., `math_clampf` on f32s | [Floats](language/floats.md#stdmath-acos-asin-atan-hypot-cbrt-fmod-trunc) |
| `std/vec2`, `std/vec2f` | `vec2 { x, y }`, the same in 2D: `vec2_new`, ..., `vec2_near` as in `std/vec3`, with `vec2_cross` a number (twice the signed area), and `vec2_perp`, `vec2_rotate(v, angle)`, `vec2_angle(v)` | [Geometry](language/geometry.md#2d-vectors-and-projections) |
| `std/vec3` | `vec3 { x, y, z }` (an extern struct of floats: copied, no `free`; [operators](language/geometry.md#operators) `a + b`, `a - b`, `-v`, `v * k`, `k * v`): `vec3_new`, `vec3_zero`, `vec3_add`, `vec3_sub`, `vec3_scale`, `vec3_scale_left`, `vec3_neg`, `vec3_dot`, `vec3_cross`, `vec3_length2`, `vec3_length`, `vec3_distance`, `vec3_normalize` (requires a positive finite squared length), `vec3_try_normalize`, `vec3_lerp`, `vec3_min`, `vec3_max`, `vec3_clamp`, `vec3_near`; each component stated | [Geometry](language/geometry.md) |
| `std/mat4` | `mat4 { c0, c1, c2, c3 }` of `vec4 { x, y, z, w }` columns (column-major, OpenGL conventions; `a * b`, `m * v` for a `vec4`): `mat4_identity`, `mat4_mul`, `mat4_mul_vec4`, `mat4_mul_point`, `mat4_mul_dir`, `mat4_project`, `mat4_transpose`, `mat4_translation`, `mat4_scale`, `mat4_rotation_x`/`_y`/`_z`, `mat4_perspective`, `mat4_ortho`, `mat4_perspective_zo` and `mat4_ortho_zo` (depth 0..1), `mat4_look_at`, `mat4_determinant`, `mat4_adjugate`, `mat4_inverse`, `mat4_near`, `vec4_new`, `vec4_near` | [Geometry](language/geometry.md) |
| `std/mat3`, `std/mat3f` | `mat3 { c0, c1, c2 }` of `vec3` columns (column-major, 9 numbers without padding; `a * b`, `m * v` for a `vec3`; `mat3f` with `f32`): `mat3_from_columns`, `mat3_identity`, `mat3_mul`, `mat3_mul_vec3`, `mat3_transpose`, `mat3_scale`, `mat3_outer`, `mat3_determinant`, `mat3_inverse` (option), `mat3_from_mat4`, `mat3_to_mat4`, `mat3_normal_matrix` (of a `mat4`, option), `mat3_from_quat`, `mat3_to_quat` (option), `mat3_near`; 2D transforms: `mat3_translation_2d`, `mat3_rotation_2d`, `mat3_scale_2d`, `mat3_mul_point_2d`, `mat3_mul_dir_2d` | [Geometry](language/geometry.md#3x3-matrices) |
| `std/vec3f`, `std/mat4f` | the same with `f32` entries: `vec3f`, `vec4f`, `mat4f`, `vec3f_...`, `mat4f_...` (generated from `std/vec3`, `std/mat4`) | [Geometry](language/geometry.md) |
| `std/quat`, `std/quatf` | rotations as unit quaternions `quat { x, y, z, w }` (scalar part last; copied, no `free`; `a * b`, `-q`; `quatf` with `f32`): `quat_new`, `quat_identity`, `quat_from_axis_angle` (option), `quat_mul`, `quat_conjugate`, `quat_neg`, `quat_dot`, `quat_length2`, `quat_length`, `quat_try_normalize`, `quat_try_inverse`, `quat_rotate`, `quat_nlerp`, `quat_slerp`, `quat_to_mat4`, `quat_from_mat4` (option), `quat_from_to` (option), `quat_near`, `quat_same_rotation` | [Geometry](language/geometry.md#rotations-quaternions) |
| `std/geom` (f32: `std/geomf`) | `ray3 { origin, dir }`, `plane3 { normal, d }`, `aabb3 { lo, hi }`, `sphere3 { center, radius }` (extern structs): `ray3_at`, `ray3_hit_plane`, `ray3_hit_aabb`, `ray3_hit_sphere` (`option[float]`, finite and `>= 0.0`), `ray3_hit_triangle` (`option[ray3_tri_hit]`), `plane3_from_point_normal`, `plane3_from_points`, `plane3_distance`, `aabb3_new`, `aabb3_from_points`, `aabb3_contains`, `aabb3_overlaps`, `aabb3_union`, `aabb3_expand`, `aabb3_center`, `aabb3_size`, `aabb3_closest`, `segment3_closest` | [Geometry](language/geometry.md#shapes-and-intersection-tests) |
| `std/bvh` (f32: `std/bvhf`) | `bvh(n)`, a tree over n `aabb3` boxes (free it): `bvh_new(boxes)`, `bvh_refit(tree, boxes)`; queries with a copyable `bvh_cursor { item, t, left, .. }`: `bvh_start(tree)`, then `bvh_ray_next(tree, c, ray, limit)`, `bvh_box_next(tree, c, box)`, `bvh_point_next(tree, c, p)` while `c.left > 0` (proved: `-1 <= c.item < n`, `left` falls) | [Geometry](language/geometry.md#finding-things-a-box-tree-and-a-grid) |
| `std/grid3` (f32: `std/grid3f`) | `grid3(n, nx, ny, nz)`, a uniform grid over n `vec3` points (free it), built in O(n): `grid3_new(points, bounds, cell)`; points within a radius: `grid3_near(grid, p, radius)`, then `grid3_next(grid, c)` while `c.left > 0` (`c.item < n`, `c.d2` the squared distance) | [Geometry](language/geometry.md#finding-things-a-box-tree-and-a-grid) |
| `std/predicates_float` | the exact signs on `float` coordinates (0, or of a size from 1e-45 to 1e45): `orient2d_sign`, `orient3d_sign`, `incircle_sign`, `insphere_sign`, `segments_cross_float`, `point_in_triangle_float`; `float_coord_ok(x)` tests a coordinate | [Geometry](language/geometry.md#exact-predicates-on-floats) |
| `std/predicates` | exact signs on `int` coordinates, as `i128` values: `orient2d`, `orient3d`, `incircle`, `insphere`, and the tests `segments_cross`, `point_in_triangle`; coordinates within `ORIENT2D_MAX` (2^61), `ORIENT3D_MAX` (2^40), `INCIRCLE_MAX` (2^29), `INSPHERE_MAX` (2^23), tested with `coord_ok(x, m)` and stated with `coord_in(x, m)`; the formulas `orient2d_det`, `orient3d_det` (opaque), `incircle_det`, `insphere_det` for contracts | [Geometry](language/geometry.md#exact-predicates) |

## The `tygin` command

| Command | Does |
|---|---|
| `tygin init [-name NAME] [DIR]` | start a project: `tygin.pkg`, `main.tgn` with a test, `.gitignore` and the skill for coding agents; keeps files that exist ([Tooling](tooling.md#starting-a-project)) |
| `tygin init -service [DIR]` | the same with a REST service over SQLite and its tests in place of the small `main.tgn` ([A service](service.md)); an error if a file of one of its names exists and differs |
| `tygin init -skill [DIR]` | write or update only the skill, `.claude/skills/tygin/` |
| `tygin check [-json] [FILE...]` | verify the files, or without one the package (a file without `fn main` is checked as a library); exit 1 if any fails; `-json` prints one object per diagnostic and a summary ([Tooling](tooling.md#checking)); `-v` prints the solver's version and the [invariants it inferred](language/loops.md#what-you-need-not-write) for each loop |
| `tygin check -stability N FILE.tgn` | prove every obligation under N solver seeds (shuffled facts, no disk cache) and list the brittle (answer varies; exit 1) and slow ones; the errors of a plain check are shown too (exit 1) ([Tooling](tooling.md#proof-stability)) |
| `tygin audit [-deny KINDS] [-json] [-baseline FILE] FILE...` | verify, then list by source line what the files rely on beyond proofs: `runtime`, `abort`, `trusted`, `axiom`, `extern`, `overflow`, `partial`, `dropped`, `todo`; `-deny` exits 1 on those kinds, `-baseline` on entries that an earlier `-json` output does not have ([Tooling](tooling.md#audit)) |
| `tygin trace PROGRAM [LOG]` | name the functions and lines of the `tygin: trace` lines that a program prints when it stops on an error ([Traces](tooling.md#traces)); LOG is standard input if left out |
| `tygin mutate [-run PATTERN] [-proofs] [-deny] [-json] [FILE...]` | change the functions of the files (or the package) in small ways and list the changes that no contract and no `test fn` notices, the results that a contract allows although none of its cases is about them, and the `pub` functions without an `ensures`; `-proofs` leaves tests out, `-deny` exits 1 if there are any ([Tooling](tooling.md#what-contracts-leave-open)) |
| `tygin version`, `-v`, `--version` | tygin's version (built from a checkout: that of the commit's tag, or one with the commit in it), the solver's version and the version tested |
| `tygin run FILE.tgn [-- ARGS]` | verify, build with `cc -O2`, run |
| `tygin build FILE.tgn [-o OUT] [-target T]` | verify and build a binary; `-target linux/amd64`, `linux/arm64`, `darwin/arm64` or `windows/amd64` builds for [another platform](tooling.md#building-for-another-platform) |
| `tygin emit-c FILE.tgn` | print the generated C |
| `tygin emit-derive FILE.tgn` | print the impls that the file's `derive` lines stand for, as Tygin source ([JSON](language/json.md#records-and-enums)) |
| `tygin test [-json] [FILE...] [-run RE] [-v] [-timeout D]` | run the `test fn`s of the files, or of the package, each in its own process |
| `tygin bench FILE.tgn [-run RE] [-time D] [-v]` | time the `bench fn`s (ns/op), each in its own process; `make bench-check` times `tygin check` over the repository |
| `tygin doc [MODULE] [NAME]` | std modules, or the pub declarations (signatures, contracts, doc comments) of `std/vec`, a `.tgn` file or a package path; `tygin doc NAME` finds a std declaration; `-search WORDS` searches all std; exit 1 with a suggestion on an unknown name ([Tooling](tooling.md#looking-up-the-library-tygin-doc)) |
| `tygin fmt [-check] [--no-color] FILE...` | format in place, or list files that would change |
| `tygin lsp [--check-overflow \| --warn-overflow \| --no-check-overflow]` | language server on stdio ([Tooling](tooling.md#language-server)) |
| `tygin pkg get [PATH[@VERSION]...]` | require [packages](packages.md) (default: the latest `vX.Y.Z` tag), fetch the build list into the module cache, write `tygin.lock` |
| `tygin pkg tidy` | drop requires no file imports; rewrite `tygin.lock` (changes nothing if an import has no require) |
| `tygin pkg verify` | check `tygin.lock` against the manifests and the cached files' hashes (no network) |

Flags: `-j N` (parallel checking), `--warn-overflow` (possible
overflows are warnings in every file; by default they are errors),
`--no-check-overflow` (no overflow checks), `--check-overflow`
(overflow is an error in every file, whatever its header says),
`-o OUT`, `-target T` (`build` only),
`--cflags "..."` (default `-O2`, with gcc also
`-fvect-cost-model=dynamic`), `--ldflags "..."`, `-g` (debug build
with `#line` to the `.tgn` source), `--hardened` (not for `check`: test
at run time the indices, views, divisors and `match`es that are proved,
[Hardened builds](tooling.md#hardened-builds)), `--no-color`.

Environment: `TYGIN_SMT` (solver binary; default: `z3` beside the `tygin` executable, symlinks resolved, else `z3` on `PATH`), `CC` (default
`cc`, on Windows the first of llvm-mingw's clang and `zig` on `PATH`; may have arguments), `TYGIN_CACHE` (proof cache directory, `off` to disable),
`TYGIN_SMT_ONESHOT` (a solver per query), `TYGIN_STD` (standard library
directory), `TYGIN_PKG` (module cache of [packages](packages.md), default
`~/.cache/tygin/pkg`), `TYGIN_PKG_GIT` (fetch package `PATH` from
`$TYGIN_PKG_GIT/PATH` instead of `https://PATH`), and for compiled programs `TYGIN_TRACE` (a file for the [trace](tooling.md#traces) of a stop instead of stderr, or `off`), `TYGIN_WORKERS` (task threads, besides `main`'s; 1: one thread for all; also the threads of a parallel loop, the caller included),
`TYGIN_STACK` (main's stack, default `1G`), `TYGIN_TASK_STACK` (each
task's, default `64M`). Details: [Getting started](getting-started.md#the-tygin-command).
