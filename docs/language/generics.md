# Generics

```tygin
fn last[T: type](a: &arr(T, n)) -> T requires n > 0 = a[n - 1]

fn main() {
  let colors = arr_new(3, 0);
  println(last(colors));           // T = int, inferred
  println(last[T = int](colors));  // or explicit
  free(colors);
}
```

`[T: type]` declares a type parameter. It can appear wherever a type can:
`x: T`, `&T`, `arr(T, n)`, or in results and tuples. Type and static
parameters can be mixed: `[T: type, k: int]`. A type parameter can also
say what it needs from its type, with [bounds](#bounds): `[T: Ord]`, or
a [trait](traits.md) of your own: `[T: Hash + Eq]`.

## How it works: monomorphization

Each distinct list of type arguments produces an *instance*, named like
`last[int]` in messages. The instance is the declaration copied with `T`
replaced, and it is checked and compiled exactly like a hand-written
function. As a result:

- **Proofs and linearity are checked per type.** `fn dup[T: type](x: T) -> (T, T) = (x, x)`
  is fine for `int`, but `dup` of a linear record is rejected with "'x'
  was already used up".
- **Capabilities are checked per type.** A generic using `==` works for
  ints and simple enums, and fails for an enum with payloads.
- **An unused generic is never checked**, just like a C++ template.
- **Errors point into the generic body**, with a note such as
  `in 'dup[tok]', needed at line 7:16`.

That is what `T: type` means. Bounds, next, move the capability checks
to the declaration and to the call.

## Bounds

```tygin
enum Level { Low, Mid, High }

fn max[T: Ord](a: T, b: T) -> T {
  if b < a {
    free(b);
    a
  } else {
    free(a);
    b
  }
}

fn count[T: Eq](a: &arr(T, n), x: &T) -> (k: int) ensures 0 <= k && k <= n {
  var k = 0;
  for i in 0..n {
    if a[i] == x {
      k = k + 1;
    }
  }
  k
}

fn twice[T: Copy](x: T) -> (T, T) = (x, x)

fn show_max[T: Ord + Show](a: T, b: T) {
  let m = max(a, b);
  println(m);
  free(m);
}

fn main() {
  let m = max(3, 9);
  assert m == 9;  // indices still flow through T
  show_max(High, Mid);
  show_max(2.5, 1.5);
  show_max(text_of("pear"), text_of("apple"));  // texts are Ord too
  println(count(arr_new(4, 1), 1));
  let (a, b) = twice("hi");
  println(a);
  println(b);
}
```

A bound names what the body may do with values of the parameter. Several
are joined with `+`. The built-in ones are below; a
[trait](traits.md) is a bound you define, which allows calling its
methods (`hash(x)` for `T: Hash`):

| Bound | Allows | Satisfied by |
|---|---|---|
| `Eq` | `==`, `!=` | int, nat, float, bool, simple enums, texts, and records, enums and tuples whose parts all have `Eq` |
| `Ord` | `<`, `<=`, `>`, `>=`, and `==` (Ord implies Eq) | int, nat, float, simple enums (by declaration order), texts (by bytes), records and tuples whose parts all have `Ord` (part by part) |
| `Show` | `print`, `println` | int, nat, float, bool, str, simple enums, texts, and records, enums and tuples whose parts all have `Show` |
| `Copy` | using a value more than once, or not at all | int, nat, float, bool, str, unit, enums that are not linear |

A *simple enum* is one without payloads or indices, like `Level` above.
Floats are `Ord`, with IEEE comparisons: with a NaN, `<` is false both
ways. `str` has `Show` and `Copy` only (strs cannot be compared; texts
can); `bool` has no order. A record or an enum with payloads has `Eq`
and `Show` when every field and payload does (a field of a type
parameter needs the bound there too); a record has `Ord` when every
field does (int, nat, float, simple enums, texts, records with `Ord`:
compared in declaration order, the first difference decides), and
neither has `Copy` unless it is a copyable enum. Texts have `Eq`, `Ord`
(bytes, a proper prefix first: `"ab" < "abc" < "b"`) and `Show`, but not
`Copy`. Arrays, files and channel endpoints have no bound.

**Only `Copy` copies.** Texts, records and linear enums have `Eq`,
`Ord` and `Show` but are linear, so a bound other than `Copy` (built in
or a trait) does not let the body copy or drop a `T`: in the
declaration's own check a `T: Ord` value must be used exactly once, like
a `T: type` one. `==`, `<` and `print` only borrow their operands, so
`a < b` uses nothing up. Copying or dropping a value is an error at the
declaration:

```
error: 'a' is used up in the 'then' branch but not in the 'else' branch
  --> max.tgn:1:46
  |
1 | fn max[T: Ord](a: T, b: T) -> T = if b < a { a } else { b }
  |                                              ^
  = 'T' is only 'Ord' here, so its values must be used exactly once; add '+ Copy' to the bound (T: Ord + Copy) if this works only for copyable types, or take '&T' (and free the values it drops) so it works for texts and records too
```

There are two fixes. If the generic is meant for scalars only, write
`T: Ord + Copy` (the editor offers it as a quick fix); a text argument is
then rejected at the call. To make it work for texts and records too,
take `&T` (`fn same[T: Eq](a: &T, b: &T) -> bool = a == b`), which
compares or prints without moving and is a plain `T` (copied) when `T`
is copyable, so `same(1, 2)` still works; move every owned `T` exactly
once, and drop one it no longer needs with `free(x)`, which takes a
value of any type (for a copyable one it does nothing). `max` above does
that: it frees the argument it does not return. That is also how
`std/map` keeps text and record keys: `map_has(m, k: &K)` borrows,
`map_insert(m, k: K, v)` moves `k` in or frees it, and `map_key` (which
copies a key out) needs `K: Ord + Copy`.

*Migrating older code*: before, `Eq`, `Ord` and `Show` implied `Copy` in
the declaration's own check. A generic that copies or drops a `T` now
needs `+ Copy` added to its bound, or the `&T`/`free` style above.

`Eq`, `Ord`, `Copy` and `Show` are reserved: no enum, record or trait may
use these names (nor `Self`).

**At the call.** Each type argument is checked against its parameter's
bounds, whether inferred or given (`max[T = str]`), and the error is at
the call:

```
error: type 'str' does not satisfy 'Ord' required by 'max'
  --> shop.tgn:9:11
  = 'max' declares [T: Ord] at line 1
  = str values cannot be compared; texts can, with text_eq and text_cmp
```

A `str` argument for a `&T` parameter makes `T = str`. Only a parameter
written `&text` takes it [as a text](text-and-files.md#a-str-where-a-text-is-borrowed).

**In the declaration.** A generic with at least one bound is also checked
once on its own, even if it is never called, against its bounds: inside
it a value of type `T` supports exactly what the bounds say. Using `<` on
a `T: Eq`, printing a `T: Ord` without `Show`, doing arithmetic on a `T`,
`match`ing on it, or calling another generic whose bounds `T` lacks are
errors in the declaration, with a note on what to add:

```
error: '<' needs the bound 'Ord' on type parameter 'T'
  = 'smaller' declares [T: Eq] at line 1; add it: [T: Eq + Ord]
```

In such a declaration a parameter written `T: type` has no capability
at all: its values may be linear, so each must be used exactly once
(returned, passed on or dropped with `free`), and it cannot be compared
or printed.

A generic makes a `T` it was not given with a
[static trait method](traits.md#static-methods): `T.zero()` (the call
`zero[Self = T]()`) for `T: Zero`, or `zero()` where a `T` is expected
(`var s: T = zero();`). The trait's clauses about `T` values (`ensures
result == 0`) are left out of the declaration's own check, like every
clause about `T` values, and hold in each instance through the impl's
own contract. A local cannot be named like a type parameter of its
function, so `T.zero()` always means the type.

A trait's [associated type](traits.md#associated-types) is named from
a type parameter: `I.Item` for `I: Iter`, bounded in the brackets
(`[I: Iter, I.Item: Ord + Copy]`). In the declaration's own check it is
one more placeholder type with those bounds (linear unless `Copy`); in
each instance it is the impl's binding, as if written there. A bound
that fixes it, `[I: Iter[Item = int]]`, makes it that type in the
declaration's own check too, and each call checks the impl's binding
([Fixing an associated type](traits.md#fixing-an-associated-type)).

Each instance is still checked per type as well, so proofs that depend
on the concrete type (indices through `T`, array contents for ints)
work as before, and an error that the declaration's own check already
reported is not repeated for its instances.

**Unbounded generics.** A generic whose parameters all say `T: type` is
not checked on its own: it keeps the per-instance checking described
above, so existing code is unchanged. Write bounds for new code; then
mistakes surface in the declaration and at the call instead of inside
an instance.

The library `std/order.tgn` has bounded helpers: `max`, `min`,
`clamp` (any `Ord` type, texts too: they free the arguments they do not
return), `index_of(a, &x)` (`Eq`, borrows `x`) and `is_sorted` (`Ord`),
and `max_of`, `min_of` and an in-place `sort` (heapsort, O(n log n),
not stable), which copy elements and need `Ord + Copy`. Import it (the
path is relative to your file); [examples/bounds.tgn](../../examples/bounds.tgn)
uses all of them:

```tygin
import "std/order"

fn top(xs: &arr(int, n)) -> int requires n > 0 {
  sort(xs);
  max_of(xs)
}
```

Their specs are modest: for ints, `max` and `min` give back one of
their arguments with its index, through the inferred pass-through facts;
`index_of` returns `-1` or an index in bounds; `sort` keeps the elements,
`perm_of(a, old(a), n)` ([`std/perm`](specs.md#any-element-type-stdperm)),
and puts them in order:

```
spec fn in_order[T: type](a: arr(T), n: int) -> bool =
  forall i, j :: 0 <= i && i <= j && j < n ==> !(a[j] < a[i])
spec fn no_nan[T: type](a: arr(T), n: int) -> bool =
  forall k :: 0 <= k && k < n ==> a[k] == a[k]

fn sort[T: Ord + Copy](a: &arr(T, n))
  ensures perm_of(a, old(a), n)
  ensures no_nan(old(a), n) ==> no_nan(a, n) && in_order(a, n)
```

Both clauses are about contents, so they mean something where contents
are tracked: ints (fixed widths, `u64`, `i128`), floats and simple enums,
which are every `Ord + Copy` type. `no_nan` is true of ints and enums,
so there the caller gets `in_order(a, n)` for nothing, and with it
`a[i] <= a[j]` for `i <= j`: a binary search that `requires in_order(a,
n)` takes the sorted array as it is
([examples/sort_search.tgn](../../examples/sort_search.tgn)). For floats
the caller shows that no element is a NaN (a NaN is not less, greater or
equal to anything, so no order puts it in place). `is_sorted(a)` is
`in_order(a, n)` where `no_nan(a, n)` holds.

The [collections](collections.md) (`vec`, `map`, `set`, `deque`,
`hashmap` in `std/`) are generic records built the same way: `type
vec[T: type](n, c) { data: arr(T, n), cap: int(c) }` with bounded
functions (`[T: Copy]` where an element is copied) in its `impl`.

Generic enums and records take bounds too (`enum box[T: Ord]`, `type
map[K: Ord, V: Copy]`); they are checked wherever the type is written
with arguments, so `map[bool, int]` is "type 'bool' does not satisfy
'Ord' required by type 'map'". See [Traits](traits.md#bounds-on-generic-types).

## Contents specs in generic code

Contents are tracked only for some element types, so a clause about the
contents of an `arr(T, n)` means something at `T = int`, `T = float`, `T =
Color` (an enum without payloads) or a record, and nothing at a `str`, an enum
with payloads or the archetype of a bounded declaration. A
generic may still write such clauses: in each instance, a conjunct of a
`requires`, `ensures`, record invariant, loop invariant or `assert`
that names contents not tracked there (or a value of the archetype
type) is **dropped**: it is neither proved nor assumed in
that instance. At `T = int` it is an ordinary clause, proved by the
body and assumed by callers.

At a record of which only some fields have a static value (`type job { id: int,
tag: str }`), `same_value(a, b)` in an instance says that the known fields are
the same, `a.id == b.id`, and so does `a == b` on whole values or arrays. So
`vec_push(v, x)` keeps `x.id` known. Where that would claim more than was
written (`!same_value(a, b)`, `ok == same_value(a, b)`, the condition of an
`if`), and in the contract of a trait's method, the clause is dropped.

```tygin
// a[i .. s) moves one place up; the contents clauses hold at T = int.
// same_value is == that also holds for a NaN, for T = float.
fn shift_up[T: Copy](a: &arr(T, c), i: int, s: int)
  requires 0 <= i && i <= s && s < c
  ensures forall q :: 0 <= q && q < i ==> same_value(a[q], old(a)[q])
  ensures forall q :: i < q && q <= s ==> same_value(a[q], old(a)[q - 1])
{
  var j = s;
  while j > i
    invariant i <= j && j <= s
    invariant forall q :: 0 <= q && q <= j ==> same_value(a[q], old(a)[q])
    invariant forall q :: j < q && q <= s ==> same_value(a[q], old(a)[q - 1])
    decreases j - i
  {
    a[j] = a[j - 1];
    j = j - 1;
  }
}

enum Color { Red, Green, Blue }

fn main() {
  let a = arr_new(4, 0);
  a[0] = 5;
  shift_up(a, 0, 3);
  assert a[1] == 5;  // proved: shift_up[int] keeps its ensures
  let b = arr_new(4, Red);
  b[0] = Blue;
  shift_up(b, 0, 3);
  assert b[1] == Blue;  // shift_up[Color]: tags are tracked too
  let f = arr_new(4, 0.5);
  f[0] = 0.25;
  shift_up(f, 0, 3);
  assert f[1] == 0.25;  // and floats
  let w = arr_new(4, "x");
  shift_up(w, 0, 3);  // shift_up[str]: the contents clauses are dropped
  println(a[1]);
  free(a);
  free(b);
  free(f);
  free(w);
}
```

With `a[q] == old(a)[q]` instead, `shift_up[float]` would fail: the
float instance is checked for every float, and a NaN that was moved is
not `==` to itself ([Float arrays](floats.md#float-arrays)).

This is sound: a dropped `ensures` or invariant only gives fewer facts,
and a dropped `requires` asks less of callers while the body, checked
in the same instance, gets the same fewer facts (and could not have
used facts about untracked contents anyway). The standard `map` and
`set` use it to state membership and sortedness for int keys
([Collections](collections.md#what-a-map-promises-about-its-contents)).
A call whose result is then unknown says so: "the 'ensures' of
'map_has[float, int]' ... speak about array contents that are not
tracked at this instance". Outside instances of generics (ordinary
functions and types) such a clause is still an error. Only conjuncts
at the top level of a clause are dropped one by one (split `&&`s).
Loop invariants, asserts and contracts are dropped, and so is a lemma
call statement whose arguments name untracked contents (it only adds
facts); a `ghost let` is not.

A payload typed by a type parameter is named like a field in contracts:
for `o: option[T]`, `o.value` is the value inside a `Some` (meaningful
when `o != None`), so `vec_try_get` can say `ensures 0 <= i && i < n
==> o.value == v.data[i]`. It is the promoted index of the payload
(see above), and only an int, bool, float or simple-enum payload has
one (an array or text payload names its contents); at a record or the
archetype a clause naming it is dropped like untracked contents
([Collections](collections.md#the-value-inside-some)). Code that knows
`T` is a record names its parts: `o.value.n` is the index `n` of the
record in an `option[box]`, and `o.value.tri` an int field of an extern
struct ([Payload scalars](enums.md#payload-scalars)).

A spec fn, lemma or axiom can have type parameters too
([Generic spec fns and lemmas](specs.md#generic-spec-fns-and-lemmas)):
`hashmap_at(m.keys, m.vals, n)` in `std/hashmap` follows the type of the
values, so its clauses hold for floats and extern structs as for ints.

A contract written over int contents (a spec fn taking `arr(int)`,
like `std/hashmap`'s `hashmap_dom(keys, n)`) also means something at
`T = bool`: in an instance, bool contents passed where int contents are
expected, a bool used as an index, and a bool compared with an int read
each bool as 0 or 1. The reading is one to one, so `hashmap_dom(m.keys,
n)[k]` at bool keys says exactly whether `k` is a key. Ordinary code
keeps the error ("expected a static int here, found bool"). Likewise
`len(x)` of a value that is a text or an array at one `T` and a scalar
at another is dropped at the scalar, so a generic may state
`len(o.value) == len(v.data[i])` for the texts and arrays it holds.

## Type arguments

- They are inferred from arguments whose parameter type is `T`, `&T`,
  `arr(T, n)` or a function type mentioning `T` (`fn(T, T) -> bool`;
  such arguments are inferred last, see [Function values](functions.md#generics)).
  Two arguments that disagree are an error: "would be both int and bool".
- A parameter that no argument gives and the result is (`-> T`, or
  inside `option[T]` and other generic types) comes from the type the
  call is expected to have: a `let`/`var` annotation, the function's
  result, an argument for a parameter of known type, a field.
  `fn start[T: Default]() -> T` is called as `let n: int = start();`.
- A parameter whose type is an associated type (`x: I.Item`, `&I.Item`,
  `option[I.Item]`) gives no type argument: `I` comes from the other
  arguments, and then `I.Item` is the impl's binding. A type parameter
  named only in an equality constraint (`T` in `[T: type, I: Iter[Item =
  T]]`, or in `d: &dyn Iter[Item = T]`) is that binding.
- A generic function, impl or lemma cannot call itself at ever larger
  types (`f(Some(x), n - 1)` in `f[T]`): every instance is compiled, so
  there would be no end of them, whatever the program does at run time.
- A generic function is a value only as an instance: `max[T = int]`.
- When nothing determines one, pass it: `f[T = bool](...)`.
- A type argument is a plain type without indices: `int`, `nat`, a
  fixed-width int like `u8` (its range is proved where the instance
  stores a `T`), `bool`, `str`, `float`, `unit`, an enum, a record, `text`,
  a function type (`fn(int) -> int`, `own fn() -> int`, or one with
  indices and a contract, `fn(x: int) -> (r: int) ensures r > x`, which
  names an instance of its own and keeps its contract for calls; a
  plain `fn` is `Copy`, see [Function values](functions.md#generics))
  an array written without its length, `arr(int)`, or a tuple of those,
  `vec[(int, bool)]`, `map[int, (text, int)]` (records, texts and
  arrays stay linear: each value of `T` is then used exactly once, and
  `Copy` rejects them; texts and records still have `Eq`, `Ord` and
  `Show` as in the table above, arrays have none of the four). With `T =
  arr(int)` a parameter `x: T` is an array of any length; a body that
  puts a `T` where an array element goes (`arr(T, n)`) gets an array
  of arrays (rows, see [Arrays](arrays.md#arrays-of-arrays)); one whose
  rows would hold linear values (`T = arr(text)`) is rejected for that
  instance.
- A type argument has no index itself, but indices still flow through
  `T`: see [Indices through type parameters](#indices-through-type-parameters).

## Generic enums and records

Enums and records take type parameters in square brackets, and their
uses give type arguments the same way:

```tygin
enum option[T: type] { None, Some(value: T) }
enum result[T: type, E: type] { Ok(value: T), Err(error: E) }

fn unwrap_or[T: type](o: option[T], d: T) -> T =
  match o { Some(v) => v, None => d }

// option is indexed by its variant, like any enum without indices, so a
// precondition can rule out None, and the match needs no None arm.
fn unwrap[T: type](o: option[T]) -> T requires o != None =
  match o { Some(v) => v }

fn parse_digit(c: int) -> result[int, str] =
  if 0 <= c && c <= 9 { Ok(c) } else { Err("not a digit") }

fn main() {
  println(unwrap_or(Some(3), 0));
  let none: option[int] = None;
  println(unwrap_or(none, 7));
  println(unwrap(Some(true)));
  println(match parse_digit(12) { Ok(_) => "ok", Err(e) => e });
}
```

`option` and `result` declared like this are also built in: a program
that uses them without declaring them gets exactly these two, and the
`?` operator propagates their `Err`/`None` ([Error handling](errors.md)).
Declaring your own, as above, replaces the built-in one.

- **Instances.** Each instance (`option[int]`, `option[option[int]]`,
  `result[int, str]`) is a separate enum, checked and compiled on its own,
  just like generic function instances.
- **Finding the type arguments.** A constructor finds them from its
  payload: `Some(3)` is an `option[int]`. When the payload doesn't
  determine them, as with `None`, they come from the expected type:
  - an annotation (`let x: option[int] = None`);
  - the parameter it is passed to, or the element type of the array or
    collection (`v = vec_push(v, None)`), also inside a tuple;
  - the other side of `==` or `!=` (`find(x) == None`);
  - the function's result type;
  - the `var` it is assigned to;
  - the other branches of an `if`, `match` or `select`, before or after it
    (`let p = if found { Some(i) } else { None };`), if one of them has the
    whole type: `Ok(1)` in one and `Err("x")` in the other is not enough;
  - an enclosing constructor (`Some(None)` passed as an
    `option[option[int]]`).

  Otherwise write them: `None[T = int]`.
- **What a type argument can be.** A type argument of a generic enum or
  record is `int`, `nat`, `bool`, `str`, `float`, an enum (including
  another instance and a linear enum), a record, `text`, a function type
  (`option[fn() -> int]`, `vec[own fn(int) -> int]`, `option[fn(x: int)
  -> int requires x > 0]`: the contract is part of the instance)
  an array without its length (`option[arr(int)]`, `pair[arr(bool), int]`)
  or a tuple of those (`vec[(int, int)]`; a tuple of scalars has its
  contents stated like an int's: `vec_push` puts `x` at `v.data[n]`). An
  instance whose payload or field holds something linear is linear itself:
  `option[list]`, `option[text]`, `option[arr(int)]`, `result[order, str]`
  and every generic record are used exactly once and `free`d with everything
  they hold; they are not `Copy`, but have `Eq`, `Ord` and `Show` when
  what they hold does (`option[text]` is `Eq`). A type
  parameter used as an array element (`items: arr(T, n)`) takes any
  element type, records, texts and arrays included (`vec[order]`,
  `vec[text]`, `vec[arr(int)]`), and a body that copies such an element
  is rejected for that instance.
- **Variant names** are shared by all instances. In a static expression
  `None` and `Some` are tag constants, as with any enum.

Generic records work the same way. They are still linear, and only
functions in their `impl` block may build or take them apart:

```tygin
type pair[A: type, B: type] {
  first: A,
  second: B,
}
impl pair {
  fn mk_pair[A: type, B: type](a: A, b: B) -> pair[A, B] =
    pair { first: a, second: b }
  fn swap[A: type, B: type](p: pair[A, B]) -> pair[B, A] {
    let pair { first: a, second: b } = p;
    pair { first: b, second: a }
  }
  fn fst[A: type, B: type](p: pair[A, B]) -> A {
    let pair { first: a, second: _b } = p;
    a
  }
}

fn main() {
  println(fst(swap(mk_pair(1, "one"))));
}
```

A generic parameter type like `option[T]` takes part in inference:
calling `unwrap_or(find(a, 7), -1)` with an `option[int]` makes `T = int`.

Texts and records as type arguments read like any other:

```tygin
type order(p) requires p >= 0 {
  id: int,
  price: int(p),
}

impl order {
  fn new_order(id: int, price: nat) -> order(price) =
    order { id: id, price: price }
  fn close_order(o: order(p)) -> int(p) {
    let order { id: _, price } = o;
    price
  }
}

// The first k bytes of t, if it has that many.
fn prefix(t: &text(n), k: int) -> option[text] =
  if 0 < k && k <= n { Some(slice(t, 0, k)) } else { None }

fn checked(id: int, price: int) -> result[order, str] =
  if price >= 0 { Ok(new_order(id, price)) } else { Err("negative price") }

fn main() {
  match prefix("hello world", 5) {
    Some(w) => {
      println(w);
      free(w);
    }
    None => println("too short"),
  }
  match checked(1, 40) {
    Ok(o) => println(close_order(o)),
    Err(e) => println(e),
  }
}
```

A text's or an array's length and contents and a record's indices
come through `T` as an int's index does (below): `Some(arr_new(2, 4))`
gives back an array of length 2 holding 4s. Only what the value was
built from is known: a parameter `o: option[arr(int)]` may hold any
array, and an array in a payload is read-only in place (match an owned
value to change it):

```tygin
fn head_or(o: option[arr(int)], d: int) -> int {
  match o {
    None => d,
    Some(a) => {
      let h = if len(a) > 0 { a[0] } else { d };
      free(a);
      h
    }
  }
}

fn main() {
  let o = Some(arr_new(3, 9));
  let k = match o {
    None => 0,
    Some(a) => {
      let n = len(a);
      free(a);
      n
    }
  };
  assert k == 3;  // the length came through option
  println(head_or(Some(arr_new(2, 4)), 0));
}
```

Generic enums can be recursive, as in `enum stack[T: type](n: nat) {
Empty where n == 0, Push(top: T, rest: stack[T](m)) where n == m + 1 }`:
see [Recursive enums](recursive-types.md).

## Indices through type parameters

A type argument is a plain type (`T = int`, never `int(5)`), so a generic
signature cannot say how its result relates to its arguments. Tygin
infers it from the body instead: when a result is *one of the inputs*,
its index comes along.

```tygin
enum option[T: type] { None, Some(value: T) }

fn id[T: type](x: T) -> T = x
fn pick[T: type](c: bool, x: T, y: T) -> T = if c { x } else { y }
fn larger[T: type](x: T, y: T) -> T = pick(x < y, y, x)
fn swap[A: type, B: type](x: A, y: B) -> (B, A) = (y, x)
fn unwrap_or[T: type](o: option[T], d: T) -> T =
  match o { Some(v) => v, None => d }

fn main() {
  let a = id(5);
  let b = larger(3, 9);
  let (c, d) = swap(1, true);
  let e = unwrap_or(Some(3), 0);
  let none: option[int] = None;
  let f = unwrap_or(none, 7);
  assert a == 5 && b == 9 && c && d == 1 && e == 3 && f == 7;
  println(a + b + d + e + f);
}
```

Two things make this work:

- **Payloads and fields of type `T` keep their index.** In an instance
  like `option[int]`, the payload of `Some(value: T)` becomes an extra
  index of the type, so `Some(3)` is an `option[int]` whose payload is an
  `int(3)`, and `match` gives that `int(3)` back. The same holds for
  record fields typed by a parameter (`pair[A, B]` with `first: A`), for
  the length of a text or an array (`T = text`, `T = arr(int)`) and for the indices of a record
  (`T = order`; the contents of arrays inside it stay unknown). These
  indices are never written; a type written without indices means "some
  payload", as usual.
- **Each instance gets an inferred postcondition** saying which inputs
  each result can be, and when. For `unwrap_or[int]` it is

  ```
  ensures (o == Some && result == o.value) || (o == None && result == d)
  ```

  The inference looks at the generic body once, before anything is
  checked: a result can be a parameter, a payload or field of a
  parameter, or a value built by a constructor from these, reached
  through `let`, blocks, `if`, `match` and calls of other generic
  functions (including recursive ones). `match` on a parameter adds
  "it is this variant" to the alternative, and an `if` whose condition
  uses only parameters, literals, variants, comparisons, `+`, `-`, `!`,
  `&&` and `||` adds the condition (or its negation).

**Soundness.** The inferred postcondition is not trusted: it is an
ordinary `ensures` of the instance, which the instance's body must prove
like any other (a failure would say "the fact inferred for this generic
function"). Callers only assume it. Anything the inference does not
understand gives no fact at all, never a wrong one:

- `fn inc[T: type](x: T) -> T = x + 1` computes its result, so `inc(5)`
  is some int.
- A result read from an array (`last(a)`) or from a `var` is some value.
- A branch the inference does not follow leaves "anything" on that path
  only: `match o { Some(v) => v + 1, None => d }` still gives `d` when
  `o` is `None`.
- A recursive function that never returns gets no fact.

Like every `ensures` in Tygin, the fact is about calls that return:
functions without `decreases` may not terminate (see
[Proofs](proofs.md#termination)). Generic functions may be mutually
recursive with each other or with plain functions; every instance is
checked against the measures of its declaration's group (see
[mutual recursion](proofs.md#mutual-recursion)).
