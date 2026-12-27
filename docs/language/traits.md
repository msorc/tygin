# Traits

A trait is a bound you define: a list of method signatures, with
contracts, that a type provides through an `impl`. A generic function
bounded by the trait can call the methods on its type parameter, and a
[trait object](#trait-objects) `dyn Tr` holds a value of any type with
an impl, dispatching its methods at run time.

```tygin
trait Shape {
  fn area(s: &Self) -> int ensures result >= 0
  fn sides(s: &Self) -> int
}

type rect(w, h) requires w >= 0 && h >= 0 {
  w: int(w),
  h: int(h),
}

enum Tile { Square, Triangle }

impl rect {
  fn rect_new(w: nat, h: nat) -> rect(w, h) = rect { w: w, h: h }
}

impl Shape for rect {
  // 'checked': the product may overflow, so it is tested at run time.
  checked fn area(r: &rect(w, h)) -> int ensures result == w * h = r.w * r.h
  fn sides(r: &Self) -> int = 4
}

impl Shape for Tile {
  fn area(t: &Tile) -> int ensures result > 0 =
    match t { Square => 4, Triangle => 2 }
  fn sides(t: &Tile) -> int = match t { Square => 4, Triangle => 3 }
}

// Knows only the trait's contract, and that is enough for its 'ensures'.
checked fn total_area[T: Shape](a: &T, b: &T) -> int ensures result >= 0 =
  area(a) + area(b)

fn main() {
  let r = rect_new(3, 4);
  let a = area(r);
  assert a == 12;             // rect's own 'ensures' is known here
  println(total_area(r, r));  // 24
  free(r);
  println(total_area(Square, Triangle));  // 6
}
```

[examples/traits.tgn](../../examples/traits.tgn) has more.

## Declaring a trait

`trait Name { fn m(x: &Self, ...) -> T requires ... ensures ... }` lists
methods (a `;` after each is optional); a method may have a body, its
[default](#default-methods). `Self` stands for
the type that implements the trait. A method usually takes a parameter
that mentions `Self` (`x: Self`, `x: &Self`, `a: arr(Self, n)`, ...),
and a call finds the impl from that argument's type; one that takes no
`Self` value but makes one (`fn zero() -> Self`) is a
[static method](#static-methods), called on a type. A method that never
mentions `Self` is an error ("trait method 'count' never mentions Self;
make it a function").

Method names are global, like function names: `hash` declared by a
trait cannot also be a function, and two traits cannot both declare
`hash`. A method has no type or static parameters of its own.

`&Self` borrows. For a type whose values are copied (int, bool, str,
float, simple enums) `&` means nothing, and the impl may write `x: int`
or `x: &int`; a record or a linear enum is borrowed, as everywhere.

## Implementing it

`impl Trait for T { ... }` gives every method of the trait for the type
`T`: `int`, `bool`, `str`, `float`, `unit`, an enum, a record, or an
instance of a generic type such as `option[int]` (`nat` is `int`). The
methods are ordinary functions: they may use `Self` for `T`, call other
functions, recurse (with `decreases` if they should be proved to
terminate), and, for a record, construct and take apart `T` as the
functions of `impl T` do.

There is at most one impl of a trait for a type, anywhere in the
program (impls in imported files count). An impl lacking a method of the
trait (that has no default body), or giving one the trait does not
declare, is an error.

### What an impl must promise

The impl's method must fit the trait's signature at that type, the same
rule as for [a function passed as a value](functions.md): its
parameters have the same types and the same borrowing, and

- its `requires` must follow from the trait's: it may ask **less** of
  the caller, never more;
- its result must satisfy the trait's `ensures`: it may promise **more**,
  never less.

```
error: the impl of 'inv' may require more than trait 'Inv' allows
  --> shop.tgn:5:3
  = 'inv' requires x != 0, which the trait's 'requires' does not imply
  = a generic function bounded by 'Inv' calls 'inv' knowing only the trait's contract; weaken this 'requires', or add it to the trait

error: the impl of 'pos' may not promise what trait 'Pos' does: the trait's 'ensures' may not hold
  = the trait promises result > 0; 'pos' must promise it too (in its own 'ensures' or result type)
  = counterexample: result = 0
```

This is what makes bounded generics sound: a generic function is
verified once against the trait's contract, and every impl is proved to
honour that contract.

## Bounds and calls

A trait is a bound like `Eq` or `Ord` (records and enums whose fields
have `Eq` or `Show` satisfy those two without an `impl`), and they combine: `[T: Hash +
Eq]`, `[T: Shape + Show]`. A call `area(x)` (or `area[Self = rect](x)`)
is resolved at compile time:

- **On a concrete type** (`rect`, `int`) it calls that type's impl
  directly, with the impl's own contract, so its stronger `ensures` are
  known. A type without an impl is an error at the call: "type 'Color'
  does not implement trait 'Hash', so 'hash' cannot be called on it".
- **Inside a bounded generic** (`T: Shape`), a bounded declaration is
  checked once on its own ([Bounds](generics.md#bounds)): there `area(x)`
  has exactly the trait's contract. Calling a method of a trait that `T`
  is not bounded by is an error in the declaration, with the bound to add.
  Each instance (`total_area[rect]`) is then compiled to call `rect`'s
  impl: there are no vtables or indirect calls.

No bound but `Copy` lets a value be copied or dropped: records
implement traits (and have `Eq`, `Ord` and `Show`) too, so a `T: Shape`
value must be used exactly once (borrow it with `&T`, or add `+ Copy`
when the generic is meant for copyable types only).

With [method-call syntax](basics.md#method-calls) the same call reads
`x.area()`, resolved the same way.

A method for one type can be used as a [function value](functions.md):
`let f = area[Self = Tile];`.

Two traits may declare methods of the same name, and so may a trait
and an `impl T { }` block: a call picks the one for the type of its
first argument ([Methods that share a name](basics.md#methods-that-share-a-name)).
A type that implements both traits names the one it means:

```tygin
trait Weight {
  fn size(x: &Self) -> int
}

trait Length {
  fn size(x: &Self) -> int
}

impl Weight for bool {
  fn size(b: bool) -> int = if b { 1 } else { 0 }
}

impl Length for int {
  fn size(n: int) -> int = 64
}

impl Weight for int {
  fn size(n: int) -> int = 8
}

fn main() {
  println(size(true));         // only Weight is for bool: 1
  println(Length.size(5));     // int has both: name the trait, 64
  println(Weight.size(5));     // 8
}
```

## Default methods

A trait method with a body is a *default*: an impl that leaves the
method out uses the body, with `Self` its own type; an impl that gives
the method overrides it (and must refine its contract, as usual).

```tygin
trait Measure {
  fn weight(x: &Self) -> int ensures result >= 0
  fn heavier(x: &Self, limit: int) -> bool ensures limit < 0 ==> result =
    limit < weight(x)
}

enum Fruit { Apple, Melon }

impl Measure for Fruit {
  fn weight(f: &Fruit) -> int ensures result > 0 =
    match f { Apple => 2, Melon => 30 }
}

fn main() {
  println(heavier(Melon, 10));  // true
}
```

The body is verified once on its own, knowing only the trait's
contracts (`weight(x) >= 0` here, not Fruit's `> 0`), like a
[bounded generic](generics.md#bounds) whose `Self` is bounded by the
trait. Each impl that uses it gets its own copy, compiled for its type
and checked again there; an error the copy shares with the default's
own check is reported once, at the trait. A default may recurse through
the trait's methods with a `decreases` clause (a method without a body
cannot have one).

## Static methods

A method without a `Self` parameter is *static*: it makes a value of
the type rather than taking one, like a constructor or a constant of
each type (`fn default() -> Self`, `fn from_int(x: int) -> Self`, `fn
lo() -> Self`). With no argument to find the impl from, a call gets
`Self` from

- an explicit type argument: `zero[Self = int]()`;
- the type the call's result is expected to have: a `let`/`var`
  annotation (`let z: int = zero();`), the function's result type, an
  argument for a parameter of known type, a field;
- in a generic, `T.zero()`: when `T` is a type parameter of the
  enclosing function (or impl), or `Self` in a trait or an impl,
  `T.m(args)` is the call `m[Self = T](args)`. This is decided by
  syntax, so a value cannot be named like a type parameter of its
  function ("'T' is a type parameter of 'make', so it cannot name a
  value here"), and `m` must be a trait method. There is no such form on
  concrete types (`int.zero()`): write `zero[Self = int]()` or annotate.

Without any of them the call is an error ("cannot tell which type's
'zero' to call", with both fixes).

```tygin
trait Zero {
  fn zero() -> Self ensures result == 0
}

trait Add {
  fn add(a: Self, b: Self) -> Self
    requires -1000 <= a && a <= 1000 && -1000 <= b && b <= 1000
    ensures result == a + b
}

impl Zero for int {
  fn zero() -> int(0) = 0
}

impl Add for int {
  fn add(a: int, b: int) -> int
    requires -1000 <= a && a <= 1000 && -1000 <= b && b <= 1000
    ensures result == a + b
  = a + b
}

// Self = T from the annotation, and T.zero() for the second start.
fn twice[T: Zero + Add + Copy](x: T) -> T
  requires -500 <= x && x <= 500
{
  var s: T = zero();
  s = add(s, x);
  add(add(s, x), T.zero())
}

fn main() {
  let z: int = zero();
  assert z == 0;             // the int impl's contract
  println(twice(21));        // 42
  let f = zero[Self = int];  // a function value, fn() -> int
  println(f());
}
```

Everything else is as for other methods: dispatch is static (a call at
a concrete type runs that type's impl, with its own contract), a
generic needs the bound (`[T: Zero]`), impls refine the trait's
contract, a static method may have a default body (`fn mid() -> Self =
Self.lo()`), and a generic impl may give one (`impl[T: type] Default
for option[T] { fn default() -> option[T] = None }`). A trait with a
static method cannot be a [trait object](#trait-objects). Static
methods cannot be called in specifications (only `hash[Self = T]` can,
see [Hashing](#hashing)).

`std/default.tgn` has the trait `Default` (`fn default() -> Self`) with
impls for `int` (0), `bool` (false), `float` (0.0), `str` (""), `text`
(empty), `unit`, `option[T]` (None) and `vec[T]` (empty), and
`arr_default[T: Default + Copy](n)`, an array of `n` default values
([examples/defaults.tgn](../../examples/defaults.tgn)).
[examples/static_methods.tgn](../../examples/static_methods.tgn) has
more.

### Contracts about Self values

A trait's contract may speak about `Self` values, as `zero` and `add`
above do (`ensures result == 0`, `requires -1000 <= a`). What such a
clause means depends on the type, so it is used where `Self` is known:

- **Each impl** is held to it at its own type: `impl Zero for int` must
  ensure `result == 0` ("the impl of 'zero' may not promise what trait
  'Zero' does"), and may require no more than the trait's `requires`
  say at int. At a type where the clause cannot be stated (a record with
  `result == 0`), it is left out for that impl, as in a generic
  instance.
- **In a bounded generic's own check**, `T` is an unknown type, so the
  clauses about `T` values are left out (neither proved nor assumed,
  like every clause about values a generic cannot see,
  [Generics](generics.md#bounds)): `twice` above is checked there
  without `add`'s `requires`.
- **Each instance** (`twice[int]`) is checked again with the impls'
  own contracts, so `add`'s `requires` is proved there, for the
  arguments `twice` passes ("in 'twice[int]', needed at ...").

So a contract about `Self` values constrains every impl and is proved
at every concrete use; a generic cannot rely on it at its own check,
only on what its instances prove. A trait whose `requires` names its
`Self` parameter cannot be a trait object (a call through the table
could not check it).

## Supertraits

`trait Sized2: Measure { ... }` makes `Measure` a *supertrait* of
`Sized2`: every type with an impl of `Sized2` must also have an impl of
`Measure` ("the impl of trait 'Sized2' for 'crate' needs 'Measure' for
'crate' too"). In return, a bound `T: Sized2` gives `T` the methods of
`Measure` as well, and so do default bodies of `Sized2`:

```tygin
trait Measure {
  fn weight(x: &Self) -> int ensures result >= 0
}

trait Sized2: Measure {
  fn count(x: &Self) -> int ensures result >= 0
  fn mean(x: &Self) -> int ensures result >= 0 {
    let k = count(x);
    if k == 0 { 0 } else { weight(x) / k }
  }
}

type crate(n) requires n >= 0 {
  items: int(n),
}

impl crate {
  fn crate_new(n: nat) -> crate(n) = crate { items: n }
}

impl Measure for crate {
  // 'checked': the product may overflow, so it is tested at run time.
  checked fn weight(c: &crate(n)) -> int ensures result >= 0 = c.items * 5
}

impl Sized2 for crate {
  fn count(c: &crate(n)) -> int ensures result == n = c.items
}

checked fn report[T: Sized2](x: &T) -> int ensures result >= 0 =
  weight(x) + mean(x)

fn main() {
  let c = crate_new(3);
  println(report(c));  // 15 + 5
  free(c);
}
```

Supertraits are traits or the built-in bounds (`trait Key: Hash + Eq`),
transitively; a trait cannot require itself.

## Generic impls

`impl[T: Hash] Hash for option[T] { ... }` implements a trait for every
instance of a generic type at once. The impl's type parameters (with
bounds, like a generic function's) must all appear in its type, which
is a generic type applied to them (`option[T]`, `pair[K, int]`); an impl
for a bare `T` is not allowed.

```tygin
trait Size {
  fn size(x: &Self) -> int ensures result >= 0
}

impl Size for int {
  fn size(x: int) -> int(1) = 1
}

enum stack[T: type](n: nat) {
  Bottom where n == 0,
  Push(top: T, rest: stack[T](m)) where n == m + 1,
}

impl[T: Size + Copy] Size for stack[T] {
  // 'checked': the sum may overflow, so it is tested at run time.
  checked fn size(s: &stack[T](n)) -> int ensures result >= n decreases n =
    match s { Bottom => 0, Push(t, r) => 1 + size(t) + size(r) }
}

fn main() {
  let s: stack[int] = Push(1, Push(2, Bottom));
  let k = size(s);
  assert k >= 2;  // the generic impl's own 'ensures', at stack[int]
  println(k);     // 4
  free(s);
}
```

A type has the trait when a generic impl covers it and its type
arguments have the impl's bounds: `stack[int]` has `Size`,
`stack[Color]` does not unless `Color` has `Size` ("'impl[T: Size +
Copy] Size for stack[T]' (line N) needs 'Size' for T = Color"). A call
on such a type instantiates the impl's method for it, as a generic
function would be, and uses that instance's own contract.

The impl is checked once on its own, with `T` known only through its
bounds (its methods' bodies, and that they refine the trait's
contracts); each instance is checked again at its type. Recursion
through the trait (`size(r)` above) is proved to terminate with
`decreases`, like any recursion.

Impls of one trait must not overlap: `impl[T: Hash] Hash for
option[T]` and `impl Hash for option[int]` both cover `option[int]`
("trait 'Hash' is implemented twice for 'option[int]'"), and so do
`pair[A, int]` and `pair[int, B]` (both cover `pair[int, int]`), whatever
their bounds.

## Associated types

A trait can leave a type to each impl: `type Item;` in the trait
declares an *associated type*, `type Item = int;` in an impl binds it,
and `T.Item` (`Self.Item` inside the trait) names it. An iterator
trait says what it yields this way, while the impl is still found from
`Self` alone (`std/iter` has this trait with iterators, adapters and
`for x in it`: see [Iterators](iterators.md)):

```tygin
trait Iter {
  type Item;
  fn left(it: &Self) -> nat  // at most this many more items
  fn next(it: &Self) -> option[Self.Item]
}

trait Zero {
  fn zero() -> Self
}

trait Add {
  fn add(a: Self, b: Self) -> Self
}

impl Zero for int {
  fn zero() -> int(0) = 0
}

impl Add for int {
  // 'checked': the sum may overflow, so it is tested at run time.
  checked fn add(a: int, b: int) -> int = a + b
}

type countdown {
  k: nat,
}

impl countdown {
  fn countdown_new(n: nat) -> countdown = countdown { k: n }
}

impl Iter for countdown {
  type Item = int;
  fn left(c: &countdown) -> nat = c.k
  fn next(c: &countdown) -> option[int] {
    let k = c.k;
    if k == 0 {
      None
    } else {
      c.k = k - 1;
      Some(k)
    }
  }
}

// I.Item is bounded in the brackets, next to I.
fn sum[I: Iter, I.Item: Zero + Add + Copy](it: &I) -> I.Item {
  var s: I.Item = zero();
  for k in 0..left(it) {
    match next(it) {
      Some(x) => {
        s = add(s, x);
      }
      None => {
        break;
      }
    }
  }
  s
}

fn main() {
  let c = countdown_new(4);
  println(sum(c));  // 10
  free(c);
}
```

- **In a trait**, `type Name;` or `type Name: Ord + Copy;`: the bounds
  are what every impl's choice must have ("'type Key = text' does not
  satisfy 'Copy', which trait 'Keyed' requires of 'Key'"), and what
  generic code may use.
- **In an impl**, every associated type is bound exactly once ("the
  impl of trait 'Iter' for 'ctr' is missing 'type Item'"), to a type
  written as a type argument is: no indices (`type Item = int(3)` is an
  error), arrays without their length. A [generic impl](#generic-impls)
  binds to its own type parameters, `impl[T: Copy] Iter for arr_iter[T]
  { type Item = T; ... }`, or to their associated types (`type Item =
  T.Item`), never to `Self` (`type Item = option[Self.Item]` would
  define it by itself).
- **A projection** `T.Item` starts from `Self` or a type parameter in
  scope whose bounds declare `Item` (supertraits included: `trait
  DoubleEnded: Iter` sees `Self.Item`). It stands wherever a type does:
  parameters, results, annotations, record fields of generic records,
  type arguments (`option[I.Item]`, `arr_empty[T = I.Item](0)`,
  `zero[Self = I.Item]()`), and nests (`I.Item.Key`). When two of the
  bounds declare `Item`, `T.Item` is ambiguous; write `(T as Iter).Item`.
  `countdown.Item` is not a projection: write `int`.
- **Bounds on a projection** go in the brackets of a function: `[I:
  Iter, I.Item: Ord + Copy]`, checked at each call after `I` is known
  ("type 'text' does not satisfy 'Copy' required by 'first_twice' for
  'I.Item'"). A parameter of type `I.Item` never decides `I`: it comes
  from the other arguments.

A projection is resolved, not reasoned about. In every instance it is
replaced by the impl's binding, so `sum` at `countdown` is checked and
compiled as if `int` had been written, with the impls' own contracts.
In a bounded generic's own check (and in a default body, and in a
generic impl's own check) `I.Item` is one placeholder type, the same
everywhere in that check, with the bounds of the trait's declaration
and the function's brackets: linear unless one of them is `Copy` (so
`count` above in [examples/assoc_types.tgn](../../examples/assoc_types.tgn)
frees each item and works for texts), with no `match`, arithmetic or
indices, like a bounded `T`. A clause about `I.Item` values is left out
of that check and proved in each instance, as for `T` values.

### Fixing an associated type

A bound may fix an associated type: `I: Iter[Item = int]` (several:
`Table[Key = int, Value = text]`; one of a supertrait's too). The
generic's own check then sees `I.Item` as `int` itself, not as a
placeholder, so the body may add, compare and match items with no
`Zero` or `Add` trait; each call checks that the impl binds `Item` to
`int`:

```tygin
fn sum[I: Iter[Item = int]](it: &I) -> int {
  let n = left(it);
  var s = 0;
  for k in 0..n {
    match next(it) {
      Some(x) => {
        s = s + x;
      }
      None => {
        break;
      }
    }
  }
  s
}
```

`sum(words_new(3))`, whose impl has `type Item = text`, is rejected at
the call ("type 'words' does not satisfy 'Iter[Item = int]' required by
'sum' for 'I': its 'Item' is text, not int"); so is a generic `[J:
Iter]` passing its `J` on, with a note to fix `Item` in its own
brackets. The fixed type may use other type parameters (`I: Iter[Item =
vec[T]]`), and a type parameter that only a constraint names is inferred
from it: `fn first[T: type, I: Iter[Item = T]](it: &I) -> option[T]`
is called as `first(it)`, T being what the impl of `it`'s type binds.
A bound on an associated type may fix that type's own associated types
(`[J: Iter, J.Item: Iter[Item = int]]`).

A generic impl's type parameters take equality constraints too, so an
impl can require two associated types to be one type. `std/iter`'s
`iter_chain` walks one iterator, then another, so both must give the
same items:

```
impl[A: Iter, B: Iter[Item = A.Item]] Iter for chained[A, B] {
  type Item = A.Item;
  fn next(c: &chained[A, B]) -> option[A.Item] {
    match next(c.a) {
      Some(x) => Some(x),
      None => next(c.b),  // B.Item is A.Item here
    }
  }
  ...
}
```

The impl's own check sees `B.Item` as `A.Item`. A type its pattern
covers has the trait only when the constraint holds, like a bound:
`chained[range_iter, words]` has no `Iter` ("'impl[A: Iter, B:
Iter[Item = A.Item]] Iter for chained[A, B]' (line N) needs
'Iter[Item = A.Item]' for B = words: its 'Item' is text, not int").
The impl is still picked by its type alone; a constraint never chooses
between impls (two impls whose types unify overlap whatever their
constraints). A generic type's parameters (`type chained[A: Iter, B:
Iter[Item = A.Item]]`) and an associated type's declared bounds take no
constraints: put them on the impl and on the functions that build the
type.

### Trait objects with associated types

A trait object hides its packed type, so it must say what the
associated types are: `dyn Iter[Item = int]` is object safe once every
associated type of the trait and its supertraits is fixed (the other
[object-safety](#trait-objects) rules still apply); `dyn Iter` alone
is rejected ("its associated type 'Item' depends on the packed type",
with the note "'dyn Iter[Item = ...]'"). In its methods `Self.Item` is
the fixed type, so calls through the object see the trait's contract
at `int` (a `requires x > 0` on an `x: Self.Item` is proved at the
call, and every impl refines it at its own binding). Packing takes the
associated types from the packed type's impl: `dyn Iter(c)` is a `dyn
Iter[Item = int]` when `c`'s impl binds `Item` to `int`; written ones
(`dyn Iter[Item = int](c)`) or an expected `dyn Iter[Item = int]` must
agree with the impl ("cannot pack 'words' into 'dyn Iter[Item = int]'
with 'Item = int': its impl of 'Iter' has 'type Item = text'"). Objects
with different fixed types are different types; objects with the same
ones share arrays whatever they pack:

```tygin
fn sum_all(its: &arr(dyn Iter[Item = int], n)) -> int {
  var s = 0;
  for i in 0..n {
    s = s + sum(its[i]);
  }
  s
}
```

A generic may leave the fixed type open, `fn peek[T: type](d: &dyn
Iter[Item = T]) -> option[T]`, with T taken from the object's type.
[examples/assoc_fixed.tgn](../../examples/assoc_fixed.tgn) has both
forms.

## Bounds on generic types

Generic enums and records take bounds too, checked wherever the type is
written with arguments:

```tygin
enum ranked[T: Ord] { Unranked, Ranked(top: T) }

fn best[T: Ord + Copy](a: T, b: T) -> ranked[T] =
  if a < b { Ranked(b) } else { Ranked(a) }

fn main() {
  match best(3, 7) {
    Ranked(x) => println(x),  // 7
    Unranked => println("none"),
  }
}
```

`ranked[bool]` is "type 'bool' does not satisfy 'Ord' required by type
'ranked'". The collections use this: `map[K: Ord, V: type]`,
`hashmap[K: Hash + Eq, V: type]` ([Collections](collections.md)).

## Hashing

`std/hash.tgn` declares the trait the hash map uses, with impls for
`int`, `bool`, `text` (its bytes; the result is in `0 .. 2^48`, so a
record's impl may add a few such hashes without overflow) and (a
generic impl) `option[T]` of a hashable `T`, and
`hash_slot(h, c)`, which maps any hash `h` to a
slot `0 <= i < c` of a table of `c > 0` slots (proved; for your own
tables):

```
trait Hash {
  fn hash(x: &Self) -> int
}
```

For int, bool and simple-enum types the hash is also a function in
specifications: `hash[Self = T](x)` is the hash of `x`, and every call
of the impl gives exactly that value. The solver knows nothing else
about it (not which slot it
picks), so a proof may rely only on equal keys hashing alike; the hash
map's invariant states its probe sequences with it. A specification
must name the type (`hash(x)` alone is an error there), and other key
types have no static hash.

```tygin
import "std/hash"

fn same(a: int, b: int) -> bool requires a == b {
  let x = hash(a);
  let y = hash(b);
  assert x == hash[Self = int](a);
  x == y  // proved true: equal keys hash alike
}

fn main() {
  println(same(4, 4));  // true
}
```

Implement it for your own keys. Equal values must hash alike, and the
checker proves it for every impl of this trait: `hash` must be
deterministic (it, and everything it calls, computes only from its
arguments: no input, clocks, random numbers, files, sockets, channels,
`extern fn`s or function values) and the key type must hold no float
(`0.0 == -0.0`); see [Collections](collections.md#hashmap-hash-maps), also for
[keys that come from outside](collections.md#keys-from-outside):

```tygin
import "std/hash"
import "std/hashmap"

enum Fruit { Apple, Pear, Plum }

impl Hash for Fruit {
  fn hash(f: &Fruit) -> int = match f { Apple => 1, Pear => 2, Plum => 3 }
}

fn main() {
  var stock = hashmap_new(Apple, 0);
  stock = hashmap_insert(stock, Pear, 4);
  println(hashmap_get_or(stock, Pear, 0));  // 4
  free(stock);
}
```

## Trait objects

`dyn Shape` is a value of *some* type that implements `Shape`, chosen
at run time: a trait object. `dyn Shape(x)` packs `x` (moving it in, if
it is linear) when its type has an impl of `Shape` (and of each of its
supertraits); a call of a method on the object runs the impl of the
packed value's type, found at run time through a table. So a mixed
array of shapes is an array whose elements are trait objects:

```tygin
trait Shape {
  fn area(s: &Self) -> int ensures result >= 0
  fn name(s: &Self) -> str
}

type rect(w, h) requires w >= 0 && h >= 0 {
  w: int(w),
  h: int(h),
}

impl rect {
  fn rect_new(w: nat, h: nat) -> rect(w, h) = rect { w: w, h: h }
}

impl Shape for rect {
  // 'checked': the product may overflow, so it is tested at run time.
  checked fn area(r: &rect(w, h)) -> int ensures result == w * h = r.w * r.h
  fn name(r: &rect) -> str = "rect"
}

enum Tile { Square, Triangle }

impl Shape for Tile {
  fn area(t: &Tile) -> int ensures result > 0 =
    match t { Square => 4, Triangle => 2 }
  fn name(t: &Tile) -> str = "tile"
}

// Knows only the trait's contract: whichever impl runs ensures it.
checked fn total(shapes: &arr(dyn Shape, n)) -> (r: int) ensures r >= 0 {
  var s = 0;
  for i in 0..n invariant s >= 0 {
    s = s + area(shapes[i]);
  }
  s
}

fn show(d: &dyn Shape) {
  println(f"{name(d)}: {area(d)}");
}

fn main() {
  var shapes = arr_empty[T = dyn Shape](2);
  shapes = arr_push(shapes, dyn Shape(rect_new(3, 4)));
  shapes = arr_push(shapes, dyn Shape(Triangle));
  println(total(shapes));  // 14
  let d = dyn Shape(Square);
  show(d);  // tile: 4
  free(d);
  free(shapes);
}
```

What the checker knows about a call on a trait object is the trait's
contract and nothing more: `area(d)` is `>= 0` here even when `d` holds
a `rect` whose own impl says `result == w * h`. That is sound because
every impl is proved to refine the trait's contract (it requires no
more and ensures no less), so the contract holds whichever impl the
table picks.

A trait object:

- is **linear**, whatever it holds: it owns the packed value, and
  `free(d)` frees both (running the packed type's own drop, so a record
  with arrays inside is freed whole). It is moved by value and borrowed
  with `&dyn Shape`; a method taking `s: &Self` borrows it, one taking
  `s: Self` uses it up (the packed value moves into the impl).
- has the methods of its trait and of the trait's supertraits (default
  methods included), and nothing else: no `==`, `print`, `match` or
  copying ("'match' cannot take apart a 'dyn Shape' value"). To show
  one, give the trait a method that does.
- satisfies its trait as a bound, so `fn bigger[T: Shape](a: &T, b:
  &T)` takes two `dyn Shape`s, and is a type argument like any type
  (`option[dyn Shape]`, a generic record's field). Records and enum
  payloads hold trait objects too, so a list of them, or a shape made of
  shapes, is an ordinary enum: `enum group { Alone, With(s: dyn Shape,
  rest: group) }` with `for x in g { s = s + area(x); }`
  ([examples/trait_objects.tgn](../../examples/trait_objects.tgn) has
  one).
- is an array element like a record: `arr(dyn Shape, n)` is a mixed
  array. No one value fills every slot of a new array, so it starts
  empty with `arr_empty[T = dyn Shape](cap)` and grows with
  `arr_push(a, dyn Shape(x))` (`arr_pop` takes the last one out).
  `a[i]` is read in place (`area(a[i])` borrows it), `replace(a, i,
  dyn Shape(y))` swaps one out, and `free(a)` frees every element
  (see [arrays of records and texts](arrays.md#arrays-of-records-and-texts);
  `vec_empty[T = dyn Shape]()` from `std/vec` works too). Channels do
  not carry trait objects.

Only an **object-safe** trait can be used as `dyn Tr`: every method
(supertraits' too) takes `Self` exactly once, as its first parameter
(`s: &Self` or `s: Self`), and has no other `Self` in its parameters or
result. `fn same(a: &Self, b: &Self) -> bool` or `fn twin(a: &Self) ->
Self` would need the packed type at the call, so `dyn` rejects the
trait, naming the method ("trait 'Same' cannot be used as 'dyn Same':
method 'same' takes Self again (parameter 'b')"). So does a
[static method](#static-methods) ("method 'zero' takes no Self value":
there is no packed value to find the impl from), and a `requires` that
names the `Self` parameter ("method 'get' requires something of its
Self value: s > k": at a call through the table the packed type is
unknown, so the clause could not be checked). Such traits still work
as bounds. A trait with an [associated type](#associated-types) is
object safe only with every associated type fixed in the type, `dyn
Iter[Item = int]` (["Trait objects with associated
types"](#trait-objects-with-associated-types)). A trait
object satisfies its trait as a bound, so these
rules are what keep a static method from ever being called with `Self
= dyn Tr`.

`dyn Shape(x)` is explicit: there is no implicit conversion from a
`rect` to a `dyn Shape`, so the allocation and the move of `x` are
visible. A trait object is never packed again (`dyn Shape(d)` with `d`
a `dyn Shape` is an error: pass `d` itself), and a type cannot have
an impl of the traits its objects already dispatch (`impl Shape for dyn
Shape`). A method called through an object cannot be taken as a
function value or spawned; call it from a function of your own.

## With imports

Traits and their methods are top-level names: a `pub trait` is visible,
methods included, in the files that import its file, unqualified with a
plain import and qualified by `import ... as m`: write `m.Hash` in
bounds and impls and call `m.hash(x)`. An impl takes no `pub`: it holds
wherever the trait and the type are visible. Inside `impl m.Hash for T`, the
methods keep their short names (`fn hash(...)`). Impls in any imported
file are found, whichever file the trait is in. A trait object of a
qualified trait is `dyn m.Shape`, packed with `dyn m.Shape(x)`.
Associated types keep their short names (`I.Item` for `I: m.Iter`,
`(I as m.Iter).Item`), and a type parameter cannot be named like an
import alias, so `m.Item` always means the import's `Item`.

## Limits

- Trait objects need object-safe traits (above), cannot be array
  elements or channel messages directly, and are always heap-boxed and
  linear (even when they hold an int). A call through one is checked
  against the trait's contract only, and a `decreases` clause proves
  termination modulo the impls such calls reach (like calls through
  [function values](functions.md)).
- No associated constants, no equality constraints outside a
  function's or a generic impl's type parameters (a generic type's
  parameters, an associated type's declared bounds), no generic or defaulted associated types,
  and no methods generic over more than `Self`. Static methods are not called on concrete types with a
  dot (`int.zero()`), nor in specifications.
- A generic impl is for a generic type applied to its parameters, never
  for a bare `T` (no blanket impls), and overlap is decided by the
  types alone: two impls whose types unify are rejected even when their
  bounds could never both hold. There is no specialization.
- The call graph is syntactic: a call of a trait method may reach every
  impl of it, so one impl that recurses through the method puts every
  impl calling that method in its recursive group (which then needs
  `decreases` clauses).
- Two traits that share a method name are told apart at a call by the
  first argument's type. A static method of such a name has no argument
  to tell by: call it through its trait with an expected type (`let z:
  int = Zero.zero();`), or as `T.zero()` in a generic bounded by the
  trait.
- A trait's contract about `Self` values binds the impls and the
  concrete instances only: a bounded generic's own check leaves those
  clauses out ([above](#contracts-about-self-values)), and an impl at a
  type where such a clause cannot be stated is not held to it.
