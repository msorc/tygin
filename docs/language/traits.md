# Traits

A trait is a bound you define: a list of method signatures, with
contracts, that a type provides through an `impl`. A generic function
bounded by the trait can call the methods on its type parameter.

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
  fn area(r: &rect(w, h)) -> int ensures result == w * h = r.w * r.h
  fn sides(r: &Self) -> int = 4
}

impl Shape for Tile {
  fn area(t: &Tile) -> int ensures result > 0 = match t { Square => 4, Triangle => 2 }
  fn sides(t: &Tile) -> int = match t { Square => 4, Triangle => 3 }
}

// Knows only the trait's contract, and that is enough for its 'ensures'.
fn total_area[T: Shape](a: &T, b: &T) -> int ensures result >= 0 = area(a) + area(b)

fn main() {
  let r = rect_new(3, 4);
  let a = area(r);
  assert a == 12;  // rect's own 'ensures' is known here
  println(total_area(r, r));  // 24
  free(r);
  println(total_area(Square, Triangle));  // 6
}
```

[examples/traits.tgn](../../examples/traits.tgn) has more.

## Declaring a trait

`trait Name { fn m(x: &Self, ...) -> T requires ... ensures ... }` lists
methods without bodies (a `;` after each is optional). `Self` stands for
the type that implements the trait. Every method takes at least one
parameter that mentions `Self` (`x: Self`, `x: &Self`, `a: arr(Self,
n)`, ...): a call finds the impl from that argument's type.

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
trait, or giving one the trait does not declare, is an error.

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

A trait bound alone does not imply `Copy`: records implement traits too,
so a `T: Shape` value must be used exactly once (borrow it with `&T`, or
add `Copy`, `Eq`, `Ord` or `Show`, which all imply `Copy`).

A method for one type can be used as a [function value](functions.md):
`let f = area[Self = Tile];`.

## Bounds on generic types

Generic enums and records take bounds too, checked wherever the type is
written with arguments:

```tygin
enum ranked[T: Ord] { Unranked, Ranked(top: T) }

fn best[T: Ord](a: T, b: T) -> ranked[T] = if a < b { Ranked(b) } else { Ranked(a) }

fn main() {
  match best(3, 7) {
    Ranked(x) => println(x),  // 7
    Unranked => println("none"),
  }
}
```

`ranked[bool]` is "type 'bool' does not satisfy 'Ord' required by type
'ranked'". The collections use this: `map[K: Ord, V: Copy]`,
`hashmap[K: Hash + Eq, V: Copy]` ([Collections](collections.md)).

## Hashing

`std/hash.tgn` declares the trait the hash map uses, with impls for
`int` and `bool`, and `hash_slot(h, c)`, which maps any hash `h` to a
slot `0 <= i < c` of a table of `c > 0` slots (proved; for your own
tables):

```
trait Hash {
  fn hash(x: &Self) -> int
}
```

Implement it for your own keys. Equal values must hash alike, and the
checker proves it for every impl of this trait: `hash` must be
deterministic (it, and everything it calls, computes only from its
arguments: no input, clocks, random numbers, files, sockets, channels,
`extern fn`s or function values) and the key type must hold no float
(`0.0 == -0.0`); see [Collections](collections.md#hashmap-hash-maps):

```tygin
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

## With imports

Traits and their methods are top-level names, so they are shared by
plain imports and qualified by `import ... as m`: write `m.Hash` in
bounds and impls and call `m.hash(x)`. Inside `impl m.Hash for T`, the
methods keep their short names (`fn hash(...)`). Impls in any imported
file are found, whichever file the trait is in.

## Limits

- Dispatch is static only: no trait objects (a value of "some type that
  implements Shape"), and no arrays of mixed types.
- No default method bodies, no associated types or constants, no traits
  that require other traits (write `T: Hash + Eq` instead), and no
  methods generic over more than `Self`.
- Impls are for concrete types: `impl Hash for option[int]` works, a
  generic `impl[T: Hash] Hash for option[T]` does not.
- A trait method takes a `Self` argument; there are no constructors like
  `fn zero() -> Self` (no argument to find the impl from).
- Method names are global, so two traits cannot share a method name.
- A trait's contract can only talk about ints and bools: `Self` values
  have no indices a generic function can name.
