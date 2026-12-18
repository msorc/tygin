# 9. Generics and traits

**Goal:** write one function or type for many element types, say what
the types must support with bounds, and define bounds of your own as
traits with contracts.

The list in [chapter 8](08-lists-and-recursion.md) held ints. A list of
orders or of edits would be the same code with another type. Tygin
writes that code once, as a *generic*, and makes a copy per type it is
used with (*monomorphization*, as C++ templates and Rust do). Each copy
is checked and compiled like hand-written code, so generics cost nothing
at run time and give up no proofs.

## Generic functions and bounds

A type parameter goes in square brackets before the parameters. After
the colon comes a *bound*: what the body is allowed to do with values of
that type.

```tygin
enum Level { Low, Mid, High }

// The largest element: needs '<' on T, and copies elements out.
fn largest[T: Ord + Copy](a: &arr(T, n)) -> T requires n > 0 {
  var best = a[0];
  for x in a {
    if best < x {
      best = x;
    }
  }
  best
}

// How many elements equal x: needs '==' on T; x is only looked at.
fn count[T: Eq](a: &arr(T, n), x: &T) -> (k: int) ensures 0 <= k && k <= n {
  var k = 0;
  for i in 0..n invariant 0 <= k && k <= i {
    if a[i] == x {
      k = k + 1;
    }
  }
  k
}

// Prints every element on one line: needs print on T. 'print(a[i])'
// borrows the element in place ('for x in a' would copy it).
fn show_all[T: Show](a: &arr(T, n)) {
  for i in 0..n {
    if i > 0 {
      print(", ");
    }
    print(a[i]);
  }
  println();
}

fn main() {
  let temps = arr_new(4, 0);
  temps[0] = 18;
  temps[1] = 23;
  temps[2] = 21;
  temps[3] = 23;
  show_all(temps);
  println(largest(temps));             // T = int, inferred from temps
  println(count[T = int](temps, 23));  // or given explicitly
  free(temps);

  let alerts = arr_new(3, Low);
  alerts[1] = High;
  show_all(alerts);
  println(largest(alerts));  // enums are ordered by declaration
  println(count(alerts, Low));
  free(alerts);
}
```

```text
18, 23, 21, 23
23
2
Low, High, Low
High
2
```

The built-in bounds:

| Bound | Allows | Satisfied by |
|---|---|---|
| `Eq` | `==`, `!=` | ints, floats, bools, simple enums, texts; records, enums and tuples whose parts all have `Eq` |
| `Ord` | `<`, `<=`, `>`, `>=` and `==` | ints, floats, simple enums (in declaration order), texts (by bytes); records and tuples whose parts all have `Ord` (part by part) |
| `Show` | `print`, `println`, `f"{x}"` | ints, floats, bools, strs, simple enums, texts; records, enums and tuples whose parts all have `Show` |
| `Copy` | using a value twice, or not at all | ints, floats, bools, strs, enums that are not linear |
| `type` | nothing: each value is used exactly once | everything that can be a type argument |

Join several with `+`: `[T: Ord + Show]`. A *simple enum* is one without
payloads or indices, like `Level`.

**Type arguments are inferred** from the arguments: `largest(temps)`
finds `T = int` from `temps: arr(int, 4)`. When nothing determines `T`,
or to be explicit, write it: `count[T = int](temps, 23)`.

**A bounded generic is checked twice.** Once on its own, against its
bounds: inside `largest`, a `T` supports `<` and nothing else, so a
mistake shows in the declaration even if nobody calls it. And at each
call, the type argument is checked against the bounds, so
`largest` on an array of `str` is an error at the call (strs have no
order; see [When it goes wrong](#when-it-goes-wrong)).

**Only `Copy` copies.** `largest` copies elements (`var best = a[0]`,
`for x in a`), so it says `T: Ord + Copy`: `Ord` alone allows `<`, not
copying, because texts and records are `Ord` too and they are linear.
`==`, `<` and `print` only look at their operands, so `count` needs no
`Copy`: it takes the value it looks for as `&T`, which at an int or an
enum is a plain copy (`count(alerts, Low)`) and at a text a borrow. A
`T: Ord` value that is copied or dropped is an error in the declaration,
with the two fixes in a note (see [When it goes
wrong](#when-it-goes-wrong) and [Generics](../language/generics.md#bounds)).

### `T: type` and linear types

A parameter with no capability, `[T: type]`, accepts everything,
including linear records, lists and texts. The body may only move such a
value on (return it, pass it by value), exactly once. Such a generic is
checked per instance instead of once: `fn twice[T: type](x: T) -> (T, T)
= (x, x)` is fine for `twice(5)`, and an error for a record, reported
inside the body with a note naming the instance (shown below). Prefer
bounds in new code: the error then shows up in the declaration and at
the call.

## Generic enums and records

Enums and records take type parameters the same way. The `stack` below is
the list of chapter 8 with `T` for `int`, and `pair` is a record with two
parameters:

```tygin
// An undo history: a stack of any type, with its depth as an index.
enum stack[T: type](n: nat) {
  Empty where n == 0,
  Push(top: T, rest: stack[T](m)) where n == m + 1,
}

// 'checked': the sum may overflow, so it is tested at run time.
checked fn depth[T: type](s: &stack[T](n)) -> int(n) decreases n =
  match s { Empty => 0, Push(_, r) => 1 + depth(r) }

// Takes the top off: (the top, the rest).
fn pop[T: type](s: stack[T](n)) -> (T, stack[T](n - 1)) requires n > 0 =
  match s { Push(x, r) => (x, r) }

enum Edit { Insert, Delete, Replace }

// A record type with two type parameters.
type pair[A: type, B: type] {
  first: A,
  second: B,
}

impl pair {
  fn mk_pair[A: type, B: type](a: A, b: B) -> pair[A, B] =
    pair { first: a, second: b }
}

fn main() {
  let edits = Push(Replace, Push(Delete, Push(Insert, Empty)));
  println(depth(edits));  // 3
  let (last, older) = pop(edits);
  println(last);          // Replace
  println(depth(older));  // 2
  free(older);

  let at = mk_pair("line", 42);  // pair[str, int]
  println(at.first);
  println(at.second);
  free(at);
}
```

```text
3
Replace
2
line
42
```

- `Push(Replace, ...)` finds `T = Edit` from the payload. `Empty`
  has no payload, so its `T` comes from the context: here the enclosing
  `Push`; elsewhere a `let x: stack[int] = Empty;` annotation, a
  parameter type, the function's result type, or `Empty[T = int]`.
- Each instance (`stack[Edit]`, `pair[str, int]`) is a separate type,
  with its own indices: `stack[Edit](3)` here.
- `pop` returns a tuple. Its `requires n > 0` is why the `match` needs
  no `Empty` arm.
- Generic records are linear, like every record, and only functions in
  their `impl` may build or take them apart.

The built-in `option[T]` (`None`, `Some(value)`) and
`result[T, E]` (`Ok(value)`, `Err(error)`) are generic enums of exactly
this kind; [chapter 10](10-errors.md) is about them.

## Indices through `T`

A type argument is a plain type without indices (`T = int`, never
`int(5)`). You can still prove things about values that go through a
generic function:

```
fn id[T: type](x: T) -> T = x

let a = id(5);
assert a == 5;  // proved
```

When a generic function's result is one of its inputs (or a payload or
field of one, possibly chosen by an `if` or `match` on the inputs), the
compiler infers an `ensures` that says so, and proves it like any other.
Results that are *computed* (`x + 1`) or read from arrays give no fact.
The [reference](../language/generics.md#indices-through-type-parameters)
has the details.

## Traits: bounds you define

`Eq` and `Ord` are about comparing. Your domain has its own capabilities:
things that have a price, an area, a hash. A **trait** names one, as a
list of method signatures *with contracts*:

```tygin
// Anything with a price in cents.
trait Priced {
  fn price(x: &Self) -> int ensures result >= 0
}

type item(p) requires p >= 0 {
  sku: int,
  cents: int(p),
}

impl item {
  fn new_item(sku: int, cents: nat) -> item(cents) =
    item { sku: sku, cents: cents }
}

enum Shipping { Standard, Express, Pickup }

// An impl may promise more than the trait: here the exact price.
impl Priced for item {
  fn price(x: &item(p)) -> int ensures result == p = x.cents
}

impl Priced for Shipping {
  fn price(s: &Shipping) -> int ensures result >= 0 =
    match s { Standard => 499, Express => 1299, Pickup => 0 }
}

// Knows only the trait's contract, and that is enough for its own.
// 'checked': the sum may overflow, so it is tested at run time.
checked fn sum_of[T: Priced](a: &T, b: &T) -> int ensures result >= 0 =
  price(a) + price(b)

fn cheapest[T: Priced](a: &arr(T, n)) -> int
  requires n > 0
  ensures result >= 0
{
  var best = price(a[0]);
  for i in 1..n invariant best >= 0 {
    let p = price(a[i]);
    if p < best {
      best = p;
    }
  }
  best
}

fn main() {
  let pen = new_item(1, 250);
  let p = price(pen);
  assert p == 250;            // item's own, stronger 'ensures' is known here
  println(sum_of(pen, pen));  // 500
  free(pen);

  println(sum_of(Standard, Express));  // 1798
  let options = arr_new(3, Express);
  options[2] = Standard;
  println(cheapest(options));  // 499
  free(options);
}
```

```text
500
1798
499
```

- `trait Priced { fn price(x: &Self) -> int ensures result >= 0 }`
  declares the method. `Self` is the implementing type. A call finds
  its impl from the type of its `Self` argument (a method without one is
  [static](#static-methods)).
- `impl Priced for item { ... }` and `impl Priced for Shipping { ... }`
  give the method for two types: one a record, one an enum. A type has
  at most one impl of a trait.
- Inside `sum_of[T: Priced]`, `price(a)` is known only by the trait's
  contract, `result >= 0`, and that is all `sum_of`'s own `ensures` needs.
- A call on a concrete type goes straight to that impl and gets its own
  contract: after `let p = price(pen);` the checker knows `p == 250`,
  because `item`'s impl promises `result == p`.
- Dispatch is static: `sum_of[item]` is compiled to call `item`'s
  `price` directly. There are no vtables.
- A trait bound does not imply `Copy` (records implement traits too),
  so `sum_of` borrows its arguments (`&T`), and `cheapest` walks the
  array by index: `price(a[i])` borrows the element in place, where `for
  x in a` would need to copy it.

### Contracts and refinement

An impl's method must *fit* the trait's signature, the same rule as for
any function used through a contract:

- its `requires` must follow from the trait's: it may ask **less** of the
  caller, never more;
- its results must satisfy the trait's `ensures`: it may promise
  **more**, never less.

`item`'s `ensures result == p` promises more than `result >= 0` (since
`p >= 0` by the record's invariant), so it fits. This is what makes
bounded generics sound: `sum_of` is verified once against the trait, and
every impl is proved to keep the trait's promises.

### Static methods

A method that takes no `Self` makes one instead, like a constructor:

```tygin
trait Zero {
  fn zero() -> Self ensures result == 0
}

impl Zero for int {
  fn zero() -> int(0) = 0
}

fn start[T: Zero]() -> T = T.zero()

fn main() {
  let z: int = zero();  // Self = int, from the annotation
  assert z == 0;
  println(start[T = int]());
}
```

With no argument to find the impl from, the type comes from the
expected type (an annotation, a parameter, the result), from
`zero[Self = int]()`, or, inside a generic, from `T.zero()`.
`std/default` has such a trait, `Default`, with impls for the basic
types, `option[T]` and `vec[T]`. See
[Static methods](../language/traits.md#static-methods).

### Associated types

A trait may name a type that each impl chooses: `trait Iter { type
Item; fn next(it: &Self) -> option[Self.Item] ... }`. A generic writes
it as `I.Item`, and a bound can fix it: `[I: Iter[Item = int]]` takes
only iterators of ints. That is how `std/iter` works
([chapter 12](12-collections-and-std.md#walking-with-iterators)); the
details are in
[Associated types](../language/traits.md#associated-types).

## Generic types with bounds; texts and records as type arguments

A generic type can carry bounds as well. They are checked wherever the
type is written with arguments, so a `leader[str]` is rejected before
any of its functions are called:

```tygin
enum Level { Low, Mid, High }

// A running maximum: the bound is on the type, so 'leader[str]' is rejected.
type leader[T: Ord](k) requires 1 <= k && k <= 1000000 {
  top: T,
  seen: int(k),
}

impl leader {
  fn lead[T: Ord](x: T) -> leader[T](1) = leader { top: x, seen: 1 }

  fn offer[T: Ord](l: leader[T](k), x: T) -> leader[T](k + 1)
    requires k < 1000000
  {
    let leader { top, seen } = l;
    // T may be linear (a text): free the value that is not kept
    let keep = if top < x {
      free(top);
      x
    } else {
      free(x);
      top
    };
    leader { top: keep, seen: seen + 1 }
  }
}

type order(p) requires p >= 0 {
  id: int,
  cents: int(p),
}

impl order {
  fn new_order(id: int, cents: int) -> result[order, str] =
    if cents >= 0 {
      Ok(order { id: id, cents: cents })
    } else {
      Err("negative price")
    }
}

// The first word of a text, if it has one: a text as a type argument.
fn first_word(t: &text(n)) -> option[text] {
  var i = 0;
  while i < n && byte_at(t, i) != 32
    invariant 0 <= i && i <= n
    decreases n - i
  {
    i = i + 1;
  }
  if i > 0 { Some(slice(t, 0, i)) } else { None }
}

fn main() {
  var best = lead(Low);
  best = offer(best, High);
  best = offer(best, Mid);
  println(best.top);   // High
  assert best.k == 3;  // the index counts the offers
  free(best);

  match new_order(7, 1250) {
    Ok(o) => {
      println(o);
      free(o);
    }
    Err(e) => println(e),
  }

  let line = text_of("ship 3 boxes");
  match first_word(line) {
    Some(w) => {
      println(w);  // ship
      free(w);
    }
    None => println("blank line"),
  }
  free(line);
}
```

```text
High
order { id: 7, cents: 1250 }
ship
```

- `leader[T: Ord](k)` mixes a type parameter and an index. The index
  `k` counts the offers, so `best.k == 3` is proved after three.
- `offer` takes the old `leader` by value and returns a new one; `best =
  offer(best, High);` is the usual way to "update" a linear value held
  in a `var`. `T: Ord` does not allow dropping a value, so `offer` frees
  the one it does not keep (nothing at an enum), and `leader[text]` works
  too.
- `result[order, str]` and `option[text]` have a record and a text as
  type arguments. Such instances are linear, like what they hold: the
  `Ok(o)` and `Some(w)` arms own `o` and `w` and must free them.

Records and texts can be type arguments of enums and records (and of
`T: type` functions), and elements of arrays, so of `vec[T]` too
(`vec[order]`; [chapter 12](12-collections-and-std.md)). A generic body
that copies an element (`a[i]` by value) is rejected for such an
instance, so `vec_get` needs `T: Copy` and records are read in place.

## When it goes wrong

Using `<` with only `Eq`:

```text
error: '<' needs the bound 'Ord' on type parameter 'T'
  --> temps.tgn:4:8
  |
4 |     if best < x {
  |        ^
  = 'largest' declares [T: Eq] at line 1; add it: [T: Eq + Ord]
```

Copying a value whose bound has no `Copy`:

```text
error: 'x' is used up in the 'then' branch but not in the 'else' branch
  --> best.tgn:1:46
  |
1 | fn max[T: Ord](x: T, y: T) -> T = if y < x { x } else { y }
  |                                              ^
  = 'T' is only 'Ord' here, so its values must be used exactly once; add '+ Copy' to the bound (T: Ord + Copy) if this works only for copyable types, or take '&T' (and free the values it drops) so it works for texts and records too
```

`if` drops `y` in one branch and `x` in the other. Either add `+ Copy`
(the editor offers it) or free the value not returned: `if y < x {
free(y); x } else { free(x); y }`, which also works for texts.

A type argument without the bound, at the call:

```text
error: type 'str' does not satisfy 'Ord' required by 'largest'
  --> temps.tgn:13:11
   |
13 |   println(largest(names));
   |           ^
  = 'largest' declares [T: Ord + Copy] at line 1
  = str values cannot be compared; texts can, with text_eq and text_cmp
```

An unbounded generic that uses its argument twice, called with a
record:

```text
error: 'x' was already used up at line 10:38
  --> orders.tgn:10:41
   |
10 | fn twice[T: type](x: T) -> (T, T) = (x, x)
   |                                         ^
  = arrays, texts, files, records and recursive enums are linear: once freed, closed, matched, returned or passed by value, they are gone
  = in 'twice[order]', needed at line 15:18
```

The note says which instance failed and which call needed it. The fix
is `[T: Copy]`, which then rejects `order` at the call instead.

An impl that does not keep the trait's promise:

```
impl Priced for Shipping {
  fn price(s: &Shipping) -> int = match s { Standard => 499, Express => 1299, Pickup => -100 }
}
```

```text
error: the impl of 'price' may not promise what trait 'Priced' does: the trait's 'ensures' may not hold
  --> shipping.tgn:8:3
  |
8 |   fn price(s: &Shipping) -> int = match s { Standard => 499, Express => 1299, Pickup => -100 }
  |   ^
  = the trait promises result >= 0; 'price' must promise it too (in its own 'ensures' or result type)
  = cannot prove: result >= 0
  = counterexample: result = -1
```

The impl's *contract* is compared with the trait's, not its body: add
`ensures result >= 0`, and the checker then reports the body itself
("postcondition may not hold", with the counterexample `s = Pickup`).

## Exercises

1. Write `index_of[T: Eq](a: &arr(T, n), x: &T) -> (r: int)`: the first
   index of `x`, or `-1`, and prove `-1 <= r && r < n`.
2. Write a trait `Weighted` with `fn grams(x: &Self) -> int ensures
   result > 0`, impls for a record `parcel` and an enum `Envelope`, and a
   generic `heavier[T: Weighted](a: &T, b: &T) -> bool`.
3. Write `min_max[T: Ord + Copy](a: &arr(T, n)) -> (T, T)` for a non-empty
   array, in one pass.

<details><summary>Solution</summary>

```tygin
// The first index of x, or -1.
fn index_of[T: Eq](a: &arr(T, n), x: &T) -> (r: int) ensures -1 <= r && r < n {
  var r = -1;
  for i in 0..n invariant -1 <= r && r < n {
    if r == -1 && a[i] == x {
      r = i;
    }
  }
  r
}

enum Day { Mon, Tue, Wed }

fn main() {
  let days = arr_new(3, Mon);
  days[2] = Wed;
  println(index_of(days, Wed));  // 2
  println(index_of(days, Tue));  // -1
  free(days);
}
```

</details>

<details><summary>Solution</summary>

`parcel`'s impl promises the exact weight, which implies the trait's
`result > 0` through the record's invariant.

```tygin
trait Weighted {
  fn grams(x: &Self) -> int ensures result > 0
}

type parcel(g) requires g > 0 {
  label: str,
  grams: int(g),
}

impl parcel {
  fn new_parcel(label: str, g: int) -> parcel requires g > 0 =
    parcel { label: label, grams: g }
}

enum Envelope { Letter, Large }

impl Weighted for parcel {
  fn grams(p: &parcel(g)) -> int ensures result == g = p.grams
}

impl Weighted for Envelope {
  fn grams(e: &Envelope) -> int ensures result > 0 =
    match e { Letter => 20, Large => 100 }
}

fn heavier[T: Weighted](a: &T, b: &T) -> bool = grams(a) > grams(b)

fn main() {
  let a = new_parcel("books", 2400);
  let b = new_parcel("socks", 300);
  println(heavier(a, b));           // true
  println(heavier(Letter, Large));  // false
  free(a);
  free(b);
}
```

</details>

<details><summary>Solution</summary>

```tygin
// The smallest and the largest element, in one pass.
fn min_max[T: Ord + Copy](a: &arr(T, n)) -> (T, T) requires n > 0 {
  var lo = a[0];
  var hi = a[0];
  for x in a {
    if x < lo {
      lo = x;
    }
    if hi < x {
      hi = x;
    }
  }
  (lo, hi)
}

fn main() {
  let temps = arr_new(4, 18);
  temps[1] = 25;
  temps[3] = 11;
  let (lo, hi) = min_max(temps);
  println(lo);  // 11
  println(hi);  // 25
  free(temps);
}
```

</details>

## What's next

[Chapter 10](10-errors.md) uses the generic `result[T, E]` and
`option[T]` to handle errors without exceptions.

Reference: [Generics](../language/generics.md),
[Traits](../language/traits.md),
[Recursive enums: generic recursive enums](../language/recursive-types.md#generic-recursive-enums).
