# Generics and traits

## Generics

- Generic type arguments are index-free plain types (int, bool, str,
  float, enums, records, `text`, and arrays written without a length:
  `option[arr(int)]`, `keep[T = arr(int)]`; the length comes through as
  an index; `vec[arr(int)]` is a vec of rows, `v.data[i][j]` is known).
  `option[text]`, `option[arr(int)]`, `result[order, E]`, `pair[order, int]`
  are linear like what they hold (free them or match them; no `Copy`),
  and so are `vec[order]`/`vec[text]`. Give type parameters bounds for what the body does:
  `[T: Eq]` for `==`, `[T: Ord]` for `<` (int, float, simple enums,
  texts by bytes, records field by field; not str or bool), `[T: Show]`
  for `print`, `[T: Copy]` to use a value twice or drop it; join with
  `+`. **Only `Copy` copies**: with `[T: Ord]` alone each `T` value is
  used exactly once (`==`, `<`, `print` only borrow), so a generic that
  copies (`var best = a[0]`, `if b < a { a } else { b }`) needs `[T:
  Ord + Copy]` ("'T' is only 'Ord' here" says so). A
  bounded generic is checked once against its bounds and at each call;
  with only `T: type` it is checked per instance (so `==` fails there for
  str and enums or records holding one). Texts, and records and enums
  whose fields have `Eq`/`Ord`/`Show`, satisfy those bounds; they are
  linear, so take `&T` (a plain copy at an int) and drop a `T` you no
  longer need with `free(x)` (any type; nothing happens for a copyable
  one): `fn max[T: Ord](a: T, b: T) -> T { if b < a { free(b); a } else
  { free(a); b } }` works for ints and texts. In a bounded
  generic a `T` has no arithmetic, `match` or static value. Generic
  `max`, `min`, `clamp` (any `Ord`), `index_of(a, &x)`, `is_sorted`,
  and `max_of`, `min_of`, `sort` (`Ord + Copy`) are in `std/order.tgn`
  (see `tygin doc std/order`; `sort`, a heapsort, ensures `perm_of(a, old(a), n)` and `in_order(a, n)`, i.e. `a[i]
  <= a[j]` for `i <= j`: for ints and enums with nothing to show, so
  `requires in_order(a, n)` on a binary search takes a sorted array as it
  is; for floats only when `no_nan(old(a), n)`, no element a NaN).

## Traits

```tygin
// A trait: method signatures with contracts. Self is the type that
// implements it; a method takes a Self argument or makes a Self.
trait Shape {
  fn area(s: &Self) -> int ensures 0 <= result && result <= 1_000_000
  fn sides(s: &Self) -> int
}

type rect(w, h) requires 0 <= w && w <= 1000 && 0 <= h && h <= 1000 {
  w: int(w),
  h: int(h),
}

enum Tile { Square, Triangle }

impl rect {
  fn rect_new(w: nat, h: nat) -> rect(w, h) requires w <= 1000 && h <= 1000 =
    rect { w: w, h: h }
}

// One impl per (trait, type). Its methods may require less and must
// ensure at least what the trait says (proved). For copied types
// (int, simple enums) '&' means nothing: 'x: int' or 'x: &int'.
impl Shape for rect {
  fn area(r: &rect(w, h)) -> int ensures result == w * h = r.w * r.h
  fn sides(r: &Self) -> int = 4
}

impl Shape for Tile {
  fn area(t: &Tile) -> int ensures 0 < result && result <= 4 =
    match t { Square => 4, Triangle => 2 }
  fn sides(t: &Tile) -> int = match t { Square => 4, Triangle => 3 }
}

// A bounded generic knows only the trait's contract. No bound but Copy
// lets a T be copied (records implement traits): borrow T or add Copy.
fn total[T: Shape](a: &T, b: &T) -> int ensures result >= 0 = area(a) + area(b)

// Generic types take bounds as well.
enum best[T: Ord] { NoBest, Best(v: T) }

fn main() {
  let r = rect_new(3, 4);
  let a = area(r);  // calls rect's impl: a == 12 is known
  assert a == 12;
  println(total(r, r));
  free(r);
  println(total(Square, Triangle));
  let b: best[int] = Best(3);
  match b {
    Best(v) => println(v),
    NoBest => println("none"),
  }
}
```

Calls resolve at compile time (no vtables). Method names are global
(like functions); with `import "f" as m` write `m.Shape`, `m.area(x)`,
and inside `impl m.Shape for T` keep the short `fn area`.

Default methods, supertraits and generic impls:

```tygin
trait Measure {
  fn weight(x: &Self) -> int ensures result >= 0
  // A default body: used by impls that leave 'heavier' out. Proved once,
  // knowing only the trait's contracts.
  fn heavier(x: &Self, limit: int) -> bool ensures limit < 0 ==> result =
    limit < weight(x)
}

// Measure is a supertrait: every Counted type must also be a Measure,
// and T: Counted can call weight.
trait Counted: Measure {
  fn count(x: &Self) -> int ensures result >= 0
}

enum stack[T: type](n: nat) {
  Bottom where n == 0,
  Push(top: T, rest: stack[T](m)) where n == m + 1,
}

// 'checked': -x and the sums below may overflow, so they are tested.
impl Measure for int {
  checked fn weight(x: int) -> int ensures result >= 0 =
    if x < 0 { 0 - x } else { x }
}

// A generic impl: every stack[T] whose T is Measure + Copy. Its type is
// a generic type applied to the impl's parameters (never a bare T), and
// two impls of a trait may not cover the same type.
impl[T: Measure + Copy] Measure for stack[T] {
  checked fn weight(s: &stack[T](n)) -> int ensures result >= 0 decreases n =
    match s { Bottom => 0, Push(t, r) => weight(t) + weight(r) }
}

impl[T: Measure + Copy] Counted for stack[T] {
  checked fn count(s: &stack[T](n)) -> int ensures result == n decreases n =
    match s { Bottom => 0, Push(_, r) => 1 + count(r) }
}

fn per_item[T: Counted](x: &T) -> int {
  let k = count(x);
  if k == 0 { 0 } else { weight(x) / k }
}

fn main() {
  let s: stack[int] = Push(-3, Push(5, Bottom));
  println(heavier(s, 7));  // true: the default body
  println(per_item(s));    // 4
  free(s);
}
```

Static methods take no `Self` and make one. A call names the type:
`zero[Self = int]()`, the expected type (`let z: int = zero();`, `var
s: T = zero();`, a result or parameter type), or `T.zero()` in a
generic (`T` a type parameter or `Self`; no local may be named `T`).
Contracts may speak about `Self` values: impls must refine them at
their type, a bounded generic's own check drops them, and each concrete
instance proves them through the impl's own contract (so an impl
restates a `requires` its body needs). Not object safe.

```tygin
trait Zero {
  fn zero() -> Self ensures result == 0
}

trait Add {
  fn add(a: Self, b: Self) -> Self
    requires 0 <= a && a <= 100 && 0 <= b && b <= 100
    ensures result == a + b
}

impl Zero for int {
  fn zero() -> int(0) = 0
}

impl Add for int {
  fn add(a: int, b: int) -> int
    requires 0 <= a && a <= 100 && 0 <= b && b <= 100
    ensures result == a + b
  = a + b
}

fn plus_zero[T: Zero + Add + Copy](x: T) -> T requires 0 <= x && x <= 100 =
  add(x, T.zero())

fn main() {
  let z: int = zero();  // Self = int from the annotation
  assert z == 0;
  println(plus_zero(7));  // the instance at int proves add's requires
  println(zero[Self = int]());
}
```

`import "std/default"`: `trait Default { fn default() -> Self }` for
int, bool, float, str, text, unit, `option[T]`, `vec[T]`, and
`arr_default[T = int](n)`.

Associated types: `type Item;` (or `type Key: Ord + Copy;`) in a trait,
`type Item = int;` in every impl (a generic impl binds its own
parameter, `type Item = T;`), and `T.Item` / `Self.Item` in types:
parameters, results, annotations, type arguments (`option[I.Item]`,
`arr_empty[T = I.Item](0)`). Bound it next to the parameter, `[I: Iter,
I.Item: Ord + Copy]`; without `Copy` its values are linear in the
generic (free what you drop). In each instance it is the impl's type
(`int`); `(T as Iter).Item` when two bounds declare `Item`. An iterator
owns its state and advances through `&Self`; loop `for k in
0..left(it)` so no `decreases` is needed.

Fixing it: `[I: Iter[Item = int]]` makes `I.Item` an `int` in the
generic's own check (arithmetic, `match`, no `Copy` bound needed) and
each call checks the impl's binding ("its 'Item' is text, not int");
`[T: type, I: Iter[Item = T]]` infers `T` from the impl. A function's
type parameters take this, and a generic impl's: `impl[A: Iter, B:
Iter[Item = A.Item]] Iter for chained[A, B]` sees `B.Item` as `A.Item`,
and `chained[X, Y]` has `Iter` only when their items agree (a generic
type's parameters take none). A trait object must fix every
associated type: `dyn Iter[Item = int]` (`dyn Iter` alone: "depends on
the packed type"); `dyn Iter(c)` takes `Item` from `c`'s impl, and a
written `dyn Iter[Item = int](c)` or an expected type must agree.

```tygin
trait Iter {
  type Item;
  fn left(it: &Self) -> nat
  fn next(it: &Self) -> option[Self.Item]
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

// Works for linear items too: each one is freed. 'checked' (here and
// below): what has no bound is tested at run time.
checked fn count[I: Iter](it: &I) -> (c: nat) {
  var c = 0;
  for k in 0..left(it) invariant 0 <= c && c <= k {
    match next(it) {
      Some(x) => {
        free(x);
        c = c + 1;
      }
      None => {
        break;
      }
    }
  }
  c
}

fn biggest[I: Iter, I.Item: Ord + Copy](it: &I, d: I.Item) -> I.Item {
  var best = d;
  for k in 0..left(it) {
    match next(it) {
      Some(x) => {
        if best < x {
          best = x;
        }
      }
      None => {
        break;
      }
    }
  }
  best
}

// Item fixed to int: '+' on items, no Add bound.
checked fn total[I: Iter[Item = int]](it: &I) -> int {
  var s = 0;
  for k in 0..left(it) {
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

checked fn main() {
  let c = countdown_new(3);
  println(count(c));  // 3
  free(c);
  let d = countdown_new(5);
  println(biggest(d, 0));  // 5
  free(d);
  var its = arr_empty[T = dyn Iter[Item = int]](2);
  its = arr_push(its, dyn Iter(countdown_new(2)));
  its = arr_push(its, dyn Iter[Item = int](countdown_new(3)));
  println(total(its[0]) + total(its[1]));  // 3 + 6 = 9
  free(its);
}
```

Trait objects (`dyn Tr`): a value of some type with an impl, its
methods dispatched at run time. The checker knows only the trait's
contract at such a call (every impl refines it).

```tygin
trait Shape {
  fn area(s: &Self) -> int ensures 0 <= result && result <= 1_000_000
}

type rect(w, h) requires 0 <= w && w <= 1000 && 0 <= h && h <= 1000 {
  w: int(w),
  h: int(h),
}

impl rect {
  fn rect_new(w: nat, h: nat) -> rect(w, h) requires w <= 1000 && h <= 1000 =
    rect { w: w, h: h }
}

impl Shape for rect {
  fn area(r: &rect(w, h)) -> int ensures result == w * h = r.w * r.h
}

impl Shape for int {
  fn area(x: int) -> int ensures 0 <= result && result <= 1000 =
    if x < 0 || x > 1000 { 0 } else { x }
}

// '&dyn Shape' borrows a trait object; area(d) runs the packed type's impl.
fn twice(d: &dyn Shape) -> int ensures result >= 0 = area(d) * 2

// A mixed array: a[i] is read in place (area borrows it).
fn total(a: &arr(dyn Shape, n)) -> (r: int) requires n <= 1000 ensures r >= 0 {
  var s = 0;
  for i in 0..n invariant 0 <= s && s <= 1_000_000 * i {
    s = s + area(a[i]);
  }
  s
}

fn main() {
  // no value fills every slot: start empty and push
  var a = arr_empty[T = dyn Shape](2);
  // dyn Shape(x) packs (moves) x; trait objects are linear: free them
  a = arr_push(a, dyn Shape(rect_new(2, 3)));
  a = arr_push(a, dyn Shape(4));
  println(total(a));  // 10
  let d = dyn Shape(rect_new(1, 5));
  println(twice(d));  // 10
  free(d);
  free(a);
}
```

Only object-safe traits make trait objects: each method takes `Self`
once, as its first parameter (`s: &Self` borrows the object, `s: Self`
uses it up), with no other `Self` in parameters or result. A trait
object has its trait's (and supertraits') methods and nothing else: no
`==`, `print`, `match` or copying; it satisfies its trait as a bound
(`fn f[T: Shape](x: &T)` takes `&dyn Shape`) and can be a record field,
an enum payload, a type argument (`option[dyn Shape]`) or an array
element (`arr(dyn Shape, n)`, built with `arr_empty`/`arr_push`, changed
with `replace`), but not a channel message.

### Methods that share a name

Functions of different `impl T` blocks, and methods of different traits,
may have the same name. A call picks the one whose receiver fits the
first argument's type; `T.name(args)` or `Trait.name(args)` (every
argument written, the receiver too) names one. Only methods share: a
plain `fn` of the same name is an error.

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

fn sizes(b: bool, n: int) -> int = size(b) + Length.size(n) + Weight.size(n)
```
