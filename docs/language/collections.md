# Collections

Tygin's standard collections are ordinary Tygin code in `std/`,
verified like any program: a growable vector, an ordered map, an
ordered set, a double-ended queue, a hash map and a slot map (a store
whose objects are named by handles). Lookups that may find nothing
give the built-in [`option[T]`](errors.md) (`None` / `Some(value)`). Import the ones you need
(`import "std/vec"`: the standard library, found wherever your file is) instead of hand-rolling arrays with a
length. `std/iter` walks any of them as an [iterator](iterators.md)
(`iter_vec`, `iter_map_keys`, `iter_set`, ...):

| Module | Type | What |
|---|---|---|
| `std/vec.tgn` | `vec[T](n, c)` | growable vector: `n` elements, capacity `c`; also of records and texts |
| `std/map.tgn` | `map[K, V](n)` | ordered map: `n` entries with distinct keys, sorted, binary search; keys also texts and records, values of any type |
| `std/set.tgn` | `set[T](n)` | ordered set of `n` elements (also texts and records), on top of `map` |
| `std/deque.tgn` | `deque[T](n, f)` | double-ended queue: two stacks; also of records and texts |
| `std/hashmap.tgn` | `hashmap[K, V](n, c)` | hash map: `n` dense entries behind an index table of `c` slots, open addressing; keys need the trait `Hash` (`std/hash.tgn`), also texts and records; values of any type |
| `std/slotmap.tgn` | `slotmap[T](n, c)` | slot map: `n` dense values in `c` slots, named by copyable handles that go stale when their value is removed; values of any type |

Every library file is checked in the default `check` overflow mode,
so no library arithmetic overflows: capacities are bounded in the type's invariant
(`vec`, `map`, `set` and `deque` at most 2^48,
`hashmap` at most 2^40, `slotmap` at most 2^32 slots). A collection that is full at its maximum capacity stops the
program with an error when it would grow; no machine holds that many
elements.

```tygin
import "std/vec"
import "std/set"

fn main() {
  var v = vec_new(0);
  for i in 0..10 invariant v.n == i {
    v = vec_push(v, i * i);
  }
  println(vec_get(v, 3));  // 9: 3 < 10 is proved from v.n == 10
  free(v);

  var s = set_new(0);
  for i in 0..20 invariant true {
    s = set_add(s, i % 3);
  }
  println(set_size(s));    // 3
  println(set_has(s, 2));  // true
  free(s);
}
```

## How they work

Every collection is a [record](records.md) that owns its arrays, so it
is **linear**: it is used exactly once. The functions that change its
size take it by value and give it back, and a `var` holds it across a
loop ([Records in `var`](loops.md#records-in-var)):

```
v = vec_push(v, x);           // the old v is used up, the new one refills the var
let (x, rest) = vec_pop(v);   // a result and the rest
free(v);                      // forgetting this is "'v' is never used up"
```

Functions that only read or write elements in place borrow it
(`vec_get(v, i)`, `vec_set(v, i, x)`, `map_has(m, k)`), so `v` is still
yours afterwards.

The indices are part of the type: `vec[int](n, c)` has `n` elements
and room for `c`, with `0 <= n <= c` and `c > 0`. Inside a loop
invariant, `assert` or `decreases`, `v.n` names the length of a `var`
or parameter `v` (`m.n`, `s.n`, `d.n` likewise). A `map[K, V](n)` and a
`set[T](n)` have only their size as an index: their arrays hold exactly
the entries. Signatures write the
indices like any record: `fn total(v: &vec[int](n, c)) -> int`, or leave
them out to mean "some": `fn make() -> vec[int]`. A result whose size
is computed uses `_` for the capacity: `-> vec[T](n + 1, _)`.

The element types are those an array can hold, with the bounds each
collection needs, declared on the types themselves (`type map[K: Ord,
V: type]`): `Copy` for the functions that copy elements and values
(int, nat, bool, str, float, simple enums), `Ord` for map keys and set
elements (int, nat, float, simple enums by declaration order, texts by
their bytes, and records whose fields all have an order, field by
field; see [Generics](generics.md#bounds)), `Hash + Eq` for hash map
keys (int, bool, texts, `option[T]`, and enums and records with an
`impl Hash`; see [Traits](traits.md)). `vec`, `deque`, and map and
hash map values also hold records, texts and linear enums
([below](#vectors-of-records-and-texts)), map and hash map keys and set
elements texts and records; rows of arrays are elements of a `vec`
only.

Some constructors take a *fill* value (`vec_new(0)`, `map_new(0, "")`,
`set_new(0)`): it fixes the element type, so `vec_new("")` is a
`vec[str]`; it is dropped. The `_empty` constructors name the types
instead and need no value: `vec_empty[T = order]()`, `map_empty[K =
text, V = int]()`, `set_empty[T = text]()`, `hashmap_empty[K = text, V
= int]()`.

## `vec`: growable vectors

| Function | Type | Notes |
|---|---|---|
| `vec_new(fill)` | `-> vec[T](0, 8)` | empty, room for 8 (`T: Copy`) |
| `vec_with(cap, fill)` | `-> vec[T](0, cap)` | requires `0 < cap <= 2^48` (the largest capacity, which keeps sizes in int64; `T: Copy`) |
| `vec_empty[T = E]()` | `-> vec[E](0, 8)` | empty, any element type, no fill |
| `vec_empty_with[T = E](cap)` | `-> vec[E](0, cap)` | requires `0 < cap <= 2^48` |
| `vec_push(v, x)` | `vec[T](n, c), T -> vec[T](n + 1, _)` | moves `x` in; doubles the room when full (amortized O(1)) |
| `vec_pop(v)` | `vec[T](n, c) -> (T, vec[T](n - 1, c))` | requires `n > 0`; moves the last element out |
| `vec_try_pop(v)` | `vec[T](n, c) -> (option[T], vec[T](m, c))` | `None` and `m == 0` when empty, else `Some` and `m == n - 1` |
| `vec_replace(v, i, x)` | `&vec[T](n, c), int, T -> T` | swaps `x` in, gives the old element; requires `0 <= i < n`; for records, texts and linear enums |
| `vec_get(v, i)` | `&vec[T](n, c), int -> T` | requires `0 <= i < n` |
| `vec_try_get(v, i)` | `&vec[T](n, c), int -> option[T]` | `Some` exactly when `0 <= i < n` |
| `vec_set(v, i, x)` | `&vec[T](n, c), int, T` | in place; requires `0 <= i < n` |
| `vec_last(v)` | `&vec[T](n, c) -> T` | requires `n > 0` |
| `vec_len(v)`, `vec_cap(v)` | `-> int(n)`, `-> int(c)` | |
| `vec_find(v, x)` | `&vec[T](n, c), &T -> int` | first index of `x` or `-1` (`T: Eq`) |
| `vec_clear(v)` | `vec[T](n, c) -> vec[T](0, c)` | frees the elements, keeps the capacity |
| `vec_map(v, f)` | `&vec[T](n, c), fn(T) -> T` | replaces each `x` by `f(x)` in place ([function values](functions.md)) |
| `vec_sort_by(v, before)` | `&vec[T](n, c), fn(T, T) -> bool` | stable insertion sort with a comparator; nothing proved about the order |

The functions know lengths, and where the elements' contents are
tracked (`vec[int]`, `nat`, `u8` .. `i32`, `bool`, floats and simple enums) they
also say what the elements are, in terms of the field `v.data` (an
`arr(T, n)` of exactly the elements), with
[`same_value`](floats.md#float-arrays) for `==`, so that NaN is kept too, and
the same for the fields of records and extern structs (`v.data[i].x`) and the
elements of arrays (`v.data[i][j]`). At strs, texts and enums with payloads
these clauses are dropped
([contents specs in generics](generics.md#contents-specs-in-generic-code)) and
only lengths are proved (for texts and arrays each element's
length: `vec_push`, `vec_pop`, `vec_try_pop` and `vec_replace` state
`len(v.data[i])` and the length of what goes in or comes out, so
`len(x)` after `vec_pop` is the length the text had when pushed):

| Function | Guarantees (tracked contents) |
|---|---|
| `vec_push(v, x)` | `r.data[n] == x`, and `r.data[k] == v.data[k]` for `k < n` |
| `vec_pop(v)` | the result is `v.data[n - 1]`; the rest keep their contents |
| `vec_try_pop(v)` | the rest keep their contents; `o.value == v.data[n - 1]` when `n > 0` |
| `vec_get(v, i)`, `vec_last(v)` | the result is `v.data[i]` (`v.data[n - 1]`) |
| `vec_try_get(v, i)` | `o.value == v.data[i]` when `0 <= i < n` |
| `vec_set(v, i, x)` | `v.data == old(v.data)[i := x]` |
| `vec_replace(v, i, x)` | the result is `old(v.data)[i]`, and `v.data == old(v.data)[i := x]` |
| `vec_find(v, x)` | `v.data[r] == x` when `r >= 0`, and no element before `r` (none at all when `r < 0`) is `x` |

`o.value` is the value inside a `Some` (see
[the value inside `Some`](#the-value-inside-some)).

```tygin
import "std/vec"

// The squares 0, 1, 4, ...: the loop invariant says what is inside,
// and the 'ensures' passes it on.
fn squares(k: nat) -> (r: vec[int](k, _))
  requires k <= 1000000
  ensures forall j :: 0 <= j && j < k ==> r.data[j] == j * j
{
  var v = vec_new(0);
  for i in 0..k
    invariant v.n == i && (forall j :: 0 <= j && j < i ==> v.data[j] == j * j)
  {
    v = vec_push(v, i * i);
  }
  v
}

fn main() {
  let v = squares(5);
  let x = vec_get(v, 4);
  assert x == 16;
  vec_set(v, 0, 7);
  assert v.data[0] == 7 && v.data[1] == 1;
  println(x);
  free(v);
}
```

### Vectors of records and texts

A `vec[order]`, `vec[text]` or `vec[arr(int)]` holds the records, texts or arrays themselves.
They are linear, so they move in (`vec_push`) and out (`vec_pop`,
`vec_try_pop`, `vec_replace`) and are read **in place** through
`v.data`, which is an `arr(order, n)` of exactly the elements
([Arrays of records and texts](arrays.md#arrays-of-records-and-texts)):
`v.data[i].price` reads a field, `f(v.data[i])` lends one to a `&`
parameter, `println(v.data[i])` shows it. Each read knows the record's
invariant, not which indices it had when it was pushed. The functions
that copy an element (`vec_get`, `vec_set`, `vec_last`, `vec_new`, ...)
need `T: Copy`; `free(v)` and `vec_clear(v)` free the elements. An
element is also written in place: `v.data[i].price = 5` assigns a field
(the record's invariant is proved for the new value) and
`v.data[i].items[k] = x` writes an array inside it
([Assigning fields](records.md#assigning-fields)).

```tygin
import "std/vec"

type order(p) requires p >= 0 {
  id: int,
  price: int(p),
}

impl order {
  fn new_order(id: int, price: nat) -> order(price) =
    order { id: id, price: price }
}

// 'checked': the sum may overflow, so '+' is tested at run time.
checked fn main() {
  var v = vec_empty[T = order]();
  for i in 0..20 invariant v.n == i {
    v = vec_push(v, new_order(i, 5 * i));
  }
  var sum = 0;
  for i in 0..vec_len(v) invariant v.n == 20 && sum >= 0 {
    sum = sum + v.data[i].price;  // price >= 0: the invariant of each read
  }
  println(sum);         // 950
  v.data[3].price = 0;  // in place: the new price keeps p >= 0
  let first = vec_replace(v, 0, new_order(99, 1));
  free(first);
  let (last, rest) = vec_pop(v);
  println(last);  // order { id: 19, price: 95 }
  free(last);
  free(rest);  // frees the 19 orders left

  var words = vec_empty[T = text]();
  words = vec_push(words, text_of("tygin"));
  println(len(words.data[0]));  // 5
  free(words);
}
```

## `map`: ordered maps

Keys are kept sorted in one array and values in another, both of
exactly the `n` entries, so a lookup is a binary search (O(log n)) and
an insert or removal shifts the entries after it (O(n)). Walking the
map by index gives the keys in increasing order.

A key is **moved in** by `map_insert`/`map_put` (if the map has an equal
key already, the new one is dropped); every lookup and removal
**borrows** the key it looks for (`&K`). For copyable keys that changes
nothing at the call (`map_has(m, 7)`: an `&int` parameter takes an int);
a text key is lent (`map_has(m, t)`, `t` stays yours).

| Function | Type | Notes |
|---|---|---|
| `map_new(k0, v0)` | `-> map[K, V](0)` | `k0` and `v0` name the types (both dropped) |
| `map_empty[K = text, V = order]()` | `-> map[K, V](0)` | any key and value types |
| `map_insert(m, k, v)` | `map[K, V](n), K, V -> map[K, V](p)` | sets or adds; `n <= p <= n + 1`, `p > 0`; `p == n` exactly when `k` was there |
| `map_remove(m, k)` | `map[K, V](n), &K -> map[K, V](p)` | `p == n` or `p == n - 1`, the latter exactly when `k` was there; drops the key and value |
| `map_get(m, k)` | `&map[K, V](n), &K -> option[V]` | `None` exactly when `k` is missing |
| `map_get_or(m, k, d)` | `&map[K, V](n), &K, V -> V` | `d` when `k` is missing |
| `map_has(m, k)` | `-> bool` | `map_in_keys(m.keys, n, k)` |
| `map_size(m)` | `-> int(n)` | |
| `map_key(m, i)`, `map_val(m, i)` | `&map[K, V](n), int -> K` / `V` | the `i`-th entry in key order; requires `0 <= i < n` (`K: Copy` / `V: Copy`; else read `m.keys[i]`, `m.vals[i]` in place) |
| `map_find(m, k)` | `-> int` | where `k` is or would go: `0 <= i <= n` |
| `map_index(m, k)` | `&map[K, V](n), &K -> int` | the index of `k` (then `m.keys[i] == k`), or `-1` when `k` is missing |
| `map_put(m, k, v)` | `map[K, V](n), K, V -> (option[V], map[K, V](p))` | moves `k` and `v` in; gives back the value `k` had (`None` exactly when `k` is new) |
| `map_take(m, k)` | `map[K, V](n), &K -> (option[V], map[K, V](p))` | moves the value of `k` out and drops the entry (`None` and `p == n` when `k` is missing); for int, bool, float and simple-enum values `o.value` is the value `k` had (for texts and arrays its length, `len(o.value)`), and the other keys keep theirs |
| `map_take_entry(m, k)` | `map[K, V](n), &K -> (option[K], option[V], map[K, V](p))` | moves the stored key and value out |

`map_insert`, `map_get`, `map_get_or` and `map_val` copy values, so they
need `V: Copy`, and `map_key` needs `K: Copy`; the others work for
every key and value type (`free(x)` drops a value of any type, so the
library drops a key or value it no longer needs whatever it is).

```tygin
import "std/map"

enum Fruit { Apple, Pear, Plum }

fn main() {
  var stock = map_new(Apple, 0);
  stock = map_insert(stock, Plum, 4);
  stock = map_insert(stock, Apple, 2);
  let pears = map_get_or(stock, Pear, 0);
  stock = map_insert(stock, Pear, pears + 1);
  for i in 0..map_size(stock) invariant true {
    print(map_key(stock, i));  // Apple, Pear, Plum: sorted
    print(" ");
    println(map_val(stock, i));
  }
  match map_get(stock, Plum) {
    Some(k) => println(k),
    None => println("none"),
  }
  free(stock);
}
```

The size facts protect users: after a `map_remove` the map may be
empty, so reading `map_key(m, 0)` needs a test first:

```
error: precondition of 'map_key' may not hold
  = 'map_key' (std/map.tgn:354) requires 0 <= i && i < n
  = cannot prove: 0 < m.n
  = counterexample: m.n = 0
```

### Maps of records and texts

The values of a map may be records and texts (`map[int, order]`,
`map[Fruit, text]`): they are moved in by `map_put` and out by
`map_take`, and in between they live in `m.vals`, an `arr(V, n)` of
exactly the values in key order. `map_index` finds a key's index, and
`m.vals[i]` is then read, lent (`f(m.vals[i])`) or changed in place
(`m.vals[i].price = 5`, `replace(m.vals, i, v)`). Keys may be texts and
records too ([below](#maps-and-sets-keyed-by-texts-or-records)).

```tygin
import "std/map"

type order(p) requires p >= 0 {
  id: int,
  price: int(p),
}

impl order {
  fn new_order(id: int, price: nat) -> order(price) =
    order { id: id, price: price }
}

// drop frees an order that may be there.
fn drop(o: option[order]) {
  match o {
    Some(x) => free(x),
    None => {}
  }
}

fn main() {
  var book = map_empty[K = int, V = order]();
  for i in 0..5 invariant true {
    let (old, b) = map_put(book, 10 - i, new_order(i, 3 * i));
    book = b;
    drop(old);  // None: every key is new
  }
  let i = map_index(book, 8);
  if i >= 0 {
    book.vals[i].price = 100;  // in place
    println(book.vals[i]);     // order { id: 2, price: 100 }
  }
  let (o, rest) = map_take(book, 9);
  println(o);  // Some(order { id: 1, price: 3 })
  drop(o);
  println(map_size(rest));  // 4
  free(rest);               // frees the orders left
}
```

### What a map promises about its contents

For **int keys** (and `nat`, `u8` .. `i32`) the map's contents are
specified, in terms of its key array `m.keys` and two spec fns from
`std/map.tgn`:

```
spec fn map_sorted_keys(a: arr(int), n: int) -> bool   // the first n keys strictly increase
spec fn map_in_keys(a: arr(int), n: int, k: int) -> bool   // k is one of the first n keys
```

- The type's invariant includes `map_sorted_keys(keys, n)`: the keys
  are strictly sorted, hence distinct, and every map value is known to
  be so (`map_key(m, i) < map_key(m, i + 1)` is proved, and
  `map_key(m, i)` is `m.keys[i]`).
- `map_insert(m, k, v)` makes `k` a key (`map_in_keys(r.keys, p, k)`),
  keeps every key it had, and has `r.keys[i] == k && r.vals[i] == v`
  at some index `i`; `map_remove(m, k)` makes `!map_in_keys(r.keys, p,
  k)` and keeps every other key. Both keep the value of every other
  key. Each also says whether the size changed: `map_in_keys(m.keys,
  n, k) == (p == n)` for an insert.
- `map_has(m, k)` is `map_in_keys(m.keys, n, k)`; `map_get(m, k)` is
  `None` exactly when it is false, and its `Some` holds the value
  stored with `k` (for int, bool, float and simple-enum values; below);
  `map_get_or(m, k, d)` is that value, or `d` when `k` is missing.

So a value written is the value read back, as a proof rather than a
test:

```tygin
import "std/map"

fn main() {
  let m = map_insert(map_insert(map_new(0, 0), 3, 30), 7, 70);
  let got = map_get_or(m, 7, 0);
  assert got == 70;
  let m2 = map_remove(m, 7);
  let gone = map_has(m2, 7);
  let kept = map_has(m2, 3);
  assert !gone && kept && m2.n == 1;
  println(got);
  free(m2);
}
```

#### The value inside `Some`

A contract names the value inside an `option`'s `Some` as `o.value`
(the payload field of `enum option[T] { None, Some(value: T) }`): for
an `option[int]`, `option[bool]` or `option[Color]` it is the payload's
value, meaningful when `o != None`. For an extern struct name a field,
`o.value.x`, or the whole struct in `same_value(o.value, s)`. `map_get`,
`vec_try_get`, `vec_try_pop`, `slotmap_get` and `hashmap_get` state it,
so a `match` on their result knows what its `Some` arm binds:

```tygin
import "std/map"

fn main() {
  let m = map_insert(map_insert(map_new(0, 0), 3, 30), 7, 70);
  match map_get(m, 3) {
    Some(v) => {
      assert v == 30;  // proved: the value stored with 3, kept by the second insert
      println(v);
    }
    None => {
      assert false;  // proved unreachable: 3 is a key
    }
  }
  free(m);
}
```

Any generic enum's payload fields work this way in contracts
(`ensures r != Nothing ==> r.value == x`), when the payload is an int,
bool, float, extern struct or simple enum in that instance (an array or text payload
means its contents, as for any payload array). For other payloads (a
record, an archetype in a bounded generic's own check) such a clause is
dropped in generic code and an error elsewhere ("'o.value' is a payload
with no static value here"); outside generic code name a part of the
record, `o.value.n` ([Payload scalars](enums.md#payload-scalars)).

For **text and array values** the collections state the *length*:
`len(o.value)` is the length of the text or array inside `Some`.
`vec_push`, `vec_pop`, `vec_try_pop` and `vec_replace` keep the lengths
of the elements (`len(v.data[i])`); `map_put` records the length of the
value it moves in, `map_take` and `map_put` give it back
(`len(o.value) == len(m.vals[i])` for the key's index `i`), and every
other key keeps its value's length; `hashmap_insert`, `hashmap_put` and
`hashmap_take` do the same (with `hashmap_index` to find the entry). So
an array taken back out of a map can be indexed without a check:

```tygin
import "std/map"

fn main() {
  let (o1, m1) = map_put(map_empty[K = int, V = arr(int)](), 1, arr_new(16, 0));
  free(o1);
  let (o2, m2) = map_put(m1, 2, arr_new(4, 0));
  free(o2);
  let (o, m3) = map_take(m2, 1);
  match o {
    Some(a) => {
      a[15] = 1;  // proved in bounds: a has the 16 elements it went in with
      println(a[15]);
      free(a);
    }
    None => {}
  }
  free(m3);
}
```

The contents of such a value are not stated (`o.value == m.vals[i]` is
dropped for them): see the limitations below. The length clauses are
stated per index of a key, so they hold for int, bool and simple-enum
keys (with text or record keys, whose comparisons are not static, they
are dropped like the other key clauses).

A loop that builds a map states what it knows in its invariant with
`map_in_keys` over the `var`'s fields (`examples/collection_specs.tgn`):

```
var s = set_new(0);
for i in 0..n invariant forall j :: 0 <= j && j < i ==> map_in_keys(s.items.keys, s.n, a[j]) {
  s = set_add(s, a[i]);
}
```

**Simple-enum keys** work the same way: the contents of an enum array
are its tags, ordered like `<` orders the enum, so a `map[Color, int]`
or `set[Color]` proves membership and sortedness as an int-keyed one
does (`examples/enum_contents.tgn`):

```tygin
import "std/map"

enum Color { Red, Green, Blue }

fn main() {
  var m = map_new(Red, 0);
  m = map_insert(m, Blue, 3);
  m = map_insert(m, Red, 1);
  let has = map_has(m, Blue);
  assert has;  // proved: Blue was inserted
  m = map_remove(m, Red);
  let gone = map_has(m, Red);
  assert !gone;  // proved: Red was removed
  println(map_get_or(m, Blue, 0));
  free(m);
}
```

For **other key types** (texts, records; a `map` with float keys does
not verify at all) and for values (strs, texts, records) other
than ints, bools, floats, extern structs and simple enums, these clauses say nothing: their
arrays' contents
are not tracked, so in those instances of the generic functions the
clauses are dropped (see [Generics](generics.md#contents-specs-in-generic-code)).
A `map[text, int]` still proves its sizes, and `map_has` still answers
correctly at run time, but `assert map_has(...)` cannot be proved
there.

## `set`: ordered sets

A `set[T](n)` is a `map[T, bool]` inside: the same costs, elements in
increasing order by index (`s.items.keys[i]`). `set_add` moves its
element in; `set_has` and `set_remove` borrow theirs.

| Function | Type | Notes |
|---|---|---|
| `set_new(fill)` | `-> set[T](0)` | `fill` names the element type (dropped) |
| `set_empty[T = text]()` | `-> set[T](0)` | any element type |
| `set_add(s, x)` | `set[T](n), T -> set[T](p)` | `n <= p <= n + 1`, `p > 0`; `x` a member, the others kept |
| `set_remove(s, x)` | `set[T](n), &T -> set[T](p)` | `p == n` or `p == n - 1`; `x` not a member, the others kept |
| `set_has(s, x)` | `&set[T](n), &T -> bool` | `map_in_keys(s.items.keys, n, x)` |
| `set_size(s)` | `-> int(n)` | |
| `set_at(s, i)` | `&set[T](n), int -> T` | the `i`-th smallest (`s.items.keys[i]`); requires `0 <= i < n` (`T: Copy`) |

As for maps, membership is specified for int elements: the set's
members are `s.items.keys[0 .. n)`, strictly increasing (the set's
invariant), and `map_in_keys(s.items.keys, n, x)` says that `x` is one.

## `deque`: double-ended queues

Two stacks: the front half (its first element on top) and the back half
(its last element on top). A push at either end is an `arr_push`
(amortized O(1)); a pop takes from its own half, and when that one is
empty it first moves half of the other over, so pops are amortized O(1)
too. No slot is ever empty, so a deque holds any element type, records
and texts too, and needs no fill value. `deque[T](n, f)` holds `n`
elements, `f` of them in the front half (an index you rarely need:
write `deque[T](n, f)` in a signature and leave `f` free).

| Function | Type | Notes |
|---|---|---|
| `deque_new(fill)` | `-> deque[T](0, 0)` | `fill` names the element type (`T: Copy`) |
| `deque_empty[T = order]()` | `-> deque[T](0, 0)` | any element type |
| `deque_push_back(d, x)`, `deque_push_front(d, x)` | `deque[T](n, f), T -> deque[T](n + 1, _)` | `x` moved in |
| `deque_pop_front(d)`, `deque_pop_back(d)` | `deque[T](n, f) -> (T, deque[T](n - 1, _))` | require `n > 0`; the element moved out |
| `deque_get(d, i)` | `&deque[T](n, f), int -> T` | `i`-th from the front (`T: Copy`); requires `0 <= i < n` |
| `deque_at(d, i)` | `&deque[T](n, f), int -> (bool, int)` | where the `i`-th is: `(true, j)` for `d.front[j]`, `(false, j)` for `d.back[j]`, read or written in place |
| `deque_front(d)`, `deque_back(d)` | `&deque[T](n, f) -> T` | require `n > 0` (`T: Copy`) |
| `deque_len(d)` | `-> int(n)` | |

```tygin
import "std/deque"

// The sum of the last three values seen, with a sliding window.
// 'checked': the running total may overflow, so it is tested at run time.
checked fn main() {
  var win = deque_new(0);
  var total = 0;
  for i in 1..10 invariant win.n <= 3 {
    win = deque_push_back(win, i);
    total = total + i;
    if deque_len(win) > 3 {
      let (old, w) = deque_pop_front(win);
      total = total - old;
      win = w;
    }
  }
  println(total);  // 24
  free(win);

  var jobs = deque_empty[T = text]();
  jobs = deque_push_back(jobs, text_of("build"));
  jobs = deque_push_front(jobs, text_of("fetch"));
  let (first, rest) = deque_pop_front(jobs);
  println(first);  // fetch
  free(first);
  free(rest);
}
```

## Maps and sets keyed by texts or records

Texts have `Ord` (their bytes, a proper prefix first: `"ab" < "b"`),
and so do records whose fields all have one (compared field by field,
in declaration order), so the same `map` and `set` hold them as keys.
Keys are moved in (and dropped when their entry goes, or at once when
an equal key was already there); lookups borrow the key they look for.
Their contents are not tracked, so only sizes are specified. Keys are
read in place: `m.keys[i]`, `s.items.keys[i]`; `map_take_entry` gives
the stored key back.

```tygin
import "std/map"
import "std/set"

type pt {
  x: int,
  y: int,
}

impl pt {
  fn pt_new(x: int, y: int) -> pt = pt { x: x, y: y }
}

fn main() {
  var seen = set_empty[T = text]();
  seen = set_add(seen, text_of("pear"));
  seen = set_add(seen, text_of("fig"));
  seen = set_add(seen, text_of("pear"));  // already there: dropped
  for i in 0..set_size(seen) invariant true {
    println(seen.items.keys[i]);  // fig, pear
  }
  var ages = map_empty[K = text, V = int]();
  ages = map_insert(ages, text_of("ada"), 36);
  let k = text_of("ada");
  match map_get(ages, k) {
    Some(n) => println(n),  // 36
    None => println("none"),
  }
  free(k);
  free(ages);
  free(seen);

  var names = map_empty[K = pt, V = text]();
  let (o, m) = map_put(names, pt_new(1, 2), text_of("a"));
  free(o);  // None: the key is new
  let q = pt_new(1, 2);
  let i = map_index(m, q);
  if i >= 0 {
    println(m.vals[i]);  // a
  }
  free(q);
  free(m);
}
```

## `hashmap`: hash maps

The entries are dense: `m.keys` and `m.vals` hold exactly the `n` keys
and values (in no particular order), behind an index table of `c`
slots (open addressing with linear probing; each slot is empty, a
removed mark, or the number of an entry). Removing an entry marks its
slot removed, which lookups step over and inserts reuse, and moves the
last entry into its place; the table is rebuilt (twice as large, or as
large when most slots are marks) before it gets half full, so inserts
and lookups take O(1) expected time. Keys need `Hash + Eq`:
`std/hash.tgn` (imported by `hashmap.tgn`) has the trait and impls for
`int`, `u64`, `i128`, `bool`, `text` and `option[T]`; give your own key types
(enums, records) an `impl Hash`. Values may be of any type.

Like `map`, a hash map moves keys and values in and lends what it
holds: `hashmap_insert(m, k, v)` moves `k` and `v` in (and drops the
old value, and the new `k`, when the key was there), lookups and
removals borrow the key they look for (`hashmap_has(m, t)` with a text
`t`; an int key is passed as it is, `hashmap_has(m, 7)`),
`hashmap_put` gives back the value it replaces, `hashmap_take` moves a
value out, `hashmap_take_entry` the key and the value, and
`hashmap_index(m, k)` finds the entry `i` of a key so that `m.vals[i]`
is read, lent or changed in place (`m.keys[i]` is its key). The
functions that copy a value out (`hashmap_get`, `hashmap_get_or`,
`hashmap_val`) need `V: Copy`; `hashmap_key` needs `K: Copy`. To walk a
map, visit its entries: `for i in 0..hashmap_size(m) { .. m.keys[i] ..
m.vals[i] .. }`.

```tygin
import "std/hashmap"

type account(b) requires b >= 0 {
  owner: text,
  balance: int(b),
}

impl account {
  fn open(owner: text, b: nat) -> account(b) =
    account { owner: owner, balance: b }
}

fn main() {
  var count = hashmap_empty[K = text, V = int]();
  count = hashmap_insert(count, text_of("pear"), 1);
  count = hashmap_insert(count, text_of("fig"), 4);
  let pear = text_of("pear");
  println(hashmap_get_or(count, pear, 0));  // 1
  count = hashmap_remove(count, pear);
  println(hashmap_has(count, pear));  // false
  free(pear);
  free(count);

  var accounts = hashmap_empty[K = int, V = account]();
  accounts = hashmap_insert(accounts, 17, open(text_of("ann"), 50));
  let i = hashmap_index(accounts, 17);
  if i >= 0 {
    accounts.vals[i].balance = 80;    // in place
    println(accounts.vals[i].owner);  // ann
  }
  let (o, rest) = hashmap_take(accounts, 17);
  match o {
    Some(a) => {
      println(a.balance);  // 80
      free(a);
    }
    None => {}
  }
  free(rest);
}
```

Every `impl Hash` must make equal keys hash alike, and the checker
proves it from two rules (a trait's contract cannot state it, since it
cannot speak about two `Self` values):

- **`hash` is deterministic**: its body, and everything it may call,
  computes only from its arguments: no input, clocks, random numbers,
  files, sockets, channels or `select`, no `extern fn` and no call
  through a function value. Tygin has no global state, so equal
  arguments then give equal hashes.
- **the key type holds no float**: for every other type `Eq` accepts,
  `==` is equality of the values (ints, bools, simple enums, texts,
  records and enums field by field). Floats break it (`0.0 == -0.0`,
  yet `float_to_text` tells them apart), so `impl Hash for` a float or
  a type holding one is an error.

```
error: this Hash impl may not be deterministic: it calls 'now_ms', whose result does not depend on its arguments alone
  = reached from the impl at line 12 through mix -> salt
```

### Keys from outside

A server that puts names or ids from requests into a hash map must not let
the sender choose keys that all land in one slot: each insert would then walk
past all the others. The hashes of `std/hash` depend on `hash_seed()`, a
random number that is drawn once per run of the program:

- texts hash with SipHash-1-3, made for this: who does not know the seed
  cannot choose texts that meet;
- `int`, `u64` and `i128` go through a cheaper mixer. Any regular pattern
  (packed ids, multiples of 1024) spreads evenly, but it is not a
  cryptographic hash.

So a hash is another number in the next run: do not store or print one. The
order of a map's entries does not depend on it.

In your own `impl Hash`, start from the hash of the parts, `hash(r.name)` or
`hash(r.id)`, and not from the number itself: with `= r.id`, keys that are
multiples of a large power of two share a slot. `hash_seed()` itself is allowed there,
being the same at every call. For an enum of a few variants a constant for
each is fine.

### What a hash map proves

For **int keys** (and `nat`, `u8` .. `i32`, `u64`, `i128`), **bool keys** and
**simple-enum keys** the contents are specified as two functions of the
entry arrays:

- `hashmap_dom(m.keys, n)`: the set of keys, an array indexed by key
  (`dom[k]` is true when `k` is a key); `hashmap_in(m.keys, n, k)` is
  `dom[k]`.
- `hashmap_at(m.keys, m.vals, n)`: the value of each key (`at[k]`,
  meaningful when `k` is a key), for int, bool, float, extern struct
  (without a `str`) and simple-enum values.

`hashmap_at` is a [generic spec fn](specs.md#generic-spec-fns-and-lemmas)
over the type of the values. The keys are `arr(int)` contents; at a bool
key type each bool reads as 0 or 1 (in an instance of a generic the checker
converts bool contents passed for int contents, a bool index and the
sides of `==`), which means the same thing, so a `hashmap[bool, V]`
proves what one with int keys does.

`hashmap_insert` gives `dom(r) == dom(m)[k := true]`, `at(r)[k] == v`
and the old value for every other key; `hashmap_remove` gives `dom(r)
== dom(m)[k := false]` and keeps the values of the keys left; both
say whether the size changed (`(p == n) == dom(m)[k]` for an insert,
`(p == n - 1) == dom(m)[k]` for a removal), so sizes are exact;
`hashmap_has`, `hashmap_index` and `hashmap_get` (`Some` or not) answer
`dom(m)[k]`, and `hashmap_get`'s `Some` holds `at(m)[k]` (`o.value`), so
do `hashmap_put`'s and `hashmap_take`'s for the value they give back;
`hashmap_get_or` gives `at(m)[k]` for a key and `d` otherwise;
`hashmap_new` and `hashmap_empty` have no keys; `hashmap_key(m,
i)`/`hashmap_val(m, i)` give an entry's key and its value. These are
quantifier-free facts about two arrays, so a program reasons about keys
without looking at the table, and a wrong claim gets a counterexample:

```tygin
import "std/hashmap"

fn swap_values(m: hashmap[int, int](n, c), a: int, b: int) -> int
  requires a != b
{
  let m1 = hashmap_insert(m, a, 10);
  let m2 = hashmap_insert(m1, b, 20);
  let x = hashmap_get_or(m2, a, 0);
  assert x == 10;  // without 'a != b' this fails: x may be 20
  let m3 = hashmap_remove(m2, a);
  let gone = hashmap_has(m3, a);
  let kept = hashmap_get_or(m3, b, 0);
  assert !gone && kept == 20;
  free(m3);
  x
}

fn main() {
  println(swap_values(hashmap_new(0, 0), 1, 2));  // 10
}
```

In a loop over a `var` map, `h.n` names its size:
`invariant forall j :: 0 <= j && j < i ==> hashmap_in(h.keys, h.n,
a[j])`.

Why the implementation is right: the type's invariant says that the
keys are distinct, that each entry's stored hash is the hash of its
key, that the full slots and the entries correspond one to one (entry
`i` sits in slot `pos[i]`, which holds `i + 1`), and that every slot on
an entry's probe sequence, from the slot of its hash up to the entry's
slot, is full or removed; so a lookup that meets an empty slot has
passed every place its key could be. The hash there is `hash[Self =
K](x)`, the hash as a static function: every `impl Hash` is
deterministic (above), so for int, bool and simple-enum keys each call
of the impl gives `hash[Self = T](x)`, an uninterpreted function of `x`
that specifications may name too. Nothing else is known about it, so no proof depends on what an
impl computes. The table part of the invariant is one uninterpreted
predicate, `hashmap_table_ok`, defined by an axiom that only the
library calls: the work on the table (finding a free slot, rebuilding,
unlinking an entry) is done by functions that are not generic, since
they need only the stored hashes, so a program checks them once. The
table, the stored hashes and the distinct keys are moreover private to
the library: the invariant states them as `hashmap_private() ==> ..`,
where `hashmap_private()` is true by an axiom only the library calls,
so a program's own proofs never see them (they need only `dom` and
`at`), and a wrong claim about several maps in one function gets a
counterexample as fast as one about a single map. The size is the
length of the entry arrays, which is what makes sizes exact.

With str, record or text values, the clauses about the values are dropped
(their contents are not tracked); the key set and the exact sizes stay.
With other key types (records, texts, `option[T]`) the clauses about keys
and values are dropped, and only sizes are proved, and not
exactly: an insert adds at most one entry (`n <= p <= n + 1`), but
"exactly when the key is new" is stated through `dom`. (`hashmap_put`
and `hashmap_take` still say through their `option` whether the key
was there: `(o != None) == (p == n)`.)

| Function | Type | Notes |
|---|---|---|
| `hashmap_empty[K = .., V = ..]()` | `-> hashmap[K, V](0, 8)` | no keys |
| `hashmap_new(k0, v0)` | `K, V -> hashmap[K, V](0, 8)` | `k0`, `v0` give the types (dropped); no keys |
| `hashmap_insert(m, k, v)` | `hashmap[K, V](n, c), K, V -> hashmap[K, V](p, q)` | moves `k`, `v` in; sets or adds; `n <= p <= n + 1`, `p == n` exactly when `dom(m)[k]`; `dom(r) == dom(m)[k := true]`, `at(r)[k] == v`, other values kept |
| `hashmap_put(m, k, v)` | `hashmap[K, V](n, c), K, V -> (option[V], hashmap[K, V](p, q))` | as `hashmap_insert`, giving back the old value (`None` for a new key) |
| `hashmap_remove(m, k)` | `hashmap[K, V](n, c), &K -> hashmap[K, V](p, c)` | `p == n` or `p == n - 1`, `p == n - 1` exactly when `dom(m)[k]`; `dom(r) == dom(m)[k := false]`, values kept |
| `hashmap_take(m, k)` | `hashmap[K, V](n, c), &K -> (option[V], hashmap[K, V](p, c))` | as `hashmap_remove`, moving the value out |
| `hashmap_take_entry(m, k)` | `-> (option[K], option[V], hashmap[K, V](p, c))` | the stored key too |
| `hashmap_index(m, k)` | `&hashmap[K, V](n, c), &K -> int` | the entry of `k` (`m.keys[i] == k`), or -1; `(i >= 0) == dom(m)[k]` |
| `hashmap_get(m, k)` | `&hashmap[K, V](n, c), &K -> option[V]` | `V: Copy`; `Some` exactly when `dom(m)[k]`, holding `at(m)[k]` (`o.value`) |
| `hashmap_get_or(m, k, d)` | `&hashmap[K, V](n, c), &K, V -> V` | `V: Copy`; `at(m)[k]` for a key, `d` when `k` is missing |
| `hashmap_has(m, k)` | `&hashmap[K, V](n, c), &K -> bool` | `dom(m)[k]` |
| `hashmap_size(m)` | `-> int(n)` | |
| `hashmap_key(m, i)`, `hashmap_val(m, i)` | `&hashmap[K, V](n, c), int -> K` / `V` | entry `i`; require `0 <= i < n`; `K: Copy` / `V: Copy` (else read `m.keys[i]`, `m.vals[i]` in place) |

```tygin
import "std/hash"
import "std/hashmap"

enum Fruit { Apple, Pear, Plum }

impl Hash for Fruit {
  fn hash(f: &Fruit) -> int = match f { Apple => 1, Pear => 2, Plum => 3 }
}

// 'checked': the counts may overflow, so '+' is tested at run time.
checked fn main() {
  var seen = hashmap_new(0, 0);
  for i in 0..30 invariant seen.n <= i {
    let k = i * i % 11;
    let c = hashmap_get_or(seen, k, 0);
    seen = hashmap_insert(seen, k, c + 1);
  }
  println(hashmap_size(seen));  // 6: the squares mod 11
  var total = 0;
  for i in 0..hashmap_size(seen) invariant true {
    total = total + hashmap_val(seen, i);  // the entries, in no particular order
  }
  println(total);  // 30
  free(seen);

  var price = hashmap_new(Apple, 0);
  price = hashmap_insert(price, Plum, 3);
  match hashmap_get(price, Plum) {
    Some(p) => println(p),  // 3
    None => println("none"),
  }
  free(price);
}
```

## `slotmap`: objects named by handles

A slot map is a store whose objects are named by small copyable
**handles**: `slotmap_insert` moves a value in and gives its
`slotmap_handle`, and the handle finds the value until it is removed.
From then on the handle is **stale**: `slotmap_has` is false and
`slotmap_get` gives `None`, also after the slot has gone to another
value. So objects can refer to each other without owning each other,
which a linear value cannot do: game entities that aim at each other,
the vertices, edges and faces of a mesh, the nodes of a graph.

```tygin
import "std/slotmap"

type unit_t {
  name: text,
  hp: int,
  target: slotmap_handle[unit_t],
}

impl unit_t {
  fn unit_new(name: str, hp: int) -> unit_t =
    unit_t { name: text_of(name), hp: hp, target: slotmap_none() }
}

fn main() {
  let (ann, m1) = slotmap_insert(slotmap_empty[T = unit_t](), unit_new("ann", 30));
  let (bob, m2) = slotmap_insert(m1, unit_new("bob", 20));
  let i = slotmap_at(m2, ann);  // proved to be in the map: no test
  m2.vals[i].target = bob;      // a handle is a plain value: copy it freely
  let m3 = slotmap_remove(m2, bob);
  let (cat, m4) = slotmap_insert(m3, unit_new("cat", 50));
  println(cat.slot == bob.slot);  // true: the slot is used again
  let j = slotmap_index(m4, ann);
  if j >= 0 {
    println(slotmap_has(m4, m4.vals[j].target));  // false: bob is gone
  }
  for k in 0..slotmap_len(m4) {
    let h = slotmap_handle_at(m4, k);
    println(f"{h.slot} {h.gen} {m4.vals[k].name}");  // 0 1 ann, then 1 2 cat
  }
  free(m4);  // frees the units left
}
```

A handle is an [extern struct](ffi.md#extern-struct) `slotmap_handle[T] {
slot: u32, gen: u32 }`: 8 bytes, compared with `==`, kept in arrays
(`arr_new(n, slotmap_none[T = unit_t]())`), records, enums and other slot maps. `gen`
is the **generation** of the slot: 1 for its first value, one more for
each later one. A lookup compares it with the slot's own.

The values are dense: `m.vals[0 .. n)`, in no particular order, so a walk
is a loop over a packed array and `slotmap_handle_at(m, i)` gives the
handle of `m.vals[i]`. A removal moves the last value into the gap. An
index is therefore good only until the next removal (the checker refuses
one kept longer, unless you prove it is still in range); keep the handle.
To remove while walking, go down, so that the value that moves has been
visited:

```
for i in 0..slotmap_len(m) rev invariant i < m.n {
  if m.vals[i].hp == 0 {
    let (u, rest) = slotmap_take_at(m, i);
    free(u);
    m = rest;
  }
}
```

| Function | Type | Notes |
|---|---|---|
| `slotmap_empty[T = unit_t]()` | `-> slotmap[T](0, 0)` | any value type |
| `slotmap_new(fill)` | `T -> slotmap[T](0, 0)` | `fill` names the type (dropped) |
| `slotmap_insert(m, x)` | `slotmap[T](n, c), T -> (slotmap_handle[T], slotmap[T](n + 1, q))` | moves `x` in, as the last value; amortized O(1) |
| `slotmap_has(m, h)` | `-> bool` | `slotmap_in(m.gens, c, h.slot, h.gen)` |
| `slotmap_index(m, h)` | `-> int` | the index of `h`'s value, or -1; then `m.vals[i]` is read, lent or written in place |
| `slotmap_at(m, h)` | `-> int` | the same for a handle proved to be in the map (after `if slotmap_has(m, h)`): no test is made |
| `slotmap_get(m, h)` | `-> option[T]` | `T: Copy`; `None` exactly when `h` is not in the map |
| `slotmap_set(m, h, x)` | `&slotmap[T](n, c), slotmap_handle[T], T -> bool` | `T: Copy`; false, and nothing written, when `h` is not in the map |
| `slotmap_replace(m, h, x)` | `&slotmap[T](n, c), slotmap_handle[T], T -> T` | swaps `x` in, gives the old value; requires `h` in the map |
| `slotmap_take(m, h)` | `slotmap[T](n, c), slotmap_handle[T] -> (option[T], slotmap[T](p, c))` | moves the value out; `None` and the same map when `h` is not in it |
| `slotmap_remove(m, h)` | `-> slotmap[T](p, c)` | drops the value, if `h` is in the map |
| `slotmap_take_at(m, i)` | `slotmap[T](n, c), int -> (T, slotmap[T](n - 1, c))` | moves `m.vals[i]` out; requires `0 <= i < n` |
| `slotmap_handle_at(m, i)` | `&slotmap[T](n, c), int -> slotmap_handle[T]` | the handle of `m.vals[i]`; requires `0 <= i < n` |
| `slotmap_len(m)` | `-> int(n)` | |
| `slotmap_clear(m)` | `-> slotmap[T](0, c)` | drops all values; every handle given so far is stale; O(n) |
| `slotmap_none()` | `-> slotmap_handle[T]` | `{ slot: 0, gen: 0 }`, never in any map: "no object" |
| `slotmap_same(a, b)` | `-> bool` | the same as `a == b`, as a function |

### What a slot map proves

Two spec fns speak about a handle, given the array of generations
`m.gens` (`m.gens[s]` is the generation of the value in slot `s`, or
minus the last one when the slot is empty):

- `slotmap_in(m.gens, c, h.slot, h.gen)`: `h` names a value of `m`;
- `slotmap_stale(m.gens, c, h.slot, h.gen)`: `h` named one that is gone.

The functions state exactly what happens to `m.gens`, at every value type:
an insert is `r.gens == m.gens[h.slot := h.gen]`, a removal of `h`
`m.gens[h.slot := -h.gen]`, and the others leave it alone. It follows that
after an insert the new handle is in the map, and that it was never given
before (it was neither in the map nor stale); that after a removal the
handle is stale; that every other handle is as it was; and that a stale
handle stays stale through all later inserts, removals and clears. The size is
exact too: `n` goes down by one exactly when the handle was in the map.

The value of a handle is `m.vals[m.pos[h.slot]]`. For int, bool and
simple-enum values the functions state that it is the one put in, and that
inserts, removals and writes through other handles keep it. For texts and
arrays they state its length, for other types nothing, as in a `vec`.

```tygin
import "std/slotmap"

fn main() {
  let (a, m1) = slotmap_insert(slotmap_new(0), 10);
  let (b, m2) = slotmap_insert(m1, 20);
  var m = slotmap_remove(m2, a);
  for i in 0..5
    invariant slotmap_stale(m.gens, m.c, a.slot, a.gen)
    invariant slotmap_in(m.gens, m.c, b.slot, b.gen) && m.vals[m.pos[b.slot]] == 20
  {
    let (_, r) = slotmap_insert(m, i);  // one of them takes a's slot
    m = r;
  }
  let has_a = slotmap_has(m, a);
  assert !has_a;
  match slotmap_get(m, b) {
    Some(x) => {
      assert x == 20;
      println(x);
    }
    None => {
      assert false;  // proved unreachable
    }
  }
  free(m);
}
```

Why it is right: the type's invariant, `slotmap_linked`, says that value
`i` is in slot `ids[i]`, that the slot points back (`pos`) and has a
positive generation, and that the empty slots to use again are listed in
`avail`, each once and none forgotten. So every access is in bounds, and
the only tests at run time are those of the handle: its slot number
against the number of slots, and its generation. The invariant is
[opaque](specs.md#opaque-spec-fns): it is revealed only inside the
library, and a program's own proofs do not carry it.

### Generations and other maps

- **A generation never wraps around.** Generations go up to 2^31 - 1. A
  slot whose value of that last generation is removed is *retired*: it is
  not used again (8 bytes are lost), so a handle kept for ever can never
  come to name another value.
- **A handle says the type of its value, not its map.** A handle of a
  `slotmap[light]` given to a `slotmap[mesh]` is a type error; one from
  another `slotmap[light]` is not. It is tested like any other, so it is
  never an error in memory, but it may by chance name an unrelated value.
  Where that matters, wrap handles in a struct per map: `extern struct
  enemy_id { h: slotmap_handle[unit_t] }`. The proofs do keep maps apart:
  `slotmap_in` of one map says nothing about another, so `slotmap_at`
  refuses the handle.
- The type of a handle comes from where it goes: `target: slotmap_none()`
  and `h == slotmap_none()` need nothing, `var last = slotmap_none[T =
  unit_t]();` does.
- A handle can also be built by hand (`slotmap_handle { slot: 3, gen: 1
  }`, read from a save file, say): that is safe for the same reason.

[`examples/slotmap.tgn`](../../examples/slotmap.tgn) has units that aim at
each other, a random test against a model, and benchmarks next to
`hashmap` with int keys.

## With `?` and in `checked fn`s

`vec_try_pop`, `vec_try_get` and `map_get` give the built-in `option`
(see [Errors as values](errors.md)), so in a function that returns an
`option`, `?` passes a `None` on:

```tygin
import "std/vec"
import "std/map"

// The last element of v plus the value stored under that key, if any.
// 'checked': k + x may overflow, so it is tested at run time.
checked fn last_lookup(v: vec[int](n, c), m: &map[int, int](p)) -> option[int] {
  let (last, rest) = vec_try_pop(v);
  free(rest);  // no owned value may be alive at a '?'
  let k = last?;
  let x = map_get(m, k)?;
  Some(k + x)
}

fn main() {
  var m = map_new(0, 0);
  m = map_insert(m, 3, 10);
  match last_lookup(vec_push(vec_new(0), 3), m) {
    Some(x) => println(x),  // 13
    None => println("none"),
  }
  free(m);
}
```

A collection still alive at a `?` is an error ("'v' would leak if this
'?' returns early"): free it or pass it on first.

In a [`checked fn`](gradual.md) a loop that grows a collection needs no
invariant, and the plain preconditions of the collection functions
(`vec_get`'s `0 <= i && i < n`) are tested at run time where they are
not proved, like any callee's `requires`: the program stops with status
4 if one fails. Where a missing element is expected, use the `try`
functions, which return `None` instead.

```tygin
import "std/vec"

checked fn fourth(k: int) -> int {
  var v = vec_new(0);
  var i = 0;
  while i < k {
    v = vec_push(v, i * i);
    i = i + 1;
  }
  let r = match vec_try_get(v, 3) { Some(x) => x, None => -1 };
  free(v);
  r
}

fn main() {
  println(fourth(10));  // 9
  println(fourth(2));   // -1
}
```

## Limitations

- **Names are prefixed** (`vec_push`, `map_insert`, ...): plain imports
  share one namespace and there are no methods yet. The libraries can
  also be imported with `as` (`import "std/vec" as v` gives
  `v.vec_push`). `option` is the built-in one; a program that declares
  its own `option` replaces it for the libraries too, so keep the shape
  `enum option[T: type] { None, Some(value: T) }` if you do.
- **Contents are specified for int, bool, float and simple-enum arrays
  only**: maps and sets state membership and sortedness for int and
  simple-enum keys (and int, bool, float or simple-enum values); a `vec`
  states its contents for int, bool, float and simple-enum elements. With
  text or record keys, only the sizes are proved and membership is a
  run-time answer (`map_has`). A `map` with float keys or a `set` of
  floats does not verify: NaN has no place in their order. The value
  inside `map_get`'s `Some` is stated only for int, bool, float and
  simple-enum values (`o.value`); for text and array values
  only its length (`len(o.value)`), and for records nothing: a record's
  indices are not named by a generic contract, and a text's or array's
  contents are not comparable to a stored one inside generic code (an
  array of texts or arrays keeps its rows' contents with their lengths
  at index -1, a plain array does not, see DESIGN.md).
- **Hash maps prove their contents for int, bool and simple-enum keys
  only**: with record, text or `option` keys the membership and value
  clauses are dropped, and the size is not exact (an insert adds at most one entry;
  `hashmap_put` and `hashmap_take` still say through their `option`
  whether the key was there). Str, record and text values drop only the
  value clauses. Text and array values keep their lengths
  (above). Every `impl Hash` is still checked to hash equal keys
  alike.
- **Records and texts as keys**: `vec`, `deque`, `map` and `hashmap`
  values hold any type, and map and hash map keys and set elements may
  be texts and records (with an order, or an `impl Hash`), but their
  contents are not tracked, so only sizes are proved.
- **Hash map entries move when one is removed**: the last entry takes
  the removed one's place, so an index from `hashmap_index` is valid
  only until the next insert or removal, and a walk over the entries
  sees them in no particular order.
- **Slot map handles are not tied to their map** or its element type
  ([above](#generations-and-other-maps)), and an index into `m.vals` is
  valid only until the next removal.
