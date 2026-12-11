# Collections

Tygin's standard collections are ordinary Tygin code in `std/`,
verified like any program: a growable vector, an ordered map, an
ordered set, a double-ended queue and a hash map. Lookups that may find nothing
give the built-in [`option[T]`](errors.md) (`None` / `Some(value)`). Import the ones you need
(`import "std/vec"`: the standard library, found wherever your file is) instead of hand-rolling arrays with a
length:

| Module | Type | What |
|---|---|---|
| `std/vec.tgn` | `vec[T](n, c)` | growable vector: `n` elements, capacity `c` |
| `std/map.tgn` | `map[K, V](n, c)` | ordered map: `n` entries with distinct keys, sorted, binary search |
| `std/set.tgn` | `set[T](n, c)` | ordered set of `n` elements, on top of `map` |
| `std/deque.tgn` | `deque[T](n, c)` | double-ended queue: a ring buffer |
| `std/hashmap.tgn` | `hashmap[K, V](n, c)` | hash map: `n` entries in `c` slots, open addressing; keys need the trait `Hash` (`std/hash.tgn`) |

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
or parameter `v` (`m.n`, `s.n`, `d.n` likewise). Signatures write the
indices like any record: `fn total(v: &vec[int](n, c)) -> int`, or leave
them out to mean "some": `fn make() -> vec[int]`. A result whose size
is computed uses `_` for the capacity: `-> vec[T](n + 1, _)`.

The element types are those an array can hold, with the bounds each
collection needs, declared on the types themselves (`type map[K: Ord,
V: Copy]`): `Copy` for elements and values (int, nat, bool, str, float,
simple enums), `Ord` for map keys and set elements (int, nat, float,
simple enums by declaration order), `Hash + Eq` for hash map keys (int,
bool, and simple enums with an `impl Hash`; see [Traits](traits.md)). Records, arrays, texts and
linear enums cannot be elements (they are not type arguments of generic
records).

Each constructor takes a *fill* value (`vec_new(0)`, `map_new(0, "")`):
arrays are created full, and the fill is what unused capacity holds. It
is never read back, and it fixes the element type, so `vec_new("")` is a
`vec[str]`.

## `vec`: growable vectors

| Function | Type | Notes |
|---|---|---|
| `vec_new(fill)` | `-> vec[T](0, 8)` | empty, room for 8 |
| `vec_with(cap, fill)` | `-> vec[T](0, cap)` | requires `cap > 0` |
| `vec_push(v, x)` | `vec[T](n, c), T -> vec[T](n + 1, _)` | doubles the array when full (amortized O(1)) |
| `vec_pop(v)` | `vec[T](n, c) -> (T, vec[T](n - 1, c))` | requires `n > 0` |
| `vec_try_pop(v)` | `vec[T](n, c) -> (option[T], vec[T](m, c))` | `None` and `m == 0` when empty, else `Some` and `m == n - 1` |
| `vec_get(v, i)` | `&vec[T](n, c), int -> T` | requires `0 <= i < n` |
| `vec_try_get(v, i)` | `&vec[T](n, c), int -> option[T]` | `Some` exactly when `0 <= i < n` |
| `vec_set(v, i, x)` | `&vec[T](n, c), int, T` | in place; requires `0 <= i < n` |
| `vec_last(v)` | `&vec[T](n, c) -> T` | requires `n > 0` |
| `vec_len(v)`, `vec_cap(v)` | `-> int(n)`, `-> int(c)` | |
| `vec_find(v, x)` | `&vec[T](n, c), T -> int` | first index of `x` or `-1` (`T: Eq`) |
| `vec_clear(v)` | `vec[T](n, c) -> vec[T](0, c)` | keeps the capacity |
| `vec_map(v, f)` | `&vec[T](n, c), fn(T) -> T` | replaces each `x` by `f(x)` in place ([function values](functions.md)) |
| `vec_sort_by(v, before)` | `&vec[T](n, c), fn(T, T) -> bool` | stable insertion sort with a comparator; nothing proved about the order |

The generic functions know lengths, not values: element contents of a
type parameter are not tracked. For `vec[int]` four more functions say
what the elements are, in terms of the field `v.data` (the array, whose
first `n` elements are the vector):

| Function | Guarantees |
|---|---|
| `vec_push_int(v, x)` | `r.data[n] == x`, and `r.data[k] == v.data[k]` for `k < n` |
| `vec_pop_int(v)` | the result is `v.data[n - 1]`; the rest keep their contents |
| `vec_get_int(v, i)` | the result is `v.data[i]` |
| `vec_set_int(v, i, x)` | `v.data == old(v.data)[i := x]` |

```tygin
import "std/vec"

// The squares 0, 1, 4, ...: the loop invariant says what is inside,
// and the 'ensures' passes it on.
fn squares(k: nat) -> (r: vec[int](k, _))
  ensures forall j :: 0 <= j && j < k ==> r.data[j] == j * j
{
  var v = vec_new(0);
  for i in 0..k
    invariant v.n == i && (forall j :: 0 <= j && j < i ==> v.data[j] == j * j)
  {
    v = vec_push_int(v, i * i);
  }
  v
}

fn main() {
  let v = squares(5);
  let x = vec_get_int(v, 4);
  assert x == 16;
  vec_set_int(v, 0, 7);
  assert v.data[0] == 7 && v.data[1] == 1;
  println(x);
  free(v);
}
```

## `map`: ordered maps

Keys are kept sorted in one array and values in another, so a lookup is
a binary search (O(log n)) and an insert or removal shifts the entries
after it (O(n)). Walking the map by index gives the keys in increasing
order.

| Function | Type | Notes |
|---|---|---|
| `map_new(k0, v0)` | `-> map[K, V](0, 8)` | `k0`, `v0` fill unused slots |
| `map_insert(m, k, v)` | `map[K, V](n, c), K, V -> map[K, V](p, _)` | sets or adds; `n <= p <= n + 1`, `p > 0` |
| `map_remove(m, k)` | `map[K, V](n, c), K -> map[K, V](p, c)` | `p == n` or `p == n - 1` |
| `map_get(m, k)` | `&map[K, V](n, c), K -> option[V]` | |
| `map_get_or(m, k, d)` | `&map[K, V](n, c), K, V -> V` | `d` when `k` is missing |
| `map_has(m, k)` | `-> bool` | |
| `map_size(m)` | `-> int(n)` | |
| `map_key(m, i)`, `map_val(m, i)` | `&map[K, V](n, c), int -> K` / `V` | the `i`-th entry in key order; requires `0 <= i < n` |
| `map_find(m, k)` | `-> int` | where `k` is or would go: `0 <= i <= n` |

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
  = 'map_key' (std/map.tgn:123) requires 0 <= i && i < n
  = cannot prove: 0 < m.n
  = counterexample: m.n = 0
```

## `set`: ordered sets

A `set[T](n, c)` is a `map[T, bool]` inside: the same costs, elements in
increasing order by index.

| Function | Type | Notes |
|---|---|---|
| `set_new(fill)` | `-> set[T](0, 8)` | |
| `set_add(s, x)` | `set[T](n, c), T -> set[T](p, _)` | `n <= p <= n + 1`, `p > 0` |
| `set_remove(s, x)` | `set[T](n, c), T -> set[T](p, c)` | `p == n` or `p == n - 1` |
| `set_has(s, x)` | `-> bool` | |
| `set_size(s)` | `-> int(n)` | |
| `set_at(s, i)` | `&set[T](n, c), int -> T` | the `i`-th smallest; requires `0 <= i < n` |

## `deque`: double-ended queues

A ring buffer: pushes and pops at both ends are O(1), amortized when
the buffer doubles.

| Function | Type | Notes |
|---|---|---|
| `deque_new(fill)` | `-> deque[T](0, 8)` | |
| `deque_push_back(d, x)`, `deque_push_front(d, x)` | `deque[T](n, c), T -> deque[T](n + 1, _)` | |
| `deque_pop_front(d)`, `deque_pop_back(d)` | `deque[T](n, c) -> (T, deque[T](n - 1, c))` | require `n > 0` |
| `deque_get(d, i)` | `&deque[T](n, c), int -> T` | `i`-th from the front; requires `0 <= i < n` |
| `deque_front(d)`, `deque_back(d)` | `&deque[T](n, c) -> T` | require `n > 0` |
| `deque_len(d)` | `-> int(n)` | |

```tygin
import "std/deque"

// The sum of the last three values seen, with a sliding window.
fn main() {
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
}
```

## `hashmap`: hash maps

Open addressing with linear probing over three arrays (keys, values,
and a state per slot: empty, full or removed). Removing leaves a
removed mark that lookups step over and inserts reuse; the map grows
(doubling, or rehashing at the same size when most slots are marks)
before it gets half full, so inserts and lookups take O(1) expected
time. Keys need `Hash + Eq`: `std/hash.tgn` (imported by
`hashmap.tgn`) has the trait and impls for `int` and `bool`; give your
key types an `impl Hash`. Walking the map visits slots in no particular
order.

| Function | Type | Notes |
|---|---|---|
| `hashmap_new(k0, v0)` | `-> hashmap[K, V](0, 8)` | `k0`, `v0` fill unused slots |
| `hashmap_insert(m, k, v)` | `hashmap[K, V](n, c), K, V -> hashmap[K, V](p, _)` | sets or adds; `n <= p <= n + 1` |
| `hashmap_remove(m, k)` | `hashmap[K, V](n, c), K -> hashmap[K, V](p, c)` | `p == n` or `p == n - 1` |
| `hashmap_get(m, k)` | `&hashmap[K, V](n, c), K -> option[V]` | |
| `hashmap_get_or(m, k, d)` | `&hashmap[K, V](n, c), K, V -> V` | `d` when `k` is missing |
| `hashmap_has(m, k)` | `-> bool` | |
| `hashmap_size(m)` | `-> int(n)` | |
| `hashmap_cap(m)` | `-> int(c)` | the number of slots |
| `hashmap_full(m, i)`, `hashmap_key(m, i)`, `hashmap_val(m, i)` | `&hashmap[K, V](n, c), int -> bool` / `K` / `V` | slot `i`; require `0 <= i < c` |

```tygin
import "std/hashmap"

enum Fruit { Apple, Pear, Plum }

impl Hash for Fruit {
  fn hash(f: &Fruit) -> int = match f { Apple => 1, Pear => 2, Plum => 3 }
}

fn main() {
  var seen = hashmap_new(0, 0);
  for i in 0..30 invariant seen.n <= i {
    let k = i * i % 11;
    let c = hashmap_get_or(seen, k, 0);
    seen = hashmap_insert(seen, k, c + 1);
  }
  println(hashmap_size(seen));  // 6: the squares mod 11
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

## With `?` and in `checked fn`s

`vec_try_pop`, `vec_try_get` and `map_get` give the built-in `option`
(see [Errors as values](errors.md)), so in a function that returns an
`option`, `?` passes a `None` on:

```tygin
import "std/vec"
import "std/map"

// The last element of v plus the value stored under that key, if any.
fn last_lookup(v: vec[int](n, c), m: &map[int, int](p, q)) -> option[int] {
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
invariant, but the collections' preconditions are still proved (only
array indices, divisors and `match` coverage become run-time checks), so
use the `try` functions there. Indexing `v.data[i]` directly is checked
at run time against the capacity, not the length: prefer
`vec_try_get`.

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
- **Contents of generic elements are not tracked**: only `vec[int]`
  has functions that say what the elements are. Which keys a map holds
  is a run-time question (`map_has`), and its sortedness is maintained
  by the code but not stated as a fact; the sizes are proved.
- **Hash maps trust their impls**: that equal keys hash alike is not
  proved (a hash that breaks it makes lookups miss), and which keys a
  hash map holds is not tracked, only its size.
- **Elements are `Copy` types**: the collections keep their elements in
  arrays, which hold neither records nor texts, so `vec[order]` and
  `vec[text]` are rejected (by the `Copy` bound). Records and texts can
  be type arguments elsewhere (`option[order]`, `result[text, E]`, a
  generic list `stack[order]` as in `examples/type_args.tgn`), and a
  growable array of records is a slot enum in a plain array (see
  [Arrays of linear values](arrays.md#arrays-of-linear-values)).
- **A fill value is needed** to create each collection.
