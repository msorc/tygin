# 12. Collections and the standard library

**Goal:** use the verified collections in `std/` (vector, ordered map,
set, deque, hash map) and the JSON library, pick the right one, and
write a generic container of your own.

The standard library is ordinary Tygin code, built into the `tygin`
binary and verified like your programs. `import "std/vec"` works from
any file, in any directory.

## How the collections work

Every collection is a generic record ([chapter 7](07-records.md),
[chapter 9](09-generics-and-traits.md)) that owns its arrays, so it is
**linear**. Two kinds of functions follow from that:

- Functions that change the size take the collection **by value** and
  return the new one: `v = vec_push(v, x);`. A `var` holds it across a
  loop.
- Functions that read, or write an element in place, **borrow** it:
  `vec_get(v, i)`, `vec_set(v, i, x)`, `map_has(m, k)`.

And at the end, `free(v)`. Forgetting it is the usual "'v' is never
used up".

The sizes are indices: a `vec[int](n, c)` has `n` elements and room for
`c`. `v.n` names the length in invariants and asserts, and preconditions
use it: `vec_get(v, i)` requires `0 <= i < n`, proved like an array
index.

The `_new` constructors take a value that fixes the element type
(`vec_new(0)`, `map_new(0, 0)`); the `_empty` ones name the types
instead (`map_empty[K = text, V = int]()`).

| Module | Type | What | Costs |
|---|---|---|---|
| `std/vec` | `vec[T](n, c)` | growable array | push/pop at the end O(1) amortized, index O(1) |
| `std/map` | `map[K, V](n)` | ordered map, sorted keys | lookup O(log n), insert/remove O(n), walk in key order |
| `std/set` | `set[T](n)` | ordered set (a map inside) | as map |
| `std/deque` | `deque[T](n, f)` | two stacks | push/pop at both ends O(1) amortized |
| `std/hashmap` | `hashmap[K, V](n, c)` | hash map: dense entries behind an index table, open addressing; text and record keys, values of any type | insert/lookup O(1) expected, no order |
| `std/order` | on `arr(T, n)` | `sort` (proved in order and a permutation), `is_sorted`, `index_of`, `max`, `min`, `clamp` | sort O(n log n) (heapsort) |
| `std/iter` | iterators | walking any of the above, adapters, consumers ([below](#walking-with-iterators)) | one item per `next` |

Elements and values are `Copy` types (ints, floats, bools, strs,
simple enums); map and set keys are `Ord`; hash map keys need
`Hash + Eq` (`impl Hash` for your own enums, see
[chapter 9](09-generics-and-traits.md#traits-bounds-you-define)). A
`vec` and a `deque` also hold texts, records and lists
(`vec_empty[T = order]()`, read in place through `v.data[i]`), and so
do a map's values (`map_empty[K = int, V = order]()`, moved in and out
by `map_put` and `map_take`). Map keys and set elements may be texts
and records too: they have `Ord` (bytes; fields in order), are moved in
by `map_insert`/`set_add`, and lookups borrow them
(`map_has(m, t)`).

## A map: counting status codes

```tygin
import "std/map"

// Counts HTTP status codes, one per line of stdin, and prints them in
// order with a bar of '#'s.
fn bar(k: nat) -> text(k) {
  var t = text_of("");
  for i in 0..k invariant len(t) == i {
    t = append_byte(t, 35);
  }
  t
}

// 'checked': the counters may overflow, so they are tested at run time.
checked fn main() {
  var counts = map_new(0, 0);
  var bad = 0;
  var going = true;
  while going {
    match read_line() {
      Eof => {
        going = false;
      }
      Line(t) => {
        match parse_int(t) {
          IsInt(code) => {
            let seen = map_get_or(counts, code, 0);
            counts = map_insert(counts, code, seen + 1);
          }
          NotInt => {
            bad = bad + 1;
          }
        }
        free(t);
      }
    }
  }
  for i in 0..map_size(counts) {
    let k = map_val(counts, i);
    if k >= 0 {
      let b = bar(k);
      println(f"{map_key(counts, i)} {k:3} {b}");
      free(b);
    }
  }
  println(f"{bad} bad lines");
  free(counts);
}
```

```text
$ printf '200\n404\n200\n500\n200\n-\n404\n200\n' | ./tygin run status.tgn
200   4 ####
404   2 ##
500   1 #
1 bad lines
```

- `map_get_or(counts, code, 0)` reads with a default; `map_insert` sets
  or adds and returns the new map.
- `map_key(counts, i)` and `map_val(counts, i)` walk the entries in key
  order; `for i in 0..map_size(counts)` keeps `i` in bounds.
- The map knows its size, not its contents: `map_val` returns "some
  int". To call `bar(k)`, which takes a `nat`, the program checks
  `k >= 0` first.

## A vector and a deque: shortest routes

Breadth-first search needs a queue; the lines of a transit network fit
in two vectors:

```tygin
import "std/vec"
import "std/deque"

// Fewest hops from station 0 to every station, by breadth-first search.
// The lines are pairs of stations, kept in two growable vectors.
// 'checked': dist[u] + 1 is tested at run time; the indices are proved.
checked fn hops(stations: nat, from: &vec[int](e, c1), to: &vec[int](e, c2)) -> arr(int, stations) {
  let dist = arr_new(stations, -1);
  if stations > 0 {
    dist[0] = 0;
    var queue = deque_new(0);
    queue = deque_push_back(queue, 0);
    while deque_len(queue) > 0 {
      let (u, rest) = deque_pop_front(queue);
      queue = rest;
      if 0 <= u && u < stations {
        for j in 0..vec_len(from) {
          // lines run both ways
          let a = vec_get(from, j);
          let b = vec_get(to, j);
          let v = if a == u { b } else if b == u { a } else { -1 };
          if 0 <= v && v < stations && dist[v] == -1 {
            dist[v] = dist[u] + 1;
            queue = deque_push_back(queue, v);
          }
        }
      }
    }
    free(queue);
  }
  dist
}

fn main() {
  var from = vec_new(0);
  var to = vec_new(0);
  from = vec_push(from, 0);
  to = vec_push(to, 1);
  from = vec_push(from, 1);
  to = vec_push(to, 2);
  from = vec_push(from, 0);
  to = vec_push(to, 3);
  from = vec_push(from, 3);
  to = vec_push(to, 4);
  from = vec_push(from, 4);
  to = vec_push(to, 2);
  let d = hops(6, from, to);
  for i, x in d {
    if x < 0 {
      println(f"station {i}: unreachable");
    } else {
      println(f"station {i}: distance {x}");
    }
  }
  free(d);
  free(from);
  free(to);
}
```

```text
station 0: distance 0
station 1: distance 1
station 2: distance 2
station 3: distance 1
station 4: distance 2
station 5: unreachable
```

- `hops` takes `from: &vec[int](e, c1)` and `to: &vec[int](e, c2)`: the
  same `e` in both types says the two vectors have the same length, so
  `vec_get(to, j)` is in bounds wherever `vec_get(from, j)` is. The
  caller must prove it.
- `deque_pop_front(queue)` requires a non-empty deque (`n > 0`), which
  the `while deque_len(queue) > 0` condition gives. It returns the value
  and the rest; `queue = rest;` refills the `var`.
- Station numbers come out of the deque as "some int", so `0 <= u && u <
  stations` is tested before `dist[u]`.
- The loop has no `decreases`: proving that BFS terminates needs a
  fact about how many times a station can be queued, which the
  collections do not track. It is allowed, and only that loop is
  unproved to end.

## JSON

`std/json` parses, inspects, builds and prints JSON. A parsed value is a
linear tree (`json(s)`, with `s` nodes), freed with `json_free`:

```tygin
import "std/json"

// Reads a service config from JSON, checks it, and prints a status
// document built by hand.
fn main() {
  match json_parse("{\"name\": \"shop\", \"port\": 8080, \"debug\": true, \"hosts\": [\"a.local\", \"b.local\"]}") {
    Err(e) => {
      let msg = json_error_text(e);
      println(msg);
      free(msg);
    }
    Ok(cfg) => {
      let port = match json_get_int(cfg, "port") {
        Some(p) => p,
        None => 80,
      };
      let debug = match json_get_bool(cfg, "debug") {
        Some(b) => b,
        None => false,
      };
      let hosts = match json_get(cfg, "hosts") {
        Some(h) => {
          let k = json_len(h);
          json_free(h);
          k
        }
        None => 0,
      };
      match json_get_string(cfg, "name") {
        Some(name) => {
          println(f"{name}: port {port}, debug {debug}, {hosts} hosts");
          free(name);
        }
        None => println("no name"),
      }
      let status = JObj(JFCons(text_of("port"), JInt(port), JFCons(text_of("ok"), JBool(port > 1024), JFNil)));
      let pretty = json_to_pretty(status);
      println(pretty);
      free(pretty);
      json_free(status);
      json_free(cfg);
    }
  }

  match json_parse("{\"port\": 80,}") {
    Err(e) => {
      let msg = json_error_text(e);
      println(msg);
      free(msg);
    }
    Ok(v) => json_free(v),
  }
}
```

```text
shop: port 8080, debug true, 2 hosts
{
  "port": 8080,
  "ok": true
}
unexpected character at 12
```

- `json_parse(t)` borrows the text and gives `result[json, json_error]`.
  `json_error_text(e)` says what and where (a byte offset).
- `json_get_int`, `json_get_bool`, `json_get_string` give an `option`
  of a member's value; `json_get(v, key)` gives a *copy* of a member
  (a lookup cannot return a borrow into a linear value), which must be
  freed too.
- Values are built from the variants `JObj`, `JFCons`, `JInt`, `JBool`,
  `JStr`, `JArr`, ... and printed with `json_to_text` (compact) or
  `json_to_pretty`.
- A record or an enum needs none of this: `derive Json for config;` gives
  it `json_decode` and `json_encode`, with the place in each error and the
  record's `requires` tested ([JSON reference](../language/json.md#records-and-enums)).

To read a big document without copying, write a function over a
borrowed `&json` and `match` it: see the
[JSON reference](../language/json.md#looking-inside-in-place).

## Walking with iterators

`std/iter` walks collections one item at a time. A *source* takes a
collection and gives an iterator (`iter_range(lo, hi)`, `iter_arr(a)`,
`iter_vec(v)`, `iter_map_keys(m)`, `iter_set(s)`, ...), an *adapter*
wraps an iterator in another (`iter_map`, `iter_filter`,
`iter_filter_map`, `iter_take`, `iter_enumerate`, `iter_zip`,
`iter_chain`), and `for x in it` walks any of them:

```tygin
import "std/iter"
import "std/order"
import "std/vec"

fn big(x: int) -> bool = x >= 100  // fits fn(&int) -> bool: ints are copied

fn main() {
  let codes = arr_new(5, 200);
  codes[1] = 404;
  codes[3] = 503;
  codes[4] = 99;
  sort(codes);  // proved: in order, and the same elements
  println(f"{codes[0]} .. {codes[4]}");

  let pairs = iter_enumerate(iter_filter(iter_arr(codes), big));
  for p in pairs {
    let (i, code) = p;
    println(f"{i}: {code}");
  }
  free(pairs);  // frees what it wraps, the array too

  var v = vec_new(1);
  v = vec_push(v, 2);
  v = vec_push(v, 3);
  let it = iter_vec(v);
  match iter_sum(it) {
    Some(s) => println(f"sum {s}"),
    None => println("too big"),
  }
  free(it);
}
```

```text
99 .. 503
0: 200
1: 200
2: 404
3: 503
sum 5
```

- An iterator is linear: it owns what it walks (the array, the vector),
  and `free` frees it all. The loop only borrows it.
- `for x in it` always terminates: each iterator says how many items
  are `left`, and the loop is checked as a counted one, so it needs no
  `decreases`.
- Consumers walk what is left: `iter_count`, `iter_sum` (`None` on
  overflow), `iter_fold`, `iter_collect` (into a `vec`), `iter_any`,
  `iter_all`.
- `iter_enumerate` gives `(index, item)` tuples, `iter_zip` pairs two
  iterators, and `iter_chain` runs one after another.
- The `Iter` trait has an associated type `Item`
  ([chapter 9](09-generics-and-traits.md#associated-types)), so your own
  types can implement it too.

See [Iterators](../language/iterators.md) and
[examples/iterators.tgn](../../examples/iterators.tgn).

## Choosing a collection

- **A list of things in order, indexed or appended to:** `vec`. Use it
  instead of an `arr` with a separate count.
- **Look things up by key:** `hashmap` for speed, `map` when you need
  the keys in order (a report, a range of keys) or the key has `Ord` but
  no `Hash`.
- **Is it there?** `set`, or `hashmap[K, bool]`.
- **First in, first out, or both ends:** `deque`.
- **Linear things (texts, records, lists):** a `vec`
  (`vec_empty[T = order]()`, `vec_push`, read in place with
  `v.data[i].price`, see
  [Vectors of records and texts](../language/collections.md#vectors-of-records-and-texts)),
  a recursive enum ([chapter 8](08-lists-and-recursion.md)), or an
  `arr(order, n)` built with `arr_empty`/`arr_push`
  ([Arrays of records and texts](../language/arrays.md#arrays-of-records-and-texts)).
  `deque` elements, `map` and `hashmap` values and keys (texts,
  records) may be linear too ([Collections](../language/collections.md#maps-of-records-and-texts)).
- **Contents you want to prove things about:** an `arr(int, n)` with
  `spec fn`s, or the `vec_*_int` functions, which state contents for
  `vec[int]` ([Collections](../language/collections.md#vec-growable-vectors)).

The collections give `option` from their `try` functions
(`vec_try_pop`, `vec_try_get`, `map_get`, `hashmap_get`), so `?` works
on them ([chapter 10](10-errors.md)).

## Writing your own generic container

The collections are records with bounded type parameters, invariants
and `impl` blocks, and nothing stops you from writing one. A ring buffer
keeps the last `c` values pushed, such as the latest log lines:

```tygin
// A ring buffer that keeps the last c values pushed: n of them so far,
// the oldest at position s.
type ring[T: Copy](n, c, s)
  requires 0 <= n && n <= c && 0 <= s && s < c && c <= 1000000
{
  data: arr(T, c),
  start: int(s),
  size: int(n),
}

impl ring {
  fn ring_new[T: Copy](cap: int, fill: T) -> ring[T](0, cap, 0)
    requires 0 < cap && cap <= 1000000
  = ring { data: arr_new(cap, fill), start: 0, size: 0 }

  // Adds x; when full, the oldest value is overwritten.
  fn ring_push[T: Copy](r: ring[T](n, c, s), x: T) -> (out: ring[T](m, c, _))
    ensures n < c ==> m == n + 1
    ensures n == c ==> m == n
  {
    let ring { data, start, size } = r;
    let cap = len(data);
    if size < cap {
      data[(start + size) % cap] = x;
      ring { data: data, start: start, size: size + 1 }
    } else {
      data[start] = x;
      ring { data: data, start: (start + 1) % cap, size: size }
    }
  }
}

// The i-th oldest value.
fn ring_get[T: Copy](r: &ring[T](n, c, s), i: int) -> T
  requires 0 <= i && i < n
= r.data[(r.start + i) % len(r.data)]

fn ring_len[T: Copy](r: &ring[T](n, c, s)) -> int(n) = r.size

fn main() {
  var recent = ring_new(3, 0);
  for x in 1..6 invariant recent.n <= 3 && recent.c == 3 {
    recent = ring_push(recent, x * 10);
  }
  for i in 0..ring_len(recent) {
    println(ring_get(recent, i));
  }
  free(recent);
}
```

```text
30
40
50
```

- The record's invariant `0 <= n && n <= c && 0 <= s && s < c` is proved
  at every construction and known everywhere else. Making the start
  position an index `s` is what proves `data[start]` in bounds; with
  `start: int` the checker would know nothing about it. The limit
  `c <= 1000000` keeps `start + size` from overflowing.
- `ring_push` takes the record apart, writes into its array, and builds
  a new one, all inside `impl ring`. Its result type `ring[T](m, c, _)`
  names the new size `m` for the `ensures` and leaves the start
  unspecified (`_`).
- Indices exist only in proofs. At run time, the capacity is
  `len(data)`: `% c` would be an error ("'c' is a static index, not a
  runtime value").
- `main`'s invariant states `recent.c == 3`: a loop forgets everything
  about a `var` it reassigns except what the invariant says.

## When it goes wrong

Reading from a vector that may be empty:

```
let (x, rest) = vec_pop(v);
println(vec_get(rest, 0));
```

```text
error: precondition of 'vec_get' may not hold
  --> stack.tgn:7:11
  |
7 |   println(vec_get(rest, 0));
  |           ^
  = 'vec_get' (std/vec.tgn:127) requires 0 <= i && i < n
```

A vector of texts:

```text
error: type 'text' does not satisfy 'Copy' required by 'vec_new'
  --> names.tgn:9:15
  |
9 |   var names = vec_new(text_of("x"));
  |               ^
  = 'vec_new' declares [T: Copy] at std/vec.tgn:34
  = texts are linear (each value is used exactly once), so they are not Copy; take them by '&' to use them with Eq, Ord or Show
```

An index used as a run-time value:

```text
error: 'c' is a static index, not a runtime value
  --> ring.tgn:24:49
   |
24 |         ring { data: data, start: (start + 1) % c, size: size }
   |                                                 ^
  = static indices are erased at compile time; take it as a parameter like 'c: int' to use it at runtime
```

## Exercises

1. Print each distinct int of stdin once, in the order first seen (a
   `set` and a `vec`).
2. Check whether the brackets `()[]{}` in a text are balanced, with a
   `vec` as the stack.
3. Add `ring_last(r)`, the newest value, to the ring buffer, and print
   it in `main`. What must `main`'s loop invariant add?

<details><summary>Solution</summary>

```tygin
import "std/vec"
import "std/set"

// Each distinct int of stdin once, in the order first seen.
fn main() {
  var seen = set_new(0);
  var order = vec_new(0);
  var going = true;
  while going {
    match read_line() {
      Eof => {
        going = false;
      }
      Line(t) => {
        match parse_int(t) {
          IsInt(x) => if !set_has(seen, x) {
            seen = set_add(seen, x);
            order = vec_push(order, x);
          },
          NotInt => {}
        }
        free(t);
      }
    }
  }
  for i in 0..vec_len(order) {
    println(vec_get(order, i));
  }
  free(order);
  free(seen);
}
```

```text
$ printf '3\n1\n3\n2\n1\n' | ./tygin run distinct.tgn
3
1
2
```

</details>

<details><summary>Solution</summary>

`vec_pop` requires a non-empty vector, so the `vec_len(open) == 0` test
comes first.

```tygin
import "std/vec"

// Are the brackets ()[]{} in t balanced? A vec is the stack of open ones.
fn closer(b: int) -> int = if b == 40 { 41 } else if b == 91 { 93 } else { 125 }

fn balanced(t: &text(n)) -> bool {
  var open = vec_new(0);
  var ok = true;
  for i in 0..n {
    let b = byte_at(t, i);
    if b == 40 || b == 91 || b == 123 {
      open = vec_push(open, closer(b));
    } else if b == 41 || b == 93 || b == 125 {
      if vec_len(open) == 0 {
        ok = false;
      } else {
        let (want, rest) = vec_pop(open);
        open = rest;
        if want != b {
          ok = false;
        }
      }
    }
  }
  let empty = vec_len(open) == 0;
  free(open);
  ok && empty
}

fn check(s: str) {
  println(f"{s}: {balanced(s)}");
}

fn main() {
  check("f(a[1], {x: 2})");
  check("(]");
  check("((");
}
```

```text
f(a[1], {x: 2}): true
(]: false
((: false
```

</details>

<details><summary>Solution</summary>

`ring_last` requires `n > 0`, and the invariant `recent.n <= 3` allows
an empty ring. Add that the ring is non-empty once something was
pushed: `x > 1 ==> recent.n > 0`.

```tygin
// A ring buffer that keeps the last c values pushed: n of them so far,
// the oldest at position s.
type ring[T: Copy](n, c, s)
  requires 0 <= n && n <= c && 0 <= s && s < c && c <= 1000000
{
  data: arr(T, c),
  start: int(s),
  size: int(n),
}

impl ring {
  fn ring_new[T: Copy](cap: int, fill: T) -> ring[T](0, cap, 0)
    requires 0 < cap && cap <= 1000000
  = ring { data: arr_new(cap, fill), start: 0, size: 0 }

  // Adds x; when full, the oldest value is overwritten.
  fn ring_push[T: Copy](r: ring[T](n, c, s), x: T) -> (out: ring[T](m, c, _))
    ensures n < c ==> m == n + 1
    ensures n == c ==> m == n
  {
    let ring { data, start, size } = r;
    let cap = len(data);
    if size < cap {
      data[(start + size) % cap] = x;
      ring { data: data, start: start, size: size + 1 }
    } else {
      data[start] = x;
      ring { data: data, start: (start + 1) % cap, size: size }
    }
  }
}

// The i-th oldest value.
fn ring_get[T: Copy](r: &ring[T](n, c, s), i: int) -> T
  requires 0 <= i && i < n
= r.data[(r.start + i) % len(r.data)]

// The newest value.
fn ring_last[T: Copy](r: &ring[T](n, c, s)) -> T requires n > 0 =
  r.data[(r.start + r.size - 1) % len(r.data)]

fn ring_len[T: Copy](r: &ring[T](n, c, s)) -> int(n) = r.size

fn main() {
  var recent = ring_new(3, 0);
  for x in 1..6
    invariant recent.n <= 3 && recent.c == 3 && (x > 1 ==> recent.n > 0)
  {
    recent = ring_push(recent, x * 10);
  }
  println(ring_last(recent));  // 50
  free(recent);
}
```

</details>

## What's next

[Chapter 13](13-functions-and-closures.md) passes functions as values:
comparators for sorting, callbacks in records, closures.

Reference: [Collections](../language/collections.md) (every function,
what is proved), [JSON](../language/json.md),
[Generics](../language/generics.md), [Traits](../language/traits.md).
