# Collections and iterators

## Collections: vec, map, set, deque

Do not write a growable array or a dictionary by hand: import the
verified library (`import "std/vec"`, from any file; `tygin doc std/vec` lists
its API). Each collection is a linear record held in a
`var`; functions that change its size take it and give it back.

```tygin
import "std/vec"
import "std/map"

// Read n, then n ints; print each distinct value with its count, in
// increasing order, and the values in input order.
// 'checked': nothing bounds a count read from the map, so its '+' is
// tested at run time.
checked fn main() {
  let n = read_int();
  var seen = vec_new(0);
  var counts = map_new(0, 0);
  for i in 0..n invariant seen.n == i {
    let x = read_int();
    seen = vec_push(seen, x);
    let k = map_get_or(counts, x, 0);  // read before the insert moves counts
    counts = map_insert(counts, x, k + 1);
  }
  for i in 0..map_size(counts) invariant true {
    print(map_key(counts, i));
    print(" ");
    println(map_val(counts, i));  // i < map_size: in bounds
  }
  for i in 0..vec_len(seen) invariant true {
    println(vec_get(seen, i));
  }
  free(seen);
  free(counts);
}
```

- `seen.n == i` in the invariant is what makes `vec_get(seen, j)` with
  `j < i` provable later; without it the loop forgets the length.
- `map_insert` proves sizes (`n <= p <= n + 1`, `p > 0`) and
  `map_remove` `p == n || p == n - 1`: after a removal, test
  `map_size(m) > 0` before `map_key(m, 0)`.
- For **int or simple-enum keys** (and int, bool or simple-enum values) maps and sets also prove
  their contents, through the spec fn `map_in_keys(keys, n, k)` over the
  field `m.keys` (`s.items.keys` for a set): a key inserted is present,
  the others stay, a removed key is gone, `map_has`/`set_has` return
  exactly `map_in_keys`, `map_get_or` returns the stored value, and the
  keys are strictly sorted (the map's invariant). Bind lookups with
  `let` before asserting (calls are not allowed in `assert`); in a loop,
  carry membership in the invariant:
  `invariant forall j :: 0 <= j && j < i ==> map_in_keys(s.items.keys, s.n, a[j])`.
  With text or record keys these facts are absent, so `assert` on
  `map_has` fails there; a `map` or `set` of floats does not verify.
- For facts about values, use a `vec` of ints, bools or a simple enum:
  `vec_push`, `vec_pop`, `vec_get`, `vec_set` (and `vec_try_get`,
  `vec_last`, `vec_replace`, `vec_find`) have `ensures` about the field
  `v.data` there: `invariant forall j :: 0 <= j && j < v.n ==> v.data[j] >= 0`.
  `map_get`'s and `hashmap_get`'s `Some` holds the stored value
  (`match map_get(m, k) { Some(v) => { assert v == 70; } ... }`); in your
  own contracts the value inside an `option[int]` is `o.value`
  (`ensures o != None ==> o.value >= 0`).
- `vec_try_pop(v)` and `map_get(m, k)` give the built-in `option`
  (`None` / `Some(x)`), so `let x = map_get(m, k)?;` works in a function
  returning an `option` (no owned collection may be alive at the `?`);
  `vec_pop` requires `n > 0`.
- `std/set` (`set_add`, `set_has`, `set_size`, `set_at`) and `std/deque`
  (`deque_push_back`, `deque_pop_front`, ...) work the same way.
- Records and texts as values: `var b = map_empty[K = int, V = order]();`,
  `let (old, b2) = map_put(b, k, o);` (moves `o` in, gives the old value
  as an `option`, free it or match it), `let i = map_index(b, k);` then
  `b.vals[i].price` / `b.vals[i].price = 5` in place, `let (x, b3) =
  map_take(b, k);`. A queue of records: `var q = deque_empty[T =
  order]();`, `deque_push_back`, `deque_pop_front` (moves out). Texts
  (and records) as keys: the same `map` and `set` (`map_empty[K = text,
  V = int]()`, `map_insert(m, t, v)` moves `t` in, `map_index(m, t)`,
  `map_get`, `map_take` and `map_has` borrow `t`; `set_empty[T =
  text]()`, `set_add(s, t)`, `set_has(s, t)`); keys in order are
  `m.keys[i]` / `s.items.keys[i]`, read in place. Sizes only are proved
  for them.
- `std/slotmap`: objects that refer to each other: `slotmap[T](n, c)`,
  `let (h, m) = slotmap_insert(slotmap_empty[T = unit_t](), u);` gives a
  copyable `slotmap_handle[unit_t]` to keep in fields and arrays (of `unit_t` itself too; another type's handle is a type error); `slotmap_has(m,
  h)`, `slotmap_get(m, h)` (option, Copy), `slotmap_index(m, h)` (-1 when
  stale) then `m.vals[i].hp = 5` in place, `slotmap_take(m, h)` ->
  `(option[T], map)`, `slotmap_remove(m, h)`, `slotmap_none()` (`slotmap_none[T = unit_t]()` where no type is expected); walk
  `for i in 0..slotmap_len(m) { .. slotmap_handle_at(m, i) .. m.vals[i] .. }`,
  remove in a walk with `rev` and `slotmap_take_at(m, i)`; loop invariants
  `slotmap_in(m.gens, m.c, h.slot, h.gen)` / `slotmap_stale(..)`; compare
  handles with `a == b`.
- `std/hashmap` is a hash map with the same shape (`hashmap_new(k0, v0)`,
  `hashmap_empty[K = text, V = order]()`, `hashmap_insert`,
  `hashmap_get_or`, `hashmap_has`, `hashmap_remove`, and for linear
  values `hashmap_put`/`hashmap_take` (moving values in and out) and
  `hashmap_index(m, k)` then `m.vals[i]` in place; walk with `for i in
  0..hashmap_size(m) { .. m.keys[i] .. m.vals[i] .. }`; sizes proved;
  for int, bool and simple-enum keys also the key set
  `hashmap_dom(m.keys, n)`: `hashmap_has(m, k) ==
  hashmap_dom(..)[k]`, an insert is `dom(r) == dom(m)[k := true]`,
  `hashmap_get_or` gives `hashmap_at(m.keys, m.vals, n)[k]`,
  other keys keep their values; float, bool and struct values too; text and array values
  keep their lengths, `len(o.value)` after `hashmap_take`). Its keys need the trait `Hash`
  (from `std/hash`, which it imports; impls for int, u64, i128, bool, text and
  option[T]) and `Eq`, so texts and records (with an impl) are keys too.
  The checker proves every impl hashes equal keys alike: `hash` may
  compute only from its argument (no input, clocks, random numbers,
  files, channels, extern fns or function values) and the key type may
  hold no float. Hash a record by its parts, `hash(r.name)` or `hash(r.id)`, never
  the bare `r.id` (patterns pile up in one slot). Hashes differ between runs
  (`hash_seed()`): do not store them. For an enum key, write the impl:

```tygin
import "std/hash"
import "std/hashmap"

enum Color { Red, Green, Blue }

impl Hash for Color {
  fn hash(c: &Color) -> int = match c { Red => 1, Green => 2, Blue => 3 }
}

// 'checked': the counts are read back from the map without a bound.
checked fn main() {
  var votes = hashmap_new(Red, 0);
  for i in 0..10 invariant votes.n <= i {
    let c = if i % 3 == 0 { Red } else { Blue };
    let k = hashmap_get_or(votes, c, 0);
    votes = hashmap_insert(votes, c, k + 1);
  }
  println(hashmap_get_or(votes, Blue, 0));  // 6
  println(hashmap_has(votes, Green));       // false
  free(votes);
}
```

More facts:

- `vec_push` puts `x` at `v.data[n]`, `vec_get` gives `v.data[i]`, `vec_set`
  leaves `old(v.data)[i := x]` (int, bool, float and simple-enum elements).
  `vec_get` and `vec_set` need `Copy`; of a `vec[order]` write
  `v.data[i].price = 5` in place or pass `v.data[i]` to a `&` parameter, and
  take elements out with `vec_pop` / `vec_replace(v, i, x)`.
- Map keys and set elements are `Ord`: scalars, simple enums, texts (by bytes),
  records (field by field). A `vec`, a `deque` and map values hold any type.
- `map_index`, `hashmap_index` give -1 for a missing key. A position of a
  `hashmap` is valid until the next removal: the last entry moves into a
  removed one's place. `hashmap_get`, `hashmap_get_or` need `V: Copy`.
- Sizes of hash maps are exact: `(p == n) == dom(m)[k]` for an insert;
  `hashmap_remove` gives `dom(m)[k := false]`.
- A text or array kept in a `vec`, `map` or `hashmap` keeps its length:
  `len(v.data[i])` after `vec_push`, `len(o.value)` inside the `Some` of
  `map_take`/`map_put`/`hashmap_take`/`hashmap_put` (so `a[15]` of an `arr(int)`
  taken back needs no check). Its contents are not stated.
- In a `checked fn` plain preconditions (`vec_get`'s `i < n`) are tested at run
  time where unproved; the `try` functions return `None` instead of stopping.

## Iterators: std/iter and for x in it

`import "std/iter"`. An iterator owns what it walks (records hold no
borrows): `iter_arr(a)` takes `a`, `arr_iter_done(it)` gives it back.
`for x in it` is `for i in 0..left(it) { match next(it) { Some(x) =>
body, None => break } }`: it always ends, the body owns `x` (free a
linear one), and the iterator stays borrowed (free it after). Each std
`next` states its item, so invariants over the iterator's fields prove
things about the items.

```tygin
import "std/iter"
import "std/vec"

fn even(x: int) -> option[int] = if x % 2 == 0 { Some(x) } else { None }

fn add(acc: int, x: int) -> int =
  if 0 <= acc && acc < 1000 && 0 <= x && x < 1000 { acc + x } else { acc }

// Works for every iterator of ints, std's or your own impl Iter.
fn biggest[I: Iter[Item = int]](it: &I, d: int) -> int {
  var best = d;
  for x in it {
    if x > best {
      best = x;
    }
  }
  best
}

fn main() {
  let r = iter_range(0, 4);
  var s = 0;
  for i, x in r invariant r.pos == i && r.hi == 4 && s == i * (i - 1) / 2 {
    s = s + x;  // x == i, from next's contract and the invariant
  }
  assert s == 6;
  free(r);

  let a = arr_new(5, 2);
  a[3] = 9;
  let it = iter_arr(a);
  println(biggest(it, 0));  // 9
  // The array back, then into an adapter, which owns what it wraps.
  let a2 = arr_iter_done(it);
  let evens = iter_filter_map(iter_arr(a2), even);
  println(iter_fold(evens, 0, add));  // 2 + 2 + 2 + 2 = 8
  free(evens);

  var names = vec_empty[T = text]();
  names = vec_push(names, text_of("ada"));
  names = vec_push(names, text_of("bo"));
  let d = iter_drain(names);  // moves linear elements out, in order
  for t in d {
    println(t);
    free(t);  // the body owns each item
  }
  free(d);
}
```

Sources: `iter_range`, `iter_arr`/`iter_slice` (`T: Copy`), `iter_vec`,
`iter_drain` (any `T`), `iter_map_keys`, `iter_map_vals`, `iter_set`,
each with a `*_done` to get the source back. Adapters: `iter_map(it,
f)`, `iter_filter(it, p)` (`p: fn(&I.Item) -> bool` borrows each item:
`fn short(t: &text) -> bool` for texts, `fn odd(x: int) -> bool` or
`|x| x > 0` for ints, since `&` on a copied type is a copy),
`iter_filter_map(it, f)` (`f` gives `Some(y)` to keep), `iter_take(it,
k)`, `iter_enumerate(it)` (items `(int, I.Item)`; `for k, p in e
invariant e.i == k { let (i, x) = p; assert i == k; }`), `iter_zip(a,
b)` (items `(A.Item, B.Item)`, stops at the shorter), `iter_chain(a, b)`
(both must give one item type). Consumers borrow: `iter_count`,
`iter_sum` (`Item = int`, `None` on overflow), `iter_fold`,
`iter_collect` (a `vec`), `iter_any`, `iter_all` (predicates borrow
items, `fn(&I.Item) -> bool`). No reverse or parallel walk.
