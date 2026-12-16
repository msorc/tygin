# Iterators

`import "std/iter"` gives the `Iter` trait, iterators over ranges,
arrays, vectors, maps and sets, adapters that wrap an iterator in a
record (`iter_map`, `iter_filter_map`, `iter_take`), and consumers that
walk what is left of one (`iter_count`, `iter_sum`, `iter_fold`,
`iter_collect`, `iter_any`, `iter_all`). `for x in it` walks any value
whose type has an `impl Iter`, with termination proved for every
iterator.

```tygin
import "std/iter"

fn even(x: int) -> option[int] = if x % 2 == 0 { Some(x) } else { None }

fn main() {
  let r = iter_range(1, 5);
  var s = 0;
  for i, x in r invariant r.pos == 1 + i && r.hi == 5 && s == i * (i + 1) / 2 {
    s = s + x;
  }
  assert s == 10;  // proved: next's contract says which int comes
  free(r);

  let a = arr_new(6, 0);
  for i in 0..6 {
    a[i] = i;
  }
  let evens = iter_filter_map(iter_arr(a), even);  // takes the array
  for x in evens {
    println(x);  // 0, 2, 4
  }
  free(evens);  // frees what it wraps, the array too
}
```

## The trait

```tygin
trait Iter {
  type Item;
  // At most this many more items (every iterator in std/iter says exactly).
  fn left(it: &Self) -> nat
  // The next item, or None once done; advances the iterator in place.
  fn next(it: &Self) -> option[Self.Item]
}
```

An iterator **owns its state**: a record holds no borrows, so an
iterator over an array takes the array (and gives it back with
`arr_iter_done`), and `next` changes the iterator through `&Self`, the
way a function writes the fields of a borrowed record. `left` is an
upper bound on the items still to come; a loop counts up to it, so it
ends for every impl. An impl whose `left` is too small only makes such
a loop stop early: it never runs forever or reads out of bounds.

The trait states no relation between `left` and `next` (that `left`
shrinks on each `Some`): a contract cannot call trait methods, and the
counted loop does not need one. What an iterator does promise is in its
impl's contracts, which every call at that type knows: `left` of a
`range_iter` is `r.hi - r.pos`, and its `next` gives `Some(old(r.pos))`
while `r.pos < r.hi` and moves `r.pos` on by one.

To make your own type an iterator, give it an `impl Iter` (see
[associated types](traits.md#associated-types)):

```tygin
import "std/iter"

// n texts "w0", "w1", ...: an iterator of linear items.
type words {
  n: nat,
  i: nat,
}

impl words {
  fn words_new(n: nat) -> words = words { n: n, i: 0 }
}

impl Iter for words {
  type Item = text;
  fn left(w: &words) -> nat {
    let i = w.i;
    let n = w.n;
    if i < n { n - i } else { 0 }
  }
  fn next(w: &words) -> option[text] {
    let i = w.i;
    if i < w.n {
      w.i = i + 1;
      Some(f"w{i}")
    } else {
      None
    }
  }
}

fn main() {
  let w = words_new(3);
  for t in w {
    println(t);  // w0, w1, w2
    free(t);     // the body owns each item
  }
  free(w);
}
```

## `for x in it`

`for x in it { body }` and `for i, x in it { body }` over a value whose
type implements `Iter` are checked and compiled as

```
for i in 0..left(it) invariant I {
  match next(it) {
    Some(x) => body,
    None => { break; }
  }
}
```

- **Termination** is that of a counted loop: no `decreases`. `left(it)`
  is called once, before the first iteration, and `i < left(it)` (that
  value) holds in the body.
- **Items are owned by the body**, as in a `match` on `next`'s result:
  a linear item (a text, a record, a `vec`) must be used up in the body
  ("text 't' is never freed"). In a generic, an `I.Item` without `Copy`
  is linear.
- `it` is a variable or a field path, owned or borrowed (`it: &I` in a
  generic, a `&dyn Iter[Item = int]`). The loop borrows it: the body may
  not use it up or give it a new value, and an owned iterator must still
  be freed after the loop ("range_iter 'r' is never used up"). The body
  may call `next(it)` itself; the loop then sees `None` sooner.
- `i` counts the items before `x`. Invariants speak about the loop
  through `i` and the iterator's fields (`r.pos == 1 + i` above).
- `break` and `continue` work as in other loops; `rev`, `step` and
  `parallel for` do not apply.

**Which `for` it is** depends on the type of the walked value: an array
or a text walks its indices ([`for x in a`](loops.md#over-arrays-for-x-in-a)),
a type with an impl of a trait named `Iter` that has `left` and `next`
(std/iter's, or one of the same shape declared by the program) is an
iterator, and any other linear enum shaped like a list is a list
([`for x in l`](loops.md#over-lists-for-x-in-l)). A list enum that also
implements `Iter` is walked as an iterator. Anything else is an error
("walks an array, a text, a list or an iterator, but this is point").

## Sources

| Function | Iterator (Item) | What it walks |
|---|---|---|
| `iter_range(lo, hi)` | `range_iter` (int) | `lo, lo + 1, ..., hi - 1`; needs `hi - lo` to fit in int64 |
| `iter_arr(a)` | `arr_iter[T](n)` (T) | the elements of `a`, copies (`T: Copy`); `arr_iter_done(it)` gives `a` back |
| `iter_slice(a, lo, hi)` | `arr_iter[T](n)` (T) | `a[lo], ..., a[hi - 1]` (`0 <= lo <= hi <= n`) |
| `iter_vec(v)` | `vec_iter[T](n, c)` (T) | the elements of `v` (`T: Copy`); `vec_iter_done(it)` gives `v` back |
| `iter_drain(v)` | `drain_iter[T](n)` (T) | the elements of `v` moved out in order, any `T` (texts, records); freeing it frees the ones not taken |
| `iter_map_keys(m)` | `map_keys_iter[K, V](n)` (K) | the keys in increasing order (`K: Copy`); `map_keys_iter_done(it)` gives `m` back |
| `iter_map_vals(m)` | `map_vals_iter[K, V](n)` (V) | the values by increasing key (`V: Copy`); `map_vals_iter_done` |
| `iter_set(s)` | `set_iter[T](n)` (T) | the members in increasing order (`T: Copy`); `set_iter_done` |

Each `left` is exact (`k == n - it.pos`), and each `next` states what it
gives: `Some` exactly while `it.pos` is below the end, the element at
the old position (`same_value(o.value, it.items[old(it.pos)])`; at int,
bool and simple-enum elements this is the value), and `it.pos` one
further. The record fields (`pos`, `hi`, `src`) are readable in
contracts and invariants.

## Adapters

An adapter is a record that owns the iterator it wraps; `free` frees
both.

| Function | Yields |
|---|---|
| `iter_map(it, f)` | `f(x)` for each item (`f: fn(I.Item) -> U`); `left` is `it`'s |
| `iter_filter_map(it, f)` | `y` for each item with `f(x) == Some(y)`, skipping `None`s (`f: fn(I.Item) -> option[U]`); a filter gives `Some(x)` back to keep `x`; `left` is `it`'s (an upper bound) |
| `iter_take(it, k)` | the first `k` items; `left(t) <= t.k` is stated, so `let k = left(t); assert k <= 2;` holds |

## Consumers

Each borrows the iterator and walks what is left of it.

| Function | Result |
|---|---|
| `iter_count(it)` | the number of items (each freed) |
| `iter_sum(it)` | for `Item = int`: `Some(sum)`, or `None` if the sum leaves int64 |
| `iter_fold(it, init, f)` | `f(...f(f(init, x0), x1)..., xk)`; `f: fn(A, I.Item) -> A`, any `A` |
| `iter_collect(it)` | a `vec[I.Item]` of the items, in order |
| `iter_any(it, p)` / `iter_all(it, p)` | whether some / every item has `p` (`p: fn(I.Item) -> bool` takes each item); stop at the first that decides |

## Limits

- No borrowing iterators: an iterator owns what it walks. Walking an
  array in place stays `for x in a`; `iter_arr` is for code that takes
  any iterator.
- Generic consumers cannot state their result against `left(it)` (`c
  <= left(it)`), because contracts cannot call trait methods; inside
  `for x in it` the counter gives `i < left(it)`.
- `enumerate` and `zip` would yield pairs: tuples cannot be type
  arguments yet (`option[(int, T)]`). `for i, x in it` gives the count.
- A plain `iter_filter(it, p)` with `p: fn(I.Item) -> bool` needs
  `I.Item: Copy` on the impl, and impls cannot bound associated types:
  use `iter_filter_map`. `iter_chain(a, b)` needs both items to be one
  type, an equality constraint impls cannot state yet.
- A `fn(&T) -> bool` type at `T = int` is an error ("only arrays,
  records and linear enums can be borrowed"), so predicates take items
  by value.
