# Arrays of records, texts and arrays; tuples

- Arrays hold records and texts (`arr(order, n)`, `arr(text, n)`), but
  no value can fill every slot, so they start empty and grow:
  `var a = arr_empty[T = order](8); a = arr_push(a, new_order(1, 30));`,
  `let (last, rest) = arr_pop(a);` (needs `len(a) > 0`). Elements are
  linear: `a[i].price` and `f(a[i])` (a `&` param) borrow in place,
  `a[i].price = 5` and `a[i].items[k] = v` write in place (the record's
  invariant proved for the new value),
  `let x = a[i];` is an error, `replace(a, i, v)` swaps one out, and
  `free(a)` frees all. Each read knows the record's invariant. Contracts name the elements' fields:
  `requires forall k :: 0 <= k && k < n ==> a[k].price > 0`, `ensures a[i].id
  == old(a)[i].id`, `same_value(a[k], old(a)[k])` for a whole one, `v.data[k].id`
  in a `vec`. Loops and callees forget the fields that they write, except what
  the invariant or `ensures` says. The record's own invariant is not known
  under a `forall`: state it. Array elements and channel
  messages are written without indices (`arr(order, n)`, `sender[part]`,
  `sender[arr(int)]`); a message cannot be an array of records or texts.

- Arrays of arrays: `arr(arr(int), n)` holds rows of any lengths (rows
  of texts, records and lists too: `arr(arr(text))`, `arr(arr(order))`,
  whose elements `g[i][j]` borrow in place). Build with `var g =
  arr_empty[T = arr(int)](h); g = arr_push(g, arr_new(w, 0));`; `g[i][j]`
  reads and `g[i][j] = v` writes in place, `len(g[i])` is the row's
  length, `f(g[i])` lends a row to a `&arr(int, m)` param, `replace(g, i,
  r)` swaps a row, `free(g)` frees all. Every row's length is tracked
  (state it as `forall i :: 0 <= i && i < n ==> len(g[i]) == w`; writes
  into rows keep it), and so are the contents of rows whose elements a
  plain array tracks (ints, bools, floats, simple enums, tuples, extern
  structs, most records), of rows of texts (their lengths) and of rows
  of rows: `g[i][j] = v` then
  `g[i][j] == v`, `ensures forall i, j :: 0 <= i && i < h && 0 <= j && j
  < w ==> g[i][j] == 0`, `old(g)[i][j]`, `spec fn rect(g: arr(arr(int)),
  h: int, w: int) -> bool`. A loop or a callee that writes into rows
  forgets the contents (not the lengths) of the rows it writes, except what
  its invariant or `ensures` states. The others are kept, do not restate them,
  when every write is to `g[i]` with `i` the `for` counter (rows not come to
  yet), a literal, or a name that the loop or the function does not assign (for
  a caller: a parameter). With `g[i + 1]`, `g[p[i]]` or a moving `var` state
  what has not changed. `f(g[i])` changes only row `i`. Rows of
  strs and payload enums are unknown at each read (lend the
  row to a `&` param). In `arr(arr(arr(T)))` a loop that writes keeps only the
  outer lengths: put `len(g[i][j])` in its invariant. `vec[arr(int)]` works
  too (`vec_empty[T = arr(int)]()`), `v.data[i][j]` is known after `vec_push`.
  `g[i] == r` and `old(g)[i := r]` are about whole rows (elements and length).

- Tuples: `-> (a: int, b: int)`, `let (a, b) = f();`, parameters
  `fn span(r: (int(lo), int(hi))) -> int(hi - lo)` (unbound names in the
  parts are implicit indices), nested `((a, b), c)` and `let ((a, b), c)
  = e;`. A tuple holding an array/record/list is linear: take it apart
  with `let (..)` and use each part up (`_` drops only copyable parts).
  `t.0`, `t.1.0.2` read a part (a copy; a linear part is borrowed in
  place, `len(t.1)`, `t.1[i]`, `f(t.1)`, and owned only by `let (..)`),
  and in invariants/contracts `t.0` is its value, `len(t.1)` an array
  part's length. A `var` may hold a tuple, reassigned whole (`st = (st.1,
  st.0 + st.1);`, `acc = step(acc);`) or by part (`st.0 = 5`, `t.1[i] =
  v`; a linear part cannot be overwritten): a loop forgets the parts it
  writes except what the invariant says about `st.0`, `st.1`. `p:
  &(arr(int, n), int)` borrows a tuple variable (writes reach the
  caller; `ensures p.1 == old(p.1) + 1`). Tuples are record fields and
  payloads (`ends: (int, int)`, `s.ends.0` in contracts, `s.ends.0 = 1`),
  array elements written without indices (`arr((int, int), n)`: scalar
  parts are tracked, `forall k :: .. e[k].0 <= e[k].1`, `e[i] = (x, y)`,
  `e[i].1 = v`, `arr_new(n, (0, 0))`; linear ones via `arr_empty[T =
  (text, int)](k)` + `arr_push`), type arguments (`vec_empty[T = (int,
  bool)]()`), channel messages and task results; `==`, `<` and print
  work part by part (`println((1, true))` shows `(1, true)`).

## Arrays of records and texts

An `arr(order, n)` holds the records themselves. Nothing can fill every
slot of a new one, so it starts empty and grows; a `vec[order]` does
the same behind its functions. Elements are read in place and moved out
only by `replace`/`arr_pop`/`vec_pop`. Contracts name `a[k].price`,
`len(a[k].name)`, `a[k].hours[d]`, `a[k].st.code` and whole elements in `same_value(a[k],
old(a)[k])`, and a test of `len(a[k].hours)` holds for the next read. A loop or a callee
forgets only the fields it writes, of the elements it writes (as for rows,
above): do not restate the others in invariants or `ensures`. A field without a static value (a `str`, an
`option[text]`) is unknown itself and makes `same_value` of whole elements an
error. In generic code it is about the other fields: they are known after
`vec_push(v, x)`, as after `arr_push(a, x)`.

```tygin
import "std/vec"

type item(q) requires 0 <= q && q <= 1000 {
  name: str,
  qty: int(q),
}

impl item {
  fn mk(name: str, qty: nat) -> item(qty) requires qty <= 1000 =
    item { name: name, qty: qty }
}

fn stock(a: &arr(item, n)) -> (s: int) requires n <= 1000 ensures s >= 0 {
  var s = 0;
  for i in 0..n invariant 0 <= s && s <= 1000 * i {
    s = s + a[i].qty;  // in place; its range comes from the record's invariant
  }
  s
}

fn main() {
  var shelf = arr_empty[T = item](4);
  shelf = arr_push(shelf, mk("pen", 3));
  shelf = arr_push(shelf, mk("ink", 5));
  println(stock(shelf));                      // 8
  let old = replace(shelf, 0, mk("pad", 1));  // owned now: use it up
  println(old);                               // item { name: "pen", qty: 3 }
  free(old);
  free(shelf);  // frees every item

  var lines = vec_empty[T = text]();
  lines = vec_push(lines, text_of("first"));
  lines = vec_push(lines, text_of("second"));
  var total = 0;
  for i in 0..vec_len(lines)
    invariant lines.n == 2 && 0 <= total && total <= 100 * i
  {
    if len(lines.data[i]) <= 100 {  // v.data[i] borrows the text
      total = total + len(lines.data[i]);
    }
  }
  println(total);  // 11
  let (last, rest) = vec_pop(lines);
  println(last);  // second
  free(last);
  free(rest);
}
```

- `let x = a[i];` is "cannot move an element out of the array"; to
  change an element, `replace` it out, rebuild it, and put it back.
- `vec_get`/`vec_set` need `Copy`: use `v.data[i]` in place and
  `vec_replace(v, i, x)` for records and texts.
