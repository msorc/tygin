# Arrays

`arr(T, n)` is a heap array of `n` elements of type `T`. Arrays are
**linear**: each owned array must be used up exactly once, by `free`,
by being returned, or by being passed to a function that takes it by
value. Every index is proved in bounds at compile time, so the generated
C has no bounds checks.

```tygin
fn main() {
  let a = arr_new(10, 0);  // arr(int, 10)
  a[3] = 7;                // proved: 0 <= 3 < 10
  println(a[3] + len(a));
  free(a);  // leaving this out is an error: "array 'a' is never freed"
}
```

## Element types

Elements are plain `int`, a fixed-width int (`u8`, `i32`, ...), `u64`,
`i128`, `bool`, `float`, `f32`, `str`, an enum, a record, a tuple
(`arr((int, int), n)`, [Tuples](records.md#tuples)), `text`, an array (`arr(arr(int), n)`,
[Arrays of arrays](#arrays-of-arrays)) or a function type
(`arr(fn(int) -> int, n)`), written without indices.
Records, texts, arrays, linear enums (a list, a tree), trait objects
(`dyn Shape`) and linear function values (`own fn`, `once fn`,
[Function values](functions.md#arrays-and-channels-of-function-values))
are linear elements:
see [Arrays of linear values](#arrays-of-linear-values) and
[Arrays of records and texts](#arrays-of-records-and-texts).

- `arr(u8, n)` (and the other fixed widths) is a compact C buffer
  (`uint8_t *`); its contents are tracked like an int array's, every
  read knows the range, and every write proves it. Make one with
  `arr_new[T = u8](n, 0)` or an annotated `let a: arr(u8, n) =
  arr_new(n, 0);` ([Integers](overflow.md#fixed-width-integers)).
- For `int` and `bool` arrays the checker tracks the contents: a write
  `a[i] = v` is known afterwards, and contracts can say `a[i] == 0` or
  `sorted(a, n)` ([Specifications](specs.md)).
- Arrays of a *simple* enum (tag-indexed, no payloads: `enum Color {
  Red, Green, Blue }`) are tracked too: their contents are the tags, so
  after `a[1] = Blue` the checker knows `a[1] == Blue`, contracts can
  say `a[i] != Red`, and everything below about contents (`old(a)`,
  slices, record fields, spec fns and lemmas over `arr(Color)`, ghosts,
  `perm`) works for them. Every read also knows the tag's range.
- `float` and `f32` elements are tracked like ints; NaN needs care in
  contracts ([Float arrays](floats.md#float-arrays)). So are the fields of
  extern structs, `p[i].x` ([Calling C](ffi.md#arrays-of-extern-structs)).
- `str` and payload-enum elements carry no tracked contents, so
  a read from an `arr(str, n)` or an `arr(shape, n)` (an enum with
  payloads) is *some* value, but not which one. An indexed enum works
  the same way: an element of `arr(list, n)` is a `list(m)` for some
  `m`, with the enum's invariant (`m >= 0`).

```tygin
enum Color { Red, Green, Blue }

// The contents of an arr(Color) are its tags: writes are remembered.
fn paint(a: &arr(Color, n), c: Color)
  ensures forall i :: 0 <= i && i < n ==> a[i] == c
{
  for i in 0..n invariant forall k :: 0 <= k && k < i ==> a[k] == c {
    a[i] = c;
  }
}

fn main() {
  let a = arr_new(3, Green);
  a[1] = Blue;
  assert a[0] == Green && a[1] == Blue;
  paint(a, Red);
  assert a[2] == Red;
  println(a[2]);
  free(a);
}
```

## Borrowing

A parameter `&arr(T, n)` *borrows*: the function may read and write the
array but does not consume it, and the caller keeps ownership.

```tygin
fn fill(a: &arr(int, n), i: nat, v: int) requires i <= n decreases n - i {
  if i < n {
    a[i] = v;
    fill(a, i + 1, v)
  }
}
```

Rules:

- A borrowed array cannot be freed or moved: "cannot move borrowed array".
- An argument cannot be moved and borrowed in the same call.
- A call that may write one of its `&` arguments cannot get the same
  array twice (`f(a, a)`), nor a record together with an array inside it
  (`f(r, r.items)`): through the other parameter it would read stale
  contents. An argument cannot write into an array an earlier argument
  borrowed.
- An array inside a record can be written in place, `r.items[i] = v` or
  `f(r.items)` (see [Writing through fields](records.md#writing-through-fields)).
- Both branches of an `if` (and every arm of a `match`) must use up the
  same arrays.
- The right side of `&&` and `||` may not run, so it cannot consume
  anything.
- Shadowing a live array with `let` is an error, because the old one
  would leak.

## Lending a part: `a[i..j]`

Where a `&` parameter borrows an array or a text, `a[i..j]` lends the
elements `i..j-1` in place, without a copy:

```tygin
import "std/order"

fn bump(a: &arr(int, n))
  requires forall k :: 0 <= k && k < n ==> a[k] < 1000
  ensures forall k :: 0 <= k && k < n ==> a[k] == old(a)[k] + 1
{
  for i in 0..n
    invariant forall k :: 0 <= k && k < i ==> a[k] == old(a)[k] + 1
    invariant forall k :: i <= k && k < n ==> a[k] == old(a)[k]
  {
    a[i] = a[i] + 1;
  }
}

fn main() {
  let a = arr_new(6, 1);
  bump(a[2..4]);
  assert a[2] == 2 && a[3] == 2;  // from the 'ensures' of bump
  assert a[1] == 1 && a[4] == 1;  // bump could not reach them
  sort(a[0..3]);                  // half of an array, with the same sort
  free(a);
}
```

Such a *view* is an ordinary array for the function that gets it: its
length is `j - i` and its index 0 is `a[i]`. The function needs no
change, and it can lend a part of the part.

- `a` is a variable, a field (`r.items[i..j]`), an element of an array of
  texts (`words[k][i..j]`), a row (`g[y][i..j]`) or a view.
- `0 <= i && i <= j && j <= len(a)` is proved at the call; a [`checked
  fn`](gradual.md) tests what it cannot prove. The bounds may not change
  `a` themselves.
- **After a call that may write the view**, the elements outside `i..j-1`
  are as before, and the function's `ensures` speaks of `a[i..j]`. The
  invariant of a record that holds the array is proved again.
- **Two views of one array in a call that may write one of them** must be
  proved apart: `copy(a[0..m], a[m..n])` is fine, `copy(a[0..3], a[2..5])`
  is the error "two views may overlap". For `copy(a[0..i], a[j..n])` the
  checker needs `i <= j`, from a `requires` or an `if` (a `checked fn` does
  not test it). Views that are only read may overlap. A view next to the
  whole array, or next to an element lent from it, is an error when one of
  them is written. Of rows only the ranges are compared: `g[0][0..2]` and
  `g[1][0..2]` count as overlapping.
- **A view lives for the call.** It cannot be returned, stored, captured
  or given to a task: "'a[1..3]' borrows a part of 'a', so it can only be
  lent". [`slice`](#slices) makes a copy that can.

Built-ins that borrow an array or a text take views too (`println(t[0..4])`,
`f"{t[i..j]}"`, `text_eq(t[i..j], "GET")`, `open_read(line[5..n])`,
`write_bytes(f, a[0..k])`, `len(a[i..j])`), and `t[0..2] == u[2..4]` compares
texts. `try_set` and `replace` take the array itself.

In specifications [`a[i..j]`](specs.md#slices-aij-and-seqt) is the
contents of the same range, so `in_order(a[0..m], m)` holds after
`sort(a[0..m])`.

### A name for a borrowed place: `let t = &place;`

`let t = &place;` names a variable, field, element or part for reading,
until the end of the block:

```tygin
import "std/text"

fn comments(lines: &arr(text, n)) -> (r: nat)
  ensures r <= n
{
  var r: nat = 0;
  for i in 0..n invariant r <= i {
    let line = &lines[i];  // not a copy, and nothing to free
    if text_starts_with(line, "#") || len(line) == 0 {
      r = r + 1;
    }
  }
  r
}
```

- `t` is read-only and keeps its owner: it is never freed, moved, returned,
  stored or captured by a closure. To write, use the place itself.
- While `t` is in scope, the variable the place starts from cannot be
  written, moved, freed or assigned, in any part: "'a' cannot be written
  here: 't' borrows 'a' (line 3) until the end of its block". A block of
  its own, `{ let t = &a; ... }`, ends the borrow sooner, and `defer
  free(a);` before the `let` frees `a` after it. Deferred code may write or
  free `a` so only if it does not name `t`, and `t` belongs to the block it
  leaves.
- The place holds an array, a text, a record, an enum or tuple that owns
  something, or a file. An int or a `str` is copied: `let x = a[0];`.
- **It helps proofs.** Nothing is known of an element of an array of
  records, so two reads of `v[0].qty` are two unknown numbers. After `let o
  = &v[0];` every `o.qty` is the same one, and `if o.qty > 0 { half(o.qty)
  }` is proved.

[`examples/borrowed_slices.tgn`](../../examples/borrowed_slices.tgn) shows
both.

### Values without a name

A value may be made where it is only borrowed. What borrows it (the call, the
comparison, or the read of a field or an element) frees it when it is done:

```tygin
type person {
  name: text,
  age: int,
}

impl person {
  fn person_new(name: text, age: int) -> person = person { name: name, age: age }
}

fn lookup(id: int) -> option[person] =
  if id == 1 { Some(person_new(text_of("Ann"), 41)) } else { None }

fn half(n: int) -> result[text, int] =
  if n % 2 == 0 { Ok(int_to_text(n / 2)) } else { Err(n) }

fn digits(n: int) -> result[int, int] = Ok(len(half(n)?))  // the text of the '?'

fn main() {
  println(len(int_to_text(1234)));              // 4
  println(lookup(2) == None);                   // true
  println(person_new(text_of("Eve"), 30).age);  // 30
  println(digits(256));                         // Ok(3)
}
```

- **Only memory** goes this way: texts, arrays, and records, enums and tuples
  of these. A file, a connection, a channel endpoint, a task, an `own fn`, a
  `dyn` value, a handle from C, or anything that holds one is an error ("this
  temporary log would be leaked; bind it with 'let' first"): how it ends
  matters, so the program says it.
- **A value with a name** is used up by hand, as everywhere else: `len({ a })`
  and `len(if c { a } else { b })` are errors. `x == Some(a)` moves `a` into
  the option, so it goes with it.
- It is freed after that one call, not at the end of the statement, so `let t =
  &make();` and `for x in make()` are errors.
- A call whose result nothing looks at (`make();`) stays an error, and so does a
  value that is held while a later `?` may return: `f(get(1)?, get(2)?)`.
- Each such value is an allocation: name one that a loop needs many times.

See [`examples/temporaries.tgn`](../../examples/temporaries.tgn).

## Passing ownership

```tygin
fn grow(a: arr(int, n), extra: nat) -> arr(int, n + extra) {
  let b = arr_new(n + extra, 0);
  copy(a, b, 0);  // borrows both
  free(a);
  b  // ownership moves to the caller
}
```

## Slices

A function that only borrows needs no copy: [lend the part](#lending-a-part-aij).
For an array of its own, `slice(a, i, j)` borrows `a: &arr(T, n)` and returns a new owned
`arr(T, j - i)` holding a copy of elements `i..j-1` (any element type an
array can hold). The checker must prove `0 <= i && i <= j && j <= n`
("slice bounds may be out of range"), and the copy is linear like any
other array: free it, return it or pass it on. Texts have the same
built-in ([Texts and files](text-and-files.md)).

For `int`, `bool` and simple-enum arrays the contents are known: element `k` of the
slice is `a[i + k]` for every `0 <= k < j - i`. So facts about `a`
carry over, which is what a task needs when it gets its own chunk:

```tygin
spec fn digits(a: arr(int), n: int) -> bool =
  forall k :: 0 <= k && k < n ==> 0 <= a[k] && a[k] <= 9

fn work(a: arr(int, n), out: sender[int])
  requires n <= 1000 && digits(a, n)
{
  var i = 0;
  var s = 0;
  while i < n
    invariant 0 <= i && i <= n && 0 <= s && s <= 9 * i
    decreases n - i
  {
    s = s + a[i];
    i = i + 1;
  }
  free(a);
  send(out, s);
  close(out);
}

// 'checked': the sum of two received ints may overflow, so it is tested
// at run time.
checked fn main() {
  let a = arr_new(10, 7);
  let (tx, rx) = channel[T = int](2);
  spawn work(slice(a, 0, 5), clone(tx));  // digits(...) proved for each chunk
  spawn work(slice(a, 5, 10), tx);
  println(recv(rx) + recv(rx));
  close(rx);
  let mid = slice(a, 3, 7);
  assert mid[0] == a[3] && len(mid) == 4;
  free(mid);
  free(a);
}
```

The source may be a variable, a `var` array or a field (`slice(p.items,
0, k)`); it is only borrowed. The slice is a copy, so writing into it
leaves `a` unchanged. In C it is one `malloc` and `memcpy`; there are no
bounds checks at run time. [`examples/slices.tgn`](../../examples/slices.tgn)
splits an array between two tasks and shows that a window of a sorted
array is sorted.

## Lengths

`len(a)` is the array's length index, and inside a static expression you
write `len(a)` too. A parameter `n` that is the length of a live array can
be used directly at runtime (see [Indexed types](indexed-types.md#static-lengths-at-runtime)).
`arr_new(n, v)` requires `n >= 0`.

## Arrays in `var`

A `var` can hold an array, so a loop can replace the array it works on,
for example to grow a buffer:

```tygin
fn grow(a: arr(int, n)) -> arr(int, 2 * n + 1) requires n <= 1000000 {
  let b = arr_new(2 * n + 1, 0);
  free(a);
  b
}

fn main() {
  var buf = arr_new(2, 0);
  var size = 0;
  while size < 10
    invariant 0 <= size && size <= len(buf) && size <= 10 && len(buf) <= 21
    decreases 10 - size
  {
    if size == len(buf) {
      buf = grow(buf);  // moves the old array into grow, stores the new one
    }
    buf[size] = size;
    size = size + 1;
  }
  println(len(buf));
  free(buf);
}
```

A `var` array is still linear. The rules:

- `buf = e;` needs the old array to be used up first: freed, moved, or
  moved by `e` itself, as in `buf = grow(buf);`. Otherwise it is an
  error: "assigning to 'buf' would leak the array it holds". Write
  `free(buf); buf = arr_new(8, 0);` to replace it.
- After it is used up, `buf` cannot be read until it gets a new array:
  "'buf' was already used up".
- At the end of its block, `buf` must hold no array (it was freed,
  returned or passed on): "array 'buf' is never freed".
- Both branches of an `if` (every arm of a `match`) must leave `buf` in
  the same state: "'buf' gets a new array in the 'then' branch but not in
  the 'else' branch".
- A loop body may use up a `var` array from outside the loop only if it
  gives it a new array before the iteration ends (and before a `break`
  or `continue`). A loop that reassigns `buf` forgets its length and
  contents, so say what you need in the invariant (`len(buf) >= 4`).
- The checker tracks the length and, for `int` and `bool` elements, the
  contents of the array `buf` holds now. `len(buf)` is the current
  array's length.
- A `var` array takes no type annotation, since its length may change.

In C a `var` array is a local array struct, and assignment copies the
struct (the pointer and length), not the elements.

## Arrays of linear values

An array can hold a linear enum: a list, a tree, or a *slot* that may
hold a record. Each element is owned by the array, so the array still
has one owner and is used up once, and no element is ever copied or
dropped without being freed:

```tygin
enum State { Created, Paid }

type order(s: State, p) requires p >= 0 {
  state: State(s),
  price: int(p),
}

impl order {
  fn new_order(price: nat) -> order(Created, price) =
    order { state: Created, price: price }

  fn pay(o: order(Created, p)) -> order(Paid, p) {
    let order { price } = o;
    order { state: Paid, price: price }
  }
}

enum slot { Empty, Full(o: order) }

// Pays the order in slot i, if there is an unpaid one.
fn pay_at(book: &arr(slot, n), i: int) -> bool requires 0 <= i && i < n =
  match replace(book, i, Empty) {
    Empty => false,
    Full(o) => {
      if o.state == Created {
        free(replace(book, i, Full(pay(o))));  // frees the Empty put there
        true
      } else {
        free(replace(book, i, Full(o)));
        false
      }
    }
  }

// Looks at slot i in place.
fn price_at(book: &arr(slot, n), i: int) -> int requires 0 <= i && i < n =
  match book[i] { Empty => 0, Full(o) => o.price }

fn main() {
  let book = arr_new(100, Empty);  // every slot is the one shared Empty
  free(replace(book, 7, Full(new_order(30))));
  println(pay_at(book, 7));    // true
  println(pay_at(book, 7));    // false: already paid
  println(price_at(book, 7));  // 30
  free(book);                  // frees the order in slot 7 too
}
```

The element type is written without indices (`arr(slot, n)`,
`arr(list, n)`): each element has some indices of its own, which a read
learns fresh, with the enum's invariant. The rules:

- **`a[i]` borrows the element in place**, like a field `r.f` of a
  record. `match a[i] { ... }` is a borrowed match (its payload parts are
  read-only), `a[i] == V` tests whether it is the variant `V`, and `f(a[i])` lends it to a `&` parameter (`length(lists[i])`).
  Using it by value is an error: "cannot move an element out of the array".
- **`replace(a, i, v)`** moves `v` into slot `i` and returns the old
  element, owned (it requires `0 <= i < len(a)`, proved like any index).
  The result must be used up like any linear value, typically by a
  `match` or `free`. `a[i] = v` is rejected on such arrays: the old
  element would be lost. To change an element, take it out with
  `replace`, change it and put it back, as `pay_at` does. `replace`
  works on arrays of copyable values too (it is then `a[i] = v` that
  also gives the old value back), so generic code over `T: type` can
  swap elements of any array.
- **`arr_new(n, V)`** needs a variant `V` without fields (`Empty`,
  `Nil`): every slot points at the same shared, static node, which
  `free` leaves alone. Any other value cannot fill every slot: "arr_new
  can fill an array of the linear enum ... only with a variant without
  fields".
- **`free(a)`** frees every element (with everything it holds) and then
  the array.
- `replace` writes the array, so `a` must be owned or a `&` parameter (or
  a field of one), not a part of a borrowed value. A function that
  replaces into a `&` parameter is a writer, so it cannot get a read-only
  array either.
- While a `match a[i]` looks into an element, its arms may not change
  `a` (by `replace`, or by passing it to a function that may) nor use
  it up: the element they borrow from could be swapped out and freed.
  Swap the element out first (`match replace(a, i, Empty) { ... }`) or
  change the array after the `match`.
- A call cannot get an element and the array it is in when it may write
  or consume the array (`put(a[0], a)`), and `replace(a, i, a[j])` is
  moving an element out, so it is rejected too.
- Such arrays can be `var`s, `&` parameters, results, record fields and
  enum payloads (`type shelf(k) { bins: arr(list, k) }`, then
  `replace(s.bins, i, v)` through a `&shelf(k)`). A channel message can
  be a list or a record, but not an array of them.
- `for x in a` and `slice(a, i, j)` would copy elements, so they are
  rejected; walk the indices (`for i in 0..len(a)`) instead.
- Generic functions over `arr(T, n)` are checked per instance: one that
  reads `a[i]` by value is rejected for a linear `T`.

`apps/order_book.tgn` keeps 100 orders this way, each a state-indexed
record whose transitions are its impl functions, and proves its revenue
is never negative; `examples/linear_arrays.tgn` keeps buckets of lists.

In C an element of a linear enum is a node pointer, `replace` swaps two
pointers, and `free` drops each element before freeing the buffer. Like
every array access, none of this has a runtime check.

## Growable arrays

Any array can grow at its end and shrink from it. The array is moved
into the call and comes back with the new length, so a `var` holds it:

```tygin
fn main() {
  var a = arr_empty[T = int](4);  // arr(int, 0), room for 4
  for i in 0..10
    invariant len(a) == i && (forall k :: 0 <= k && k < i ==> a[k] == k * k)
  {
    a = arr_push(a, i * i);  // arr(int, i + 1), a[i] == i * i
  }
  let (last, rest) = arr_pop(a);  // needs len(a) > 0: the last element and the rest
  assert last == 81 && len(rest) == 9 && rest[3] == 9;
  println(last);
  free(rest);
}
```

- **`arr_empty[T = E](cap)`** is an empty `arr(E, 0)` with room for
  `cap` elements (`cap >= 0` proved). The element type is written out,
  since there is no value to read it from.
- **`arr_push(a, x)`** moves `a` (and `x`, if it is linear) in and gives
  `arr(E, n + 1)` with `x` at index `n`; the elements before it are
  unchanged (for int and bool arrays the contents say so). When the
  buffer is full it doubles, so pushing is amortized O(1).
- **`arr_pop(a)`** needs `n > 0` (proved) and gives the last element
  (moved out) and the rest, `arr(E, n - 1)`, with the same contents.
- Texts grow with `append_byte` and `append_text` instead.

In C an array is `{ len, data, cap }`: `cap` is the room in the buffer
(0 when it is exactly `len`, as after `arr_new`). The value is computed
before the array is moved, so `arr_push(a, len(a))` is fine.

## Arrays of records and texts

`arr(order, n)` holds records themselves, and `arr(text, n)` texts: no
slot enum is needed. Nothing could fill every slot of a new array of
records (one record cannot be in two places), so such arrays start
empty and grow with `arr_push`; every element of an `arr(order, n)`
exists, so a read never sees a missing one. Elements are linear and
follow the rules above:

```tygin
type order(p) requires 0 <= p && p <= 1000000 {
  id: int,
  price: int(p),
}

impl order {
  fn new_order(id: int, price: nat) -> order(price) requires price <= 1000000 =
    order { id: id, price: price }
}

fn total(book: &arr(order, n)) -> (s: int) requires n <= 1000 ensures s >= 0 {
  var s = 0;
  for i in 0..n invariant 0 <= s && s <= 1000000 * i {
    s = s + book[i].price;  // in place; each read knows price >= 0
  }
  s
}

fn main() {
  var book = arr_empty[T = order](8);
  for i in 0..5 invariant len(book) == i {
    book = arr_push(book, new_order(i, 10 * i));  // moved in, not copied
  }
  println(total(book));                         // 100
  let old = replace(book, 0, new_order(9, 7));  // swap one out
  println(old);                                 // order { id: 0, price: 0 }
  free(old);
  let (last, rest) = arr_pop(book);
  println(last.id);  // 4
  free(last);
  var names = arr_empty[T = text](2);
  names = arr_push(names, text_of("ada"));
  println(len(names[0]));  // a text element is borrowed in place: 3
  free(names);
  free(rest);  // frees every order
}
```

- `a[i]` is a place: `a[i].price` reads a field, `f(a[i])` lends it to a
  `&` parameter, `print(a[i])` shows it, `len(names[i])` measures a text
  (texts' lengths are tracked, as for [arrays of arrays](#arrays-of-arrays)).
  `let x = a[i];` would move it: "cannot move an element out of the array".
- Each read knows the record's invariant (`price >= 0` above). What each
  element holds is known too, for [most records](#known-fields-of-elements).
  Otherwise each read is fresh.
- An element is a place that may be written when the array may (owned,
  a `&` parameter or a field of one): `a[i].price = 5` assigns a field
  and `a[i].items[k] = v` (or a call, `fill(a[i].items, 0)`) writes an
  array inside it, and the element's
  invariant is proved for the new values
  ([Assigning fields](records.md#assigning-fields)).
- `replace(a, i, v)` swaps one out, `arr_pop(a)` takes the last one,
  `free(a)` frees them all.
- A record cannot hold an array of its own type (directly or through
  other records): "record 'node' contains itself". Put the recursion in
  an enum.
- A channel message cannot be an array of records or texts; send each.

### Known fields of elements

The checker knows of an element of an `arr(order, n)` what it knows of a record
in a variable: scalars, enums with their payloads, texts, arrays, tuples and
records inside it. Contracts, invariants and asserts name the fields of an
element:

```tygin
enum State { Created, Paid }

type order(p) requires p >= 0 { id: int, state: State, price: int(p) }

fn pay(book: &arr(order, n), i: int)
  requires 0 <= i && i < n
  ensures book[i].state == Paid && book[i].price == old(book)[i].price
  ensures forall k :: 0 <= k && k < n && k != i ==> same_value(book[k], old(book)[k])
{
  book[i].state = Paid;
}

fn main() {}
```

- Texts and arrays in an element are named the same way: `len(a[k].name)`,
  `a[k].name[0]`, `len(a[k].hours)`, `a[k].hours[d]`. A test holds for the
  next read, so `if d < len(a[k].hours) { a[k].hours[d] = h; }` needs nothing
  else.
- Writes in place, calls (`f(book[i])`), `replace`, `arr_push` and `arr_pop`
  are followed. A loop or a callee that writes elements forgets the fields
  that it writes, in every element, except what its invariant or `ensures`
  says. The other fields are kept without being told: after `for i in 0..n { a[i].w
  = 0; }` each `a[k].id` and `len(a[k].name)` is as before. A write into an
  array in an element (`a[i].hours[d] = h`) keeps its length. The elements that
  the code [does not come to](#which-rows-a-loop-changes) keep everything.
- The same holds in a `vec[order]` (`v.data[k].price`) and for an array in a
  field of a record.
- In a contract, a whole element stands only in `same_value(a[k], b[k])`;
  otherwise name its fields.
- The record's invariant is known of an element that code reads, not inside a
  `forall`, of `old(a)[k]` or in a lemma: state it there if you need it.
- `same_value` compares texts and arrays by length and contents, as `==` does.
- A payload and an index that no field carries exist only in proofs:
  `a[k].st == Failed && a[k].st.code > 0`, `a[k].grid.w`.
- A field without a static value leaves only itself unknown: a `str`, the text
  in an `option[text]`, the variant of an indexed enum. But two whole elements
  that hold one cannot be compared in a contract: `same_value(a[k], x)` and `a
  == old(a)` are errors. In an instance of a generic `same_value` compares the
  known fields ([Generics](generics.md#contents-specs-in-generic-code)), so
  after `v = vec_push(v, x)` they stay known.

See [`examples/record_elems.tgn`](../../examples/record_elems.tgn) for scalars,
[`examples/record_parts.tgn`](../../examples/record_parts.tgn) for texts and
arrays and [`examples/record_status.tgn`](../../examples/record_status.tgn) for
enums with payloads, tuples and a `str`.

Trait objects are elements the same way: `arr(dyn Shape, n)` is a
mixed array, built with `arr_empty[T = dyn Shape](cap)` and
`arr_push(a, dyn Shape(x))`, read in place (`area(a[i])`) and changed
with `replace` ([Traits](traits.md#trait-objects)).

`std/vec.tgn` builds `vec[order]` and `vec[text]` on these arrays
([Collections](collections.md)).

## Arrays of arrays

`arr(arr(int), n)` holds `n` *rows*, each an array of its own length
(jagged or rectangular). Rows are linear elements like texts: the array
starts empty and grows with `arr_push`, `g[i]` borrows a row in place,
`replace(g, i, r)` swaps one out and `free(g)` frees every row. A row
holds any array element (`int`, a fixed width like `u8`, `bool`,
`float`, `str`, an enum) and linear ones too: texts, records, linear
enums, trait objects and rows (`arr(arr(text))`, `arr(arr(order))`,
`arr(arr(arr(int)))`; see [below](#rows-of-linear-values)), not
function values.

The checker tracks **every row's length**, so `g[i][j]` is proved in
bounds from what the program checked or stored, and contracts and
invariants speak about rows with `len(g[i])`. It also tracks the
**rows' contents** when it would track those of the row alone: for rows
of ints, bools, floats, simple enums, scalar tuples, extern structs,
[records with known fields](#known-fields-of-elements), texts (the texts'
lengths) and rows again. `g[i][j] = v` then `g[i][j]` reads `v`, and
contracts say `g[i][j]`, `g[i][j].price`, `old(g)[i][j]` and
`forall i, j :: ... ==> g[i][j] == 0`. Rows of strs and payload
enums are known by their lengths only: each read of such a row
sees unknown values.

```tygin
// A jagged triangle: row i has i + 1 cells.
fn triangle(n: nat) -> (g: arr(arr(int), n))
  ensures forall i :: 0 <= i && i < n ==> len(g[i]) == i + 1
{
  var g = arr_empty[T = arr(int)](n);
  for i in 0..n
    invariant len(g) == i && (forall k :: 0 <= k && k < i ==> len(g[k]) == k + 1)
  {
    g = arr_push(g, arr_new(i + 1, 0));
  }
  g
}

// Writes into rows change no length: the caller keeps what it knew.
fn number_rows(g: &arr(arr(int), n)) {
  for i in 0..n {
    for j in 0..len(g[i]) {
      g[i][j] = i;
    }
  }
}

fn first_or(r: &arr(int, m), d: int) -> int = if m > 0 { r[0] } else { d }

fn main() {
  let g = triangle(4);
  number_rows(g);
  println(g[3][3]);             // 3: len(g[3]) == 4 is still known
  println(first_or(g[2], -1));  // 2: a row lent to a '&' parameter
  let old = replace(g, 0, arr_new(5, 7));
  println(len(old));  // 1
  free(old);
  println(g[0][4]);  // 7: the new row's length is known
  free(g);
}
```

- `g[i][j] = v` writes in place when `g` may be changed (owned, a `&`
  parameter or a field of one; not a part of a borrowed value), and so
  do `replace(g[i], j, v)` and a call that lends the row to a writing
  `&` parameter (`scale(g[i], 3)`: row `i` gets what the callee's
  `ensures` say, every other row stays). Such a write never changes a
  length, so a loop that only writes into rows keeps every `len(g[i])`,
  and so does a caller of a function that does. What they keep of the
  contents is [below](#which-rows-a-loop-changes).
- `replace(g, i, r)` stores `r` (its length and tracked contents) at
  `i` and gives back the old row; a function that replaces rows of a
  `&` parameter tells its caller nothing about the new lengths unless
  its `ensures` says so (`ensures len(g[i]) == k`).
- In static expressions `len(g)`, `len(g[i])` and `len(old(g)[i])`
  work for every array of rows; with tracked contents also `g[i][j]`,
  `old(g)[i][j]`, `g` and `g[i]` as contents (`ghost let s = g;`, a
  spec fn or lemma parameter `g: arr(arr(int))`, `perm(g[i], s, n)`),
  and for rows of rows `len(g[i][j])` and `g[i][j][k]`.
  Generic code knows them too: after `v = vec_push(v, row)` the elements
  `v.data[i][j]` of a `vec[arr(int)]` are known.
- `g[i] == r`, `same_value(g[i], r)` and `old(g)[i := r]` are about the whole
  row: its elements and its length.
- `arr(text, n)` is an array of rows of bytes: `len(names[i])` is
  tracked the same way (the bytes are not).
- Records hold arrays of arrays (`rows: arr(arr(int), h)`, with
  `len(s.rows[i])` in invariants), and `vec[arr(int)]` is a growable
  array of rows ([Collections](collections.md)). A channel message
  cannot be an array of arrays.

### Contents of rows

The contents of rows are tracked like those of an array alone, so loops
over a matrix state their progress with `forall i, j` and transposes
prove where each cell went ([`examples/matrix.tgn`](../../examples/matrix.tgn)
has more, and [`examples/row_contents.tgn`](../../examples/row_contents.tgn)
does it with bools, floats, records and three dimensions):

```tygin
// Every row of g has w cells, all v.
spec fn filled_with(g: arr(arr(int)), h: int, w: int, v: int) -> bool =
  forall i, j :: 0 <= i && i < h && 0 <= j && j < w ==> len(g[i]) == w && g[i][j] == v

fn fill(g: &arr(arr(int), h), w: nat, v: int)
  requires forall i :: 0 <= i && i < h ==> len(g[i]) == w
  ensures forall i, j :: 0 <= i && i < h && 0 <= j && j < w ==> g[i][j] == v
{
  for i in 0..h
    invariant forall k, j :: 0 <= k && k < i && 0 <= j && j < w ==> g[k][j] == v
  {
    for j in 0..w
      invariant forall m :: 0 <= m && m < j ==> g[i][m] == v
      invariant forall k, m :: 0 <= k && k < i && 0 <= m && m < w ==> g[k][m] == v
    {
      g[i][j] = v;  // the lengths stay: the loops keep len(g[i]) == w
    }
  }
}

// t[j][i] is g[i][j].
fn transpose(g: &arr(arr(int), h), w: nat) -> (t: arr(arr(int), w))
  requires forall i :: 0 <= i && i < h ==> len(g[i]) == w
  ensures forall j :: 0 <= j && j < w ==> len(t[j]) == h
  ensures forall i, j :: 0 <= i && i < h && 0 <= j && j < w ==> t[j][i] == g[i][j]
{
  var t = arr_empty[T = arr(int)](w);
  for j in 0..w
    invariant len(t) == j
    invariant forall k :: 0 <= k && k < j ==> len(t[k]) == h
    invariant forall i, k :: 0 <= i && i < h && 0 <= k && k < j ==> t[k][i] == g[i][k]
  {
    let col = arr_new(h, 0);
    for i in 0..h invariant forall m :: 0 <= m && m < i ==> col[m] == g[m][j] {
      col[i] = g[i][j];
    }
    t = arr_push(t, col);
  }
  t
}

// A row lent to a '&' parameter: the callee's 'ensures' tell what it holds.
fn double_first(r: &arr(int, m))
  requires m > 0 && -1000 <= r[0] && r[0] <= 1000
  ensures r[0] == 2 * old(r)[0]
  ensures forall j :: 1 <= j && j < m ==> r[j] == old(r)[j]
{
  r[0] = 2 * r[0];
}

fn main() {
  var g = arr_empty[T = arr(int)](2);
  g = arr_push(g, arr_new(3, 0));
  g = arr_push(g, arr_new(3, 0));
  fill(g, 3, 4);
  assert filled_with(g, 2, 3, 4);
  g[1][2] = 7;
  double_first(g[1]);  // only row 1 changes
  assert g[1][0] == 8 && g[1][2] == 7 && g[0][0] == 4;
  let t = transpose(g, 3);
  assert t[2][1] == 7;
  println(t[2][1]);  // 7
  free(t);
  free(g);
}
```

### Which rows a loop changes

A loop forgets the contents of the rows that it writes (not their lengths)
except what its invariant says, and a caller those that the function writes,
except what its `ensures` says. The other rows stay as they were, without
being told:

```tygin
// Only row r changes, and the caller knows it.
fn clear_row(g: &arr(arr(int), h), r: int)
  requires 0 <= r && r < h
  ensures forall j :: 0 <= j && j < len(g[r]) ==> g[r][j] == 0
{
  for j in 0..len(g[r])
    invariant forall k :: 0 <= k && k < j ==> g[r][k] == 0
  {
    g[r][j] = 0;  // the other rows are kept
  }
}

// Row 0 is a header.
fn clear_body(g: &arr(arr(int), h))
  requires h > 0 && len(g[0]) > 0
  ensures g[0][0] == old(g)[0][0]
  ensures forall i, j :: 1 <= i && i < h && 0 <= j && j < len(g[i]) ==> g[i][j] == 0
{
  for i in 1..h
    invariant forall k, j :: 1 <= k && k < i && 0 <= j && j < len(g[k]) ==> g[k][j] == 0
  {
    clear_row(g, i);  // has changed the rows from 1 to i - 1, not yet the rest
  }
}

fn main() {
  let g = arr_empty[T = arr(int)](2);
  let g = arr_push(g, arr_new(3, 5));
  let g = arr_push(g, arr_new(3, 6));
  clear_body(g);
  assert g[0][0] == 5 && g[1][2] == 0;
  println(g[0][0] + g[1][2]);  // 5
  free(g);
}
```

The checker sees which rows are written when the index of every write
`g[i][..]`, `f(g[i])` and `replace(g, i, r)` is

- the counter of the `for` itself: at the start of an iteration only the rows
  that it has passed have changed (also with `rev` and `step`);
- or the same through the whole loop: a literal, a name that the loop does not
  assign, or a sum or difference of these;
- in a function, for its callers: a literal or a parameter that is not
  reassigned.

With any other index (`g[i + 1]`, `g[order[i]]`, a `var` that moves) every row
may have changed: say in the invariant what has not. Arrays of records are the
same, `a[i].w = 0` leaves the elements that `i` has not come to. An array of
plain values (`arr(int)`) is not: a loop that writes it keeps what its
invariant says.

Of the rows that are written, the lengths are kept, at every depth that the
writes go through: `q[i][j][k] = v` keeps `len(q[i])` and `len(q[i][j])`,
`replace(q[i], j, r)` only `len(q[i])`. Of records in rows the other fields
are: `g[i][j].w = 0` keeps each `g[i][j].id`.

### Rows of linear values

A row may hold texts, records, linear enums, trait objects or rows.
Its elements are places, as in any [array of linear
values](#arrays-of-records-and-texts): `g[i][j]` borrows in place
(`g[i][j].price`, `match g[i][j] { .. }`, `f(g[i][j])` for a `&`
parameter, `g[i][j].price = 5`), `replace(g[i], j, v)` swaps an element
out, and `free(g)` frees every element of every row.

What is tracked is the same as for other rows: every row's length, the
[known fields](#known-fields-of-elements) of records, and for rows of texts the texts' lengths,
so a check of `len(g[0][1])` holds at the next read of `g[0][1]` until
something writes into the row. Of rows of linear enums and of other
records only the length is known: each read of an element is fresh. A
function that takes the row as a `&` parameter knows its contents for
the whole call:

```tygin
fn words(n: nat) -> (r: arr(text, n)) {
  var r = arr_empty[T = text](n);
  for i in 0..n invariant len(r) == i {
    r = arr_push(r, text_of("w"));
  }
  r
}

// Inside, len(line[j]) is the same at every read.
fn first_bytes(line: &arr(text, n)) -> int requires n < 1000000 {
  var s = 0;
  for j in 0..n invariant 0 <= s && s <= j * 255 {
    if len(line[j]) > 0 {
      s = s + byte_at(line[j], 0);
    }
  }
  s
}

fn main() {
  var lines = arr_empty[T = arr(text)](2);
  lines = arr_push(lines, words(2));
  lines = arr_push(lines, words(3));
  println(lines[1][2]);            // w
  println(first_bytes(lines[1]));  // 357
  free(replace(lines, 0, words(1)));
  free(lines);  // every text of every row
}
```
