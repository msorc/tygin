# Verified Tygin patterns

Each program below verifies with `tygin check` and runs with `tygin run`.
Copy the shape, not just the code: the comments say which fact each
proof needs and where it comes from.

## Contents

1. [Validate input once, then rely on it](#validate-input-once-then-rely-on-it)
2. [Sorting (sorted + permutation) and exact binary search](#sorting-and-binary-search)
3. [Lists with their length in the type](#lists-with-their-length-in-the-type)
4. [A state machine of records in a slot array](#a-state-machine-of-records-in-a-slot-array)
5. [Arrays of records and texts](#arrays-of-records-and-texts)
6. [Parallel sum over a counted channel of records](#parallel-sum-over-a-counted-channel-of-records)
7. [Byte input: word count](#byte-input-word-count)
8. [Ints until the end of input](#ints-until-the-end-of-input)
9. [Line input into a growing buffer](#line-input-into-a-growing-buffer)
10. [Collections: vec, map, set, deque](#collections-vec-map-set-deque)
    and [iterators](#iterators-stditer-and-for-x-in-it)
11. [Parsing and printing JSON](#parsing-and-printing-json)
12. [Text tools: words, lines, options](#text-tools-words-lines-options)
    and [services: signatures, URLs, tables, logs](#services-signatures-urls-tables-logs)
13. [UTF-8: code points of a text](#utf-8-code-points-of-a-text)
14. [Geometry: vectors and matrices](#geometry-vectors-and-matrices)
15. [Parallel loops over shared arrays](#parallel-loops-over-shared-arrays)

The stdin skeleton (read `n`, then `n` ints; `argmax` with a `forall`
ensures) is in SKILL.md.

## Validate input once, then rely on it

Input values are unknown to the checker. Write the property as a `spec
fn`, a checking function whose `ensures` links its boolean answer to the
property, and `requires` it where it is needed. The `if` around the call
is what makes the precondition provable.

```tygin
// Check untrusted input once, prove the check, then rely on it.

spec fn digits(a: arr(int), n: int) -> bool =
  forall k :: 0 <= k && k < n ==> 0 <= a[k] && a[k] <= 9

// The ensures ties the runtime answer to the static fact.
fn all_digits(a: &arr(int, n)) -> (ok: bool) ensures ok ==> digits(a, n) {
  var ok = true;
  for i in 0..n invariant ok ==> digits(a, i) {
    if a[i] < 0 || a[i] > 9 {
      ok = false;
    }
  }
  ok
}

// Same check with an early exit: after 'break' the loop's facts come
// from the break path, so 'ok == false' is all that is known there.
fn all_digits_fast(a: &arr(int, n)) -> (ok: bool) ensures ok ==> digits(a, n) {
  var ok = true;
  for i in 0..n invariant ok && digits(a, i) {
    if a[i] < 0 || a[i] > 9 {
      ok = false;
      break;
    }
  }
  ok
}

// Needs the fact: a[i] is used as an index into counts.
fn histogram(a: &arr(int, n)) -> arr(int, 10) requires digits(a, n) {
  let counts = arr_new(10, 0);
  for i in 0..n
    invariant forall k :: 0 <= k && k < 10 ==> 0 <= counts[k] && counts[k] <= i
  {
    let d = a[i];
    counts[d] = counts[d] + 1;  // in bounds: digits(a, n)
  }
  counts
}

fn main() {
  let n = read_int();
  if n >= 0 {
    let a = arr_new(n, 0);
    for i in 0..n {
      a[i] = read_int();
    }
    if all_digits(a) && all_digits_fast(a) {
      let h = histogram(a);  // allowed: the check proved digits(a, n)
      for d in 0..10 {
        print(h[d]);
        print(" ");
      }
      println();
      free(h);
    } else {
      println("not all digits");
    }
    free(a);
  }
}
```

Variants of the same idea: a guard `if 0 <= i && i < len(a) { ... a[i]
... }` for one value; an indexed enum `enum parsed(ok: bool, n) {
Bad(code: int) where !ok, Good(v: int(n)) where ok && 300 <= n && n <=
850 }` when the checked value should travel in a type.

## Sorting and binary search

To sort, `import "std/order"` and call `sort(a)` (heapsort, O(n log n),
not stable): it ensures
`perm_of(a, old(a), n)` and `in_order(a, n)` (`forall i, j :: 0 <= i &&
i <= j && j < n ==> !(a[j] < a[i])`), for any `Ord + Copy` element
(floats: when `no_nan(old(a), n)`). A search can `requires in_order(a,
n)` and take the sorted array as it is (`examples/sort_search.tgn`).
The program below proves its own sort instead, the way to state other
orders (descending, by a key).

`sorted` is a `spec fn`; `perm` and `swap` come from the multiset
library of the standard library (`std/mset.tgn`, `import "std/mset"`). Doing every write
through `swap` keeps `perm(a, old(a), n)` invariant for free. The
selection sort's second invariant ("everything sorted so far is <=
everything left") is what lets the new minimum extend the sorted prefix.

```tygin
// Selection sort proved sorted AND a permutation, then a binary search
// whose answer is exact. The mset library path is relative to this file.
import "std/mset"

spec fn sorted(a: arr(int), n: int) -> bool =
  forall i, j :: 0 <= i && i <= j && j < n ==> a[i] <= a[j]

fn sort(a: &arr(int, n)) ensures sorted(a, n) && perm(a, old(a), n) {
  for i in 0..n
    invariant sorted(a, i) && perm(a, old(a), n)
    invariant forall p, q :: 0 <= p && p < i && i <= q && q < n ==> a[p] <= a[q]
  {
    // find the smallest of a[i..n)
    var m = i;
    for j in i + 1..n
      invariant i <= m && m < n && (forall k :: i <= k && k < j ==> a[m] <= a[k])
    {
      if a[j] < a[m] {
        m = j;
      }
    }
    swap(a, i, m);  // from mset: keeps perm(a, old(a), n)
  }
}

// -1 exactly when x is absent; otherwise an index holding x.
fn find(a: &arr(int, n), x: int) -> (r: int)
  requires sorted(a, n)
  ensures r == -1 ==> (forall k :: 0 <= k && k < n ==> a[k] != x)
  ensures r != -1 ==> 0 <= r && r < n && a[r] == x
{
  var lo = 0;
  var hi = n;
  while lo < hi
    invariant 0 <= lo && lo <= hi && hi <= n
    invariant forall k :: 0 <= k && k < lo ==> a[k] < x
    invariant forall k :: hi <= k && k < n ==> a[k] > x
    decreases hi - lo
  {
    let mid = lo + (hi - lo) / 2;
    if a[mid] < x {
      lo = mid + 1;
    } else if a[mid] > x {
      hi = mid;
    } else {
      lo = mid;  // found: leave with a[lo] == x and lo < hi
      break;
    }
  }
  if lo < hi { lo } else { -1 }
}

fn main() {
  let a = arr_new(6, 0);
  a[0] = 42;
  a[1] = 7;
  a[2] = 19;
  a[3] = 3;
  a[4] = 25;
  a[5] = 7;
  sort(a);
  for i in 0..6 {
    print(a[i]);
    print(" ");
  }
  println();
  println(find(a, 19));  // allowed: sort ensured sorted(a, 6)
  println(find(a, 8));   // -1
  free(a);
}
```

Notes:

- `find`'s loop keeps two quantified invariants that split the array at
  `lo` and `hi`; the exit condition plus these give the exact `ensures`.
- The found case leaves with `break`, so after the loop the checker
  knows *either* `lo >= hi` and the invariants *or* the break's facts
  (`a[lo] == x`, `lo < hi`): the final `if lo < hi` separates them.
- `old(a)` may be used only on a borrowed (`&`) array parameter, in
  `ensures`, invariants and asserts. Elsewhere (in `main`, or for the
  contents between two loops) name the contents with a ghost:
  `ghost let input = a; sort(a); assert perm(a, input, n);`.
- To write elements directly instead of through `swap`, call
  `mset_store(a, n, i, v)` just before `a[i] = v`, or take a ghost
  `ghost let s = a;` before the write and call `mset_store(s, n, i, v)`
  after it; it states how the multiset changes.

## Lists with their length in the type

A recursive enum is linear and lives on the heap. Its index (`n`) is the
length, proved through every function. `&list(n)` borrows; an owned
`match` takes a node apart and must use up every part.

```tygin
overflow off
// A linked list whose length is in its type. Lists are linear: every
// list is matched (owned), freed, moved or returned exactly once.
enum list(n: nat) {
  Nil where n == 0,
  Cons(head: int, tail: list(m)) where n == m + 1,
}

// Borrowed (&): reads only. The result type says it is exactly n.
fn length(l: &list(n)) -> int(n) decreases n =
  match l { Nil => 0, Cons(_, t) => 1 + length(t) }

// Owned: the match takes the node apart; every bound part is used up.
fn rev_onto(l: list(n), acc: list(m)) -> list(n + m) decreases n =
  match l { Nil => acc, Cons(h, t) => rev_onto(t, Cons(h, acc)) }

fn reverse(l: list(n)) -> list(n) = rev_onto(l, Nil)

// Builds [a[0], ..., a[n-1]] in a loop: an owned list in a var.
fn from_array(a: &arr(int, n)) -> list(n) {
  var out = Nil;
  for i in 0..n invariant out.n == i {
    out = Cons(a[n - 1 - i], out);
  }
  out
}

// A borrowed walk: p steps through a list the caller still owns.
fn print_all(l: &list(n)) {
  var p = l;
  while p != Nil decreases p.n {
    match p {
      Cons(h, t) => {
        print(h);
        print(" ");
        p = t;
      }
    }
  }
  println();
}

fn main() {
  let a = arr_new(4, 0);
  for i in 0..4 {
    a[i] = 10 * i;
  }
  let l = from_array(a);
  free(a);
  let r = reverse(l);
  print_all(r);     // 30 20 10 0
  assert r.n == 4;  // r.n: the index of r (proofs only)
  println(length(r));
  free(r);
}
```

- `decreases n` works because the `Cons` arm knows `n == m + 1` and
  `n: nat` gives `n >= 0`.
- A walk that only reads is shortest as `for x in l { ... }` (or
  `for i, x in l invariant k == i { ... }`): the list is borrowed for
  the loop (owned or `&`), `x` is the head (borrowed if linear), and
  with a length index `i < n` holds in the body and `i == n` after it;
  no `decreases`.
- In a loop over a `var` holding a list, `cur.n` (or `p.n`) names its
  index in invariants and `decreases`; it is not a runtime value.
- `cur != Nil` tests the variant without moving `cur`, so the `match`
  in the body needs no `Nil` arm.
- An owned walk: `var cur = l; while cur != Nil decreases cur.n { match
  cur { Cons(h, t) => { ...; cur = t; } } } free(cur);` (the final
  `Nil` must be used up too).
- `rev_onto` is a tail call, so it runs in constant stack;
  `Cons(h, f(t))` is not (about 32 bytes of the 1 GiB main stack per
  element).

## A state machine of records in a slot array

The state is an index of the record, every transition is an impl
function whose types allow only legal moves, and many records live in
an array of a slot enum. `book[i]` borrows an element in place;
`replace(book, i, v)` swaps one out (owned) and must be used up.

```tygin
// An order state machine. The state is an index of the record type, and
// each transition is an impl function whose types forbid illegal moves:
// ship(o) on an unpaid order is a type error, not a runtime check.
enum State { Created, Paid, Shipped }

type order(s: State, p) requires p >= 0 {
  id: int,
  state: State(s),
  price: int(p),
}

impl order {
  fn new_order(id: int, price: nat) -> order(Created, price) =
    order { id: id, state: Created, price: price }

  fn pay(o: order(Created, p)) -> order(Paid, p) {
    let order { id, price } = o;  // destructure: only inside the impl
    order { id: id, state: Paid, price: price }
  }

  fn ship(o: order(Paid, p)) -> order(Shipped, p) {
    let order { id, price } = o;
    order { id: id, state: Shipped, price: price }
  }

  // A precondition on the state index instead of a new state.
  fn cancel(o: order(s, p)) requires s != Shipped {
    let order { id } = o;  // non-linear fields may be left out
  }
}

// A slot enum gives each place an Empty state (arr_new(n, Empty) fills
// them all). A plain list of orders is an arr(order, n) too: start with
// arr_empty[T = order](cap) and arr_push (see "Arrays of records").
enum slot { Empty, Full(o: order) }

// Take the element out with replace, change it, put it back.
fn pay_at(book: &arr(slot, n), i: int) -> bool requires 0 <= i && i < n =
  match replace(book, i, Empty) {
    Empty => false,
    Full(o) => {
      if o.state == Created {                  // the field read refines s to Created
        free(replace(book, i, Full(pay(o))));  // frees the Empty we put in
        true
      } else {
        free(replace(book, i, Full(o)));
        false
      }
    }
  }

fn ship_at(book: &arr(slot, n), i: int) -> (ok: bool, gain: int)
  requires 0 <= i && i < n
  ensures gain >= 0
{
  match replace(book, i, Empty) {
    Empty => (false, 0),
    Full(o) => {
      if o.state == Paid {
        let p = o.price;  // >= 0 by the record's invariant
        free(replace(book, i, Full(ship(o))));
        (true, p)
      } else {
        free(replace(book, i, Full(o)));
        (false, 0)
      }
    }
  }
}

// book[i] borrows the element in place: a read-only look.
fn count(book: &arr(slot, n), s: State) -> int {
  var k = 0;
  for i in 0..n invariant 0 <= k && k <= i {
    match book[i] {
      Empty => {}
      Full(o) => {
        if o.state == s {
          k = k + 1;
        }
      }
    }
  }
  k
}

fn main() {
  let book = arr_new(10, Empty);  // only a field-less variant can fill it
  free(replace(book, 3, Full(new_order(1, 30))));
  free(replace(book, 5, Full(new_order(2, 50))));
  println(pay_at(book, 3));  // true
  println(pay_at(book, 3));  // false: already paid
  let (ok, gain) = ship_at(book, 3);
  println(ok);
  println(gain);  // 30
  match replace(book, 5, Empty) {
    Empty => {}
    Full(o) => {
      if o.state != Shipped {
        cancel(o);
      } else {
        free(o);
      }
    }
  }
  println(count(book, Shipped));  // 1
  free(book);                     // frees every order still in it
}
```

- `if o.state == Created` refines the state index inside the branch, so
  `pay(o)` type-checks there.
- `free(replace(book, i, Full(x)))` puts `x` in and frees what was there
  (the `Empty` placed earlier). A `replace` result that is not used up
  is "this slot result is dropped and would leak".
- While `match book[i]` borrows an element, its arms may not change or
  use up `book`; swap the element out first.
- Revenue-style facts (`gain >= 0`) come from the record invariant
  (`requires p >= 0`), known whenever a record is read.

## Arrays of records and texts

An `arr(order, n)` holds the records themselves. Nothing can fill every
slot of a new one, so it starts empty and grows; a `vec[order]` does
the same behind its functions. Elements are read in place and moved out
only by `replace`/`arr_pop`/`vec_pop`.

```tygin
overflow off
import "std/vec"

type item(q) requires q >= 0 {
  name: str,
  qty: int(q),
}

impl item {
  fn mk(name: str, qty: nat) -> item(qty) = item { name: name, qty: qty }
}

fn stock(a: &arr(item, n)) -> (s: int) ensures s >= 0 {
  var s = 0;
  for i in 0..n invariant s >= 0 {
    s = s + a[i].qty;  // in place; qty >= 0 from the invariant of each read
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
  for i in 0..vec_len(lines) invariant lines.n == 2 {
    total = total + len(lines.data[i]);  // v.data[i] borrows the text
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

## Parallel sum over a counted channel of records

`slice(a, i, j)` copies a chunk (proved `0 <= i <= j <= len(a)`), which
moves into the task. A counted channel `channel[T = part, n = 4]`
promises exactly 4 messages: each worker's endpoint `sender[part](1)`
owes one, `close(tx)` needs `len(tx) == 0`, and each `recv` is proved to
find a message. Records travel with their invariant, so `p.chunk` is a
safe index.

```tygin
overflow off
// Parallel sum: 4 tasks each get their own chunk (a slice, moved into
// the task) and send back a record over one counted channel.
type part(k) requires 0 <= k && k < 4 {
  chunk: int(k),
  sum: int,
}

impl part {
  fn mk(k: int, s: int) -> part(k) requires 0 <= k && k < 4 =
    part { chunk: k, sum: s }
}

// A spawned function owns its arguments (no & params) and returns nothing.
// sender[part](1): this endpoint must send exactly one message.
fn worker(k: int, a: arr(int, n), out: sender[part](1))
  requires 0 <= k && k < 4
{
  var s = 0;
  for i in 0..n {
    s = s + a[i];
  }
  free(a);
  send(out, mk(k, s));  // moves the record; the count drops to 0
  close(out);           // allowed only when the count is 0
}

fn main() {
  let a = arr_new(100, 0);
  for i in 0..100 {
    a[i] = i;
  }
  // Messages are written without indices: T = part, not part(k).
  let (tx, rx) = channel[T = part, n = 4](4);
  for k in 0..4 invariant len(tx) == 4 - k {
    spawn worker(k, slice(a, 25 * k, 25 * k + 25), clone[n = 1](tx));
  }
  close(tx);  // len(tx) == 0 now
  let sums = arr_new(4, 0);
  for got in 0..4 invariant len(rx) == 4 - got {
    let p = recv(rx);       // proved: a message is still owed
    sums[p.chunk] = p.sum;  // in bounds: the invariant came with the record
    free(p);
  }
  close(rx);
  println(sums[0] + sums[1] + sums[2] + sums[3]);  // 4950
  free(sums);
  free(a);
}
```

- Spawned functions take every argument by value (no `&` parameters)
  and return nothing; results come back over channels.
- `clone[n = 1](tx)` splits one message off `tx`'s count; the loop
  invariant must track `len(tx)` (and `len(rx)`), or the loop forgets it.
- For an unknown number of messages use an uncounted channel and a
  `select` with a `closed(rx)` arm (see syntax.md, Tasks).

## Byte input: word count

`read_byte()` returns `-1` at the end of input, otherwise `0..255`, and
the checker knows that range.

```tygin
overflow off
// Counts lines, words and bytes of stdin. read_byte() is 0..255, or -1
// at the end of the input; the checker knows that range.
fn is_space(b: int) -> bool = b == 32 || b == 10 || b == 9 || b == 13

fn main() {
  var lines = 0;
  var words = 0;
  var bytes = 0;
  var in_word = false;
  var b = read_byte();
  while b >= 0 {  // no decreases: input length is unknown, so this may run forever
    bytes = bytes + 1;
    if b == 10 {
      lines = lines + 1;
    }
    if is_space(b) {
      in_word = false;
    } else if !in_word {
      in_word = true;
      words = words + 1;
    }
    b = read_byte();
  }
  print(lines);
  print(" ");
  print(words);
  print(" ");
  println(bytes);
}
```

## Ints until the end of input

`read_int()` stops the program ("expected an integer on stdin") at the
end of input or on a non-number, so use it only when the input format
guarantees the numbers. To stop cleanly at EOF, parse bytes:

```tygin
overflow off
// Reads whitespace-separated ints until the end of input. read_int()
// stops the program at the end of input, so a reader that must notice
// EOF parses bytes itself and returns an enum.
enum num { End, Num(v: int) }

fn is_space(c: int) -> bool = c == 32 || c == 10 || c == 13 || c == 9

// The next int on stdin, or End. A '-' or other junk counts as 0.
fn next_int() -> num {
  var c = read_byte();
  while is_space(c) {
    c = read_byte();
  }
  if c < 0 {
    End
  } else {
    var neg = false;
    if c == 45 {  // '-'
      neg = true;
      c = read_byte();
    }
    var v = 0;
    while 48 <= c && c <= 57 {  // '0'..'9'
      v = v * 10 + (c - 48);
      c = read_byte();
    }
    Num(if neg { -v } else { v })
  }
}

fn main() {
  var sum = 0;
  var count = 0;
  var going = true;
  while going {
    match next_int() {
      End => {
        going = false;
      }
      Num(v) => {
        sum = sum + v;
        count = count + 1;
      }
    }
  }
  print(count);
  print(" numbers, sum ");
  println(sum);
}
```

## Line input into a growing buffer

`read_line()` gives `Eof` or `Line(t)` with an owned text; `parse_int(t)`
gives `IsInt(v)` or `NotInt`. A `var` array can be replaced, but only
after the old one was used up (`buf = grow(buf)` moves it). A loop that
reassigns `buf` forgets its length, so the invariant says
`used <= len(buf)`.

```tygin
overflow off
// Reads one number per line until the end of the input into a growing
// buffer, skipping lines that are not numbers, then prints them in
// reverse order and a summary line built as a text.

// A bigger copy: the old array is moved in and freed.
fn grow(a: arr(int, n)) -> arr(int, 2 * n + 1) {
  let b = arr_new(2 * n + 1, 0);
  for i in 0..n {
    b[i] = a[i];
  }
  free(a);
  b
}

fn main() {
  var buf = arr_new(4, 0);
  var used = 0;
  var bad = 0;
  var going = true;
  while going invariant 0 <= used && used <= len(buf) {
    match read_line() {
      Eof => {
        going = false;
      }
      Line(t) => {
        match parse_int(t) {
          IsInt(v) => {
            if used == len(buf) {
              buf = grow(buf);  // moves the old array, stores the new one
            }
            buf[used] = v;
            used = used + 1;
          }
          NotInt => {
            bad = bad + 1;
          }
        }
        free(t);  // every line is an owned text
      }
    }
  }
  var i = used;
  while i > 0 invariant 0 <= i && i <= used && used <= len(buf) decreases i {
    i = i - 1;
    println(buf[i]);
  }
  free(buf);
  // Build "N bad" as an owned text.
  let suffix = text_of(" bad");                     // a borrowed argument must be a name
  let msg = append_text(int_to_text(bad), suffix);  // uses up its first argument
  println(msg);
  free(msg);
  free(suffix);
}
```

## Collections: vec, map, set, deque

Do not write a growable array or a dictionary by hand: import the
verified library (`std/` in the Tygin repository, built into `tygin`:
`import "std/vec"`, from any file). Each collection is a linear record held in a
`var`; functions that change its size take it and give it back.

```tygin
overflow off
import "std/vec"
import "std/map"

// Read n, then n ints; print each distinct value with its count, in
// increasing order, and the values in input order.
fn main() {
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
- `set.tgn` (`set_add`, `set_has`, `set_size`, `set_at`) and `deque.tgn`
  (`deque_push_back`, `deque_pop_front`, ...) work the same way; the full
  API is in `docs/language/collections.md`.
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
- `slotmap.tgn`: objects that refer to each other: `slotmap[T](n, c)`,
  `let (h, m) = slotmap_insert(slotmap_empty[T = unit_t](), u);` gives a
  copyable `slotmap_handle[unit_t]` to keep in fields and arrays (of `unit_t` itself too; another type's handle is a type error); `slotmap_has(m,
  h)`, `slotmap_get(m, h)` (option, Copy), `slotmap_index(m, h)` (-1 when
  stale) then `m.vals[i].hp = 5` in place, `slotmap_take(m, h)` ->
  `(option[T], map)`, `slotmap_remove(m, h)`, `slotmap_none()` (`slotmap_none[T = unit_t]()` where no type is expected); walk
  `for i in 0..slotmap_len(m) { .. slotmap_handle_at(m, i) .. m.vals[i] .. }`,
  remove in a walk with `rev` and `slotmap_take_at(m, i)`; loop invariants
  `slotmap_in(m.gens, m.c, h.slot, h.gen)` / `slotmap_stale(..)`; compare
  handles with `a == b`.
- `hashmap.tgn` is a hash map with the same shape (`hashmap_new(k0, v0)`,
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
  (from `hash.tgn`, which it imports; impls for int, u64, i128, bool, text and
  option[T]) and `Eq`, so texts and records (with an impl) are keys too.
  The checker proves every impl hashes equal keys alike: `hash` may
  compute only from its argument (no input, clocks, random numbers,
  files, channels, extern fns or function values) and the key type may
  hold no float. For an enum key, write the impl:

```tygin
overflow off
import "std/hash"
import "std/hashmap"

enum Color { Red, Green, Blue }

impl Hash for Color {
  fn hash(c: &Color) -> int = match c { Red => 1, Green => 2, Blue => 3 }
}

fn main() {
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

## Parsing and printing JSON

`std/json.tgn` (`docs/language/json.md`) has a linear `json` value
(`JNull`, `JBool`, `JInt`, `JNum`, `JStr`, `JArr(jlist)`, `JObj(jfields)`),
`json_parse(&text) -> result[json, json_error]`, `json_to_text`,
`json_to_pretty`, `json_get(v, "key")` (an `option[json]` **copy** to
free), `json_get_int(v, "key")` and friends, `json_error_text(e)`. Free a
parsed value with `json_free(v)` on every path; to read without copying,
write a function over `&json` / `&jlist(n)` and `match` on the borrowed
value (recursion `decreases n`).

```tygin
import "std/json"

fn main() {
  let t = text_of("{\"items\": [1, 2, 3], \"ok\": true}");
  match json_parse(t) {
    Err(e) => {
      let msg = json_error_text(e);
      println(msg);
      free(msg);
    }
    Ok(doc) => {
      match json_get(doc, "items") {
        Some(items) => {
          println(json_len(items));  // 3
          json_free(items);
        }
        None => println("no items"),
      }
      json_free(doc);
    }
  }
  free(t);
}
```

To write a parser of your own over a text, use the library's shape: a
success variant that carries the next position and says in its `where`
clause that it is past the start and not past the end
(`POk(v, next: int(m)) where i < m && m <= n`), `decreases n - i`
(lexicographic `n - i, k` between mutually recursive functions), and
free what was built on every failure path.

## Text tools: words, lines, options

`std/text`, `std/path` and `std/args` (`docs/language/text-tools.md`). A
helper that checks the number of words says so in its `ensures`, and
after its `?` the indices prove themselves.

```tygin
import "std/args"
import "std/text"
import "std/vec"

enum bad { WrongArity(want: int), NotANumber }

fn arity(count: int, want: int) -> (r: result[int, bad])
  ensures r == Ok ==> count == want
= if count == want { Ok(want) } else { Err(WrongArity(want)) }

fn number(w: &text(n)) -> result[int, bad] =
  match parse_int(w) { IsInt(v) => Ok(v), NotInt => Err(NotANumber) }

// "move 3 4"
fn parse(line: &text(n)) -> result[(int, int), bad] {
  let words = text_words(line);
  defer free(words);
  arity(vec_len(words), 3)?;
  Ok((number(words.data[1])?, number(words.data[2])?))
}

fn main() {
  var a = args_new("moves [options] LINE", "Reads a move.");
  a = args_flag(a, "quiet", "q", "print nothing");
  match args_parse(a) {
    Err(e) => {
      println(args_error_text(e));
      free(e);
    }
    Ok(a) => {
      let line = if len(a.rest) > 0 {
        slice(a.rest[0], 0, len(a.rest[0]))
      } else {
        text_of("move 3 4")
      };
      let r = parse(line);
      if !args_has(a, "quiet") {
        println(r);  // Ok((3, 4))
      }
      free(line);
      free(a);
    }
  }
}
```

Edge cases: `text_split` keeps empty pieces (an empty text is one),
`text_words` has none; `text_lines` drops `\n` and `\r\n` and a newline
at the end starts no further line; an empty needle is found at once.

## An HTTP service

`std/http` and `std/http_server` (`docs/language/http.md`). The state goes
through `answer` and comes back; `examples/http_orders.tgn` does the same
with a map of orders and tests it without a network.

```tygin
import "std/http"
import "std/http_server"

fn answer(hits: u32, r: &http_request) -> (u32, result[http_response, http_error]) =
  if http_route(r, "POST /hits") {
    let n = wrap_u32(hits + 1);
    (n, Ok(http_text(200, f"{n}\n")))
  } else {
    (hits, Err(http_no_route(r)))
  }

fn counter() -> own fn(&http_request) -> result[http_response, http_error] {
  var hits: u32 = 0;
  |r: &http_request| -> result[http_response, http_error] {
    let (next, a) = answer(hits, r);
    hits = next;
    a
  }
}

fn main() {
  if arg_count() > 1 {
    match listen_tcp("127.0.0.1", 8080) {
      ListenFailed(code) => println(f"cannot listen ({code})"),
      Listening(l) => http_run_state(l, http_options_new(), counter()),
    }
  }
}
```

## Services: signatures, URLs, tables, logs

`std/sha256`, `std/hex`, `std/url`, `std/csv` and `std/log`
(`docs/language/service-libraries.md`). Everything from outside is a
`result` to match; `r.width` makes the columns of a table proved.

```tygin
import "std/csv"
import "std/hex"
import "std/log"
import "std/sha256"
import "std/url"

// Is sig (64 hex digits) the HMAC of body? Never compare it with ==.
fn signed(key: &text(n), body: &text(m), sig: &text(k)) -> bool =
  match hex_decode(sig) {
    Err(_) => false,
    Ok(given) => {
      let want = sha256_hmac(key, body);
      let r = sha256_equal(given, want);
      free(want);
      free(given);
      r
    }
  }

// The parameter 'name' of a request target such as "/find?name=x".
fn param(target: &text(n), name: str) -> option[text] =
  match url_parse_ref(target) {
    Err(_) => None,
    Ok(u) => {
      let r: option[text] = match u.query {
        None => None,
        Some(q) => match url_query_parse(q) {
          Err(_) => None,
          Ok(v) => {
            let found = url_query_value(v, name);
            free(v);
            found
          }
        }
      };
      free(u);
      r
    }
  }

fn load(out: log_handle, table: &text(n)) {
  let r = csv_text(table);
  r.width = 2;
  var more = true;
  while more invariant r.width == 2 {
    match csv_next(r) {
      CsvEnd => {
        more = false;
      }
      CsvFailed(e) => {
        let why = csv_error_text(e);
        out.log_warn("bad row").log_text("why", why).log_end();
        free(why);
      }
      CsvRow(row) => {
        println(f"{row.data[0]} = {row.data[1]}");  // both proved to be there
        free(row);
      }
    }
  }
  free(r);
}

fn main() {
  let out = log_new(LogInfo);
  let target = text_of("/find?q=a%20b");
  match param(target, "q") {
    Some(q) => {
      out.log_info("request").log_text("q", q).log_int("status", 200).log_end();
      println(signed(target, q, q));  // false
      free(q);
    }
    None => {}
  }
  free(target);
  let table = text_of("x,1\ny\nz,\"2, 3\"\n");
  load(out, table);
  free(table);
}
```

## SQLite

`std/sqlite` (`docs/language/sqlite.md`). Each `sql_db`, `sql_stmt`,
`sql_tx`, `sql_error` is freed once; `defer free(..)` right after it is
made. A function that reads a row takes `&sql_stmt(d, COLUMNS)`.

```tygin
import "std/sqlite"
import "std/vec"

type user {
  pub id: int,
  pub name: text,
  pub age: option[int],
}

impl user {
  fn user_row(q: &sql_stmt(d, 3)) -> result[user, sql_error] {
    let id = q.sql_int(0)?;
    let age = q.sql_int_opt(2)?;  // NULL is None
    Ok(user { id: id, name: q.sql_text(1)?, age: age })
  }
}

fn users(db: &sql_db(d), min_id: int) -> result[vec[user], sql_error] {
  var all = vec_empty[T = user]();
  errdefer free(all);
  let q = db.sql_query("SELECT id, name, age FROM users WHERE id >= ?", 3)?;
  defer free(q);
  q.sql_bind_int(1, min_id);
  while q.sql_step(db)? {
    all = vec_push(all, user_row(q)?);
  }
  Ok(all)
}

// All of the names, or none if one is there already.
fn add_users(db: &sql_db(d), names: &vec[text](n, c)) -> result[bool, sql_error] {
  let tx = db.sql_begin()?;
  defer free(tx);  // a rollback, unless committed
  let add = db.sql_prepare("INSERT INTO users (name) VALUES (:name)")?;
  defer free(add);
  for i in 0..vec_len(names) {
    add.sql_bind_text(add.sql_param(":name"), names.data[i]);
    add.sql_run(db)?;
  }
  tx.sql_commit(db)
}

fn run() -> result[int, text] {
  let db = sql_memory().sql_err_text("opening")?;
  defer free(db);
  db.sql_exec("CREATE TABLE users (id INTEGER PRIMARY KEY, name TEXT NOT NULL UNIQUE, age INT)").sql_err_text("making the table")?;
  let names = vec_push(vec_push(vec_empty[T = text](), text_of("ann")), text_of("ann"));
  defer free(names);
  match add_users(db, names) {
    Ok(_) => println("added"),
    Err(e) => {
      println(if sql_is_duplicate(e) { "taken" } else { "failed" });  // taken
      free(e);
    }
  }
  let all = users(db, 0).sql_err_text("listing")?;
  defer free(all);
  Ok(vec_len(all))  // 0: the first ann was rolled back
}

fn main() {
  match run() {
    Ok(n) => println(n),
    Err(e) => {
      println(e);
      free(e);
    }
  }
}
```

A `convert fn` from `sql_error` is not applied by a `?` that has a `defer`
before it ("'?' would return an error of type sql_error"): convert with a
function, as `db_step` in `examples/sqlite.tgn` does.

## UTF-8: code points of a text

`std/utf8.tgn` (`docs/language/utf8.md`) decodes and encodes UTF-8
over texts, with the Unicode well-formedness rules as per-position
specs. Walk a text with `utf8_decode` (works at any byte; `Invalid`
where no sequence starts) and `utf8_next` (the next boundary, one byte
past an invalid one), validate with `utf8_check`, build with
`utf8_append`, whose `ensures` keeps `utf8_valid` and adds one to
`utf8_length`, so a building loop carries both in its invariant.

```tygin
import "std/utf8"

// The code points of t, printed; a bad byte as '?'.
fn dump(t: &text(n)) {
  var i = 0;
  while i < n invariant 0 <= i && i <= n decreases n - i {
    match utf8_decode(t, i) {
      Char(c) => println(c),
      Invalid => println("?"),
    }
    i = utf8_next(t, i);
  }
}

// A valid text of k copies of code point c.
fn repeat(c: int, k: nat) -> (r: text(m))
  requires utf8_scalar(c)
  ensures utf8_valid(r, m) && utf8_length(r, m) == k
{
  var r = text_of("");
  utf8_valid_step(r, 0, 0);  // unfold the definitions at the empty text
  utf8_count_step(r, 0, 0);
  for j in 0..k invariant utf8_valid(r, len(r)) && utf8_length(r, len(r)) == j {
    r = utf8_append(r, c);
  }
  r
}

fn main() {
  let t = repeat(0x20AC, 3);  // "€€€": 9 bytes, 3 code points
  println(f"{t} {len(t)} {utf8_count(t)} {utf8_check(t)}");
  dump(t);
  free(t);
  match read_line() {
    Eof => {}
    Line(l) => {
      if utf8_check(l) {
        println(utf8_count(l));
      } else {
        println("not UTF-8");
      }
      free(l);
    }
  }
}
```

`utf8_char(t, i)` (the code point without the enum) needs
`utf8_width(t, n, i) > 0`: guard it with `if utf8_width_at(t, i) > 0`.
To make the solver look at known bytes (a literal), call
`utf8_width_def(t, n, i)` / `utf8_cp_def(t, n, i)` first.

## Geometry: vectors and matrices

`std/vec3` and `std/mat4` (`docs/language/geometry.md`) are copyable
extern structs (no `free`): `vec3 { x, y, z }` and a column-major
OpenGL-style `mat4 { c0, c1, c2, c3 }` of `vec4` columns (`m.c3.x` is
the x translation); `std/vec3f`/`std/mat4f` are the same with `f32`
(`vec3f_add`, `mat4f_mul`, literals `1.0f32`). Each function's
`ensures` states every component as the rounded result unless it is
NaN (`r.x == a.x + b.x || is_nan(a.x + b.x)`), with no `requires` on the
inputs: put `is_finite` on your own function's inputs and you get the
plain equations. `vec3_normalize` requires a positive, finite squared
length (test `vec3_length2(v)` first, or use `vec3_try_normalize` ->
`option[vec3]`). Rotation entries of a finite angle are in -1..1
(`fabs(r.c1.y) <= 1.0`), and `mat4_perspective`'s `c2.z`, `c3.z` are
`<= 0.0` for `0.0 < near < far`; unit length, rotations' trigonometry
and inverses are not proved (test them with `vec3_near`/`mat4_near` in `test fn`s).
In code write operators: `p + v * dt`, `a - b`, `-v`, `2.0 * v` (vec2,
vec3), `m1 * m2`, `m * vec4` (mat4), `m * vec3` (mat3),
`q1 * q2`, `-q` (quat); each is the named function's call. No `v * v` (use `vec3_dot`/`vec3_cross`) and no
`mat4 * vec3` (`mat4_mul_point`/`_dir`); contracts name the fields.
`std/vec2` and `std/quat` (f32: `std/vec2f`, `std/quatf`) follow the same
rules; compare rotations with `quat_same_rotation`, since `q` and `-q`
are the same one. `std/mat3` (f32: `std/mat3f`) has 3x3 matrices of `vec3`
columns: `mat3_normal_matrix(model)` for normals (an `option`; normalize
the results), `mat3_outer` for inertia tensors, and 2D transforms,
`mat3_translation_2d(t) * mat3_rotation_2d(a) * mat3_scale_2d(s)` applied
with `mat3_mul_point_2d`; `mat3_inverse` is `Some` exactly when the
determinant is not 0 and finite (`examples/mat3.tgn`). A `mat3f` is
`float[9]` with no padding; in a std140 uniform block use a `mat4f`.
`std/geom` has rays, planes, boxes, spheres and their
intersection tests; `examples/picking.tgn` finds the nearest hit with a
proved index. With thousands of triangles or points use `std/bvh` (a tree of boxes) or
`std/grid3` (a grid): `examples/spatial.tgn` picks in a mesh and counts
neighbours with both. Where a wrong sign breaks the algorithm use
`std/predicates` on integer coordinates: `examples/delaunay.tgn` keeps
`forall k :: 0 <= k && k < n ==> coord_in(x[k], INCIRCLE_MAX)` for its
points and indexes with proved corner numbers. For floats that must stay
as they are use `std/predicates_float`: `examples/hull.tgn` keeps its
points in records with `requires float_coord(x) && float_coord(y)`.

```tygin
import "std/vec3"
import "std/mat4"

// Proved for every finite input, rounding included.
fn translate(p: vec3, t: vec3) -> (r: vec3)
  requires is_finite(p.x) && is_finite(p.y) && is_finite(p.z)
  requires is_finite(t.x) && is_finite(t.y) && is_finite(t.z)
  ensures r.x == p.x + t.x && r.y == p.y + t.y && r.z == p.z + t.z
= mat4_mul_point(mat4_translation(t), p)

// The clamp keeps the result in the box whatever the inputs (NaN too).
fn step(pos: vec3, vel: vec3, dt: float) -> (r: vec3)
  ensures -10.0 <= r.x && r.x <= 10.0 && 0.0 <= r.y && r.y <= 5.0
{
  let lo = vec3 { x: -10.0, y: 0.0, z: -10.0 };
  let hi = vec3 { x: 10.0, y: 5.0, z: 10.0 };
  vec3_clamp(vec3_add(pos, vec3_scale(vel, dt)), lo, hi)
}

fn main() {
  let p = translate(vec3_new(1.0, 2.0, 3.0), vec3_new(0.5, 0.5, 0.5));
  assert p.x == 1.5;
  let q = step(p, vec3_new(100.0, 0.0, 0.0), 1.0);
  println(q);  // vec3 { x: 10.0, y: 2.5, z: 3.5 }
  match vec3_try_normalize(vec3_sub(q, p)) {
    Some(d) => println(f"{d.x}"),  // 1.0
    None => println("no direction"),
  }
}
```

A `mat4_mul` gives the caller 16 entry equations. Later proofs about
unrelated values (indices, counters, other floats) skip them and stay
fast; proofs about its operands or result carry all of them and take
seconds. So assert what you need about the operands before the product,
and keep code that reasons about matrix entries in small functions.

## Parallel loops over shared arrays

`owns` names what an iteration may touch; the parts are proved disjoint.
`ensures` is per iteration and holds for all of them afterwards. A sum,
count, minimum or maximum is a `reduce` clause; anything else goes
through one element per row or block.

```tygin
// Fills an image row by row and sums it by blocks, on every core.
fn fill(img: &arr(int, n), w: int, h: int)
  requires 0 < w && w <= 10_000 && 0 <= h && h <= 10_000 && n == w * h
{
  parallel for y in 0..h owns img[y * w..(y + 1) * w] {
    for x in 0..w {
      assert y * w + x < (y + 1) * w;  // the hint the range proof needs
      img[y * w + x] = x & 255;
    }
  }
}

fn row_sums(img: &arr(int, n), w: int, sums: &arr(int, h))
  requires 0 < w && w <= 10_000 && h <= 10_000 && n == w * h
  ensures forall y :: 0 <= y && y < h ==> 0 <= sums[y] && sums[y] <= 2_550_000
{
  parallel for y in 0..h owns sums[y]
    ensures 0 <= sums[y] && sums[y] <= 2_550_000
  {
    var s = 0;
    for x in 0..w invariant 0 <= s && s <= 255 * x {
      assert y * w + x < (y + 1) * w && (y + 1) * w <= h * w;
      s = s + (img[y * w + x] & 255);
    }
    sums[y] = s;
  }
}

// A reduction: in the body 'bright' is this row's share (from 0), which
// the 'ensures' bounds; after the loop the count is at most h * w.
fn count_bright(img: &arr(int, n), w: int, h: int) -> (c: int)
  requires 0 < w && w <= 10_000 && 0 <= h && h <= 10_000 && n == w * h
  ensures 0 <= c && c <= h * w
{
  var bright = 0;
  parallel for y in 0..h reduce bright with +
    ensures 0 <= bright && bright <= w
  {
    for x in 0..w invariant 0 <= bright && bright <= x {
      assert y * w + x < (y + 1) * w && (y + 1) * w <= h * w;
      if img[y * w + x] > 200 {
        bright += 1;
      }
    }
  }
  bright
}

fn main() {
  let img = arr_new(640 * 480, 0);
  fill(img, 640, 480);
  println(count_bright(img, 640, 480));
  let sums = arr_new(480, 0);
  row_sums(img, 640, sums);
  var total = 0;
  for s in sums invariant 0 <= total && total <= 2_550_000 * 480 {
    total = (total + (s & 0x3f_ffff)) % 1_000_000_007;
  }
  println(total);
  free(img);
  free(sums);
}
```
