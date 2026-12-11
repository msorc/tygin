# Records and tuples

## Records

```tygin
enum State { Created, Paid, Shipped }

type order(s: State, p)  // indices: a State and an int
  requires p >= 0        // invariant
{
  id: int,
  state: State(s),  // a field can mention the indices
  price: int(p),
}
```

A record type is **linear**: like an array, every value must be used up
exactly once. Its indices make facts part of the type: an
`order(Paid, 30)` is an order that has been paid and costs 30.

- **Invariants**: `requires` on a type is proved at every construction and
  assumed for every record parameter and result.
- **Indices from fields**: building `order { id: 1, state: Created, price: 30 }`
  infers `order(Created, 30)`. When a field doesn't determine an index,
  give it explicitly: `order[p = 30] { ... }`.
- **Field types**: fields are `int`, `nat`, `bool`, `str`, enums, arrays
  or other records, with or without indices. See
  [Records that own values](#records-that-own-values) below.

## Encapsulation with `impl`

Only functions inside `impl T { ... }` can build a `T` or take it apart:

```tygin
impl order {
  fn new_order(id: int, price: nat) -> order(Created, price) =
    order { id: id, state: Created, price: price }

  fn pay(o: order(Created, p), bal: nat) -> (paid: order(Paid, p), left: nat)
    requires p <= bal
    ensures left == bal - p
  {
    let order { id, price } = o;  // consumes o
    (order { id: id, state: Paid, price: price }, bal - price)
  }
}
```

Outside the impl block, the only way to hold an `order(Paid, p)` is to
call `pay`. That is what makes the index trustworthy.

- `let order { id, price: q } = o;` destructures: it consumes `o` and
  binds the fields you name (`price: q` renames).
- `o.price` reads a field anywhere, borrowing `o`.
- `&order(s, p)` borrows a record.
- `o: &order`, without indices, means an order with any indices.

See `apps/orders.tgn` for a full state machine.

## Records that own values

A field can hold an array, a linear enum (such as a list) or another
record. The record owns it. An index of the record can be the length of
an array field, so the indices say how big the collections inside are:

```tygin
type ledger(n) requires n > 0 {
  owner: str,
  amounts: arr(int, n),  // the length is the record's index
}

impl ledger {
  fn open(owner: str, months: int) -> ledger(months) requires months > 0 =
    ledger { owner: owner, amounts: arr_new(months, 0) }

  // Taking a ledger apart moves the array out; it is owned, so it can
  // be written, and then it goes into a new ledger.
  fn add(l: ledger(n), month: int, x: int) -> ledger(n)
    requires 0 <= month && month < n
  {
    let ledger { owner, amounts } = l;
    amounts[month] = amounts[month] + x;
    ledger { owner: owner, amounts: amounts }
  }
}

// Reading a field borrows it. 'n' is the array's length, so the loop
// runs to len(l.amounts) at runtime, and every read is in bounds.
fn total(l: &ledger(n)) -> int {
  var i = 0;
  var s = 0;
  while i < n invariant 0 <= i && i <= n decreases n - i {
    s = s + l.amounts[i];
    i = i + 1;
  }
  s
}

fn last(l: &ledger(n)) -> int = l.amounts[n - 1]  // n > 0: the invariant

fn main() {
  let l = open("ann", 3);
  let l = add(l, 0, 10);
  let l = add(l, 2, 5);
  println(total(l));  // 15
  println(last(l));   // 5
  free(l);            // frees the ledger and its array
}
```

The rules:

- **Construction moves the parts in.** `ledger { amounts: a, ... }` uses
  up `a`.
- **Taking a record apart moves them out.** `let ledger { owner, amounts } = l;`
  (inside `impl ledger`) binds owned values, and each must be used up
  like any other. The pattern must name every linear field: leaving one
  out would lose it without freeing it.
- **`v.f` borrows, it never moves.** A linear field can be used wherever
  a borrow is fine: `v.f[i]`, `len(v.f)`, passing `v.f` to a `&`
  parameter, `match v.f { ... }` (which binds its parts as borrows, like a
  match on a `&` parameter), and nested reads like `b.book.limits[0]`.
  `let a = v.f;`, `free(v.f)` or returning `v.f` is an error ("cannot move
  the field").
- **Arrays inside a record can be written in place**: `v.f[i] = x`, or
  passing `v.f` to a function that writes its `&arr` parameter. See
  [Writing through fields](#writing-through-fields) below. The parts
  bound by a borrowed `match` stay read-only.
- **Indices flow through fields.** A field `amounts: arr(int, n)` ties
  the record's `n` to the array's length: reading `l.amounts` gives an
  `arr(int, n)`, and a static `n` can be used at runtime (it becomes the
  field's length; likewise an `int` field written `id: int(n)` carries `n`, so `for i in 0..n` runs to `v.id`). An array field written `arr(int)` has some length,
  fresh at every read. The record's invariant, and those of records
  inside it, are known whenever a field is read.
- **Array contents are tracked through fields.** The contents of an
  `int`, `bool` or simple-enum array inside a record are part of the record's type
  (an index that is never written), so `l.amounts[0] == l.amounts[0]`
  holds, a write is seen by the next read, and `ensures` and invariants
  can talk about them.
- **`free(r)` frees a record and everything it holds**: its arrays, the
  nodes of its enums and the records inside it, in any record.
- A record can hold a record (`type branch(n, k) { book: portfolio(n, k) }`)
  but cannot contain itself, directly or through other records: its
  values would be infinite. Recursion goes through an enum, whose values
  are heap nodes:

```tygin
type node {
  v: int,
  kids: nodes,  // a list of nodes: records inside a recursive enum
}

enum nodes { NoNodes, Nodes(first: node, rest: nodes) }

impl node {
  fn leaf(v: int) -> node = node { v: v, kids: NoNodes }
  fn with(v: int, kids: nodes) -> node = node { v: v, kids: kids }
}

fn total(n: &node) -> int = n.v + totals(n.kids)

fn totals(ns: &nodes) -> int =
  match ns { NoNodes => 0, Nodes(n, rest) => total(n) + totals(rest) }

fn main() {
  let t = with(1, Nodes(leaf(2), Nodes(leaf(3), NoNodes)));
  println(total(t));  // 6
  free(t);
}
```

A `var` can hold a record and be refilled by a call that takes and
returns it (`v = vec_push(v, x);`, see [Records in
`var`](loops.md#records-in-var)). An array holds records directly
(`arr(order, n)`): it starts empty and grows with `arr_push`, and its
elements are read in place (`a[i].price`), see
[Arrays of records and texts](arrays.md#arrays-of-records-and-texts);
`vec[order]` wraps that. A slot enum (`enum slot { Empty, Full(o:
order) }`, `arr(slot, n)`) gives every place an empty state instead
([Arrays of linear values](arrays.md#arrays-of-linear-values)). Channels carry
records as messages, moved with everything they own (see
[Concurrency](concurrency.md#sending-records-and-lists)).
`apps/portfolio.tgn` combines all of this: a portfolio owning a list of
customer records and an array of limits, a record holding a record, and
business rules proved over the collections.

In C a record is a struct holding its fields by value (an array is its
`{ len, data }` header, a linear enum a pointer). `free(r)` calls a
generated `tl_drop_rec_R` that frees what the fields own.

## Writing through fields

A record owns its arrays and nothing else can reach them, so the
contents of an `int` or `bool` array inside a record are part of the
record's type, like its indices. They can be changed in place, outside
the impl block too, and the record's invariant may talk about them: a
field name in `requires` means the array's contents.

```tygin
spec fn sorted(a: arr(int), n: int) -> bool =
  forall i, j :: 0 <= i && i <= j && j < n ==> a[i] <= a[j]

// Limits are never negative; the ranking stays sorted.
type book(k)
  requires k > 0 && (forall i :: 0 <= i && i < k ==> limits[i] >= 0)
{
  limits: arr(int, k),
}

type ranks(k) requires k > 0 && sorted(top, k) {
  top: arr(int, k),
}

impl book {
  fn open(k: int) -> book(k)
    requires k > 0
    ensures forall i :: 0 <= i && i < k ==> result.limits[i] == 0
  = book { limits: arr_new(k, 0) }
}

impl ranks {
  fn zeros(k: int) -> ranks(k) requires k > 0 = ranks { top: arr_new(k, 0) }
}

// '&book' may be written: the caller learns the new contents from the
// 'ensures', where old(b.limits) is the contents on entry.
fn set_limit(b: &book(k), i: int, v: nat)
  requires 0 <= i && i < k
  ensures b.limits == old(b.limits)[i := v]
{
  b.limits[i] = v;  // the invariant is proved again here: v >= 0
}

// Raising the last (largest) entry keeps the ranking sorted.
fn bump_last(r: &ranks(k)) {
  r.top[k - 1] = r.top[k - 1] + 1;
}

fn main() {
  let b = open(3);
  set_limit(b, 1, 250);
  assert b.limits[1] == 250 && b.limits[0] == 0;
  println(b.limits[1]);  // 250
  free(b);
  let r = zeros(2);
  bump_last(r);
  println(r.top[1]);  // 1
  free(r);
}
```

The rules:

- **Where writes may happen.** `v.f[i] = x` (and `v.f.g[i] = x` for a
  record inside a record) needs `v` to be an owned local or a `&`
  parameter. Passing `v.f` to a function that writes its `&arr`
  parameter, or `v` (or `v.f` holding a record) to one that writes its
  `&T` parameter, counts as a write too. Parts bound by a borrowed `match`
  are read-only ("a part of a borrowed value"), and so are arrays inside
  an enum payload, whose contents are not tracked ("not tracked through
  its fields"). Arrays inside a generic record held by a field
  (`m: map[int, int](n, c)`, `s: stack[int](k)`) are tracked like any
  other: `h.s.items[0] = 1` is a write, and the outer record's invariant
  may speak about `m.keys`.
- **The invariant is proved right after each write**: after the
  statement `v.f[i] = x`, and after a call that writes `v.f`, for the
  record `v` and every record on the path to the array (`d` and
  `d.book` for `d.book.limits[0] = 0`). So a record satisfies its
  invariant between any two statements; a loop that writes through a
  field keeps it without saying so in its `invariant`, and a function
  that writes a `&T` parameter ends with it holding. A write that breaks
  it is reported where it happens: "writing 'b.limits' may break the
  invariant of 'b' (book)". To change several elements in a way that
  only holds at the end, take the record apart inside its impl block.
- **Calls see the new contents.** A function that may write a `&T`
  parameter (directly or through calls, found from the bodies) gives the
  record new contents in the caller, described only by its `ensures` and
  the invariant: facts about the old contents do not survive.
- **No aliasing.** A call cannot get two overlapping places when it may
  write one of them: `f(b, b.limits)`, `f(b.limits, b.limits)` and
  `f(a, a)` are errors ("'b' and 'b.limits' overlap"). Disjoint fields,
  `f(b.limits, b.other)`, are fine. An argument also cannot write into an
  array that an earlier argument of the same call borrowed.

## Equality and printing

`==`, `!=`, `print` and `println` work on records whose fields all have
them (ints, bools, floats, texts, arrays of these, enums and records of
the same kind), field by field. Both sides are borrowed, so the records
stay usable (and must still be freed):

```tygin
type pt { x: int, y: int }

impl pt {
  fn make(x: int, y: int) -> pt = pt { x: x, y: y }
}

fn main() {
  let a = make(1, 2);
  let b = make(1, 2);
  println(a == b);   // true
  println(a);        // pt { x: 1, y: 2 }
  free(a);
  free(b);
}
```

A field that is a `str`, `unit`, file, connection or function value makes
`==` an error naming the field (`print` accepts a `str`). Floats compare
by IEEE `==`. The format and the rules for operands that are not names
are in [Enums](enums.md#equality-and-printing).

## Tuples

Functions can return several values:

```tygin
fn divmod(a: nat, b: int) -> (q: int, r: int)
  requires b > 0
  ensures a == q * b + r
= (a / b, a % b)

fn main() {
  let (q, r) = divmod(17, 5);
  println(q);
  println(r);
}
```

Build a tuple with `(x, y)` and take it apart with `let (a, b) = e;`.
A tuple is a value like any other: a `let` may hold it, a function may
take it as a parameter, and tuples nest. Each part keeps its own index,
so unbound names in a tuple parameter's parts are implicit indices of
the function, as in any parameter type:

```tygin
fn span(r: (int(lo), int(hi))) -> int(hi - lo) requires lo <= hi {
  let (a, b) = r;
  b - a
}

fn bounds(a: &arr(int, n)) -> ((int(0), int(n)), bool(n > 0)) = ((0, n), n > 0)

fn main() {
  let r = (3, 10);
  println(span(r));      // 7
  let xs = arr_new(4, 0);
  let ((lo, hi), some) = bounds(xs);   // a nested pattern
  assert lo == 0 && hi == 4 && some;
  free(xs);
}
```

A tuple that holds a linear part (an array, a record, a list, a text, a
channel endpoint) is linear itself: passing it by value moves it, and it
must be taken apart with `let (...)` so that each part is used up.
`_` may drop a copyable part, not a linear one:

```tygin
fn total(p: (arr(int, n), int)) -> int {
  let (a, k) = p;
  let s = len(a) + k;
  free(a);
  s
}

fn main() {
  let q = (arr_new(3, 0), 2);
  println(total(q));     // 5; q is used up
}
```

Tuples are not borrowed (`&(int, arr(int, n))` and a borrowed part are
errors), cannot be held in a `var`, and cannot be record fields, payloads,
array elements, channel messages or type arguments. Inside a tuple
parameter, an array's length is a static index but not a runtime value:
read it with `len(a)` after taking the tuple apart.
