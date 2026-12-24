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
- **Literals in heads**: after the head of an `if`, `while`, `for` or
  `match`, and after a clause, a `{` starts the body. A record literal
  stands there only inside brackets: `match find(cell { x: 3, y: 2 })
  { ... }`, `if (cell { x: 1, y: 9 }).y > 8 { ... }`. See
  `examples/record_heads.tgn`.
- **Field types**: fields are `int`, `nat`, `bool`, `str`, enums, arrays
  or other records, with or without indices. Indices and lengths left
  out are still fixed for each record value: with `words: vec[text]` and
  `opts: arr(opt)`, a loop up to `vec_len(p.words)` reads
  `p.words.data[i]`, and contracts name `p.words.n` and `len(p.opts)`
  (`examples/left_out_indices.tgn`). See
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
- `o.price` reads a field, borrowing `o`, in the record's own file; in
  other files only a `pub` field (see below).
- `&order(s, p)` borrows a record.
- `o: &order`, without indices, means an order with any indices. A
  contract names one by its name, `requires o.p > 0`, also of a result
  (`-> (o: order) ensures o.p == price`), like a loop invariant does.

See `apps/orders.tgn` for a full state machine.

### Private fields

A field is private to the file that declares its record unless it is
marked `pub`. Other files that see the type read and write only its
`pub` fields, in code, contracts and invariants alike, and use the
record's functions for the rest. The type's `impl` blocks reach every
field wherever they are.

```tygin
pub type account requires 0 <= balance && balance <= 1_000_000_000 {
  pub id: int,   // every importer reads and writes it
  balance: int,  // only this file and impl account
}
```

A file that imports this one and writes `a.balance` gets "'balance' is
a private field of 'account'", with the note to mark it `pub` or use the
type's functions. So a deposit or a withdrawal is the only way to move
money, and the library may change how it keeps the balance without
breaking its users ([`apps/accounts.tgn`](../../apps/accounts.tgn)).
The code of a generic function or impl runs with its own file's rights
in every instance, so a library's generic code reaches its private
fields wherever it is instantiated.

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
  // be written, and then it goes into a new ledger. 'checked': the '+'
  // may overflow, so it is tested at run time.
  checked fn add(l: ledger(n), month: int, x: int) -> ledger(n)
    requires 0 <= month && month < n
  {
    let ledger { owner, amounts } = l;
    amounts[month] = amounts[month] + x;
    ledger { owner: owner, amounts: amounts }
  }
}

// Reading a field borrows it. 'n' is the array's length, so the loop
// runs to len(l.amounts) at runtime, and every read is in bounds.
checked fn total(l: &ledger(n)) -> int {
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
  fixed for the record's value (a hidden index, like its contents), so
  `if len(b.items) > 0 { b.items[0] }` checks. The record's invariant, and those of records
  inside it, are known whenever a field is read.
- **Array contents are tracked through fields.** The contents of an
  `int`, fixed-width, `bool` or simple-enum array inside a record are part of the record's type
  (an index that is never written), so `l.amounts[0] == l.amounts[0]`
  holds, a write is seen by the next read, and `ensures` and invariants
  can talk about them.
- **Float fields carry their values** the same way: `r.x` of a `x:
  float` (or `f32`) field is what construction or the last write `r.x =
  v` put there, and contracts and invariants name it (`ensures r.x ==
  a.x + b.x`, `type particle requires mass > 0.0 { mass: float }`); see
  [Floats](floats.md#float-fields-and-payloads).
- **Plain fields carry their values too.** An `int`, `nat`, fixed-width,
  `u64`, `i128` or `bool` field that no index carries (`id: int`, `qty:
  u8`) is known from construction and the last write: `o.id = 7; assert
  o.id == 7` holds, every read agrees, and contracts, invariants and
  `old(...)` name it (`ensures o.id == old(o.id) + 1`, `b.pos.id`). An
  enum in a field is known by its variant and its scalar and float
  payloads (`requires j.st == Failed && j.st.code > 0`, and `match j.st
  { Failed(c) => .. }` needs no other arm); `j.st = Failed(3)` writes
  them together. A function that writes a field of a `&` record tells
  its callers what it wrote only by `ensures` ("'renumber' (called on
  line 9) may write 'o.id', so the caller knows of it only what the
  'ensures' of 'renumber' says"); the fields it never writes they keep
  without one. A loop forgets the fields it writes except what its
  invariant says. In an array of records these fields are known too,
  for [most records](arrays.md#known-fields-of-elements);
  elements of other arrays of records are read fresh. `==` and `<` on whole
  records are known through these fields
  ([below](#structural-equality-and-order)). See
  [`examples/plain_fields.tgn`](../../examples/plain_fields.tgn).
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

// 'checked': the sums may overflow, so they are tested at run time.
checked fn total(n: &node) -> int = n.v + totals(n.kids)

checked fn totals(ns: &nodes) -> int =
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
field name in `requires` means the array's contents, or the bytes of a
`text` field ([below](#the-bytes-of-a-text-field)).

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

// Raising the last (largest) entry keeps the ranking sorted: that is
// proved; only the overflow of '+' is tested at run time ('checked').
checked fn bump_last(r: &ranks(k)) {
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
  an enum payload. Arrays inside a generic record held by a field
  (`m: map[int, int](n)`, `s: stack[int](k)`, `t: tagged[order]`,
  whatever the type arguments) are tracked like any other:
  `h.s.items[0] = 1` is a write, and the outer record's invariant may
  speak about `m.keys`.
- **What cannot change is kept.** The length of an `arr(int)` or
  `text` field (written without one; `slice(u.host, 0, len(u.host))` is
  proved, and a contract may say `len(u.host)`), the bytes of a text and the arrays inside an enum held by a field
  (`p: parcel`, see [Arrays in payloads](enums.md#arrays-in-payloads))
  are part of the record's value too. Writes and calls leave them as
  they were, so a `match` on `s.p` knows what was put in when `s` was
  built. Which variant `s.p` is, though, is known only if the record
  keeps it as an index (`type shelf(k: parcel) { p: parcel(k) }`); an
  enum field written without one may be any variant at each read.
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

### The bytes of a text field

The bytes of a `text` field are part of the record's value like the elements
of an `arr(int)` field, so an invariant, a contract and an `assert` name them
in the same way, also through fields of fields (`p.unit.code[0]`):

```tygin
spec fn is_upper(b: int) -> bool = 65 <= b && b <= 90

type code(n)
  requires n > 0 && (forall k :: 0 <= k && k < n ==> is_upper(name[k]))
{
  name: text(n),
  uses: int,
}

impl code {
  fn code_new(t: text(n)) -> (r: code(n))
    requires n > 0 && (forall k :: 0 <= k && k < n ==> is_upper(t[k]))
    ensures r.name[0] == t[0]
  = code { name: t, uses: 0 }
}

// Every code that anyone holds has only such bytes.
fn first(c: &code) -> (b: int)
  ensures is_upper(b) && b == c.name[0]
= c.name[0]

fn main() {
  let c = code_new(text_of("EUR"));
  for i in 0..3 {
    c.uses = i;
  }
  assert c.name[0] == 69;  // a write into another field changes no byte
  println(first(c));
  free(c);
}
```

- A test is remembered: after `if len(w.name) > 0 && w.name[0] == 65`, the
  branch knows the byte. `if a.name == b.name` gives equal lengths and equal
  bytes.
- A text is never written in place, and a text field is never assigned. So the
  bytes change only when the variable gets another record: no write into a
  field, call or loop that keeps the record makes the checker forget them.
- A byte is in `0..255` for every index below the length. Past it, nothing is
  known.
- The bytes of an f-text, a `concat` or a line that was read are unknown. Test
  them before such a text goes into a record with an invariant about its bytes.
- Not known are the bytes of the texts in an `arr(text)` (only their lengths)
  and of a text that a variant holds (`Say(t: text)`): `match` on the value, or
  let the variant hold a record with the text in a field. A record in an array
  is read fresh each time, so name the element (`let a = &v[i];`) to keep what
  a test says of it.

See [`examples/text_field_bytes.tgn`](../../examples/text_field_bytes.tgn).

## Assigning fields

A field that holds a copyable value (an int, a `u8` .. `i32`, a bool, a
float, a `str`, an enum without linear payloads, a function value) can
be assigned in place with `x.f = v`, inside or outside the impl block:

```tygin
type order(p) requires p >= 0 {
  id: int,
  price: int(p),
  qty: u8,
}

impl order {
  fn new_order(id: int, price: nat) -> order(price) =
    order { id: id, price: price, qty: 1 }
}

// Every element of an array of records is a place that may be written.
fn discount(book: &arr(order, n), by: nat) {
  for i in 0..n {
    let p = book[i].price;
    if p >= by {
      book[i].price = p - by;  // the invariant p >= 0 is proved for the new price
    }
    book[i].qty = 2;  // and 2 fits in a u8
  }
}

// A borrowed record's unindexed fields: the caller sees the write.
fn renumber(o: &order(p), id: int) {
  o.id = id;
}

fn main() {
  let o = new_order(1, 30);
  o.id = 7;  // a field the type does not index: any int, known after
  assert o.id == 7;
  o.price = 40;  // an index: o is an order(40) now
  assert o.p == 40;
  renumber(o, 8);
  println(o);  // order { id: 8, price: 40, qty: 1 }
  free(o);
  var book = arr_empty[T = order](2);
  book = arr_push(book, new_order(1, 10));
  book = arr_push(book, new_order(2, 20));
  discount(book, 5);
  println(book[1]);  // order { id: 2, price: 15, qty: 2 }
  free(book);
}
```

- **Elements of arrays of records** (`a[i].price = v`, also
  `v.data[i].price = v` in a `vec[order]` and `m.vals[i].price = v` in a
  `map[int, order]`) may be written when the array may: it is owned, a
  `&` parameter or a field of one, never a part of a borrowed value.
  Elements are written without indices, so a write may change any
  index that only this field carries (`price: int(p)` gives the element
  a new `p`); the record's invariant is proved for the new values
  ("writing 'a[i].price' may break the invariant of order"). An index
  that another field also carries must keep its value.
- **Arrays inside an element** are written the same way:
  `a[i].items[k] = v` proves the element's invariant (and that of every
  record on the path) for the new contents. If the record is not one of
  those [with known fields](arrays.md#known-fields-of-elements), nothing is
  remembered about the element afterwards, so its length is known only from its
  invariant: `a[i].items[k]` with `k` beyond what the invariant promises
  needs a check (`checked fn`) or a `requires` on the type.
- **A local record** (`let o = ...`, a `var`, or a parameter taken by
  value) may be assigned too, and its type follows: a field the type
  does not index (`id: int`) takes any value (known until the next write),
  and a field that carries
  an index no other field carries (`price: int(p)`) gives the variable
  that index (`o.price = 40` makes `o` an `order(40)`, so `o.p == 40`;
  `o.state = Paid` turns an `order(Created, p)` into an `order(Paid,
  p)`). The invariant is proved for the new indices ("writing 'o.price'
  may break the invariant of order"). After an `if` the type is the
  join of the branches (`o.p` is `if c { 40 } else { 30 }`), and a loop
  that assigns the field forgets that index like any value it changes:
  state what you need in the `invariant` (`invariant w.p == 10`). A
  field of a field (`b.o.price = v`) keeps its index: the type of `b.o`
  is fixed by the record holding it.
- **A `&` record parameter's own fields** may be assigned: C passes a
  borrowed record by pointer, so the caller sees the write. Its type is
  fixed by the signature, which the caller keeps, so only fields the
  type does not index change freely (the caller learns their values from
  the function's `ensures`) ("'o' is borrowed, so its type is
  fixed by the signature (the caller keeps it) and a field it indexes
  keeps its value"); take the record by value and return it to change
  an index. Its arrays (`b.limits[i] = v`) and the elements of an array
  it holds (`b.items[i].price = v`) are written as before.
- **Calls that write inside an element**: `fill(a[i].items, v)` passes
  an array inside an element to a function that writes it, and
  `relabel(a[i])` a whole element to one that writes its fields; the
  element's invariant is proved after the call from the callee's
  `ensures` ("writing 'a[i].items' may break the invariant of 'a[i]'
  (bin)"), then forgotten like every element read.
- **A field holding a linear value** (an array, a record, a text, a list)
  cannot be assigned, since the old value would be dropped without being
  freed: change it in place, or take the record apart in its impl block.
- Fixed-width fields are proved to fit (`qty = 300` is "field 'qty' is u8
  but the value may not fit in 0..255"), and the value may not use up
  the variable being written (`a[0].price = g(a)` with `g` taking `a`).

## Equality and printing

`==`, `!=`, `print` and `println` work on records whose fields all have
them (ints, bools, floats, texts, arrays of these, enums and records of
the same kind), field by field. Both sides are borrowed, so the records
stay usable (and must still be freed):

```tygin
type pt {
  x: int,
  y: int,
}

impl pt {
  fn make(x: int, y: int) -> pt = pt { x: x, y: y }
}

fn main() {
  let a = make(1, 2);
  let b = make(1, 2);
  println(a == b);  // true
  println(a);       // pt { x: 1, y: 2 }
  free(a);
  free(b);
}
```

A field that is a `str`, `unit`, file, connection or function value makes
`==` an error naming the field (`print` accepts a `str`). Floats compare
by IEEE `==`. The format and the rules for operands that are not names
are in [Enums](enums.md#equality-and-printing).

## Structural equality and order

The checker knows what `a == b` and `a < b` compute, from the parts of
the values it tracks: `a == b` is the conjunction of the fields'
equalities (`a.x == b.x && a.y == b.y`), with floats compared by IEEE
`==` (a NaN field makes `a == a` false; 0.0 equals -0.0), arrays and
texts by their lengths and a `forall` over their elements (when their
contents are tracked), records inside recursively, and an enum by its
variant and that variant's payloads. `a < b` (`<=`, `>`, `>=`) compares
field by field in declaration order, the first field where the two
differ deciding, as the generated C does (a NaN field compares as
neither below nor above, so the next field decides). So `if a == b`
gives the field facts, `assert a == b` holds of two values built from
the same fields, and contracts compare whole values:

```tygin
type pt {
  x: int,
  y: int,
}

fn same(a: &pt, b: &pt) -> bool
  ensures result == (a.x == b.x && a.y == b.y)
= a == b

fn before(a: &pt, b: &pt) -> bool
  ensures result == (a.x < b.x || a.x == b.x && a.y < b.y)
= a < b

fn pass(p: pt) -> pt
  ensures result == p
= p
```

In a contract (`requires`, `ensures`, invariants), the two sides are
names, field paths (`a.inner`) or `old(p)`; an element of an array of
extern structs is compared by its fields (`a[i].x < a[j].x`), or whole
with `same_value(a[i], b)`. So `std/order`'s `sort` sorts an array of
extern structs (the only records with `Ord + Copy`) and keeps it a
permutation, but its `in_order` clause, about whole elements, is
dropped there, as for texts. `same_value(a, b)` on two whole values is
the same comparison with floats compared as values (a NaN is the same
value as itself). Indices no field carries (`n` in `type tok(n) { id:
int }`) are not compared, since the run time does not compare them.

Some parts have no term: the contents of an array of records that hold a
`str` or a payload enum ([Known fields](arrays.md#known-fields-of-elements)), a text
that a variant holds, the inner node of a recursive enum (only the outer one is
known) and the variant of an indexed enum (`reply(ok)`). In code such a
part leaves the result partly unknown (`a == b` still implies every
tracked field equal); in an `assert` or a contract it is an error that
names it ("'r == a' has no static value: 'r.orders' is an array of
order, whose contents are not tracked"), and in an instance of a
generic the clause is dropped. Compare the parts you need instead
(`len(a.items) == len(b.items)`), or state the fact with a spec fn. The
order of two texts is known only as far as whether they are equal. See
[`examples/structural_eq.tgn`](../../examples/structural_eq.tgn).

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
// 'checked': hi - lo may overflow, so it is tested at run time.
checked fn span(r: (int(lo), int(hi))) -> int(hi - lo) requires lo <= hi {
  let (a, b) = r;
  b - a
}

fn bounds(a: &arr(int, n)) -> ((int(0), int(n)), bool(n > 0)) = ((0, n), n > 0)

fn main() {
  let r = (3, 10);
  println(span(r));  // 7
  let xs = arr_new(4, 0);
  let ((lo, hi), some) = bounds(xs);  // a nested pattern
  assert lo == 0 && hi == 4 && some;
  free(xs);
}
```

A tuple that holds a linear part (an array, a record, a list, a text, a
channel endpoint) is linear itself: passing it by value moves it, and it
must be taken apart with `let (...)` so that each part is used up.
`_` may drop a copyable part, not a linear one:

```tygin
fn total(p: (arr(int, n), int)) -> int
  requires 0 <= p.1 && p.1 <= 1000000 && n <= 1000000
{
  let (a, k) = p;
  let s = len(a) + k;
  free(a);
  s
}

fn main() {
  let q = (arr_new(3, 0), 2);
  println(total(q));  // 5; q is used up
}
```

`t.0`, `t.1`, ... name the parts of a tuple (`t.1.0.2` inside nested
ones). At run time `t.0` copies a copyable part and leaves the tuple
alive; a linear part is borrowed in place, like a record's array field
(`len(t.1)`, `t.1[i]`, `f(t.1)` for a `&` parameter), and owned only by
taking the tuple apart ("cannot move 't.0' out of the tuple"). In
contracts, invariants and asserts `t.0` is the part's value and
`len(t.1)` an array part's length.

A `var` may hold a tuple. It changes as a whole (`t = (b, a + b);`,
`t = step(t);`), and one with a linear part follows the rules of a var
array: its old value must be used up (taken apart, or passed by value)
before it is reassigned. `t.0 = v` writes a copyable part and `t.1[i] =
v` writes into an array part; a linear part cannot be overwritten (the
old value would be dropped). A loop forgets the parts it writes except
what the invariant says about `t.0`, `t.1`:

```tygin
// 'checked': fib(93) is above 2^63, so the sum is tested at run time.
checked fn fib(n: nat) -> (r: int) ensures r >= 0 {
  var st = (0, 1);
  for i in 0..n invariant st.0 >= 0 && st.1 >= 1 {
    st = (st.1, st.0 + st.1);
  }
  st.0
}

fn grow(p: (arr(int, k), int(k))) -> (arr(int, k + 1), int(k + 1))
  requires k < 100
{
  let (a, c) = p;
  (arr_push(a, c), c + 1)
}

fn main() {
  println(fib(10));  // 55
  var acc = (arr_empty[T = int](4), 0);
  for i in 0..3 invariant len(acc.0) == i && acc.1 == i {
    acc = grow(acc);  // the old tuple is moved into the call
  }
  let (a, n) = acc;
  println(a[n - 1]);  // 2
  free(a);
}
```

### Borrowed tuples

A `&(..)` parameter borrows a tuple held in a variable (a tuple built on
the spot must be bound first, also for a generic `&T` with `T` a
tuple). The function reads and writes its parts
in place, like the fields of a borrowed record: what it writes reaches
the caller, which knows of it only what the `ensures` says (`p.1` after
the call, `old(p.1)` before); a part that carries an index of the
caller's type keeps its value:

```tygin
fn bump(p: &(arr(int, n), int))
  requires p.1 < 1000
  ensures p.1 == old(p.1) + 1
{
  if len(p.0) > 0 {
    p.0[0] = p.1;
  }
  p.1 = p.1 + 1;
}

fn main() {
  var t = (arr_new(2, 0), 7);
  bump(t);
  assert t.1 == 8;
  let (a, _) = t;
  free(a);
}
```

### Tuples in fields, arrays, generics and channels

A tuple is a record field or a payload (`ends: (int, int)`, `Box(c:
((int, int), (int, int)))`); its parts are fields of their own (`s.ends.0`
in contracts, `s.ends.0 = 1` and `s.data.0[1] = 7` in place). An array
holds tuples written without indices, `arr((int, int), n)`. When every
part is a scalar (ints, fixed widths, u64, i128, bools, floats, simple
enums) its contents are known part by part: `e[k].0` in contracts and
invariants, `e[i] = (x, y)` and `e[i].1 = v` write them, and
`arr_new(n, (0, 0))` fills it. Tuples with a linear part are elements
like records: `arr_empty[T = (text, int)](k)`, `arr_push`, `arr_pop`,
`replace`, borrowed in place (`len(a[i].0)`), read fresh:

```tygin
fn orient(e: &arr((int, int), n))
  ensures forall k :: 0 <= k && k < n ==> e[k].0 <= e[k].1
{
  for i in 0..n
    invariant forall k :: 0 <= k && k < i ==> e[k].0 <= e[k].1
  {
    if e[i].0 > e[i].1 {
      e[i] = (e[i].1, e[i].0);
    }
  }
}

fn main() {
  let e = arr_new(2, (5, 1));
  e[1].1 = 9;
  orient(e);
  assert e[0].0 <= e[0].1;
  println(e[0]);  // (1, 5)
  free(e);
}
```

Tuples are type arguments part by part (`vec_empty[T = (int, bool)]()`,
`map[int, (text, int)]`), channel messages (`channel[T = (int, text),
n = 2](2)`; not with an endpoint or a file inside) and task results.
`==`, `!=`, `<` and print work on tuples part by part when every part
has the operation (`(1, (2, 3)) < (1, (2, 4))`, `println((1, true,
"x"))` shows `(1, true, "x")`), and so do the bounds `Eq`, `Ord` and
`Show`. `examples/tuples2.tgn` uses all of these.
