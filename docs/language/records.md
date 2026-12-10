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

See `apps/orders.tygin` for a full state machine.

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
- **Fields are read-only.** `v.f[i] = x` is an error, and so is passing
  `v.f` to a function that may write its `&arr` parameter. To change a
  field, take the record apart inside its impl block, change the part and
  build a new record (as `add` does). The same holds for the parts bound
  by a borrowed `match`.
- **Indices flow through fields.** A field `amounts: arr(int, n)` ties
  the record's `n` to the array's length: reading `l.amounts` gives an
  `arr(int, n)`, and a static `n` can be used at runtime (it becomes the
  field's length). An array field written `arr(int)` has some length,
  fresh at every read. The record's invariant, and those of records
  inside it, are known whenever a field is read.
- **Array contents are not tracked through a field.** Each read of
  `l.amounts` has fresh contents, so `l.amounts[0] == l.amounts[0]` cannot
  be proved; prove facts about contents before storing the array, or on
  the owned array after taking the record apart.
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

Records with linear fields cannot be held by arrays, channels or `var`s.
`apps/portfolio.tygin` combines all of this: a portfolio owning a list of
customer records and an array of limits, a record holding a record, and
business rules proved over the collections.

In C a record is a struct holding its fields by value (an array is its
`{ len, data }` header, a linear enum a pointer). `free(r)` calls a
generated `tl_drop_rec_R` that frees what the fields own.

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

Tuples appear only as results. Build them with `(x, y)` and take them
apart with `let (a, b) = e;`. They cannot be nested or passed as
parameters.
