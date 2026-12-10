# Records and tuples

## Records

```tygin
enum State { Created, Paid, Shipped }

type order(s: State, p)       // indices: a State and an int
  requires p >= 0             // invariant
{
  id: int,
  state: State(s),            // a field can mention the indices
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
- **Field types**: fields are `int`, `nat`, `bool`, `str` or enums, with
  or without indices.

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
    let order { id, price } = o;          // consumes o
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

## Tuples

Functions can return several values:

```tygin
fn divmod(a: nat, b: int) -> (q: int, r: int) requires b > 0 ensures a == q * b + r =
  (a / b, a % b)

fn main() {
  let (q, r) = divmod(17, 5);
  println(q); println(r);
}
```

Tuples appear only as results. Build them with `(x, y)` and take them
apart with `let (a, b) = e;`. They cannot be nested or passed as
parameters.
