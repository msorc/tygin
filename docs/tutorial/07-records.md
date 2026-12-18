# 7. Records

**Goal:** define records with indices and invariants, protect them with
an `impl` block so their indices can be trusted, put arrays inside
them, write through their fields, and use them to build a state machine
the type checker enforces.

## A record with indices

A record type is declared with `type`. Like an enum, it can have
indices, and like a function, it can have a `requires`: the record's
*invariant*.

```text
enum Stage { Packed, Shipped, Delivered }

type parcel(s: Stage, w)
  requires w > 0 && w <= 30_000  // couriers take up to 30 kg
{
  id: int,
  stage: Stage(s),
  grams: int(w),
}
```

Read it as: "a `parcel(s, w)` is a parcel at stage `s` that weighs `w`
grams, and `w` is always between 1 and 30000".

- The indices `s` (a `Stage`) and `w` (an int) are static, like the
  `n` of an array. The fields `stage: Stage(s)` and `grams: int(w)` are
  their run-time copies: the field's value *is* the index.
- The invariant is **proved** whenever a parcel is built, and
  **assumed** for every parcel a function receives. So any function
  holding a parcel may divide by `p.grams` without a check.
- Records are **linear**, like arrays: every parcel must be used up
  exactly once (taken apart, returned, passed on by value, or `free`d).

## The `impl` boundary

Only functions inside `impl parcel { ... }` may **build** a parcel
(`parcel { ... }`) or **take one apart** (`let parcel { ... } = p;`).
Everyone else can read fields (`p.grams`, a borrow) and call the impl's
functions. That rule is what makes the indices trustworthy: if the only
function that returns a `parcel(Delivered, w)` is `deliver`, and it
takes a `parcel(Shipped, w)`, then *every* delivered parcel in the
program was shipped first. The type checker enforces your business
process.

```tygin
// A parcel's life: Packed -> Shipped -> Delivered, with its weight in grams.
enum Stage { Packed, Shipped, Delivered }

type parcel(s: Stage, w)
  requires w > 0 && w <= 30_000  // couriers take up to 30 kg
{
  id: int,
  stage: Stage(s),
  grams: int(w),
}

impl parcel {
  // The only way to make a parcel: it starts Packed.
  fn pack(id: int, grams: int) -> parcel(Packed, grams)
    requires 0 < grams && grams <= 30_000
  = parcel { id: id, stage: Packed, grams: grams }

  fn ship(p: parcel(Packed, w)) -> parcel(Shipped, w) {
    let parcel { id, grams } = p;
    parcel { id: id, stage: Shipped, grams: grams }
  }

  fn deliver(p: parcel(Shipped, w)) -> parcel(Delivered, w) {
    let parcel { id, grams } = p;
    parcel { id: id, stage: Delivered, grams: grams }
  }

  // A parcel may disappear only once delivered.
  fn archive(p: parcel(Delivered, w)) -> int {
    let parcel { id } = p;
    id
  }
}

// Reading fields borrows; any function may do it.
fn label(p: &parcel(s, w)) -> str =
  match p.stage {
    Packed => "packed",
    Shipped => "on its way",
    Delivered => "delivered",
  }

// The invariant is known for every parcel: w > 0, so no division by zero.
fn price_per_kg(p: &parcel(s, w), fee: nat) -> int requires fee <= 1000000000 =
  fee * 1000 / p.grams

fn main() {
  let p = pack(7, 2_500);
  println(label(p));
  let p = ship(p);
  println(label(p));
  println(price_per_kg(p, 900));
  let p = deliver(p);
  println(p);
  println(archive(p));
}
```

```text
packed
on its way
360
parcel { id: 7, stage: Delivered, grams: 2500 }
7
```

Things to notice:

- **Building** `parcel { id: id, stage: Packed, grams: grams }` infers
  the indices from the fields: `parcel(Packed, grams)`. The invariant
  `grams > 0 && grams <= 30000` is proved there, from `pack`'s
  `requires`.
- **Taking apart** with `let parcel { id, grams } = p;` uses up `p`
  and binds the fields you name. `archive` names only `id`: plain
  fields may be left out.
- **Transitions consume the old state.** `ship` takes the packed parcel
  and returns a shipped one, so there is never a stale "packed" copy
  around. `let p = ship(p);` shadows the name, which is the usual style.
- `&parcel(s, w)` borrows a parcel at any stage: `s` and `w` are
  universal, as with `&arr(int, n)`. `&parcel` without indices means the
  same.
- `println(p)` prints a record field by field, and `==` and `<`
  compare records field by field too. The checker knows what they
  compute: `if a == b` gives `a.id == b.id` and so on, two values built
  from the same fields are `==`, and an `ensures` may compare whole
  values (`ensures result == p`). See
  [Structural equality and order](../language/records.md#structural-equality-and-order).
- A plain field (an int, a fixed-width int, a bool, an enum) that no
  index carries is tracked by value like a `var`: after `p.id = 9;` the
  checker knows `p.id == 9`. A callee that writes a field of a `&`
  record tells its caller what it wrote through its `ensures`; the
  fields it never writes keep what the caller knew
  ([examples/plain_fields.tgn](../../examples/plain_fields.tgn)).
- A parcel cannot silently vanish half-way: leaving one unused is a
  leak error, so every parcel ends somewhere visible, in `archive` or
  in an explicit `free(p)`.

## Records that own arrays

A field can hold an array (or a list, or another record). The record
owns it, and an index of the record can be the array's length. The
invariant can even talk about the array's contents:

```tygin
// A shopping cart owns an array of quantities, one slot per product.
// Its invariant: no quantity is negative or above 10.
type cart(n)
  requires n > 0
  requires forall k :: 0 <= k && k < n ==> 0 <= qty[k] && qty[k] <= 10
{
  customer: int,
  qty: arr(int, n),
}

impl cart {
  fn empty_cart(customer: int, products: int) -> cart(products)
    requires products > 0
  = cart { customer: customer, qty: arr_new(products, 0) }
}

// Writes through a field, from outside the impl: the invariant is
// proved again right after the write.
fn set_qty(c: &cart(n), product: int, q: int)
  requires 0 <= product && product < n
  requires 0 <= q && q <= 10
  ensures c.qty[product] == q
{
  c.qty[product] = q;
}

// Adds one, but never past the limit.
fn add_one(c: &cart(n), product: int) requires 0 <= product && product < n {
  if c.qty[product] < 10 {
    c.qty[product] += 1;
  }
}

fn items(c: &cart(n)) -> (t: int) requires n <= 1000 ensures t >= 0 {
  var t = 0;
  for i, x in c.qty invariant 0 <= t && t <= 10 * i {
    t = t + x;  // x >= 0: the cart's invariant
  }
  t
}

fn main() {
  let c = empty_cart(42, 5);
  set_qty(c, 1, 3);
  add_one(c, 1);
  add_one(c, 4);
  println(items(c));
  println(c.qty[1]);
  println(c);
  free(c);  // frees the cart and its array
}
```

```text
5
4
cart { customer: 42, qty: [0, 4, 0, 0, 1] }
```

The rules for fields that own things:

- **`c.qty` borrows.** It can be indexed, passed to a `&` parameter,
  walked with `for`, but not moved out: `let q = c.qty;` is "cannot move
  the field". To own the array, take the record apart inside its impl.
- **Writes through fields are allowed anywhere** the record is owned
  or borrowed with `&`: `c.qty[product] = q`. Right after each write,
  the checker proves the record's invariant again. So between any two
  statements every record satisfies its invariant, and every function
  can rely on it (`items` knows each `x >= 0`).
- **Callers see writes through `ensures`.** After `set_qty(c, 1, 3)`
  the caller knows `c.qty[1] == 3` from the `ensures`, and nothing else
  about the new contents beyond the invariant.
- **`free(c)` frees everything the record owns.**

## Records in `var`

A `var` can hold a record. It changes the way a `var` array does: a
function takes the old record and returns a new one, and the
assignment stores it.

```tygin
// A till counts its sales; the count is an index, the takings a field.
type till(n) requires n >= 0 {
  sales: int(n),
  takings: nat,
}

impl till {
  fn open_till() -> till(0) = till { sales: 0, takings: 0 }

  // 'checked': the sums may overflow, so they are tested at run time.
  checked fn sell(t: till(n), cents: nat) -> till(n + 1) {
    let till { sales, takings } = t;
    till { sales: sales + 1, takings: takings + cents }
  }
}

fn main() {
  var t = open_till();
  for i in 0..4 invariant t.n == i {
    t = sell(t, 250 * (i + 1));  // uses up the old till, refills t
  }
  assert t.n == 4;
  println(t);
  free(t);
}
```

```text
till { sales: 4, takings: 2500 }
```

In proofs, `t.n` names the index `n` of the record `t` holds. A loop
that reassigns a record `var` forgets its indices, so the invariant
`t.n == i` carries the count through the loop. (`t.n` exists only in
proofs; at run time read the field, `t.sales`.)

## The order state machine

Put together, these pieces give a classic: an order that is created,
paid and shipped, where the type system makes sure an order is paid
exactly once, never shipped unpaid, and that the shop's balance adds
up. Here is a compact version; `apps/orders.tgn` in the repository is
a fuller one with refunds and cancellation.

```tygin
enum State { Created, Paid, Shipped }

type order(s: State, p) requires p >= 0 {
  id: int,
  state: State(s),
  price: int(p),
}

impl order {
  fn new_order(id: int, price: nat) -> order(Created, price) =
    order { id: id, state: Created, price: price }

  // Paying moves money: the result says exactly how much is left.
  fn pay(o: order(Created, p), wallet: nat) -> (paid: order(Paid, p), left: nat)
    requires p <= wallet
    ensures left == wallet - p
  {
    let order { id, price } = o;
    (order { id: id, state: Paid, price: price }, wallet - price)
  }

  fn ship(o: order(Paid, p)) -> order(Shipped, p) {
    let order { id, price } = o;
    order { id: id, state: Shipped, price: price }
  }

  fn close_order(o: order(Shipped, p)) -> int {
    let order { id } = o;
    id
  }
}

fn checkout(wallet: nat) -> (left: int)
  requires wallet >= 45
  ensures left == wallet - 45
{
  let a = new_order(1, 30);
  let b = new_order(2, 15);
  let (a, w1) = pay(a, wallet);
  let (b, w2) = pay(b, w1);  // w1 == wallet - 30 >= 15: proved
  let a = ship(a);
  let b = ship(b);
  println(close_order(a));
  println(close_order(b));
  w2
}

fn main() {
  println(checkout(100));
}
```

```text
1
2
55
```

What the checker proved here, with no test written:

- `pay(b, w1)` has enough money: `w1 == wallet - 30` and
  `wallet >= 45`.
- Each order went through `Created`, `Paid`, `Shipped` in that order,
  and none was paid twice (a paid order is no longer a
  `order(Created, p)`).
- No order is lost: each is closed exactly once.
- The money adds up: `checkout` returns exactly `wallet - 45`.

## When it goes wrong

Mistakes against the parcel type from the start of the chapter
(`main` replaced):

```text
fn main() {
  let p = pack(7, 2_500);
  let d = deliver(p);
  let q = parcel { id: 8, stage: Shipped, grams: 100 };
  let r = pack(9, 40_000);
  free(q);
  free(r);
}
```

```text
error: argument 'p' of 'deliver' has the wrong index
  --> parcels.tgn:48:19
   |
48 |   let d = deliver(p);
   |                   ^
  = expected index Shipped, got Packed

error: only functions inside 'impl parcel' can create a parcel
  --> parcels.tgn:49:11
   |
49 |   let q = parcel { id: 8, stage: Shipped, grams: 100 };
   |           ^
  = this is what makes parcel's index trustworthy: every parcel is made by its own functions

error: precondition of 'pack' may not hold
  --> parcels.tgn:50:11
   |
50 |   let r = pack(9, 40_000);
   |           ^
  = 'pack' (line 14) requires 0 < grams && grams <= 30000; in this call grams = 40000, so it is false
```

- `d` is never used up either, but a value whose call failed a check
  is not reported as leaked: fix the call first, and the leak shows
  up on the next check.
- Delivering a parcel that was never shipped is a *type* error:
  `expected index Shipped, got Packed`.
- Forging a shipped parcel outside the impl is not allowed.
- A 40 kg parcel breaks `pack`'s precondition (and would break the
  invariant if it were built).

And mistakes against the cart (the file starts with the `cart` type
and its impl, as above but without the comments):

```text
fn add_one(c: &cart(n), product: int) requires 0 <= product && product < n {
  c.qty[product] = c.qty[product] + 1;
}

fn take_list(c: &cart(n)) -> arr(int, n) {
  let q = c.qty;
  q
}
```

```text
error: writing 'c.qty' may break the invariant of 'c' (cart)
  --> cart.tgn:16:18
   |
16 |   c.qty[product] = c.qty[product] + 1;
   |                  ^
  = 'type cart' requires forall k :: 0 <= k && k < n ==> 0 <= qty[k] && qty[k] <= 10
  = a record's invariant must hold again right after each write into it
  = cannot prove: forall k :: 0 <= k && k < n ==> 0 <= c.qty[k] && c.qty[k] <= 10
  = counterexample: c.qty = [0: 11, others: 7], n = 1

error: cannot move the field 'c.qty' out of 'c': reading a field only borrows it
  --> cart.tgn:20:11
   |
20 |   let q = c.qty;
   |           ^
  = use it in place: pass c.qty to a '&' parameter, index it or match on it
  = to own the field, take the record apart inside 'impl cart': let cart { qty } = c;
```

The counterexample `c.qty = [0: 11, ...]` shows the array after the
write: a quantity of 11. Guard the write, as the real `add_one` does.

## Exercises

1. Add a `Returned` stage to the parcel, reachable only from
   `Delivered`, with `fn return_parcel(p: parcel(Delivered, w)) ->
   parcel(Returned, w)`. What else has to change for the program to
   verify?
2. Give `cart` a function `fn clear(c: &cart(n)) ensures forall k :: 0
   <= k && k < n ==> c.qty[k] == 0` (outside the impl).
3. Write a `type account(b) requires b >= 0 { owner: int, balance:
   int(b) }` with `deposit` and `withdraw` in its impl, where
   `withdraw` requires enough money. Show in `main` that a withdrawal
   after a deposit is accepted.

<details><summary>Solution</summary>

1. Add `Returned` to `Stage` and the new function to the impl. The
   `match` in `label` then fails ("does not cover 'Returned'") until it
   gets an arm. `archive` still takes only delivered parcels; a returned
   parcel needs its own way out, or it can never be used up.

2. and 3.:

```tygin
type cart(n)
  requires n > 0
  requires forall k :: 0 <= k && k < n ==> 0 <= qty[k] && qty[k] <= 10
{
  customer: int,
  qty: arr(int, n),
}

impl cart {
  fn empty_cart(customer: int, products: int) -> cart(products)
    requires products > 0
  = cart { customer: customer, qty: arr_new(products, 0) }
}

fn clear(c: &cart(n)) ensures forall k :: 0 <= k && k < n ==> c.qty[k] == 0 {
  for i in 0..n invariant forall k :: 0 <= k && k < i ==> c.qty[k] == 0 {
    c.qty[i] = 0;
  }
}

type account(b) requires 0 <= b && b <= 1000000000 {
  owner: int,
  balance: int(b),
}

impl account {
  fn open_account(owner: int) -> account(0) =
    account { owner: owner, balance: 0 }

  fn deposit(a: account(b), x: nat) -> account(b + x)
    requires b + x <= 1000000000
  {
    let account { owner, balance } = a;
    account { owner: owner, balance: balance + x }
  }

  fn withdraw(a: account(b), x: nat) -> account(b - x) requires x <= b {
    let account { owner, balance } = a;
    account { owner: owner, balance: balance - x }
  }
}

fn main() {
  let c = empty_cart(1, 3);
  c.qty[2] = 7;
  clear(c);
  println(c.qty[2]);
  free(c);
  let a = open_account(5);
  let a = deposit(a, 100);
  let a = withdraw(a, 60);  // 60 <= 100: proved
  println(a.balance);
  free(a);
}
```

```text
0
40
```

</details>

## What's next

That ends part 1. [Chapter 8](08-lists-and-recursion.md) starts part 2
with lists and trees: enums that contain themselves, with indices
(like a list's length) that flow through recursion.

Reference: [Records and tuples](../language/records.md),
[Business rules](../language/business-rules.md),
[Loops: records in `var`](../language/loops.md#records-in-var),
`apps/orders.tgn`, `apps/portfolio.tgn`.
