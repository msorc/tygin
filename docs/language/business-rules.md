# Business rules as types

Domain rules such as KYC status, credit eligibility and input ranges are
ordinary indices and contracts. The checker proves them before the program
runs, and the proofs leave no trace in the generated C. The full program is
`examples/lending.tgn`.

## Lifecycle: KYC

A linear record indexed by an enum is a state machine. Only the `impl` block
builds or takes apart `customer`, so the only way to hold a
`customer(Verified, a)` is to have gone through `approve`.

```tygin
enum Kyc { Unverified, Pending, Verified }

type customer(k: Kyc, a) requires a >= 0 {
  id: int,
  kyc: Kyc(k),
  age: int(a),
}

impl customer {
  fn register(id: int, age: nat) -> customer(Unverified, age) =
    customer { id: id, kyc: Unverified, age: age }

  fn submit_docs(c: customer(Unverified, a)) -> customer(Pending, a) {
    let customer { id, age } = c;
    customer { id: id, kyc: Pending, age: age }
  }

  fn approve(c: customer(Pending, a)) -> customer(Verified, a)
    requires a >= 18
  {
    let customer { id, age } = c;
    customer { id: id, kyc: Verified, age: age }
  }
}

fn open_account(c: &customer(Verified, a)) -> int = c.id
```

Passing an unverified customer to `open_account` is rejected
(`expected index Verified, got Unverified`), and so is approving a customer
the checker cannot show to be 18 or older.

## Eligibility: decisions that carry their rule

An enum indexed by a `bool` ties each variant to a condition with `where`.
The function's result type states the rule, and the body must agree with it.

```tygin
enum decision(ok: bool) {
  Reject(reason: int) where !ok,
  Approve(limit: int) where ok,
}

fn assess(score: int, income: nat, age: int) -> decision(score >= 650 && income >= 20_000 && age >= 18) {
  if score >= 650 && income >= 20_000 && age >= 18 {
    Approve(income / 4)
  } else {
    Reject(1)
  }
}

fn disburse(score: int, income: nat, age: int) -> int
  requires score >= 650 && income >= 20_000 && age >= 18
{
  match assess(score, income, age) { Approve(l) => l }
}
```

`disburse` needs no `Reject` arm: under its `requires` the checker proves
that arm unreachable. Callers have to establish eligibility first.

## Validation: check once, carry the proof

Put the checked value in the index, and the `Good` arm of a `match` gets the
range for free.

```tygin
fn credit_tier(score: int) -> (t: int)
  requires 300 <= score && score <= 850
  ensures 0 <= t && t <= 3
{
  if score >= 750 {
    3
  } else if score >= 650 {
    2
  } else if score >= 500 {
    1
  } else {
    0
  }
}

enum parsed(ok: bool, n) {
  Bad(code: int) where !ok,
  Good(v: int(n)) where ok && 300 <= n && n <= 850,
}

fn parse_score(x: int) -> parsed(300 <= x && x <= 850, x) {
  if 300 <= x && x <= 850 { Good(x) } else { Bad(1) }
}

fn tier_of(x: int) -> int {
  match parse_score(x) {
    Good(s) => credit_tier(s),
    Bad(c) => 0 - 1,
  }
}
```

## Limits

A rule over a collection can live in a record: a record can own an array
and a list of customer records, with the collections' sizes as its
indices. [apps/portfolio.tgn](../../apps/portfolio.tgn) proves rules
over such a portfolio (see [Records that own
values](records.md#records-that-own-values)), and like every program
it proves that its money arithmetic fits in int64.
