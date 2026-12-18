# 6. Enums and `match`

**Goal:** model choices with enums, use an enum's variant as a type
index (so states and rules appear in types), attach facts to variants
with `where`, and let the checker prove that a `match` covers every
case that can happen.

## Simple enums

An enum lists the values a thing can take:

```tygin
// Support tickets: priorities are an enum, and so are the rules.
enum Priority { Low, Normal, High, Urgent }

fn response_hours(p: Priority) -> (h: int) ensures h > 0 =
  match p {
    Low => 72,
    Normal => 24,
    High => 4,
    Urgent => 1,
  }

// Escalation moves one step up; there is nothing above Urgent.
fn escalate(p: Priority) -> Priority(q)
  requires p != Urgent
  ensures q == p + 1
= match p { Low => Normal, Normal => High, High => Urgent }

fn main() {
  let p = Normal;
  println(p);
  println(response_hours(p));
  let q = escalate(p);
  println(q);
  println(response_hours(q));
  println(q > p);
  let top = escalate(q);
  println(top == Urgent);
}
```

```text
Normal
24
High
4
true
true
```

- `match p { Variant => expr, ... }` picks the arm for `p`'s variant.
  It is an expression, so its arms give the function's result.
- Simple enums (no payloads) support `==`, `!=`, `print` (the variant
  name), and `<`, `<=`, `>`, `>=` in declaration order (`Low < Normal`).
- Enum values are copied freely, like ints.

### The variant is the index

Look at `escalate`. Its match has **no `Urgent` arm**, and that is not
an oversight: `requires p != Urgent` makes the case impossible, and the
checker *proves* that before it accepts the match. That works because a
simple enum is *indexed by its variant*, the way an int is indexed by
its value:

- `Priority(q)` is "a priority whose variant is `q`".
- A parameter `p: Priority` names its variant `p` statically, so
  `requires p != Urgent` and `ensures q == p + 1` can talk about it.
- Variant names are constants in proofs, and they are ordered, so
  `p + 1` is the next variant.

And the checker tracks variants through code like values: after
`let q = escalate(p);` with `p` being `Normal`, it knows `q` is `High`.
That is why `main` may call `escalate(q)` (it is not `Urgent`), and it
is also how it caught this mistake when this chapter was written:

```text
let top = escalate(escalate(q));
```

```text
error: precondition of 'escalate' may not hold
  --> tickets.tgn:26:13
   |
26 |   let top = escalate(escalate(q));
   |             ^
  = 'escalate' (line 13) requires p != Urgent
  = cannot prove: q != Urgent
  = counterexample: q = Urgent
```

`q` is `High`, so `escalate(q)` is `Urgent`, which cannot be escalated.

An enum can also be the *sort* of an index of another type. In
[chapter 7](07-records.md) an order record is `order(s: State, p)`:
its state is part of its type, so a function can demand an
`order(Paid, p)`.

## Payloads

Variants can carry data. A payment at a till:

```tygin
// How a customer pays at the till.
enum payment {
  Cash,
  Card(last4: int),
  Voucher(code: int, value: nat),
}

// Amount still due after the payment is applied to 'total' cents.
fn still_due(p: payment, total: nat) -> (due: int)
  ensures 0 <= due && due <= total
= match p {
  Voucher(_, v) => if v >= total { 0 } else { total - v },
  _ => 0,  // cash and card pay in full
}

fn describe(p: payment) {
  match p {
    Cash => println("cash"),
    Card(d) => println(f"card ending {d}"),
    Voucher(c, v) => println(f"voucher {c} worth {v}"),
  }
}

fn main() {
  let a = Card(4242);
  let b = Voucher(17, 500);
  describe(a);
  describe(b);
  println(still_due(b, 1299));
  println(b);  // structural printing
  println(a == Card(4242));
  println(a != b);
}
```

```text
card ending 4242
voucher 17 worth 500
799
Voucher(17, 500)
true
true
```

- A payload field is named (`Card(last4: int)`) or positional
  (`Pair(int, int)`). An arm binds fields by position: `Voucher(c, v)`;
  `_` ignores one.
- A `_ => ...` arm catches every variant not matched above; it must
  come last.
- The payload's types count: in the `Voucher` arm, `v` is a `nat`, so
  `v >= 0` is a fact there.
- `==`, `!=` and `print` work field by field on enums with payloads too
  (and on records, next chapter). `print` shows a value like source
  code: `Voucher(17, 500)`.

## Indexed enums: variants that carry facts

Enums can have their own indices, and each variant can state, with
`where`, what holds when it is the one built. This turns validation
into a type: the result of a check says, in its type, which rule it
checked.

```tygin
// Validating a quantity typed by a customer: the result carries the rule.
enum checked(ok: bool, n) {
  TooFew where !ok,
  TooMany(max: int) where !ok,
  Fine(q: int(n)) where ok && 1 <= n && n <= 99,
}

fn check_qty(x: int) -> checked(1 <= x && x <= 99, x) =
  if x < 1 { TooFew } else if x > 99 { TooMany(99) } else { Fine(x) }

// Line price for a quantity the caller has already validated.
fn line_price(unit_cents: nat, x: int) -> (p: int)
  requires 1 <= x && x <= 99 && unit_cents <= 1000000
  ensures p >= unit_cents
= match check_qty(x) { Fine(q) => q * unit_cents }  // no other arm needed

// A 'checked fn': m can be any int, so the product is tested for overflow
// at run time.
checked fn order(unit_cents: nat, x: int) -> int =
  match check_qty(x) {
    TooFew => 0,
    TooMany(m) => m * unit_cents,
    Fine(q) => q * unit_cents,
  }

fn main() {
  println(line_price(250, 4));
  println(order(250, 0));
  println(order(250, 500));
  println(order(250, 12));
}
```

```text
1000
0
24750
3000
```

How to read `checked(ok: bool, n)`:

- It has two indices: a bool `ok` and an int `n`.
- Each variant's `where` must be proved **when the variant is built**:
  `Fine(x)` is only accepted where `1 <= x && x <= 99` is known (in
  `check_qty` it is, from the `if`s).
- Inside a `match` arm, the variant's `where` is a **fact**: in the
  `Fine(q)` arm, `q` is between 1 and 99, so `line_price` can promise
  `p >= unit_cents`.
- The return type `checked(1 <= x && x <= 99, x)` ties `ok` to the
  rule. Callers who already know the rule holds (like `line_price`,
  through its `requires`) need no arms for the failures: they are proved
  unreachable.

Indices are inferred from payload fields (`Fine(q: int(n))` fixes `n`)
and from the expected type (`TooFew` gets `ok` and `n` from the
function's result type).

## `match` is exhaustive by proof

Every variant without an arm must be **proved impossible** at that
point. Leaving one out where it can happen is an error with a
counterexample:

```text
error: this 'match' does not cover 'TooMany'
  --> checked.tgn:18:3
   |
18 |   match check_qty(x) {
   |   ^
  = add an arm 'TooMany(max) => ...' or a catch-all '_ => ...', or make sure this case cannot happen
  = cannot prove: check_qty(...) != TooMany
  = counterexample: check_qty(...) = TooMany
```

The three ways to fix it are in the note: add the arm, add a `_` arm,
or add a fact (`requires`, an `if`) that rules the case out.

`match` compiles to a C `switch` whose default is "unreachable", with
no runtime check. That is safe only because the checker proved it.

## When it goes wrong

```text
enum Priority { Low, Normal, High, Urgent }

enum checked(ok: bool, n) {
  TooFew where !ok,
  TooMany(max: int) where !ok,
  Fine(q: int(n)) where ok && 1 <= n && n <= 99,
}

fn bad_check(x: int) -> checked(1 <= x && x <= 99, x) =
  if x < 0 { TooFew } else { Fine(x) }

fn hours(p: Priority) -> int =
  match p {
    Low => 72,
    Normal => 24,
    High => 4,
  }
```

```text
error: variant 'Fine' cannot be built with these indices
  --> checked.tgn:10:30
   |
10 |   if x < 0 { TooFew } else { Fine(x) }
   |                              ^
  = 'enum checked' declares 'Fine where ok && 1 <= n && n <= 99'
  = cannot prove: 1 <= x && x <= 99
  = counterexample: x = 0

error: this 'match' does not cover 'Urgent'
  --> checked.tgn:13:3
   |
13 |   match p {
   |   ^
  = add an arm 'Urgent => ...' or a catch-all '_ => ...', or make sure this case cannot happen
  = cannot prove: p != Urgent
  = counterexample: p = Urgent
```

- `bad_check` builds `Fine(0)`: the check `x < 0` should be `x < 1`
  (and `x > 99` is missing altogether). The `where` clause caught an
  off-by-one in a validator, which is exactly what it is for.
- `hours` forgot `Urgent`. Nothing rules it out, so the match is
  rejected. When you add a variant to an enum, every `match` that does
  not handle it (and cannot prove it away) is reported.

## Exercises

1. Add a `Critical` priority above `Urgent` to the ticket example.
   Which functions does the checker make you change?
2. Write `fn deescalate(p: Priority) -> Priority(q) requires p != Low
   ensures q + 1 == p` with a `match` that has no `Low` arm.
3. Write an enum `discount(ok: bool) { NoDiscount where !ok,
   Percent(p: u8) where ok }` and `fn member_discount(years: int) ->
   discount(years >= 2)` giving 5% from two years of membership and 10%
   from five. Then write `fn loyal_price(price: nat, years: int) -> int
   requires years >= 2 && price <= 1000000` that needs no
   `NoDiscount` arm.

<details><summary>Solution</summary>

1. Both matches are reported: `response_hours` does not cover
   `Critical`, and in `escalate` the `requires p != Urgent` now lets `p`
   be `Critical`, which has no arm. Add `Critical => ...` to the first,
   and change the second to `requires p != Critical` with a new arm
   `Urgent => Critical`.

2. and 3.:

```tygin
enum Priority { Low, Normal, High, Urgent }

fn deescalate(p: Priority) -> Priority(q)
  requires p != Low
  ensures q + 1 == p
= match p { Normal => Low, High => Normal, Urgent => High }

enum discount(ok: bool) {
  NoDiscount where !ok,
  Percent(p: u8) where ok,
}

fn member_discount(years: int) -> discount(years >= 2) =
  if years >= 5 {
    Percent(10)
  } else if years >= 2 {
    Percent(5)
  } else {
    NoDiscount
  }

fn loyal_price(price: nat, years: int) -> int
  requires years >= 2 && price <= 1000000
= match member_discount(years) { Percent(p) => price - price * p / 100 }

fn main() {
  println(deescalate(Urgent));
  println(loyal_price(2000, 3));
  println(loyal_price(2000, 7));
}
```

```text
High
1900
1800
```

</details>

## What's next

[Chapter 7](07-records.md) builds records: linear, indexed structs
whose invariants are proved, and whose state (an enum index) can only
change through the functions you allow.

Reference: [Enums and match](../language/enums.md),
[Business rules](../language/business-rules.md),
[Recursive enums](../language/recursive-types.md) (enums with
themselves inside, in [chapter 8](08-lists-and-recursion.md)).
