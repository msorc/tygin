# 2. Values and functions

**Goal:** write functions over Tygin's basic values, give them
contracts (`requires`, `ensures`), and understand *indexed types* such
as `int(n)`, the feature everything else in Tygin builds on.

## Values

The basic types are:

| Type | Values | Notes |
|---|---|---|
| `int` | `42`, `-7`, `1_000_000` | 64-bit at run time; the checker reasons about them as mathematical integers |
| `nat` | an `int` that is `>= 0` | the fact is proved wherever a `nat` is required |
| `bool` | `true`, `false` | |
| `str` | `"text"` with `\n \t \r \" \\` | an immutable string literal, for printing and storing |
| `unit` | `()` | the "nothing" result of a function without `->` |

There are also fixed-width integers (`u8`, `i32`, ...) and `float`;
[chapter 16](16-numbers.md) covers them. Texts that a program builds or
reads are `text(n)`, in [chapter 11](11-text-and-io.md).

A first program with a little arithmetic, an order line in a shop:

```tygin
fn main() {
  let quantity = 3;
  let unit_price = 1_250;  // cents; '_' groups digits
  let member = true;
  let label = "widget";
  var total = quantity * unit_price;
  if member {
    total -= total / 10;  // members get 10% off
  }
  print(label);
  print(" x");
  print(quantity);
  print(": ");
  println(total);
  println(f"{label} x{quantity}: {total} cents, member: {member}");
  assert total == 3375;
}
```

```text
widget x3: 3375
widget x3: 3375 cents, member: true
```

- `let x = e;` binds a name for good. It cannot be assigned again
  (you may *shadow* it with another `let x = ...`).
- `var x = e;` declares a mutable local, changed with `x = e;`.
  `x op= e;` (`+= -= *= /= %=`, and the bitwise `&= |= ^= <<= >>=
  >>>=`) is short for `x = x op e;`, with the same proofs.
- `if` is an expression: `let fee = if express { 900 } else { 500 };`.
  Without `else` its branch must produce unit.
- Operators are the usual ones: `+ - * / %`, `== != < <= > >=`,
  `&& || !`. Division truncates toward zero as in C, and every divisor
  must be proved non-zero. Comparisons do not chain: write
  `0 <= i && i < n`.
- `f"..."` builds a formatted text with `{expr}` holes; `println` takes
  it directly.

The last line, `assert total == 3375;`, is checked at compile time and
erased. It verifies because the checker *follows the values*: it knows
`quantity` is 3, `unit_price` is 1250, `member` is true, so `total` is
3375 after the `if`. How it knows that is the subject of this chapter.

## Functions

```tygin
// block body: the last expression is the result
fn subtotal(price: int, quantity: int) -> int { price * quantity }
// expression body after '='
fn with_shipping(amount: int) -> int = amount + 500
// no '->': the result is unit
fn banner() {
  println("--- receipt ---");
}
```

Functions may be declared in any order. Parameters are passed by value
(for ints, bools and strings that is a copy; arrays and records are
different, see [chapter 5](05-ownership.md)).

## Contracts: `requires` and `ensures`

A function's *contract* says what it needs and what it promises:

- `requires P` is a precondition. Every caller must prove `P`; the body
  may assume it.
- `ensures Q` is a postcondition. The body must make `Q` true for every
  result; every caller may assume it.

The result is named in the signature, `-> (r: int)`, or called
`result` when it has no name. Several `ensures` (or `requires`) clauses
are joined with "and". `P ==> Q` means "if `P` then `Q`",
and `P <==> Q` "`P` exactly when `Q`".

```tygin
// Price rules for an online shop. All amounts are in cents.

// The member discount: 10%, rounded down in the shop's favour.
fn member_price(price: nat) -> int(price - price / 10) = price - price / 10

// A coupon takes off a fixed amount, but a price never goes below zero.
fn apply_coupon(price: nat, coupon: nat) -> (r: int)
  ensures r >= 0 && r <= price
  ensures coupon <= price ==> r == price - coupon
{
  if coupon > price { 0 } else { price - coupon }
}

// Clamp a quantity into what one order may contain.
fn order_quantity(wanted: int, max_per_order: int) -> (q: int)
  requires max_per_order >= 1
  ensures 1 <= q && q <= max_per_order
= if wanted < 1 {
  1
} else if wanted > max_per_order {
  max_per_order
} else {
  wanted
}

fn main() {
  let p = member_price(2000);
  assert p == 1800;  // the result type says exactly what p is
  let q = order_quantity(15, 10);
  let c = apply_coupon(p * q, 500);
  assert c <= p * q;
  println(p);
  println(q);
  println(c);
}
```

```text
1800
10
17500
```

Each call proves the callee's `requires` (`max_per_order >= 1`: 10 is),
and each `nat` parameter is a hidden `requires x >= 0` (`p * q` is,
because the checker knows `p` and the bounds on `q`).

### The caller sees only the contract

This is the most important rule for writing Tygin, so it is worth
seeing fail. After `let q = order_quantity(15, 10);` the program prints
10, but try `assert q == 10;`:

```text
error: assertion may not hold
  = cannot prove: q == 10
  = counterexample: q = 1
```

The checker does not look into the body of `order_quantity` at the
call. It knows only the `ensures`: `1 <= q && q <= 10`, and `q = 1`
satisfies that. This is deliberate: a function can be changed without
re-checking its callers as long as the contract stays the same, and
checking stays fast because each function is checked once, on its own.

If callers need more, the contract must say more. For example:

```text
  ensures wanted > max_per_order ==> q == max_per_order
```

When the callee has no `ensures` at all, the error says so directly:

```text
error: assertion may not hold
  --> receipt.tgn:7:10
  |
7 |   assert t == 1500;
  |          ^
  = 'assert' is checked at compile time and erased from the program
  = cannot prove: t == 1500
  = 'add_shipping' (called on line 6) has no 'ensures' about its result, so the caller knows nothing of it; add 'ensures' to 'add_shipping' (like '-> (r: int) ensures r == ...') or give the result an index ('-> int(x + 1)')
  = counterexample: t = 2
```

## Indexed types

Look again at `member_price`:

```tygin
fn member_price(price: nat) -> int(price - price / 10) = price - price / 10
```

Its result type is `int(price - price / 10)`: "an int *equal to*
`price - price / 10`". The part in parentheses is an *index*: a static
expression the checker reasons about, and that the compiler erases. An
indexed type says exactly which value it holds, so the caller knows `p
== 1800` without any `ensures`.

Every int and bool in Tygin has an index, whether you write it or not:

| Written | Means |
|---|---|
| `int` | some int (the checker invents a fresh unknown) |
| `int(n + 1)` | an int equal to `n + 1` |
| `nat` | an int with index `>= 0` |
| `bool(x < y)` | a bool equal to `x < y` |

The checker computes indices as it goes. `let y = x + 1;` gives `y` the
type `int(x + 1)`, and `let b = y > 10;` gives `b` the type
`bool(x + 1 > 10)`. That is how it knew `total == 3375` at the start of
the chapter: there is no magic beyond following these expressions.

Two more ways names get into indices:

- **A parameter `x: int` (or `nat`, `bool`) names its own value**, so
  `requires`, `ensures` and other types can mention `x`, as
  `member_price` mentions `price`.
- **Any other unbound name in a parameter type is universal.** In
  `fn twice(x: int(n)) -> int(2 * n)`, `n` is not declared anywhere: it
  stands for "whatever value the argument has", fixed by each call.

```tygin
// Splits an amount in cents into whole euros and the cents left over.
fn split_cents(amount: nat) -> (euros: int, cents: int)
  ensures amount == 100 * euros + cents
  ensures 0 <= cents && cents < 100
= (amount / 100, amount % 100)

fn show_price(amount: nat) {
  let (e, c) = split_cents(amount);
  print(e);
  print(".");
  if c < 10 {
    print("0");
  }
  println(c);
}

fn twice(x: int(n)) -> int(2 * n) requires -1000000000 <= n && n <= 1000000000 =
  x + x

fn is_bulk(quantity: int) -> bool(quantity >= 100) = quantity >= 100

fn main() {
  show_price(17505);
  show_price(99);
  let d = twice(21);
  assert d == 42;
  let b = is_bulk(150);
  assert b;
  println(d);
}
```

```text
175.05
0.99
42
```

An unbound name in a *result* type means "some value", which `ensures`
can then describe: `-> arr(int, m) ensures m == 2 * n` returns an array
of *some* length `m`, and the `ensures` pins it down. You will meet that
in [chapter 4](04-arrays-and-loops.md).

## Tuples

`split_cents` above returns two values as a tuple:

- The result type is `(euros: int, cents: int)` (names optional:
  `(int, int)`), and `ensures` can talk about each name.
- The body builds one with `(x, y)`.
- The caller takes it apart with `let (e, c) = split_cents(amount);`,
  or keeps it whole and reads `t.0`, `t.1`.

A tuple is a value like any other: a `let` or `var` may hold it, a
function may take it as a parameter (`&(int, int)` borrows it), and
tuples nest (`((a, b), c)`). A tuple may also be a record field, an
array element (`arr((int, int), n)`), a type argument
(`vec[(int, bool)]`) or a channel message; `==`, `<` and `print` work
part by part ([Tuples](../language/records.md#tuples-in-fields-arrays-generics-and-channels)).
When the parts deserve names everywhere, use a record
([chapter 7](07-records.md)).

## Constants

`const NAME = value` at the top level names a value known at compile
time. The name means exactly that value, in code, in contracts and
(from [chapter 4](04-arrays-and-loops.md) on) in types such as
`arr(int, SIZE)`:

```tygin
const FREE_SHIPPING = 5_000  // cents
const SHIPPING = 490
const MAX_ORDER = 100 * FREE_SHIPPING
const SHOP = "widgets & co"

fn shipping(total: nat) -> (fee: int)
  requires total <= MAX_ORDER
  ensures total >= FREE_SHIPPING ==> fee == 0
  ensures total < FREE_SHIPPING ==> fee == SHIPPING
{
  if total >= FREE_SHIPPING { 0 } else { SHIPPING }
}

fn main() {
  let total = 3 * 1_250;
  let fee = shipping(total);
  assert fee == SHIPPING;
  println(f"{SHOP}: {total} + {fee} cents");
}
```

```text
widgets & co: 3750 + 490 cents
```

- A constant's name starts with a capital letter, and nothing else
  (parameter, `let`, field) may reuse it.
- Its value is built from literals, other constants, operators and
  conversions such as `to_float`; no function calls. Ints are computed
  exactly, and `const MASK: u8 = 0xf0` checks that the value fits the
  type.
- It costs nothing at run time: the generated C has the value.

Remove the second `ensures` and the `assert` fails, with the
counterexample `fee = 0`: the caller knows only what the contract says.

The full rules are in [Basics](../language/basics.md#constants).

## When it goes wrong

This program has three mistakes:

```text
fn add_shipping(price: int) -> int = price + 500

fn member_price(price: nat) -> int(price - price / 10) = price - price / 10

fn main() {
  let t = add_shipping(1000);
  assert t == 1500;
  let refund = 0 - 300;
  println(member_price(refund));
  let n = 5;
  n = 6;
}
```

Tygin reports all of them in one run:

```text
error: assertion may not hold
  --> receipt.tgn:7:10
  |
7 |   assert t == 1500;
  |          ^
  = 'assert' is checked at compile time and erased from the program
  = cannot prove: t == 1500
  = 'add_shipping' (called on line 6) has no 'ensures' about its result, so the caller knows nothing of it; add 'ensures' to 'add_shipping' (like '-> (r: int) ensures r == ...') or give the result an index ('-> int(x + 1)')
  = counterexample: t = 2

error: precondition of 'member_price' may not hold
  --> receipt.tgn:9:11
  |
9 |   println(member_price(refund));
  |           ^
  = 'member_price' (line 3) requires price >= 0
  = cannot prove: refund >= 0
  = counterexample: refund = -300

error: 'n' cannot be assigned: it was bound with 'let'
  --> receipt.tgn:11:3
   |
11 |   n = 6;
   |   ^
  = declare it with 'var n = ...' to make it mutable

3 error(s)
```

The fixes: give `add_shipping` the result type `int(price + 500)`;
don't pass a negative amount where a `nat` is required (a `nat`
parameter is a `requires price >= 0`); declare `n` with `var`.

## Exercises

1. Write `fn loyalty_points(amount: nat) -> int` that gives one point
   per full 10 euros (1000 cents). Give it a result type or `ensures`
   precise enough that `main` can `assert` that 2599 cents give 2 points.
2. Write `fn max(a: int, b: int) -> (r: int)` with an `ensures` that
   says `r` is the larger of the two (it is `>=` both, and equal to one
   of them).
3. Write `fn safe_ratio(part: int, whole: int) -> int` that returns the
   percentage `part * 100 / whole`, and returns 0 when `whole` is 0.
   Why is no `requires` needed?
4. Write `fn minutes_to_hm(m: nat) -> (h: int, min: int)` with an
   `ensures` like `split_cents`, and print `125` minutes as `2h05`.

<details><summary>Solution</summary>

```tygin
fn loyalty_points(amount: nat) -> int(amount / 1000) = amount / 1000

fn max(a: int, b: int) -> (r: int)
  ensures r >= a && r >= b
  ensures r == a || r == b
= if a >= b { a } else { b }

// The 'if' gives the else branch the fact whole != 0, so the division
// is proved safe without asking anything of the caller.
fn safe_ratio(part: int, whole: int) -> int
  requires -1000000000 <= part && part <= 1000000000
= if whole == 0 { 0 } else { part * 100 / whole }

fn minutes_to_hm(m: nat) -> (h: int, min: int)
  ensures m == 60 * h + min && 0 <= min && min < 60
= (m / 60, m % 60)

fn main() {
  let pts = loyalty_points(2599);
  assert pts == 2;
  println(pts);
  println(max(3, 8));
  println(safe_ratio(1, 4));
  println(safe_ratio(1, 0));
  let (h, min) = minutes_to_hm(125);
  print(h);
  print("h");
  if min < 10 {
    print("0");
  }
  println(min);
}
```

```text
2
8
25
0
2h05
```

</details>

## What's next

[Chapter 3](03-proving-things.md) looks at how the checker reasons:
path facts, `assert`, lemmas and termination.

Reference: [Basics](../language/basics.md),
[Indexed types](../language/indexed-types.md),
[Records and tuples](../language/records.md#tuples).
