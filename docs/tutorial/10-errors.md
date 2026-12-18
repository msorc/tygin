# 10. Errors as values

**Goal:** report failures with `result` and `option`, pass them up with
`?`, design error enums that say what went wrong, and keep linear values
safe on the early-return path.

Tygin has no exceptions and no `return`. A function that can fail says
so in its result type, and its caller must look: a `match` that leaves
out the error case is rejected unless the error is *proved* impossible.

## `result` and `option`

Two generic enums ([chapter 9](09-generics-and-traits.md)) are built in:

```
enum result[T: type, E: type] { Ok(value: T), Err(error: E) }
enum option[T: type] { None, Some(value: T) }
```

`option[T]` is for "there may be no answer" (a lookup that found
nothing). `result[T, E]` is for "it failed, and here is why": `E` is
usually an enum of your own. A program that mentions them gets them, no
import needed.

## Designing an error enum

A good error type answers the question the caller will ask next. Take a
tool that imports order lines of the form `quantity,price`:

- *What* failed: a missing comma, a bad quantity, a bad price.
- *Why* a field failed: it was empty, not a number, or negative, and
  then which value.

That is two enums, one per layer. The field parser knows nothing about
quantities, and the line parser wraps its errors:

```
enum field_error { Missing, NotANumber, Negative(value: int) }

enum import_error {
  NoComma,
  BadQty(e: field_error),
  BadPrice(e: field_error),
}
```

Payloads carry data (`Negative(value: int)`). Since both enums hold only
ints and other copyable enums, they are copyable, comparable with `==`
and printable: `println(e)` shows `BadPrice(Negative(-5))`.

## The `?` operator

A chain of steps that can each fail would nest one `match` per step.
`e?` does that `match` for you: if `e` is `Ok(v)` its value is `v`; if
it is `Err(x)`, the whole function returns `Err(x)` right there. On
`option`, `Some(v)` gives `v` and `None` returns `None`.

```tygin
// One line of an order import: "quantity,price".
enum field_error { Missing, NotANumber, Negative(value: int) }

enum import_error {
  NoComma,
  BadQty(e: field_error),
  BadPrice(e: field_error),
}

// A non-negative int, or why not.
fn field(t: &text(n)) -> result[int, field_error] {
  if n == 0 {
    Err(Missing)
  } else {
    match parse_int(t) {
      NotInt => Err(NotANumber),
      IsInt(v) => if v < 0 { Err(Negative(v)) } else { Ok(v) },
    }
  }
}

// Where the first comma is, or -1.
fn comma(t: &text(n)) -> (r: int) ensures -1 <= r && r < n {
  var i = 0;
  while i < n && byte_at(t, i) != 44
    invariant 0 <= i && i <= n
    decreases n - i
  {
    i = i + 1;
  }
  if i < n { i } else { -1 }
}

// Converting errors: a field error becomes an import error.
fn qty(r: result[int, field_error]) -> result[int, import_error] =
  match r { Ok(v) => Ok(v), Err(e) => Err(BadQty(e)) }

fn price(r: result[int, field_error]) -> result[int, import_error] =
  match r { Ok(v) => Ok(v), Err(e) => Err(BadPrice(e)) }

// The line's total in cents.
// 'checked': q * p may overflow, so it is tested at run time.
checked fn line_total(t: &text(n)) -> result[int, import_error] {
  let c = comma(t);
  if c < 0 {
    Err(NoComma)
  } else {
    let a = slice(t, 0, c);
    defer free(a);  // runs at every exit, a '?' included
    let b = slice(t, c + 1, n);
    defer free(b);
    let q = qty(field(a))?;
    let p = price(field(b))?;
    Ok(q * p)
  }
}

fn show(s: str) {
  let t = text_of(s);
  match line_total(t) {
    Ok(cents) => println(f"{s}: {cents} cents"),
    Err(e) => println(f"{s}: {e}"),
  }
  free(t);
}

fn main() {
  show("3,250");
  show("3;250");
  show(",250");
  show("3,x");
  show("3,-5");
}
```

```text
3,250: 750 cents
3;250: NoComma
,250: BadQty(Missing)
3,x: BadPrice(NotANumber)
3,-5: BadPrice(Negative(-5))
```

### Converting errors

`?` needs the operand's error type to be the function's error type:
`field(a)?` inside `line_total` would be "'?' would return an error of
type field_error, but 'line_total' returns errors of type
import_error". `qty` and `price` are the conversion: one `match` that
wraps the error in the outer enum. Each layer of a program converts the
errors of the layer below into its own words, and the final caller gets
an error that says both what and why.

### Linear values at a `?`

`slice` gives owned texts, and an early return would skip a `free`
written after it. So every owned linear value alive at a `?` must have
a `defer` (or an `errdefer`) that frees it, or be used up before the
`?`. Borrowed values, like `t`, are fine: the caller owns them.

The checker does not insert frees on its own. In Tygin every use of a
linear value is written in the program, a `defer` included; the
[last section](#when-it-goes-wrong) shows what happens if you forget.

### Cleanup with `defer` and `errdefer`

`defer e;` runs `e` whenever its block is left: at its end, at a
`break` or `continue` that leaves it, and when a `?` inside it returns
early. Several run latest first. Write one right after the value it
frees, as `line_total` does. The checker places a copy at each exit and
checks those copies like frees you wrote, so a `defer` costs nothing at
run time, and using the value up before the exit is an error.

`errdefer e;` runs only when a `?` returns early. It is for a value the
function hands back on success:

```tygin
import "std/vec"

enum bad { Negative(at: int) }

fn check(x: int, i: int) -> result[int, bad] =
  if x < 0 { Err(Negative(i)) } else { Ok(x) }

// On an error the vector built so far is freed; on success the caller
// gets it.
fn checked_all(a: &arr(int, n)) -> result[vec[int], bad] {
  var out = vec_empty[T = int]();
  errdefer free(out);
  for i, x in a {
    out = vec_push(out, check(x, i)?);
  }
  Ok(out)
}

fn main() {
  let a = arr_new(3, 5);
  a[2] = -1;
  match checked_all(a) {
    Ok(v) => free(v),
    Err(e) => println(e),
  }
  free(a);
}
```

```text
Negative(2)
```

The deferred expression must be a `unit`: `defer close_file(f);` is an
error, because `close_file` reports a failed write with `false`. More
in [Cleanup with defer and errdefer](../language/errors.md#cleanup-with-defer-and-errdefer).

## `?` in loops, and `maybe` from `try_get`

In a loop body, `?` leaves every loop and returns from the function at
once. This order checker stops at the first bad line:

```tygin
enum order_error { UnknownSku(sku: int), TooMany(sku: int, qty: int) }

// try_get tests the index at run time and gives maybe[int];
// one match turns it into a result with a useful error.
fn unit_price(prices: &arr(int, n), sku: int) -> result[int, order_error] =
  match try_get(prices, sku) {
    Just(p) => Ok(p),
    Nothing => Err(UnknownSku(sku)),
  }

fn checked_qty(sku: int, q: int) -> result[int, order_error] =
  if q > 100 { Err(TooMany(sku, q)) } else { Ok(q) }

// The order's total; the first bad line ends the loop and the function.
// 'checked': the sum may overflow, so it is tested at run time.
checked fn total(prices: &arr(int, n), skus: &arr(int, k), qtys: &arr(int, k)) -> result[int, order_error] {
  var sum = 0;
  for i in 0..k {
    let p = unit_price(prices, skus[i])?;
    let q = checked_qty(skus[i], qtys[i])?;
    sum = sum + p * q;
  }
  Ok(sum)
}

fn report(r: result[int, order_error]) {
  match r {
    Ok(cents) => println(f"total {cents} cents"),
    Err(e) => match e {
      UnknownSku(s) => println(f"no such product: {s}"),
      TooMany(s, q) => println(f"{q} of product {s} is more than we ship"),
    }
  }
}

fn main() {
  let prices = arr_new(4, 0);
  prices[0] = 250;
  prices[1] = 1200;
  prices[2] = 75;
  prices[3] = 990;
  let skus = arr_new(3, 0);
  let qtys = arr_new(3, 1);
  skus[1] = 2;
  qtys[1] = 10;
  skus[2] = 3;
  report(total(prices, skus, qtys));
  skus[2] = 9;
  report(total(prices, skus, qtys));
  skus[2] = 1;
  qtys[2] = 500;
  report(total(prices, skus, qtys));
  free(prices);
  free(skus);
  free(qtys);
}
```

```text
total 1990 cents
no such product: 9
500 of product 1 is more than we ship
```

`try_get(a, i)` reads `a[i]` without a bounds proof: it tests the index
at run time and gives the built-in `maybe[T]`, `Just(value)` or
`Nothing`. `?` does not apply to `maybe`, on purpose: it says nothing
about *why*. One `match` turns it into a `result` with an error that
does (`UnknownSku(sku)`). `try_div(a, b)` works the same way for a
divisor that may be zero. (When the index *is* proved, `match
try_get(a, i) { Just(v) => v }` needs no `Nothing` arm.)

The loop needs no invariant for the `?`: the early path leaves the
loop. Nothing owned from before the loop may be alive at it either, so
`total` borrows its arrays.

### Reading input until the first error

On `option`, `?` passes `None` on. This program sums one int per line of
stdin; the line `t` is owned, so a `defer` frees it, also when the `?`
returns:

```tygin
// Sums one int per line of stdin; None at the first line that is not one.
fn number(t: &text(n)) -> option[int] =
  match parse_int(t) {
    IsInt(v) => Some(v),
    NotInt => None,
  }

// 'checked': the sum may overflow, so it is tested at run time.
checked fn sum_lines() -> option[int] {
  var s = 0;
  var going = true;
  while going {
    match read_line() {
      Eof => {
        going = false;
      }
      Line(t) => {
        defer free(t);  // freed at the '?' too
        s += number(t)?;
      }
    }
  }
  Some(s)
}

fn main() {
  match sum_lines() {
    Some(s) => println(f"total {s}"),
    None => println("not a number"),
  }
}
```

```text
$ printf '12\n30\n' | ./tygin run sum.tgn
total 42
$ printf '12\nabc\n30\n' | ./tygin run sum.tgn
not a number
```

## Where `?` may appear

- In a statement of the function body (`let`, `var`, assignment,
  expression statement), in its result, and in the branches of an `if` or
  `match` that is the result or a statement.
- Inside loop bodies, as above; not in a loop's condition, invariant or
  `decreases`.
- Not in a branch whose value is used afterwards (`let v = if c { f()? }
  else { 0 };`), not on the right of `&&`/`||`, and not in erased code
  (`assert`, contracts, lemmas). Each is an error that says so; move the
  `?` into a `let` before the expression.
- All `?`s of one statement run first, left to right: in
  `g(read_int(), f(x)?)`, `f(x)` runs before `read_int()`. Bind with
  `let` when the order matters.

On the `Ok` path the checker knows the value came from `Ok`, and indices
carried through `T` stay known.

## When it goes wrong

Freeing the slices *after* the `?`s:

```
    let q = qty(field(a))?;
    let p = price(field(b))?;
    free(a);
    free(b);
```

```text
error: 'b' would leak if this '?' returns early
  --> import.tgn:50:26
   |
50 |     let q = qty(field(a))?;
   |                          ^
  = 'b' (declared on line 49) is linear: use it up before the '?', or write 'defer free(b);' (or 'errdefer free(b);' to free it only when a '?' returns early) after its declaration

error: 'a' would leak if this '?' returns early
  --> import.tgn:50:26
   |
50 |     let q = qty(field(a))?;
   |                          ^
  = 'a' (declared on line 48) is linear: use it up before the '?', or write 'defer free(a);' (or 'errdefer free(a);' to free it only when a '?' returns early) after its declaration
```

The simplest way out is a `defer free(a);` right after each `let`, as
`line_total` does. The others: free the values before the `?`, or
`match` by hand and free them in both arms. Inside a loop, values owned
from before the loop count too: a `defer` written before the loop covers
them ([exercise 3](#exercises)).

A constructor whose type the checker cannot see:

```
let q = match try_div(vals[i], weights[i]) { Just(v) => Ok(v), Nothing => Err(ZeroWeight(i)) };
```

```text
error: cannot tell which 'result' this 'Ok' is
  --> stats.tgn:11:20
   |
11 |         Just(v) => Ok(v),
   |                    ^
  = annotate the binding (let x: result[int, E] = Ok) or write Ok[E = ...], giving the missing type(s)
```

`Ok(v)` fixes `T` but not `E`. Annotate the binding with both type
arguments: `let q: result[int, stats_error] = match ...`.

## Exercises

The numbers here have no bounds, so write the functions that add or
multiply them as `checked fn`s, as above.

1. Write `product(a: &text(i), b: &text(j)) -> option[int]`: the product
   of two numbers if both parse, using `?` twice.
2. Write `weighted(vals: &arr(int, n), weights: &arr(int, n))`: the sum
   of `vals[i] / weights[i]`, with an error `Empty` for empty arrays and
   `ZeroWeight(at)` naming the first zero weight. Use `try_div`.
3. Read up to three ints, one per line, into an `arr_new(3, 0)` buffer
   and return their sum as a `result`. Write it first without `?` in
   the loop (what would a `?` there leak?), then with a `defer`.

<details><summary>Solution</summary>

`println` shows an `option` as `Some(42)` or `None`.

```tygin
fn number(t: &text(n)) -> option[int] =
  match parse_int(t) {
    IsInt(v) => Some(v),
    NotInt => None,
  }

// The product of two numbers, if both parse.
checked fn product(a: &text(i), b: &text(j)) -> option[int] {
  let x = number(a)?;
  let y = number(b)?;
  Some(x * y)
}

fn main() {
  let a = text_of("6");
  let b = text_of("7");
  let c = text_of("seven");
  println(product(a, b));  // Some(42)
  println(product(a, c));  // None
  free(a);
  free(b);
  free(c);
}
```

</details>

<details><summary>Solution</summary>

```tygin
enum stats_error { Empty, ZeroWeight(at: int) }

// Each value divided by its weight, summed. try_div gives Nothing for a 0 divisor.
checked fn weighted(vals: &arr(int, n), weights: &arr(int, n)) -> result[int, stats_error] {
  if n == 0 {
    Err(Empty)
  } else {
    var s = 0;
    for i in 0..n {
      let q: result[int, stats_error] = match try_div(vals[i], weights[i]) {
        Just(v) => Ok(v),
        Nothing => Err(ZeroWeight(i)),
      };
      s = s + q?;
    }
    Ok(s)
  }
}

fn main() {
  let v = arr_new(3, 100);
  let w = arr_new(3, 4);
  println(weighted(v, w));  // Ok(75)
  w[1] = 0;
  println(weighted(v, w));  // Err(ZeroWeight(1))
  free(v);
  free(w);
}
```

</details>

<details><summary>Solution</summary>

A `?` in the loop would return while `buf` is still owned. Without a
`defer`, match the error by hand, `break`, and decide after
`free(buf)`:

```tygin
// Reads up to three ints, one per line, into a buffer, and sums them.
// A '?' inside the loop would leak 'buf', so the error is matched by hand.
enum input_error { BadLine }

fn number(t: &text(n)) -> result[int, input_error] =
  match parse_int(t) {
    IsInt(v) => Ok(v),
    NotInt => Err(BadLine),
  }

checked fn read_three() -> result[int, input_error] {
  let buf = arr_new(3, 0);
  var ok = true;
  for i in 0..3 {
    match read_line() {
      Eof => {
        break;
      }
      Line(t) => {
        let r = number(t);
        free(t);
        match r {
          Ok(v) => {
            buf[i] = v;
          }
          Err(_) => {
            ok = false;
            break;
          }
        }
      }
    }
  }
  let s = buf[0] + buf[1] + buf[2];
  free(buf);
  if ok { Ok(s) } else { Err(BadLine) }
}

fn main() {
  println(read_three());
}
```

With `defer free(buf);` right after `arr_new`, the buffer is freed at
every exit, so the loop may use `?`:

```tygin
enum input_error { BadLine }

fn number(t: &text(n)) -> result[int, input_error] =
  match parse_int(t) {
    IsInt(v) => Ok(v),
    NotInt => Err(BadLine),
  }

checked fn read_three() -> result[int, input_error] {
  let buf = arr_new(3, 0);
  defer free(buf);
  for i in 0..3 {
    match read_line() {
      Eof => {
        break;
      }
      Line(t) => {
        defer free(t);
        buf[i] = number(t)?;
      }
    }
  }
  Ok(buf[0] + buf[1] + buf[2])
}

fn main() {
  println(read_three());
}
```

</details>

## What's next

[Chapter 11](11-text-and-io.md) builds texts, formats output, and
talks to files, the environment and the network, where nearly every
operation can fail.

Reference: [Error handling](../language/errors.md),
[Gradual verification: `try_get`, `try_div`](../language/gradual.md).
