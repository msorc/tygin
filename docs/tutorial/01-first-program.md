# 1. Your first program

**Goal:** build the compiler, run a program, and learn to read the
two things Tygin prints most often: a verified program and a failed
proof with its counterexample.

## What you need

Tygin is a compiler written in Go that turns `.tgn` files into C and
hands them to a C compiler. Before a program is compiled, its proofs go
to the [Z3](https://github.com/Z3Prover/z3) solver. So you need three
tools:

| Tool | Why | How to get it |
|---|---|---|
| Go 1.24.7 or newer | builds the `tygin` compiler (not needed with a release archive) | [go.dev/dl](https://go.dev/dl) or your package manager |
| `gcc` or `clang` | compiles the generated C | your package manager (`build-essential`, Xcode tools) |
| `z3` | proves what your program claims | in a release archive; else `pip install z3-solver` or your package manager, on `PATH` |

From the root of the repository:

```sh
go build -o tygin ./cmd/tygin
./tygin
```

Without arguments `tygin` prints its usage. The rest of the tutorial
writes `tygin` for `./tygin` (put it on your `PATH` if you like).

## Hello, world

Create `hello.tgn`:

```tygin
fn main() {
  println("Hello, Tygin!");
}
```

and run it:

```sh
tygin run hello.tgn
```

```text
Hello, Tygin!
```

`tygin run` did three things: it *checked* the program (types,
ownership and every proof obligation), translated it to C, and built
the C with `cc -O2` into a temporary directory and ran it. Each step has
its own command:

| Command | What it does |
|---|---|
| `tygin check FILE.tgn` | type-check and prove, nothing else |
| `tygin run FILE.tgn` | check, build and run |
| `tygin build FILE.tgn -o prog` | check and build a native binary `prog` |
| `tygin emit-c FILE.tgn` | print the generated C |
| `tygin fmt FILE.tgn` | format the file in place |

A few things to notice already:

- Every program has a `fn main()` with no parameters and no result.
- Statements end with `;`. Blocks use braces, as in Rust, Go or C.
- `println` prints a value and a newline; `print` prints without the
  newline.

## A program with a promise

Hello world has nothing to prove. Here is a function that does: a
shipping fee in cents, 5 euros for the first kilogram and 25 cents per
started 100 grams after that.

```tygin
// Shipping fee in cents for a parcel of 'grams' grams.
fn shipping_fee(grams: nat) -> (fee: int)
  ensures fee >= 500
{
  if grams <= 1000 { 500 } else { 500 + (grams - 1000) / 100 * 25 }
}

fn main() {
  println(shipping_fee(800));
  println(shipping_fee(2500));
}
```

```text
500
875
```

Read the signature from left to right:

- `grams: nat` is a parameter that can never be negative. `nat` is an
  `int` with the fact `grams >= 0` attached.
- `-> (fee: int)` gives the result a name, so the contract can talk
  about it.
- `ensures fee >= 500` is a *postcondition*: a promise about every
  result the function returns.
- The body is a block whose last expression (here the `if`) is the
  result. There is no `return` statement in Tygin.

`tygin check` tells you the promise holds:

```sh
tygin check shipping.tgn
```

```text
ok: shipping.tgn verified (1 proof obligations sent to the solver)
```

One *proof obligation* (the `ensures`) went to Z3, which showed that
both branches of the `if` give at least 500. Results are cached on
disk, so checking the same file again sends nothing to the solver and
reports `0 proof obligations`.

The proof is *erased*: look at the C with `tygin emit-c` and the
function is just an `if`, with no trace of the `ensures`:

```c
static int64_t tf_shipping_fee(int64_t v_grams_1) {
	return ({ ((v_grams_1 <= INT64_C(1000)) ? ({ INT64_C(500); }) : ({ (INT64_C(500) + (((v_grams_1 - INT64_C(1000)) / INT64_C(100)) * INT64_C(25))); })); });
}
```

That is the deal Tygin offers: you state facts, the checker proves them
once at compile time, and the program pays nothing for them at run time.

## Reading a failed proof

Now break the function. Suppose someone "simplified" it and dropped the
first-kilogram case:

```text
fn shipping_fee(grams: nat) -> (fee: int)
  ensures fee >= 500
{
  500 + (grams - 1000) / 100 * 25
}
```

`tygin check` refuses it:

```text
error: postcondition may not hold
  --> shipping.tgn:2:11
  |
2 |   ensures fee >= 500
  |           ^
  = the 'ensures' clause must hold for every value the function returns
  = cannot prove: 500 + (grams - 1000) / 100 * 25 >= 500
  = counterexample: grams = 0

1 error(s)
```

Every failed proof has the same shape:

| Line | Meaning |
|---|---|
| `error:` | what could not be shown |
| `-->` and the caret | where: file, line and column |
| `=` notes | the rule involved, often with the fix |
| `cannot prove:` | the exact goal, written as Tygin source in your names |
| `counterexample:` | values that satisfy everything the checker knows but break the goal |

The counterexample is the most useful line. `grams = 0` is a parcel for
which the fee would be `500 + (-1000) / 100 * 25 = 250`. You did not
have to write a test to find it: the solver searched all possible
values of `grams` and handed you one that breaks the promise.

## Untrusted input

Values from outside the program carry no facts. `read_int()` reads an
integer from standard input, and nothing is known about it:

```text
fn average(total: int, count: int) -> int requires count > 0 = total / count

fn main() {
  let n = read_int();
  println(average(100, n));
}
```

```text
error: precondition of 'average' may not hold
  --> average.tgn:5:11
  |
5 |   println(average(100, n));
  |           ^
  = 'average' (line 1) requires count > 0
  = cannot prove: n > 0
  = counterexample: n = 0
```

`requires count > 0` is a *precondition*: every caller must prove it.
The fix is to check the input once, and an `if` gives its branch the
fact it tested:

```tygin
fn average(total: int, count: int) -> int requires count > 0 = total / count

fn main() {
  let n = read_int();
  if n > 0 {
    println(average(100, n));  // here the checker knows n > 0
  } else {
    println("count must be positive");
  }
}
```

Without the `requires` at all, the division itself would be the
problem: Tygin proves every divisor non-zero, so `total / count` alone
gives `error: possible division by zero` with `counterexample: count = 0`.

Run it with input from a pipe:

```sh
echo 4 | tygin run average.tgn
```

```text
25
```

## Formatting

`tygin fmt` rewrites a file in the one canonical style (two-space
indents, spaces around operators, long signatures split into lines).
Given

```text
fn   discount(price:int,percent:int)->int requires 0<=percent&&percent<=100 =price-price*percent/100
fn main(){println(discount(2000,15));}
```

`tygin fmt discount.tgn` produces

```tygin
fn discount(price: int, percent: int) -> int
  requires 0 <= percent && percent <= 100
  requires 0 <= price && price <= 1000000000
= price - price * percent / 100
fn main() {
  println(discount(2000, 15));
}
```

`tygin fmt -check FILE...` changes nothing; it lists files that are not
formatted and exits with status 1, which is handy in CI. All examples
in this tutorial are formatted this way.

## When it goes wrong

Some first-day mistakes and what they look like:

- **A `return` statement.** Tygin has none; the last expression of a
  block is its value:

  ```text
  error: Tygin has no 'return': a function's result is the last expression of its body, written without ';' (choose it with if/else or match, end a loop with 'break', or pass an Err on early with '?')
    --> fee.tgn:2:3
    |
  2 |   return 500;
    |   ^
  ```

- **A trailing `;` on the result.** `{ 500; }` is a block that ends
  with a statement, so its value is `()` (unit):

  ```text
  error: the body produces unit, but 'fee' returns int
    --> fee.tgn:2:3
    |
  2 |   500;
    |   ^
    = remove the trailing ';' so this expression becomes the result
  ```

- **`z3` not found.** `tygin check` needs the solver binary on `PATH`
  (or named by `TYGIN_SMT`). `pip install z3-solver` installs one.
- **A proof that "should" hold fails.** Read the counterexample first:
  it is a concrete case you have not handled. Then decide whether the
  code is wrong (fix it) or the promise is too strong (weaken the
  `ensures`, or require more from the caller).

## Exercises

1. Change `shipping_fee` so parcels over 20 kg (20000 grams) cost a
   flat 6000 cents, and add `ensures fee <= 6000`. Does it verify?
2. Write `fn vat(net: nat) -> (gross: int) ensures gross >= net` that
   adds 20% VAT (`net + net / 5`) and print `vat(1999)`.
3. Remove the `if n > 0` check from the `average` program and read
   the error. Which line does the caret point at, and why there?

<details><summary>Solution</summary>

1. The extra branch keeps the lower bound and gives the new upper
   bound. It verifies: in the last branch `grams <= 20000`, so the fee
   is at most `500 + 19000 / 100 * 25 = 5250`.

```tygin
fn shipping_fee(grams: nat) -> (fee: int)
  ensures fee >= 500 && fee <= 6000
{
  if grams <= 1000 {
    500
  } else if grams > 20000 {
    6000
  } else {
    500 + (grams - 1000) / 100 * 25
  }
}

fn main() {
  println(shipping_fee(800));
  println(shipping_fee(2500));
  println(shipping_fee(50000));
}
```

```text
500
875
6000
```

2.

```tygin
fn vat(net: nat) -> (gross: int)
  requires net <= 1000000000
  ensures gross >= net
= net + net / 5

fn main() {
  println(vat(1999));  // 2398
}
```

3. The caret points at the call `average(100, n)`: a precondition is
   proved at each call, where the argument is known, and assumed inside
   the function.

</details>

## What's next

[Chapter 2](02-values-and-functions.md) goes through Tygin's values,
`let` and `var`, functions and contracts, and the idea that makes Tygin
different: types that carry values, like `int(n)`.

Reference: [Getting started](../getting-started.md),
[Basics](../language/basics.md), [Diagnostics](../diagnostics.md).
