# 13. Functions and closures

**Goal:** pass functions as values, give function types contracts that
callers can rely on, write closures that capture local values and the
facts about them, and store functions in records and enums.

## Functions as values

A top-level function named without parentheses is a value. It can be
passed, bound with `let` or `var`, returned, and stored in fields. Its
type is written like a signature without a name: `fn(int, int) -> bool`.

The commonest use is a comparator. `vec_sort_by(v, before)` from
`std/vec` ([chapter 12](12-collections-and-std.md)) sorts with any
`before: fn(T, T) -> bool`:

```tygin
import "std/vec"

enum Prio { Low, Normal, Urgent }

// A comparator says whether a goes before b.
fn by_value(a: int, b: int) -> bool = a < b

fn by_value_desc(a: int, b: int) -> bool = a > b

fn urgent_first(a: Prio, b: Prio) -> bool = a > b

fn show[T: Show + Copy](v: &vec[T](n, c)) {
  for i in 0..vec_len(v) {
    print(vec_get(v, i));
    print(" ");
  }
  println();
}

// Applies f to every element of an array, in place.
fn apply_all(a: &arr(int, n), f: fn(int) -> int) {
  for i in 0..n {
    a[i] = f(a[i]);
  }
}

// 'checked': 2 * x may overflow, so it is tested at run time.
checked fn double(x: int) -> int = 2 * x

fn main() {
  var v = vec_new(0);
  v = vec_push(v, 30);
  v = vec_push(v, 10);
  v = vec_push(v, 20);
  vec_sort_by(v, by_value);
  show(v);
  vec_sort_by(v, by_value_desc);
  show(v);
  free(v);

  var tickets = vec_new(Low);
  tickets = vec_push(tickets, Normal);
  tickets = vec_push(tickets, Urgent);
  tickets = vec_push(tickets, Low);
  vec_sort_by(tickets, urgent_first);
  show(tickets);
  free(tickets);

  let a = arr_new(3, 5);
  let f = double;  // f: fn(int) -> int
  apply_all(a, f);
  apply_all(a, double);
  println(a[0]);  // 20
  free(a);
}
```

```text
10 20 30 
30 20 10 
Urgent Normal Low 
20
```

- `vec_sort_by(v, by_value)` infers `T = int` from `v` first, then
  checks `by_value` against `fn(int, int) -> bool`. Arguments of function
  type are inferred last.
- `let f = double;` gives `f` the type `fn(int) -> int`, and `f(x)` calls
  it. A local function value shadows a top-level function of the same
  name.
- A plain `fn` value owns nothing: it is copied freely and never freed.
  In C it is a code pointer plus a small inline environment; nothing is
  allocated. (A closure that owns what it captures is linear: see
  [below](#closures-that-own-their-captures).)

## Contracts in function types

A plain `fn(int) -> int` promises nothing about its result: after
`let y = f(3);` the checker knows only that `y` is an int. When the
caller needs more, put the contract in the type:

```
fn(p: int) -> (r: int) requires p >= 0 ensures 0 <= r && r <= p
```

A caller of such a value proves its `requires` and assumes its
`ensures`, like for any call. And a function can be used as a value of
that type only if it *fits*: its own `requires` must follow from the
type's (it may ask less), and its result must satisfy the type's
`ensures` (it may promise more). The checker proves both where the
function is passed.

Discount rules for a shop, where no rule may raise a price or make it
negative:

```tygin
// A discount rule takes a price in cents and gives a new price that is
// never negative and never more than the old one. The contract is part
// of the function type.
fn apply_rules(price: nat, first: fn(p: int) -> (r: int) requires p >= 0 ensures 0 <= r && r <= p, second: fn(p: int) -> (r: int) requires p >= 0 ensures 0 <= r && r <= p) -> (r: int)
  ensures 0 <= r && r <= price
{
  let a = first(price);
  second(a)  // a >= 0 is known from first's 'ensures'
}

// A named function fits the type when its contract does.
fn to_dollar(p: int) -> (r: int) requires p >= 0 ensures 0 <= r && r <= p =
  p - p % 100

// Closures made by functions: each captures its argument, and what is
// known about it (0 <= pct <= 100) is known in the body.
// 'checked': p * pct may overflow, so it is tested at run time.
checked fn percent_off(pct: int) -> (rule: fn(p: int) -> (r: int) requires p >= 0 ensures 0 <= r && r <= p)
  requires 0 <= pct && pct <= 100
= |p| p - p * pct / 100

fn coupon_off(c: nat) -> (rule: fn(p: int) -> (r: int) requires p >= 0 ensures 0 <= r && r <= p) =
  |p| if p > c { p - c } else { 0 }

fn main() {
  let sale = percent_off(15);
  let coupon = coupon_off(250);
  println(apply_rules(1999, sale, coupon));
  println(apply_rules(1999, coupon, to_dollar));
  println(apply_rules(1999, |p| p, |p| p / 2));  // closures written in place
  println(sale(1000));                           // called through a local name
}
```

```text
1450
1700
999
850
```

- `apply_rules` knows nothing about the rules except their type, and
  that is enough to prove its own `ensures`.
- `to_dollar` is a named function whose `requires` and `ensures` match
  the type, so it fits.
- `percent_off` and `coupon_off` *return* closures. The result is named
  `(rule: ...)` so that the function type's own clauses are not taken
  for those of `percent_off`, whose `requires` follows on the next line.

## Closures

A closure is a function written in place: `|p| p / 2`, `|a, b| a < b`,
`|| 42`. Where a function type is expected (an argument, an annotated
`let`, a field, a result), parameter types can be left out and come from
that type, and the body is checked against the type's contract: in
`percent_off`, the checker proves `0 <= p - p * pct / 100 <= p` for every
`p >= 0`.

**Captures.** A closure may use locals of the function around it. It
keeps a *copy* of each, taken where the closure is written, and what is
known about the value there is known in the body. That is why
`percent_off` verifies: `pct` is captured together with the fact
`0 <= pct && pct <= 100` from the `requires`. The rules:

- A plain `fn` closure keeps small copyable values: ints, bools,
  floats, strs and enums without payloads, at most four. A tuple of
  them counts one per part: `(x, y)` takes two of the four.
- Capturing anything else (an array, a text, a record, a list, another
  function value, an enum with payloads, a fifth value) makes the
  closure *linear*: an `own fn` ([below](#closures-that-own-their-captures)).
- A captured local cannot be assigned in the body, and assigning the
  local later does not change the closure's copy.

Outside a place that expects a function type, every closure parameter
needs a type (`let add = |x: int| x + k;`), and the closure's type is
the plain one its annotations spell (`fn(int) -> int`), without a
contract. Such a value cannot then be passed where a type with a contract
is expected ([below](#when-it-goes-wrong)): write the closure in place
there, or annotate the `let` with the full type.

## Closures that own their captures

```tygin
// Price lookups over a table the closure owns.
// 'checked': the sum may overflow, so it is tested at run time.
checked fn total(price: &own fn(int) -> int, n: nat) -> int {
  var s = 0;
  for i in 0..n {
    s = s + price(i);
  }
  s
}

fn settle(pay: once fn() -> int) -> int = pay()

fn main() {
  let table = arr_new(3, 250);
  table[1] = 999;
  let price = |i: int| -> int {
    if 0 <= i && i < len(table) {
      table[i]
    } else {
      0
    }
  };
  println(total(price, 3));  // 1499
  println(price(1));         // 999
  free(price);               // frees table too
  let refunds = arr_new(2, 100);
  println(settle(|| {
    let n = len(refunds);
    free(refunds);
    n * 100
  }));  // 200
}
```

`price` captures the array `table`, so it cannot be a plain `fn` (a copy
of the closure would be a second owner of the array). It is an `own
fn(int) -> int`: `table` *moves* into it when the closure is built
(using `table` afterwards is "'table' was already used up"), calls only
borrow it (`total` takes `&own fn(int) -> int` and calls it three
times), its body may only read `table`, and `free(price)` frees it with
the array. Forgetting the `free` is a leak error, like for an array.

`settle` takes a `once fn() -> int`: a closure written there owns what
it captured outright, so its body may free `refunds` (and must use it
up), and the call uses the closure up: a `once fn` is called exactly
once (or freed without a call).

Linear closures go wherever linear values go: records, arrays
(`arr_empty[T = own fn(int) -> int](n)` and `arr_push`), channel
messages (a `channel[T = once fn() -> int]` is a job queue for worker
tasks) and spawned tasks.

## Functions in records and enums

Fields and payloads can hold functions. `r.f(x)` calls the function in
field `f` of `r` (it is a call through a field, not a method call):

```tygin
// A sensor with a calibration function stored in a field.
type sensor {
  name: str,
  calibrate: fn(int) -> int,
}

impl sensor {
  fn new_sensor(name: str, f: fn(int) -> int) -> sensor =
    sensor { name: name, calibrate: f }
}

// What to do with a reading: an enum payload can hold a function too.
enum action { Ignore, Alert(limit: int, describe: fn(int) -> str) }

fn severity(x: int) -> str = if x > 100 { "critical" } else { "high" }

fn check(s: &sensor, raw: int, a: action) {
  let x = s.calibrate(raw);  // a call through the field
  match a {
    Ignore => println(f"{s.name}: {x}"),
    Alert(limit, describe) => if x > limit {
      println(f"{s.name}: {x} is {describe(x)}");
    } else {
      println(f"{s.name}: {x} ok");
    },
  }
}

// 'checked': r * 2 + offset may overflow, so it is tested at run time.
checked fn main() {
  let offset = 3;
  let t = new_sensor("boiler", |r| r * 2 + offset);
  check(t, 20, Ignore);
  check(t, 40, Alert(50, severity));
  check(t, 60, Alert(50, |x| if x > 120 { "critical" } else { "high" }));
  var f = t.calibrate;  // a function value in a var
  println(f(1));
  f = |r| r;
  println(f(1));
  free(t);
}
```

```text
boiler: 43
boiler: 83 is high
boiler: 123 is critical
5
1
```

A plain `fn` in a field or payload does not make the record or enum
linear, and `free` has nothing to do for it. `sensor` is linear here
only because it is a record.

## Limits

- A closure that keeps state (assigns a captured `var` or changes an
  array or record it captured) cannot take `own fn`/`once fn` values or
  trait objects as parameters: one could be the closure itself, called
  again in the middle of a call.
- A call needs a name or a field before the parentheses: `(|x| x)(1)` and
  `f(1)(2)` are errors; bind the function with `let` first.
- A call through a value is assumed to write every array and record it
  borrows, unless the type's `ensures` says otherwise
  (`ensures a == old(a)`).
- Function values are runtime things: they cannot appear in `assert`,
  contracts or lemmas.
- A recursive group with `decreases` proves its own calls shrink the
  measure; calls through values are not compared, so termination holds
  *provided the functions passed in terminate*.
- `spawn` takes a named function ([chapter 14](14-concurrency.md)); to
  run a function value in a task, spawn a named function that receives it.

## When it goes wrong

A function without the promise the type makes, and a closure that
breaks it:

```
fn half(p: int) -> int = p / 2

println(apply_rules(1999, half, |p| p + 1));
```

```text
error: 'half' cannot be used as a value of type fn(p: int) -> (r: int) requires p >= 0 ensures 0 <= r && r <= p: the type's 'ensures' may not hold
  --> rules.tgn:27:29
   |
27 |   println(apply_rules(1999, half, |p| p + 1));
   |                             ^
  = the type promises 0 <= r && r <= p; 'half' must promise it too (in its own 'ensures' or result type)
  = cannot prove: 0 <= result && result <= p
  = counterexample: p = 0, result = 1

error: the closure's result may not satisfy the 'ensures' of its type
  --> rules.tgn:27:39
   |
27 |   println(apply_rules(1999, half, |p| p + 1));
   |                                       ^
  = the closure's type fn(p: int) -> (r: int) requires p >= 0 ensures 0 <= r && r <= p promises it for every call
  = cannot prove: 0 <= p + 1 && p + 1 <= p
  = counterexample: p = 0
```

`half` does compute a smaller price, but says nothing about it: callers
see only contracts. Add `-> (r: int) ensures 0 <= r && r <= p` (and
`requires p >= 0`, which the type gives anyway).

A closure that captures an array where a plain `fn` is expected:

```text
error: the closure cannot capture 'a': it is arr(int, _), which is linear, and the expected type fn(i: int) -> int is a copyable 'fn'
  --> rules.tgn:29:36
   |
29 |   let get: fn(i: int) -> int = |i| a[i];
   |                                    ^
  = a copyable 'fn' holds at most 4 word-sized copies (ints, bools, floats, strs, enums without payloads; a tuple of them takes a word per part)
  = expect an 'own fn' (or a 'once fn') instead, which owns what it captures; or pass 'a' as a parameter of the closure
```

A closure bound with its plain type, then passed where a contract is
expected:

```
let id = |p: int| p;
println(apply_rules(5, id, id));
```

```text
error: argument 'first' of 'apply_rules' should be fn(p: int) -> (r: int) requires p >= 0 ensures 0 <= r && r <= p, found fn(p: int) -> int
  --> rules.tgn:32:26
   |
32 |   println(apply_rules(5, id, id));
   |                          ^
  = function types match only exactly; a named function converts to any type it fits, so pass the function itself rather than a value of another type
```

Write `|p| p` directly as the argument; it then gets the expected type
and is checked against it.

## Exercises

1. Write `count_if(a: &arr(int, n), keep: fn(int) -> bool) -> (k: int)`
   with `0 <= k <= n` proved, and count the temperatures above a
   `limit` with a closure.
2. Write `apply_twice(f, x)` where `f: fn(x: int) -> (r: int) ensures r >
   x`, and prove the result is greater than `x + 1`.
3. Sort a `vec[int]` by distance from a target value with
   `vec_sort_by` and a closure.

<details><summary>Solution</summary>

```tygin
// How many elements keep accepts.
fn count_if(a: &arr(int, n), keep: fn(int) -> bool) -> (k: int)
  ensures 0 <= k && k <= n
{
  var k = 0;
  for i in 0..n invariant 0 <= k && k <= i {
    if keep(a[i]) {
      k = k + 1;
    }
  }
  k
}

fn main() {
  let temps = arr_new(5, 18);
  temps[1] = 31;
  temps[3] = 27;
  let limit = 25;
  println(count_if(temps, |t| t > limit));  // 2
  free(temps);
}
```

</details>

<details><summary>Solution</summary>

`f(x) > x`, and `f(f(x)) > f(x)`, so the result is at least `x + 2`.
The closure `|x| x + step` fits the type because `step == 5` is known
where it is written.

```tygin
// Calls f twice. Its contract makes the result at least x + 2.
fn apply_twice(f: fn(x: int) -> (r: int) ensures r > x, x: int) -> (r: int)
  ensures r > x + 1
= f(f(x))

// 'checked': the closure's x + step is tested at run time.
checked fn main() {
  let step = 5;
  let r = apply_twice(|x| x + step, 10);
  assert r >= 12;
  println(r);  // 20
}
```

</details>

<details><summary>Solution</summary>

```tygin
import "std/vec"

// 'checked': the gap may overflow, so it is tested at run time.
checked fn dist(a: int, b: int) -> int = if a > b { a - b } else { b - a }

// Sorts by distance from target; the closure captures target.
fn main() {
  var v = vec_new(0);
  v = vec_push(v, 10);
  v = vec_push(v, 47);
  v = vec_push(v, 52);
  v = vec_push(v, 30);
  let target = 45;
  vec_sort_by(v, |a, b| dist(a, target) < dist(b, target));
  for i in 0..vec_len(v) {
    print(f"{vec_get(v, i)} ");
  }
  println();  // 47 52 30 10
  free(v);
}
```

```text
47 52 30 10 
```

</details>

## What's next

[Chapter 14](14-concurrency.md) runs code in parallel tasks that share
nothing, talking over channels.

Reference: [Function values](../language/functions.md) (function types,
what a function must fit, closures, calls through fields, how they look
in C).
