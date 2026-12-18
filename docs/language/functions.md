# Function values

Examples: [closures.tgn](../../examples/closures.tgn),
[closure_kinds.tgn](../../examples/closure_kinds.tgn) (`fn`, `own fn`
and `once fn`, captured tuples),
[linear_closures.tgn](../../examples/linear_closures.tgn) and
[closure_state.tgn](../../examples/closure_state.tgn) (state between
calls).

```tygin
// 'checked': the result may overflow, so it is tested at run time.
checked fn double(x: int) -> int = 2 * x
checked fn negate(x: int) -> int = -x

fn apply_all(a: &arr(int, n), f: fn(int) -> int) {
  for i in 0..n invariant true {
    a[i] = f(a[i]);
  }
}

fn main() {
  let a = arr_new(3, 5);
  apply_all(a, double);
  let g = negate;  // g: fn(int) -> int
  apply_all(a, g);
  println(a[0]);  // -10
  free(a);
}
```

A top-level function used without parentheses is a *function value*:
it can be passed, returned, bound with `let` or `var`, stored in record
fields and enum payloads, and called through a local name, `g(x)`, or a
field, `b.on_click(x)`. A *closure* (`|x: int| x + k`, see
[Closures](#closures)) is a function value written in place that keeps
the locals it uses. A value of a plain `fn` type owns nothing, so it is
copied freely, never freed, and may be sent to a spawned task like an
int. A closure that captures more (an array, a record, another function
value, more than four values) is *linear*, of type `own fn(...)` or
`once fn(...)` ([Linear closures](#linear-closures-own-fn-and-once-fn)).

## Function types

A function type is written like a signature without a name:

| Type | Meaning |
|---|---|
| `fn(int, int) -> bool` | two ints in, a bool out |
| `fn(&arr(int)) -> unit` or `fn(&arr(int))` | borrows an array of any length |
| `fn(nat) -> int` | callers must pass a value `>= 0` |
| `fn(text) -> (int, bool)` | takes an owned text, returns a tuple |
| `fn(x: int) -> (r: int) requires x > 0 ensures r > x` | with a contract |
| `own fn(int) -> int` | linear: owns what it captured, called through a borrow |
| `once fn() -> int` | linear: its call uses it up (and what it captured) |

Parameters are types, optionally named (`x: int`); a borrowed parameter
is `&T`. On a copied type (int, bool, float, a simple enum, a `Copy`
type parameter) `&` is a copy: `fn(&int) -> bool` is `fn(int) -> bool`,
so a generic `fn(&T) -> bool` takes `fn short(t: &text) -> bool` at
`T = text` and `fn odd(x: int) -> bool` at `T = int` (a top-level
function still writes `x: int`, not `x: &int`). An array or text written without a length (`arr(int)`, `text`)
has a length of its own, and a record or enum without indices has
indices of its own, exactly as in a signature. A function type is
*closed*: the names in it are its own parameters and results, never the
variables around it.

Where no function type is expected, a function's value has its *plain*
type: its parameter and result types with the indices and the contract
removed, so `fn get(a: &arr(int, n), i: int) -> int` has the plain type
`fn(&arr(int), int) -> int`. Where a type is expected (a parameter, an
annotation, a field, a result), the function gets that type.

Two function types are the same only if they are written the same way
(up to the names of their own parameters). A *named* function converts
to any type it fits, but a value of one function type does not convert
to another: annotate it, or pass the function itself.

## What a function must fit

Calling a function value checks the call against the value's type, so
the type is all the caller relies on. To be stored under a type, a
function must fit it; the checker proves this where the function is
named:

- **Its precondition must follow from the type's.** A function with
  `requires` (or a `nat` parameter, which is a precondition `x >= 0`)
  only fits a type that requires at least as much:

  ```tygin
fn half(x: nat) -> int = x / 2

fn main() {
  let f: fn(nat) -> int = half;  // fine
  println(f(8));
}
```

  `let f: fn(int) -> int = half;` is rejected with "'half' cannot be used
  as a value of type fn(int) -> int: its precondition may not hold", and
  the counterexample `x = -1`. Likewise `get` above, whose `requires 0 <=
  i && i < n` no plain type promises, fits `fn(a: &arr(int, n), i: int)
  -> int requires 0 <= i && i < n` but not its plain type.

- **Its result must have the type's result type and its `ensures`.** The
  type's `ensures` is what a caller learns:

  ```tygin
checked fn grow(x: int) -> (r: int) ensures r > x = x + 1

fn climb(step: fn(x: int) -> (r: int) ensures r > x, start: int, times: nat) -> (r: int)
  ensures r >= start
{
  var v = start;
  for i in 0..times invariant v >= start {
    v = step(v);
  }
  v
}

fn main() {
  println(climb(grow, 0, 3));
}
```

  `climb(fn_without_ensures, ...)` is rejected: "the type's 'ensures' may
  not hold". A value of a type without `ensures` promises nothing about
  its result (only that it has the result type, with that type's
  invariant): after `let y = f(3);` nothing is known about `y`.

## Closures

```tygin
fn apply(f: fn(int) -> int, x: int) -> int = f(x)

fn climb(step: fn(x: int) -> (r: int) ensures r > x, start: int) -> (r: int)
  ensures r > start
= step(start)

// 'checked': x + k may overflow, so it is tested at run time.
checked fn adder(k: int) -> fn(int) -> int = |x| x + k

checked fn main() {
  let k = 10;
  let add = |x: int| x + k;      // add: fn(int) -> int
  println(add(5));               // 15
  println(apply(|x| x * k, 3));  // 30: x's type comes from fn(int) -> int
  println(climb(|x| x + k, 1));  // 11: proves x + k > x, since k == 10
  let add5 = adder(5);
  println(add5(1));  // 6
  let ratio = |d: int| -> int requires d != 0 { 100 / d };
  println(ratio(4));  // 25
  let answer = || 42;
  println(answer());
}
```

A closure is `|params| body`. A parameter is `name` or `name: type`;
`||` takes none. The body extends as far as an expression can, so a
closure inside a larger expression goes in parentheses. With a result
type, a `requires` or an `ensures`, the body is a block: `|x: int| ->
int requires x > 0 { ... }`.

**Its type.** Where a function type is expected (an argument, a `let`
annotation, a field, a result, a `var` assignment), the closure has that
type: parameter types may be left out, and the body is checked against
the type's contract, as a function of that type: the type's `requires`
is assumed and its `ensures` and result index are proved from the body
("the closure's result may not satisfy the 'ensures' of its type", with
a counterexample, otherwise). Elsewhere the closure's type is the one
its annotations spell: every parameter needs a type, and a result type
that is not written is inferred from the body without indices (`|x:
int| x + k` is `fn(int) -> int`; the parameter names are kept only when
the closure's contract or its other types mention them), and its kind is
`fn` if its captures fit in a copyable value, else `own fn`. A closure's own `requires` and
`ensures` make up its type, so they mention only its parameters and
result; callers of the closure prove its `requires` like for any value.

**Captures.** A local of the function around the closure that the body
uses is *captured*: the closure keeps a copy of its value at the point
where the closure is written. What is known about the value there is
known in the body (a captured `k` with `0 <= k < n` keeps those facts),
but a caller of the closure knows only the closure's type. A captured
local cannot be assigned in the body ("'total' cannot be assigned in the
closure: the closure has its own copy of it"), unless the closure is an
`own fn` that keeps state (see [State between calls](#state-between-calls)),
and assigning the local later does not change the closure's copy. What
may be captured depends on the closure's kind:

- a copyable `fn` keeps at most four values that fit in one machine
  word each: ints, `nat`s, bools, floats, `str`s and enums without
  payloads. A tuple of such values (nested too) counts one per part:
  `let t = (1, 2); let f = || t.0 + 1;` is a `fn`, and a tuple of three
  leaves room for one more value. Anything else is rejected where a
  `fn` type is expected ("the closure cannot capture 'a': it is
  arr(int, _), which is linear, and the expected type fn(int) -> int is
  a copyable 'fn'"; a fifth value: "this closure captures 5 values ...,
  but a copyable 'fn' holds at most 4 words"). Compute what the closure needs first (`let n =
  len(a);`), or make the value a parameter of the closure.
- an `own fn` or `once fn` keeps any number of values of any type but
  channel endpoints, on the heap: linear ones (arrays, texts, records,
  lists, trait objects, files, linear function values, tuples with a
  linear part) *move* into the closure when it is built, so the local is
  used up there ("'a' was already used up"); copyable ones (other function values, enums with
  payloads too) are copied. An `own fn` body reads the copyable parts
  of a captured tuple (`p.1`); a `once fn` body takes it apart (`let
  (a, k) = p;`). A borrowed value (a `&` parameter or a part
  of one) cannot be captured: the closure could outlive the borrow.

A closure inside a closure captures through it. Top-level functions are
not captures: a closure may call any function.

**Everything else** is as in a function body: `?` returns from the
closure, so it needs the closure's result type written as `result[T,
E]` or `option[T]` (`|x: int| -> result[int, E] { let y = f(x)?; Ok(y)
}`), and works in the closure's loops and statement branches too (a
`once fn` must not own anything still alive there: "'t' would leak if
this '?' returns early"); in a `checked fn` the closure's unproved proofs become runtime checks
as in the fn itself (indices, divisors, `match`, overflow, conversions,
callee `requires`; [Gradual](gradual.md)); `break` and `continue` cannot leave the
closure. Closures cannot appear in lemmas, asserts, contracts or spec
fns. A recursive call inside a closure is a call of the enclosing
function: it must shrink the function's `decreases` measure.

## Linear closures: own fn and once fn

```tygin
// 'checked': the sum may overflow, so it is tested at run time.
checked fn sum_over(f: &own fn(int) -> int, n: nat) -> int {
  var s = 0;
  for i in 0..n {
    s = s + f(i);
  }
  s
}

fn finish(job: once fn() -> int) -> int = job()

fn main() {
  let prices = arr_new(4, 10);
  let price = |i: int| -> int {  // own fn(int) -> int: prices moves in
    if 0 <= i && i < len(prices) {
      prices[i]
    } else {
      0
    }
  };
  println(sum_over(price, 4));  // 40: borrowed, called four times
  println(price(1));            // 10: still ours
  free(price);                  // frees prices too
  let parts = arr_new(3, 7);
  println(finish(|| {  // once fn() -> int, from finish's type
    let n = len(parts);
    free(parts);  // the body owns what it captured
    n * 7
  }));
}
```

A closure that captures a linear value, a function value, an enum with
payloads or more than four values cannot be a plain `fn`: copying it
would copy (or share) what it holds. It is linear, of one of two kinds:

- **`own fn(...)`** keeps its captures for every call. Calling it, `f(x)`
  or through a `&own fn(...)` parameter, only borrows it, so it may be
  called any number of times; its body reads linear captures like the
  parts of a borrowed value, unless it changes them: then they are its
  state (see [State between calls](#state-between-calls)), and freeing
  one without giving it a new value is an error. `free(f)` frees it with
  everything it holds; forgetting is "function value 'f' (own fn(int) ->
  int) is never used up". A closure with no expected type that needs a
  heap environment is an `own fn`.
- **`once fn(...)`** is used up by its call: `f()` moves `f`, so a
  second call is "'f' was already used up", a call in a loop of an `f`
  from outside it is rejected, and a `&once fn` cannot be called. In
  return its body owns what it captured and must use up its linear
  captures like owned parameters (free, return or pass them on; "the
  'once fn' closure owns the array 'a' it captured, but does not use it
  up" otherwise). A closure is a `once fn` only where that type is
  expected (an argument, an annotation `let f: once fn() -> int = || ...`,
  a field, a message). `free(f)` frees an uncalled one.

Both kinds are linear like arrays: they move when passed by value,
borrow with `&`, live in `var`s, record fields (`free(r)` frees them,
and a record field of `once fn` type is called by taking the record
apart in its impl), enum payloads (which makes the enum linear), arrays
and channel messages, and may be passed to a spawned task. A named
function fits either kind (it holds nothing). A `fn`, `own fn` and
`once fn` of the same signature are three different types: a closure
gets the kind expected where it is written, but a value bound with
`let` keeps its kind ("argument 'f' of 'apply' should be fn(int) -> int,
found own fn(int) -> int").

Why two kinds: a value called many times can only lend what it holds to
each call, and a value that hands its captures to the body (so it may
free or move them) can be called once. The facts about a captured value
where the closure is written stay true in the body in both cases,
since nobody else can change it: an `own fn` only reads it (or, for
state it changes, starts each call knowing only its type), and a
`once fn` runs once.

## State between calls

```tygin
fn drive(f: &own fn(int) -> int, n: nat) -> int {
  var last = 0;
  for i in 0..n {
    last = f(i);
  }
  last
}

fn main() {
  var count = 0;
  let next: own fn() -> int = || {
    if count < 1000 {
      count = count + 1;
    }
    count
  };
  println(next());  // 1
  println(next());  // 2
  println(count);   // 0: the closure counted its own copy
  free(next);
  var sum: nat = 0;
  let acc: own fn(int) -> int = |x: int| {
    if 0 <= x && x <= 1000 && sum <= 1000000 {
      sum = sum + x;
    }
    sum
  };
  println(drive(acc, 5));  // 10
  println(drive(acc, 3));  // 13: the state carries over
  free(acc);
}
```

An `own fn` closure may assign a captured `var` of a scalar type (int,
`nat`, fixed-width ints, bool, float, `str`, an enum without payloads).
The closure keeps its own copy, which starts as the var's value where
the closure is written and changes from call to call; the outer var
does not change. Since any number of calls may have run before, the
body knows nothing about the copy but its type (`nat`, `u8`, ... ranges
are kept and proved on every assignment): "assertion may not hold" for
an `assert count == 0` in the body, and callers know nothing about the
state either (a closure's contract cannot mention it).

The state needs one owner, so the closure must be given an `own fn`
type (an annotation, a parameter, a field): a closure with no expected
type that assigns a capture is "'total' cannot be assigned in the
closure: the closure has its own copy of it" with a note, since the
copy, not the outer var, would change; a copyable `fn` type is
"... a copyable 'fn', whose copies would each change their own
state". A `once fn` may assign its copies too (they are just its
locals).

An `own fn` may also change the linear values it captured: write an
array's elements (`hist[k] = hist[k] + 1`) or a record's fields
(`t.sum = s + x`), pass them to a function that writes them, or replace
them (`seen = vec_push(seen, x)`, `free(buf); buf = arr_new(n, 0);`
for a captured `var`). These moved into the closure when it was built,
so they are its own (not a copy, and no annotation is needed: `|x: int|
-> int { seen = vec_push(seen, x); vec_len(seen) }` is an `own fn`).
The body owns them while a call runs, starts knowing only their types
(a captured array keeps its length unless the body assigns it, its
contents are unknown; a record keeps its invariant), and must leave
them alive at every return: "the closure keeps 'buf' between calls,
but this call leaves it used up" otherwise, also at an early return of
a `?`.

```tygin
import "std/vec"

fn feed(f: &own fn(int) -> int, n: nat) -> int {
  var last = 0;
  for i in 0..n {
    last = f(i);
  }
  last
}

fn main() {
  var seen = vec_empty[T = int]();
  let log = |x: int| -> int {
    seen = vec_push(seen, x);  // the vec is the closure's state
    vec_len(seen)
  };
  println(log(7));        // 1
  println(feed(log, 3));  // 4
  free(log);              // frees the vec too
  let hist = arr_new(4, 0);
  let count = |k: int| -> int {
    if 0 <= k && k < len(hist) {
      if hist[k] < 1000 {
        hist[k] = hist[k] + 1;  // written in place
      }
      hist[k]
    } else {
      0
    }
  };
  println(count(2));  // 1
  println(count(2));  // 2
  free(count);
}
```

A closure that keeps state (a scalar copy or a linear value it
changes) must not be reachable from its own arguments: its parameters
cannot hold an `own fn`/`once fn` value or a trait object, at any depth
("this closure keeps state between calls, so its parameter 'c' cannot
hold a linear function value or a trait object"). Such a parameter
could hold the closure itself (a record with the closure in a field,
passed to it through a borrow: `c.f(c)`), and a call through it in the
middle of a call would change, or free and replace, the state the outer
call is still using. Nothing else can lead back to the closure: what it
captured was built before it, and Tygin has no globals. Plain `fn`
parameters, which hold no environment, are fine.

## Converting between kinds

```tygin
fn total(f: own fn(int) -> int) -> int {
  let s = f(2);
  free(f);
  s
}

fn finish(job: once fn() -> int) -> int = job()

fn main() {
  let k = 7;
  let add: fn(int) -> int = |x: int| if x < 1000 { x + k } else { 0 };
  println(total(add));  // 9: the fn is boxed as an own fn
  println(total(add));  // add is copyable: still ours
  let z: fn() -> int = || k;
  println(finish(z));  // a fn where a once fn is expected
  let a = arr_new(3, 5);
  let g: own fn() -> int = || a[0] + len(a);
  println(finish(g));  // an own fn used up as a once fn
}
```

A value fits where a function type of the same signature but another
kind is expected when that only takes uses away: a `fn` where an `own
fn` or a `once fn` is expected, and an `own fn` where a `once fn` is
(the `own fn` is moved). The other directions are errors ("argument
'f' of 'apply' should be fn(int) -> int, found own fn(int) -> int"): a
linear value cannot be copied, and a `once fn` cannot be called twice.
Converting allocates a small box holding the value (freed by the call
of a `once fn`, or with the `own fn`), so it costs one allocation; a
closure or named function written where the type is expected needs no
conversion. A `&own fn` parameter takes only an `own fn` (a borrow
cannot box). Contracts must match exactly, as between any two function
types.

## Arrays and channels of function values

```tygin
// 'checked': the arithmetic may overflow, so it is tested at run time.
checked fn double(x: int) -> int = 2 * x

checked fn triple(x: int) -> int = 3 * x

checked fn sum_over(f: &own fn(int) -> int, n: nat) -> int {
  var s = 0;
  for i in 0..n {
    s = s + f(i);
  }
  s
}

checked fn main() {
  let ops = arr_new(2, double);  // arr(fn(int) -> int, 2)
  ops[1] = triple;
  for f in ops {
    println(f(10));  // 20, 30
  }
  free(ops);
  let base = arr_new(1, 100);
  var hs = arr_empty[T = own fn(int) -> int](2);
  hs = arr_push(hs, |x| x + base[0]);  // the element type types the closure
  hs = arr_push(hs, |x| x * 2);
  println(sum_over(hs[0], 2));  // 201: hs[0] is borrowed in place
  free(hs);                     // frees both closures and base
}
```

An array element type may be a function type, written as usual.
Copyable `fn` elements behave like ints: `arr_new(n, f)`, `a[i] = g`,
`let f = a[i];`, `for f in a`. Linear (`own fn`, `once fn`) elements
follow the rules of [arrays of records](arrays.md): `arr_empty[T = own
fn(int) -> int](cap)` and `arr_push`, `a[i]` is a place that borrows
(pass it to a `&own fn` parameter), `replace(a, i, g)` swaps one out
(then call a `once fn` you took out), `arr_pop` takes the last, and
`free(a)` frees every one. A channel carries function values too:
`channel[T = fn(int) -> int](cap)` copies them, `channel[T = once fn()
-> int](cap)` moves them (a job queue for workers), and a channel that
closes with linear messages still in it frees them. A closure passed to
`arr_push` or `send` gets the element or message type.

## Calls through a value

`f(x)` where `f` is a local function value (a parameter, `let`, `var`,
match binding...) is checked like a call to a function with the type's
signature: argument types and indices, the type's `requires`, moves and
borrows. A local function value shadows top-level functions and
built-ins of the same name. `r.f(x)` calls the function value in the
field `f` of the record `r` the same way (the record is borrowed).

- **Writes.** Any function may stand behind a value, so a call through
  a value is assumed to write every array and record it borrows: after
  `f(a)` with `f: fn(&arr(int))`, the contents of `a` are unknown, and
  an argument that may not be written (a part of a borrowed `match`
  binding) cannot be passed. Write the contents' fate into the type's
  `ensures` (`ensures a == old(a)`) to keep them known.
- **Erased code.** Lemmas, axioms, `assert` and lemma arguments cannot
  name, hold or call function values: they are erased, and a function
  value is a run-time thing. A lemma cannot take a function parameter.
- **`spawn`** takes a named function; to run a function value in a task,
  spawn a named function that receives the value and calls it.
- **Termination.** A recursive group with `decreases` proves that its
  own calls shrink the measure; a call through a value is like a call
  out of the group, which is not compared. So `decreases` on a function
  that calls a value proves termination *provided the values it calls
  terminate*. Lemmas never call values, so proofs do not depend on it.

## Gradual verification, `?` and collections

- A `checked fn` or `trusted fn` can be a value. What fitting a type
  needs is the same as for direct calls: its `requires` must follow
  from the type's (a trusted fn's `requires` is proved at calls like any
  other), and its `ensures`, which a trusted fn does not prove, is what
  it contributes to the type's `ensures`, just as callers rely on it
  directly. Calls through values inside checked and trusted fns prove
  the type's `requires` like any call (no run-time test stands in).
- `f(x)?` works when the value's result type is a `result` or `option`.
- `std/vec.tgn` has `vec_map(v, f)` and `vec_sort_by(v, before)`
  ([Collections](collections.md)).

## Generics

A type parameter may appear inside a function type. The instance is per
type argument, not per function passed: the function value is a pointer.

```tygin
fn sort_by[T: Copy](a: &arr(T, n), before: fn(T, T) -> bool) {
  for i in 1..n invariant true {
    var j = i;
    while j > 0 && before(a[j], a[j - 1])
      invariant 0 <= j && j <= i
      decreases j
    {
      let t = a[j];
      a[j] = a[j - 1];
      a[j - 1] = t;
      j = j - 1;
    }
  }
}

fn desc(a: int, b: int) -> bool = a > b

fn main() {
  let a = arr_new(4, 1);
  a[2] = 9;
  sort_by(a, desc);  // T = int from 'a'; desc checked against fn(int, int) -> bool
  println(a[0]);
  free(a);
}
```

Arguments of function type are inferred last, so the other arguments fix
`T` first and a named function is checked against the instance's
function type.

A function type is also a type argument: `option[fn() -> int]`,
`vec[own fn(int) -> int]`, `keep[T = fn(int) -> int](f)`, and a `T`
inferred from a function value. It may carry indices and a contract:
`option[fn(x: int) -> (r: int) requires x < 1000 ensures r > x]`,
`vec_empty[T = fn(n: int) -> (m: int) ensures m >= n]()`. The contract
is part of the type, so that instance is not `option[fn(int) -> int]`
(passing one for the other is "argument 'o' of 'run' should be
option[fn(p1: int) -> int requires p1 > 0], found option[fn(int) ->
int]": instances are named by the canonical spelling, with parameters
and results numbered), and a value taken out of it (a `Some(f)` payload,
`vec_get(v, i)`) is called with that contract: its `requires` is proved
at the call and its `ensures` known after it. A plain `fn` is `Copy` (so `vec_new(f)`,
`vec_get` and `[T: Copy]` generics take it) and has no `Eq`, `Ord` or
`Show`; an `own fn` or `once fn` makes the instance linear, like a
record (`vec_empty[T = own fn(int) -> int]()`, `vec_push`, free the
vec). `try_get` works on arrays of plain `fn` values.

```tygin
import "std/vec"

fn pick(b: bool) -> option[fn(int) -> int] =
  if b { Some(|x: int| x / 2) } else { None }

fn apply_or(o: option[fn(int) -> int], x: int) -> int = match o {
  Some(f) => f(x),
  None => x,
}

fn call1(f: &own fn(int) -> int, x: int) -> int = f(x)

fn main() {
  println(apply_or(pick(true), 8));  // 4
  let base = arr_new(1, 100);
  var hs = vec_empty[T = own fn(int) -> int]();
  hs = vec_push(hs, |x: int| if x < 1000 { x + base[0] } else { 0 });
  println(call1(hs.data[0], 1));  // 101
  free(hs);                       // frees the closure and base
}
```

A generic function itself becomes a value only as an
instance: `let m = max[T = int];` (plain `max` is "'max' is generic: name
the instance to use it as a value").

## Records, enums and vars

```tygin
type button {
  label: str,
  on_click: fn(int) -> int,
}

impl button {
  fn new_button(label: str, f: fn(int) -> int) -> button =
    button { label: label, on_click: f }
}

enum action { Skip, Run(f: fn(int) -> int) }

// 'checked': x + 1 may overflow, so it is tested at run time.
checked fn inc(x: int) -> int = x + 1

fn main() {
  let b = new_button("ok", inc);
  println(b.on_click(1));  // call through the field
  let f = b.on_click;      // or read the field, then call it
  println(f(41));
  free(b);
  let a = Run(inc);
  match a {
    Skip => {}
    Run(g) => println(g(1)),
  }
  var h = inc;
  h = f;
  println(h(0));
}
```

A field read `b.on_click` gives the value, and `b.on_click(x)` calls
it: `x.f(...)` calls the field when some record declares a field `f`
of function type (of any kind: `own fn` and `once fn` fields too; a
`once fn` field cannot be called in place), and is otherwise the [method call](basics.md#method-calls)
`f(x, ...)` (a name that is both is an error). A plain `fn` value in a field or
payload does not make the record or enum linear and holds nothing for
`free`; an `own fn` or `once fn` does. In an `if` or `match` whose branches give different named
functions, the branches must agree on one type: annotate the value
(`let f: fn(nat) -> int = if c { half } else { inc };`) and each
function is checked against it.

## In C

A function value is a `tl_fn`, a struct of a code pointer and an inline
environment of four 64-bit words: `{ void (*code)(void); uint64_t
env[4]; }`. The code takes a pointer to the value itself and then the
arguments; a call casts it to that C type, `((int64_t (*)(const tl_fn *,
int64_t))f.code)(&f, x)`. A named function used as a value gets a small
thunk that ignores the environment and calls it. A closure becomes a C
function of its own that copies its captured values out of `env`;
building a closure copies the captured locals' current values in. So a
copyable closure is never allocated and never freed: copying the value
copies the captures, which is why only small copyable values fit.
Borrowed arrays are passed as for direct calls.

A linear closure keeps its captures in a heap struct instead, whose
first member is a function that frees it with the linear values in it;
`env[0]` points to it (0 when nothing is captured, as for a named
function given an `own fn` type). `free(f)` and the drops of records,
arrays and channel messages holding the value call `tl_fn_drop(f)`,
which calls that function. The body of an `own fn` copies the captures
out of the struct and only reads them, except the state it changes
(scalar copies and the linear values it writes), which it reads and
writes in place in the struct; the body of a `once fn` takes
them and frees the struct at once, since its call used the value up.
Nothing is reference-counted: each environment has exactly one owner.

## Not yet

- Nothing about a closure's state is known at a call (its contract
  cannot mention it), and a closure that keeps state cannot take
  linear function values or trait objects as parameters.
- A closure's own `requires`/`ensures` cannot mention the locals it
  captures (they are part of its type).
- Conversions between function types that differ in more than the kind
  (only named functions convert; a closure converts to the type
  expected where it is written).
- Calling an expression that is not a name or a field (`(|x| x)(1)`,
  `f(1)(2)`): bind it with `let` first.
