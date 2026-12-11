# Function values

```tygin
fn double(x: int) -> int = 2 * x
fn negate(x: int) -> int = -x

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
copies of the locals it uses. A function value owns nothing, so it is
copied freely, never freed, and may be sent to a spawned task like an
int.

## Function types

A function type is written like a signature without a name:

| Type | Meaning |
|---|---|
| `fn(int, int) -> bool` | two ints in, a bool out |
| `fn(&arr(int)) -> unit` or `fn(&arr(int))` | borrows an array of any length |
| `fn(nat) -> int` | callers must pass a value `>= 0` |
| `fn(text) -> (int, bool)` | takes an owned text, returns a tuple |
| `fn(x: int) -> (r: int) requires x > 0 ensures r > x` | with a contract |

Parameters are types, optionally named (`x: int`); a borrowed parameter
is `&T`. An array or text written without a length (`arr(int)`, `text`)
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
  fn grow(x: int) -> (r: int) ensures r > x = x + 1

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

fn climb(step: fn(x: int) -> (r: int) ensures r > x, start: int) -> (r: int) ensures r > start =
  step(start)

fn adder(k: int) -> fn(int) -> int = |x| x + k

fn main() {
  let k = 10;
  let add = |x: int| x + k;    // add: fn(x: int) -> int
  println(add(5));             // 15
  println(apply(|x| x * k, 3));  // 30: x's type comes from fn(int) -> int
  println(climb(|x| x + k, 1));  // 11: proves x + k > x, since k == 10
  let add5 = adder(5);
  println(add5(1));            // 6
  let ratio = |d: int| -> int requires d != 0 { 100 / d };
  println(ratio(4));           // 25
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
int| x + k` is `fn(x: int) -> int`). A closure's own `requires` and
`ensures` make up its type, so they mention only its parameters and
result; callers of the closure prove its `requires` like for any value.

**Captures.** A local of the function around the closure that the body
uses is *captured*: the closure keeps a copy of its value at the point
where the closure is written. What is known about the value there is
known in the body (a captured `k` with `0 <= k < n` keeps those facts),
but a caller of the closure knows only the closure's type. A captured
local cannot be assigned in the body ("'total' cannot be assigned in the
closure: the closure has its own copy of it"), and assigning the local
later does not change the closure's copy. Only copyable values that fit
in one machine word are captured: ints, `nat`s, bools, floats, `str`s
and enums without payloads, at most four per closure. Rejected, each with
its own message:

- linear values (arrays, texts, records, lists, channels, files):
  compute what the closure needs first (`let n = len(a);`), or make the
  value a parameter of the closure (`|a: &arr(int)| ...` borrows it at
  each call);
- function values, including other closures (call a named function, or
  pass the value as a parameter);
- enums with payloads (match first and capture the parts);
- a fifth capture (combine values before the closure).

A closure inside a closure captures through it. Top-level functions are
not captures: a closure may call any function.

**Everything else** is as in a function body: `?` returns from the
closure, so it needs the closure's result type written as `result[T,
E]` or `option[T]` (`|x: int| -> result[int, E] { let y = f(x)?; Ok(y)
}`); in a `checked fn` the closure's unproved index, divisor and match
proofs become runtime checks; `break` and `continue` cannot leave the
closure. Closures cannot appear in lemmas, asserts, contracts or spec
fns. A recursive call inside a closure is a call of the enclosing
function: it must shrink the function's `decreases` measure.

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
function type. A generic function itself becomes a value only as an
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

fn inc(x: int) -> int = x + 1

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
of function type, and is otherwise the [method call](basics.md#method-calls)
`f(x, ...)` (a name that is both is an error). A function value in a field or
payload does not make the record or enum linear and holds nothing for
`free`. In an `if` or `match` whose branches give different named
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
closure is never allocated and never freed: copying the value copies the
captures, which is why only small copyable values are captured.
Borrowed arrays are passed as for direct calls.

## Not yet

- Capturing linear values (a closure that owns an array would itself be
  linear: called once, or borrowed), function values, enums with
  payloads, or more than four values.
- A closure's own `requires`/`ensures` cannot mention the locals it
  captures (they are part of its type).
- Arrays of function values, function values as channel messages or
  type arguments, and conversions between two different function types
  of values (only named functions convert; a closure converts to the
  type expected where it is written).
- Calling an expression that is not a name or a field (`(|x| x)(1)`,
  `f(1)(2)`): bind it with `let` first.
