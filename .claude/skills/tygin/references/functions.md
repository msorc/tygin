# Function values, closures, method calls

## Method calls

`x.f(a)` is `f(x, a)`: `r.area()`, `a.len()`, `v = v.vec_push(x)`,
`a.free()`, with `x` passed as `f`'s first parameter says. Names are not
derived from the type (`v.push` is not `vec_push`), and not for functions of an
`as` import (`m.f(x)`). A record field of function type wins over a function,
and a name that is both is an error (`b.on_click(x)`). Functions of different
`impl T` blocks may share a name: [traits.md](traits.md#methods-that-share-a-name).

## Function values

```tygin
// 'checked': the result may overflow, so it is tested at run time.
checked fn double(x: int) -> int = 2 * x
fn half(x: nat) -> int = x / 2
checked fn grow(x: int) -> (r: int) ensures r > x = x + 1

type button {
  label: str,
  on_click: fn(int) -> int,
}

impl button {
  fn new_button(label: str, f: fn(int) -> int) -> button =
    button { label: label, on_click: f }
}

fn map_arr[T: Copy](a: &arr(T, n), f: fn(T) -> T) {
  for i in 0..n invariant true {
    a[i] = f(a[i]);
  }
}

fn climb(step: fn(x: int) -> (r: int) ensures r > x, v: int) -> (r: int)
  ensures r > v + 1
= step(step(v))

fn main() {
  let a = arr_new(3, 4);
  map_arr(a, double);
  println(a[0]);  // 8
  free(a);
  let h: fn(nat) -> int = half;  // half needs x >= 0: fits fn(nat), not fn(int)
  println(h(9));
  println(climb(grow, 0));
  let b = new_button("ok", double);
  println(b.on_click(5));  // call through a field
  free(b);
}
```

- A function value is a top-level function or a closure, copied freely
  (a plain `fn`; linear `own fn`/`once fn` below), and may be stored in
  fields, payloads, `let`/`var`, arrays (`arr_new(3, double)`, `a[i] =
  triple`), channel messages, returned, or passed to a spawned task. Not
  a type argument.
- A function fits a type only if its `requires` follows from the type's
  (`nat` params count) and its `ensures` gives the type's. Without
  `ensures` in the type, a call's result is unknown.
- Values of two different function types never convert; annotate
  (`let f: fn(nat) -> int = if c { half } else { double };`).
- A call through a value may write every borrowed argument; lemmas,
  `assert` and contracts cannot use function values.

## Closures

```tygin
import "std/vec"

fn climb(step: fn(x: int) -> (r: int) ensures r > x, v: int) -> (r: int)
  ensures r > v
= step(v)

// 'checked' covers the closures inside: x + k may overflow.
checked fn adder(k: int) -> fn(int) -> int = |x| x + k

checked fn main() {
  let k = 10;
  let add = |x: int| x + k;      // fn(int) -> int; k copied in
  println(add(1));               // 11
  println(climb(|x| x + k, 0));  // proves x + k > x from k == 10
  let ratio = |d: int| -> int requires d != 0 { 100 / d };
  println(ratio(4));  // callers prove d != 0
  var v = vec_new(0);
  v = vec_push(v, 3);
  v = vec_push(v, 1);
  vec_map(v, |x| x * k);
  vec_sort_by(v, |a, b| a < b);
  println(vec_get(v, 0));  // 10
  free(v);
  let add5 = adder(5);
  println(add5(1));  // 6
}
```

- `|x: int| e`, `|x| e` (parameter types from the expected function
  type), `|x: int| -> R requires .. ensures .. { .. }` (a block body),
  `|| e`. The body runs to the end of the expression: parenthesize a
  closure inside a larger one.
- With an expected function type, the closure has that type and its body
  must prove the type's `ensures` under its `requires`. Without one,
  every parameter needs a type; the result type is inferred if not
  written. A closure's own clauses mention only its parameters.
- Captures: locals the body uses are copied when the closure is built
  (later assignments do not change the copy) and keep their facts in the
  body; callers see only the type. A plain `fn` closure holds at most
  four, each an int, nat, bool, float, str or payload-free enum; a
  captured local cannot be assigned in the body.
- Capturing more (arrays, texts, records, lists, function values,
  enums with payloads, a fifth value) makes the closure linear, below.
  Channel endpoints and borrowed values (`&` params) are never captured.
- `?` in a closure needs its result type written (`-> result[int, E]`);
  `break`/`continue` cannot leave it; a recursive call in it must shrink
  the enclosing function's `decreases` measure.

## Linear closures: own fn and once fn

```tygin
// 'checked': nothing is known of f's results, so the sum is tested.
checked fn total(f: &own fn(int) -> int, n: nat) -> int {
  var s = 0;
  for i in 0..n {
    s = s + f(i);
  }
  s
}

fn finish(job: once fn() -> int) -> int = job()

checked fn main() {
  let a = arr_new(3, 5);
  let get = |i: int| -> int {  // own fn(int) -> int: a moves in here
    if 0 <= i && i < len(a) {
      a[i]
    } else {
      0
    }
  };
  println(total(get, 3));  // 15: borrowed, called 3 times
  println(get(0));         // 5
  free(get);               // frees a too
  let b = arr_new(2, 4);
  println(finish(|| {  // once fn: the body owns b
    let n = len(b);
    free(b);
    n
  }));
  var hs = arr_empty[T = own fn(int) -> int](2);
  hs = arr_push(hs, |x| x + 1);  // the element type types the closure
  println(total(hs[0], 2));      // 3: hs[0] borrowed in place
  free(hs);
}
```

- `own fn(..) -> R`: linear, keeps its captures for every call; calls
  (`f(x)`, through `&own fn(..)`) borrow it; its body only *reads*
  linear captures (no writes, no free); `free(f)` frees it and them.
  A closure with no expected type that cannot be a plain `fn` is one.
- `once fn(..) -> R`: linear, used up by its call (a second call is
  "already used up"; not callable through `&`); its body owns what it
  captured and must use the linear ones up. Only where that type is
  expected (parameter, `let f: once fn() -> int = || ...`, field,
  message). `free(f)` drops an uncalled one.
- `fn`, `own fn` and `once fn` are different types: write the closure
  where the type is expected. A named function fits any kind. A `fn`
  value converts to `own fn`/`once fn`, and an `own fn` to `once fn`
  (it is moved; boxed at run time); never the other way.
- State between calls: an `own fn` (given that type: `let next: own
  fn() -> int = || { count = count + 1; count };`) may assign a captured
  scalar `var`. It changes its own copy (the outer var stays); the body
  knows nothing about the copy's value but its type, callers nothing.
  It may also change the linear values it captured (moved in): write
  `a[i] = v`, `r.f = v`, or replace a captured `var` (`v = vec_push(v,
  x);`, `free(b); b = arr_new(n, 0);`); they must be alive at every
  return, and each call knows only their types. A closure that keeps
  state cannot take `own fn`/`once fn`/`dyn` parameters (reentry).
- Function types are type arguments, plain or with a contract:
  `option[fn() -> int]`, `vec_empty[T = own fn(int) -> int]()`
  (`vec_push`, call `v.data[i]` through a `&own fn` parameter, free the
  vec), `option[fn(x: int) -> (r: int) requires x < 9 ensures r > x]`
  (its own instance; `Some(f) => f(v)` proves `v < 9`, knows `r > v`);
  a plain `fn` is `Copy`.
- A `&` parameter in a function type borrows (`fn(&text) -> bool` takes
  `fn short(t: &text) -> bool`); on a copied type it is a copy:
  `fn(&int) -> bool` is `fn(int) -> bool`, so a generic `fn(&T) ->
  bool` predicate takes `fn odd(x: int) -> bool` at `T = int` (a
  top-level fn still writes `x: int`).
- `?` in a closure (result type written) works in its loops too and
  returns from the closure.
- Both kinds go in `var`s, fields (`free(r)` frees them), payloads,
  arrays (`arr_empty`/`arr_push`, `replace`, read in place) and channels
  (`channel[T = once fn() -> int](4)` moves jobs to worker tasks).
- `main` always runs on the process's main thread, a spawned task on any:
  call thread-bound C (OpenGL, SDL, window events) from `main` only and
  send it the tasks' results.
