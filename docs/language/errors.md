# Error handling: `result`, `option` and `?`

Tygin has no exceptions. A function that can fail says so in its
result type, and the caller has to look at it: a `match` that leaves
out the error case is rejected unless the error is *proved* impossible.
Two generic enums are built in for this:

```
enum result[T: type, E: type] { Ok(value: T), Err(error: E) }
enum option[T: type] { None, Some(value: T) }
```

They need no declaration: a program that mentions `result`, `option`
or one of their variants gets them, as it gets `line` and `maybe_int`
for `read_line` and `parse_int` ([Texts and files](text-and-files.md)).
A program that declares its own `option` (or `result`, or a variant
named `Ok`, `Err`, `Some` or `None`) keeps its own, and the built-in one
is not added. They are ordinary generic enums
([Generics](generics.md)): `T` and `E` are any plain types (numbers, bool,
str, texts, arrays, enums, records, `unit`), `None` gets its type from the
context, and `option[list]` is linear when `list` is.

A function that only succeeds or fails has no value to give. Its type is
`result[unit, E]`, and `()` is the value of `unit`:

```tygin
enum bad_port { Reserved(port: int) }

fn check_port(p: int) -> result[unit, bad_port] =
  if p >= 1024 { Ok(()) } else { Err(Reserved(p)) }

fn serve(p: int) -> result[int, bad_port] {
  check_port(p)?;  // nothing to bind
  Ok(p)
}
```

`r == Ok`, `r != Ok` and `o == Some` test which variant a value is, in code as
in contracts, without moving it; a `match` after that needs the remaining arms
only ([Testing the variant](enums.md#testing-the-variant)).

## The `?` operator

A chain of fallible steps written with `match` nests one level per
step. `e?` does the `match` for you: when `e` is `Ok(v)` its value is
`v`, and when it is `Err(x)` the whole function returns `Err(x)` at
once. On `option`, `Some(v)` gives `v` and `None` returns `None`.

```tygin
enum parse_error { Empty, NotANumber, TooBig(value: int) }

fn number(t: &text(n)) -> result[int, parse_error] {
  if n == 0 {
    Err(Empty)
  } else {
    match parse_int(t) {
      NotInt => Err(NotANumber),
      IsInt(v) => if v > 1000 { Err(TooBig(v)) } else { Ok(v) },
    }
  }
}

// 'checked': x + y may overflow, so it is tested at run time.
checked fn sum(a: &text(i), b: &text(j)) -> result[int, parse_error] {
  let x = number(a)?;  // on Err, sum returns it here
  let y = number(b)?;
  Ok(x + y)
}

fn main() {
  let a = "12";
  match sum(a, a) {
    Ok(v) => println(v),  // 24
    Err(_) => println("error"),
  }
  match sum(a, "x") {
    Ok(v) => println(v),
    Err(e) => match e {
      Empty => println("empty"),
      NotANumber => println("not a number"),  // this one
      TooBig(v) => println(v),
    }
  }
}
```

The rules:

- **The function must return the same kind.** `?` on a
  `result[T, E]` is allowed in a function that returns `result[U, E]`
  (any `U`, the *same* `E`, or an `E` with a [conversion](#converting-errors)
  to the function's), and `?` on an `option[T]` in one that
  returns `option[U]`. Anything else is an error: "'?' can only be used
  in a function that returns result[T, E] or option[T]", "'?' would
  return an error of type low, but 'f' returns errors of type high".
- **Where it may appear.** In a statement of the function body (`let`,
  `var`, assignment, expression statement, `spawn`), in the body's
  result, in loop bodies and in a `while`'s condition, nested anywhere:
  `Ok(f(a)? + g(b)?)`, `h(f(x)?)?`, `if f(x)? > 0 { ... }`, and in code
  that [may not run](#in-code-that-may-not-run).
- **`Err(e)?` and `None?`** leave the function at once, from a branch
  too: `if x < 0 { Err(Negative)?; }`, `let v = match m { Just(v) => v,
  Nothing => Err(Missing)? };`. They fit where a value of any type is
  expected, and `Ok(x)?` is `x`; the type arguments that the value does not
  tell come from the function's result type.
- **Order.** The operands of the `?`s of one statement run before the
  rest of that statement, left to right (inner ones first). So in
  `g(read_int(), f(x)?)`, `f(x)` runs before `read_int()`. Bind a value
  with `let` first when the order matters.
- **Not** in a loop's invariant or `decreases`, nor in other erased code
  (`assert`, `requires`, `ensures`, lemmas): each is an error saying so.
  Bind the value with a `let` before it and state the fact about that.
- **Facts flow.** On the `Ok` path the checker knows the value came
  from `Ok`, and the indices of `T` carried through generic functions
  stay known: after `let v = wrap(x)?;` with
  `fn wrap[T: type](v: T) -> option[T] = Some(v)`, `assert v == x`
  holds.

## In code that may not run

A `?` in a branch, or on the right of `&&` or `||`, runs only when that
code does, and a `?` in a `while`'s condition runs again for every test:

```tygin
enum bad { Negative(at: int) }

fn check(a: &arr(int, n), i: int) -> result[int, bad]
  requires 0 <= i && i < n
= if a[i] < 0 { Err(Negative(i)) } else { Ok(a[i]) }

// a[i] is checked only when i is an index of a.
fn at_or(a: &arr(int, n), i: int, default: int) -> result[int, bad] {
  let v = if 0 <= i && i < len(a) { check(a, i)? } else { default };
  Ok(v)
}

// How many values at the start of a are below 10.
fn leading_small(a: &arr(int, n)) -> result[int, bad] {
  var i = 0;
  while i < len(a) && check(a, i)? < 10
    invariant 0 <= i && i <= n
    decreases n - i
  {
    i = i + 1;
  }
  Ok(i)
}

fn main() {
  let a = arr_new(3, 5);
  a[2] = -1;
  println(at_or(a, 7, 1));    // Ok(1)
  println(at_or(a, 2, 1));    // Err(Negative(2))
  println(leading_small(a));  // Err(Negative(2))
  a[1] = 20;
  println(leading_small(a));  // Ok(1)
  free(a);
}
```

- The facts are those of the code written out: the right side of `&&`
  is checked where the left side holds (`check(a, i)` above needs
  `i < n`), and where the whole condition holds, both sides do.
- Such an `if`, `match`, block, `&&` or `||` counts as one of the `?`s
  of its statement: it runs before the rest of the statement, in its
  place among the other `?`s. In
  `f(if c { g(1)? } else { 0 }, h(2)?)`, `g(1)` runs first if `c` holds,
  then `h(2)`.
- For the same reason a bare `None` or `Ok(1)` in a branch of such an
  `if` may need its type written (`None[T = int]`) when the `if` stands
  next to other operands. As a whole `let` value, a result or the only
  argument (`Ok(if c { Some(f(x)?) } else { None })`) it needs none.
- No owned linear value may be alive at any such `?` either
  ([below](#linear-values-and-the-early-return)).

## Saying where an error happened

`std/errors` puts what was being done before an error, on its way to a
`?`. The error becomes (or stays) a `text`, which the caller frees:

```tygin
import "std/errors"
import "std/files"

fn size(path: &text(n)) -> result[int, text] {
  let t = read_file(path, 1000)
    .err_text("reading the file")
    .err_context_text(f"size of {path}")?;
  let k = len(t);
  free(t);
  Ok(k)
}

fn main() {
  match size("/no/such/file") {
    Ok(k) => println(k),
    Err(e) => {
      println(e);  // size of /no/such/file: reading the file: FileNotOpened(2)
      free(e);
    }
  }
}
```

| Function | From | `what` |
|---|---|---|
| `err_text(r, what)` | `result[T, E]` for an `E` that is copied (int, str, an enum without texts or arrays) | a `str` |
| `err_context(r, what)` | `result[T, text]` | a `str` |
| `err_context_text(r, what)` | `result[T, text]` | a `text`, used up (also when `r` is `Ok`) |

Each gives a `result[T, text]` with `"what: "` before the error, and an
`Ok` as it was, with what is known about its value. To keep an error a
caller can `match` on, put the place into the enum instead and use a
[conversion](#converting-errors). `examples/error_branches.tgn` uses
both this and the `?`s above.

## Converting errors

A parser has its own error type; the program that uses it has a larger
one. `convert fn` declares how one becomes the other, and every `?`
whose operand's error type is the parameter's, in a function whose
error type is the result's, applies it on the way out:

```tygin
enum perr { Empty, NotDigit(at: int) }

enum app_error { Parse(e: perr), TooBig(n: int) }

convert fn from_perr(e: perr) -> app_error = Parse(e)

fn digit(t: &text(n), i: int) -> result[int, perr] {
  if i < 0 || i >= n {
    Err(Empty)
  } else {
    let b = byte_at(t, i);
    if b < 48 || b > 57 { Err(NotDigit(i)) } else { Ok(b - 48) }
  }
}

fn small(x: int) -> result[int, app_error] =
  if x > 5 { Err(TooBig(x)) } else { Ok(x) }

// 'checked': a + b may overflow, so it is tested at run time.
checked fn sum2(t: &text(n)) -> result[int, app_error] {
  let a = digit(t, 0)?;          // an Err(e) returns Err(from_perr(e))
  let b = small(digit(t, 1)?)?;  // small's errors pass as they are
  Ok(a + b)
}

fn main() {
  match sum2("3x") {
    Ok(v) => println(v),
    Err(e) => println(e),  // Parse(NotDigit(1))
  }
}
```

A conversion is an ordinary function (verified, and callable as
`from_perr(e)` too) with these limits, each an error at its
declaration:

- exactly one parameter, the error, **by value** and written without
  indices (`e: perr`), and one result written the same way: the types
  are compared as written in `result[T, E]`;
- no `requires`, since every error of the type must convert (`ensures`
  is fine), no type parameters, not `checked`/`trusted`;
- **at most one per pair of types**, so a `?` never chooses between
  functions; there is no chaining (`a -> b` and `b -> c` do not give
  `a -> c`: declare that one too).

The code of a `defer` runs first, then the conversion. It also works in loops, generic functions and closures whose result is
`result[.., E]`. Because a `?` may call any conversion, the termination
check counts a call from every function with a `?` to every conversion:
a conversion that calls back into a recursive function with `?` joins
its group and needs `decreases`. `examples/error_convert.tgn` has the
whole program.

## `maybe`, checked and trusted functions

The checked operations of [gradual verification](gradual.md)
(`try_get`, `try_div`) return their own built-in `maybe[T]` (`Nothing`,
`Just(value)`), not `option`, and `?` does not apply to it. One `match`
turns it into a `result` with a useful error, and `?` takes over from
there:

```
fn score(a: &arr(int, n), i: int) -> result[int, app_error] =
  match try_get(a, i) { Just(v) => Ok(v), Nothing => Err(NoScores) }
```

`?` works the same in a `checked fn` and a `trusted fn`: the `match` it
stands for covers both variants, so it never needs a runtime check, and
everything after the `?` is checked under the function's own rules.
It also works in generic functions (bounded or not) and in recursive
functions with any `decreases` (`examples/errors.tgn` has each).

## `?` in loops

In a loop body a `?` returns the `Err` (or `None`) from the whole
function at once, leaving every loop it is in:

```tygin
enum bad { TooBig(at: int) }

fn check(x: int, at: int) -> result[int, bad] =
  if x > 100 { Err(TooBig(at)) } else { Ok(x) }

// 'checked': the sum may overflow, so it is tested at run time.
checked fn total(a: &arr(int, n)) -> result[int, bad] {
  var s = 0;
  for i, x in a {
    s = s + check(x, i)?;
  }
  Ok(s)
}

fn main() {
  let a = arr_new(3, 40);
  match total(a) {
    Ok(v) => println(v),
    Err(e) => match e { TooBig(at) => println(at) }
  }
  a[2] = 500;
  match total(a) {
    Ok(v) => println(v),
    Err(e) => match e { TooBig(at) => println(at) }
  }
  free(a);
}
```

- The returned value is checked like the function's result: its type,
  its indices and every `ensures` must hold for it ("postcondition may
  not hold ... here: the early return of the '?' on line 8").
- A `?` in the loop's condition returns the same way. It is not part of
  the loop's body, so a `defer` in the body does not run for it.
- Nothing owned may be alive at the `?`, including values from before
  the loop (a `var` buffer the loop fills): the early return would leak
  them ("'buf' would leak if this '?' returns early ... a '?' in a loop
  returns from the whole function"). Free them with a `defer` or an
  `errdefer` ([below](#cleanup-with-defer-and-errdefer)), borrow them
  from the caller, or `match` the value by hand, `break` on the error
  and free them after the loop.
- The loop's invariants are not needed on the early path: it leaves the
  loop.

## Linear values and the early return

Every linear value (array, text, file, record, list, channel endpoint)
must be used up exactly once, and an early return would skip the code
that uses it. So at a `?`, no *owned* linear value may be alive:

```
error: 'buf' would leak if this '?' returns early
  --> tests/fail/try_leak.tgn:6:17
  |
6 |     let v = g(x)?;
  |                 ^
  = 'buf' (declared on line 5) is linear: use it up before the '?', or write 'defer free(buf);' (or 'errdefer free(buf);' to free it only when a '?' returns early) after its declaration
```

Free it (or hand it on) before the `?`, say where it is freed with a
`defer` or an `errdefer` (next section), or write the `match` by hand
and free it on both paths. Borrowed values (`&` parameters) are fine:
the caller still owns them. The checker never frees a value you did not
name: every use of a linear value is written in the program, once.

An `Ok` value that is itself linear (`option[list]`) is moved into the
name the `let` binds, like any other value, and an error value is
moved into the `Err` the function returns.

## Cleanup with `defer` and `errdefer`

`defer e;` runs `e` whenever its block is left: at the end of the
block, at a `break` or `continue` that leaves it, and when a `?` inside
it returns early. `errdefer e;` runs `e` only when a `?` returns early,
for a value the function hands back on success. Several run latest
first. Write one right after the value it frees:

```tygin
import "std/vec"

enum bad { Negative(at: int) }

fn check(x: int, i: int) -> result[int, bad] =
  if x < 0 { Err(Negative(i)) } else { Ok(x) }

// The values of a that are at most 100; on an error the vector built
// so far is freed, on success the caller gets it.
fn small(a: &arr(int, n)) -> result[vec[int], bad] {
  var out = vec_empty[T = int]();
  errdefer free(out);
  for i, x in a {
    let v = check(x, i)?;
    if v <= 100 {
      out = vec_push(out, v);
    }
  }
  Ok(out)
}

// How many values are small, with a scratch array freed on every exit.
fn count(a: &arr(int, n)) -> result[int, bad] {
  let s = small(a)?;
  defer free(s);
  let scratch = arr_new(4, 0);
  defer free(scratch);
  Ok(vec_len(s) + scratch[0])
}

fn main() {
  let a = arr_new(3, 5);
  match count(a) {
    Ok(v) => println(v),
    Err(e) => match e { Negative(at) => println(at) }
  }
  a[1] = -1;
  match count(a) {
    Ok(v) => println(v),
    Err(e) => match e { Negative(at) => println(at) }
  }
  free(a);
}
```

The checker puts a copy of the deferred code at each exit of the block
and then checks the function as if you had written those copies: the
frees are counted like any others, and there is no run-time cost.
So:

- A deferred value must still be owned when its block is left: it can
  be borrowed or read until then, but using it up first is an error
  ("'a' was already used up at line 5:9, before the 'defer' on line 4
  runs"). An `errdefer`'s value may be used up on the success path
  (returned, as above), and must be: an `errdefer` alone leaves it
  owned when no `?` returns ("'buf' is used up by this 'errdefer' when
  a '?' returns early, but it is still owned when no '?' does").
- An `Err` that is the *value* of a branch is a result like any other: no
  `errdefer` runs there. In `if bad { Err(Late) } else { Ok(t) }` with an
  `errdefer free(t)` above it, `t` is used up in one branch only; write
  `Err(Late)?`, which returns early, or free `t` in that branch.
- `abort`, `todo` and `exit` end the process, so neither `defer` nor
  `errdefer` runs there ([Basics](basics.md#ending-the-program-abort-todo-exit)).
- The deferred expression must have type `unit`: a value it gives would
  be lost. `defer close_file(f);` is an error, because `close_file`
  reports a failed write with `false`. Close a file you wrote where you
  test the result; for a file you only read, write what to do with it:
  `defer if !close_file(f) { println("close failed"); }`.
- A `defer` uses the names it mentions as they are at the exit. Binding
  one of them again later in the block is an error; a `var` that is
  assigned is fine (the `defer` frees its value at the exit).
- A `defer` belongs to the code that runs: it is an error in a lemma,
  a `spec fn` or a proof. It cannot contain a `?`, or a `break` or
  `continue` that would leave it. In a closure, it belongs to the
  closure's body.

[examples/defer.tgn](../../examples/defer.tgn) reads numbers from a
file with a `defer` for the file and for each line, and an `errdefer`
for the vector it returns.

## How it works

`?` is sugar. Before a function is checked, each statement with a `?`
and everything after it in its block become the `Ok` arm of a `match`:

```
let x = f(a)?;          match f(a) {
rest            =>        Ok(v) => { let x = v; rest },
                          Err(e) => Err(e),
                        }
```

so the proofs, the linearity checks and the generated C are those of an
ordinary `match`. Where the rest of the function is not the rest of the
block (in a loop's body or condition, or a branch of an `if`/`match`
that is not the function's result), the `Err` arm is an early return instead: `Err(e) => { return Err(e); }`.
`a && f()?` becomes `if a { f()? } else { false }`, and `a || f()?`
becomes `if a { true } else { f()? }`.
With a [conversion](#converting-errors) the `Err` arm is
`Err(e) => Err(from_perr(e))`, filled in once the operand's error type
is known. Tygin has no `return` you can write; this one exists only for `?`. The
checker checks the returned value as the function's result there and
treats the rest of that path as never reached, like after a `break`;
in C it is a plain `return`. `tygin fmt` keeps the `?` as written.
