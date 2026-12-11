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
([Generics](generics.md)): `T` and `E` are int, nat, bool, str, float or
an enum, `None` gets its type from the context, and `option[list]` is
linear when `list` is.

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
      IsInt(v) => if v > 1000 { Err(TooBig(v)) } else { Ok(v) }
    }
  }
}

fn sum(a: &text(i), b: &text(j)) -> result[int, parse_error] {
  let x = number(a)?;  // on Err, sum returns it here
  let y = number(b)?;
  Ok(x + y)
}

fn main() {
  let a = text_of("12");
  let b = text_of("x");
  match sum(a, a) {
    Ok(v) => println(v),  // 24
    Err(_) => println("error"),
  }
  match sum(a, b) {
    Ok(v) => println(v),
    Err(e) => match e {
      Empty => println("empty"),
      NotANumber => println("not a number"),  // this one
      TooBig(v) => println(v),
    }
  }
  free(a);
  free(b);
}
```

The rules:

- **The function must return the same kind.** `?` on a
  `result[T, E]` is allowed in a function that returns `result[U, E]`
  (any `U`, the *same* `E`), and `?` on an `option[T]` in one that
  returns `option[U]`. Anything else is an error: "'?' can only be used
  in a function that returns result[T, E] or option[T]", "'?' would
  return an error of type low, but 'f' returns errors of type high". To
  change the error type, write a small function that matches and wraps
  it (`Err(e) => Err(Parse(e))`; see `examples/errors.tgn`).
- **Where it may appear.** In a statement of the function body (`let`,
  `var`, assignment, expression statement, `spawn`), in the body's
  result, and in the branches of an `if`, `match` or `select` that *is*
  the function's result, at any depth. Inside such a place it may be
  nested anywhere that is always evaluated: `Ok(f(a)? + g(b)?)`,
  `h(f(x)?)?`, `if f(x)? > 0 { ... }`.
- **Order.** The operands of the `?`s of one statement run before the
  rest of that statement, left to right (inner ones first). So in
  `g(read_int(), f(x)?)`, `f(x)` runs before `read_int()`. Bind a value
  with `let` first when the order matters.
- **Not in loops**, not in a branch whose value is used afterwards
  (`let v = if c { f()? } else { 0 };`), not on the right of `&&`/`||`
  and not in erased code (`assert`, `requires`, `ensures`, lemmas): each
  is an error saying so. In a loop, `match` the value and `break` on an
  error; elsewhere, move the `?` into a `let` before the expression.
- **Facts flow.** On the `Ok` path the checker knows the value came
  from `Ok`, and the indices of `T` carried through generic functions
  stay known: after `let v = wrap(x)?;` with
  `fn wrap[T: type](v: T) -> option[T] = Some(v)`, `assert v == x`
  holds.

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
  = 'buf' (declared on line 5) is linear: use it up before the '?', or take the value apart with 'match' and use up 'buf' in both arms
```

Free it (or hand it on) before the `?`, or write the `match` by hand
and free it on both paths. Borrowed values (`&` parameters) are fine:
the caller still owns them. The checker does not insert frees for you:
in Tygin every use of a linear value is written in the program.

An `Ok` value that is itself linear (`option[list]`) is moved into the
name the `let` binds, like any other value, and an error value is
moved into the `Err` the function returns.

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
ordinary `match`. `tygin fmt` keeps the `?` as written.
