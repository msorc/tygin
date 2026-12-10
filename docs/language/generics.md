# Generics

```tygin
fn last[T: type](a: &arr(T, n)) -> T requires n > 0 = a[n - 1]

fn main() {
  let colors = arr_new(3, 0);
  println(last(colors));           // T = int, inferred
  println(last[T = int](colors));  // or explicit
  free(colors);
}
```

`[T: type]` declares a type parameter. It can appear wherever a type can:
`x: T`, `&T`, `arr(T, n)`, or in results and tuples. Type and static
parameters can be mixed: `[T: type, k: int]`.

## How it works: monomorphization

Each distinct list of type arguments produces an *instance*, named like
`last[int]` in messages. The instance is the declaration copied with `T`
replaced, and it is checked and compiled exactly like a hand-written
function. As a result:

- **Proofs and linearity are checked per type.** `fn dup[T: type](x: T) -> (T, T) = (x, x)`
  is fine for `int`, but `dup` of a linear record is rejected with "'x'
  was already used up".
- **Capabilities are checked per type.** A generic using `==` works for
  ints and simple enums, and fails for an enum with payloads.
- **An unused generic is never checked**, just like a C++ template.
- **Errors point into the generic body**, with a note such as
  `in 'dup[tok]', needed at line 7:16`.

## Type arguments

- They are inferred from arguments whose parameter type is `T`, `&T` or
  `arr(T, n)`. Two arguments that disagree are an error: "would be both
  int and bool".
- When nothing determines one, pass it: `f[T = bool](...)`.
- A type argument is a plain type without indices: `int`, `nat`, `bool`,
  `str`, `unit`, an enum, or a record (which stays linear). Arrays can't
  be type arguments; write `arr(T, n)` in the signature instead.
- A type argument has no index itself, but indices still flow through
  `T`: see [Indices through type parameters](#indices-through-type-parameters).

## Generic enums and records

Enums and records take type parameters in square brackets, and their
uses give type arguments the same way:

```tygin
enum option[T: type] { None, Some(value: T) }
enum result[T: type, E: type] { Ok(value: T), Err(error: E) }

fn unwrap_or[T: type](o: option[T], d: T) -> T =
  match o { Some(v) => v, None => d }

// option is indexed by its variant, like any enum without indices, so a
// precondition can rule out None, and the match needs no None arm.
fn unwrap[T: type](o: option[T]) -> T requires o != None =
  match o { Some(v) => v }

fn parse_digit(c: int) -> result[int, str] =
  if 0 <= c && c <= 9 { Ok(c) } else { Err("not a digit") }

fn main() {
  println(unwrap_or(Some(3), 0));
  let none: option[int] = None;
  println(unwrap_or(none, 7));
  println(unwrap(Some(true)));
  println(match parse_digit(12) { Ok(_) => "ok", Err(e) => e });
}
```

- **Instances.** Each instance (`option[int]`, `option[option[int]]`,
  `result[int, str]`) is a separate enum, checked and compiled on its own,
  just like generic function instances.
- **Finding the type arguments.** A constructor finds them from its
  payload: `Some(3)` is an `option[int]`. When the payload doesn't
  determine them, as with `None`, they come from the expected type:
  - an annotation (`let x: option[int] = None`);
  - the parameter it is passed to;
  - the function's result type;
  - the `var` it is assigned to;
  - an enclosing constructor (`Some(None)` passed as an
    `option[option[int]]`).

  Otherwise write them: `None[T = int]`.
- **What a type argument can be.** A type argument of a generic enum or
  record is `int`, `nat`, `bool`, `str` or an enum, including another
  instance and a linear enum (`option[list]` is then linear). A record or
  an array can't be one; a non-generic record or enum can hold them as
  fields instead.
- **Variant names** are shared by all instances. In a static expression
  `None` and `Some` are tag constants, as with any enum.

Generic records work the same way. They are still linear, and only
functions in their `impl` block may build or take them apart:

```tygin
type pair[A: type, B: type] {
  first: A,
  second: B,
}
impl pair {
  fn mk_pair[A: type, B: type](a: A, b: B) -> pair[A, B] =
    pair { first: a, second: b }
  fn swap[A: type, B: type](p: pair[A, B]) -> pair[B, A] {
    let pair { first: a, second: b } = p;
    pair { first: b, second: a }
  }
  fn fst[A: type, B: type](p: pair[A, B]) -> A {
    let pair { first: a, second: _b } = p;
    a
  }
}

fn main() {
  println(fst(swap(mk_pair(1, "one"))));
}
```

A generic parameter type like `option[T]` takes part in inference:
calling `unwrap_or(find(a, 7), -1)` with an `option[int]` makes `T = int`.

Generic enums can be recursive, as in `enum stack[T: type](n: nat) {
Empty where n == 0, Push(top: T, rest: stack[T](m)) where n == m + 1 }`:
see [Recursive enums](recursive-types.md).

## Indices through type parameters

A type argument is a plain type (`T = int`, never `int(5)`), so a generic
signature cannot say how its result relates to its arguments. Tygin
infers it from the body instead: when a result is *one of the inputs*,
its index comes along.

```tygin
enum option[T: type] { None, Some(value: T) }

fn id[T: type](x: T) -> T = x
fn pick[T: type](c: bool, x: T, y: T) -> T = if c { x } else { y }
fn larger[T: type](x: T, y: T) -> T = pick(x < y, y, x)
fn swap[A: type, B: type](x: A, y: B) -> (B, A) = (y, x)
fn unwrap_or[T: type](o: option[T], d: T) -> T =
  match o { Some(v) => v, None => d }

fn main() {
  let a = id(5);
  let b = larger(3, 9);
  let (c, d) = swap(1, true);
  let e = unwrap_or(Some(3), 0);
  let none: option[int] = None;
  let f = unwrap_or(none, 7);
  assert a == 5 && b == 9 && c && d == 1 && e == 3 && f == 7;
  println(a + b + d + e + f);
}
```

Two things make this work:

- **Payloads and fields of type `T` keep their index.** In an instance
  like `option[int]`, the payload of `Some(value: T)` becomes an extra
  index of the type, so `Some(3)` is an `option[int]` whose payload is an
  `int(3)`, and `match` gives that `int(3)` back. The same holds for
  record fields typed by a parameter (`pair[A, B]` with `first: A`). These
  indices are never written; a type written without indices means "some
  payload", as usual.
- **Each instance gets an inferred postcondition** saying which inputs
  each result can be, and when. For `unwrap_or[int]` it is

  ```
  ensures (o == Some && result == o.value) || (o == None && result == d)
  ```

  The inference looks at the generic body once, before anything is
  checked: a result can be a parameter, a payload or field of a
  parameter, or a value built by a constructor from these, reached
  through `let`, blocks, `if`, `match` and calls of other generic
  functions (including recursive ones). `match` on a parameter adds
  "it is this variant" to the alternative, and an `if` whose condition
  uses only parameters, literals, variants, comparisons, `+`, `-`, `!`,
  `&&` and `||` adds the condition (or its negation).

**Soundness.** The inferred postcondition is not trusted: it is an
ordinary `ensures` of the instance, which the instance's body must prove
like any other (a failure would say "the fact inferred for this generic
function"). Callers only assume it. Anything the inference does not
understand gives no fact at all, never a wrong one:

- `fn inc[T: type](x: T) -> T = x + 1` computes its result, so `inc(5)`
  is some int.
- A result read from an array (`last(a)`) or from a `var` is some value.
- A branch the inference does not follow leaves "anything" on that path
  only: `match o { Some(v) => v + 1, None => d }` still gives `d` when
  `o` is `None`.
- A recursive function that never returns gets no fact.

Like every `ensures` in Tygin, the fact is about calls that return:
functions without `decreases` may not terminate (see
[Proofs](proofs.md#termination)). Generic functions may be mutually
recursive with each other or with plain functions; every instance is
checked against the measures of its declaration's group (see
[mutual recursion](proofs.md#mutual-recursion)).
