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
- Values passing through `T` keep their type but lose their index: `id(5)` is some int.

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
- **What a type argument can be.** Payloads and record fields hold
  scalars, so a type argument of a generic enum or record is `int`, `nat`,
  `bool`, `str` or an enum, including another instance. A record can't be
  one.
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
