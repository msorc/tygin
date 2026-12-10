# Generics

```tygin
fn last[T: type](a: &arr(T, n)) -> T requires n > 0 = a[n - 1]

fn main() {
  let colors = arr_new(3, 0);
  println(last(colors));          // T = int, inferred
  println(last[T = int](colors)); // or explicit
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

Only functions can be generic; generic enums and records are on the roadmap.
