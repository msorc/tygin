# Arrays

`arr(T, n)` is a heap array of `n` elements of type `T`. Arrays are
**linear**: each owned array must be used up exactly once, by `free`,
by being returned, or by being passed to a function that takes it by
value. Every index is proved in bounds at compile time, so the generated
C has no bounds checks.

```tygin
fn main() {
  let a = arr_new(10, 0);     // arr(int, 10)
  a[3] = 7;                   // proved: 0 <= 3 < 10
  println(a[3] + len(a));
  free(a);                    // leaving this out is an error: "array 'a' is never freed"
}
```

## Element types

Elements are plain `int`, `bool`, `str` or an enum.

- For `int` and `bool` arrays the checker tracks the contents: a write
  `a[i] = v` is known afterwards, and contracts can say `a[i] == 0` or
  `sorted(a, n)` ([Specifications](specs.md)).
- `str` and enum elements carry no per-element indices, so a read from an
  `arr(Color, n)` is *some* `Color`, but not which one.

## Borrowing

A parameter `&arr(T, n)` *borrows*: the function may read and write the
array but does not consume it, and the caller keeps ownership.

```tygin
fn fill(a: &arr(int, n), i: nat, v: int) requires i <= n decreases n - i {
  if i < n { a[i] = v; fill(a, i + 1, v) }
}
```

Rules:

- A borrowed array cannot be freed or moved: "cannot move borrowed array".
- An argument cannot be moved and borrowed in the same call.
- Both branches of an `if` (and every arm of a `match`) must use up the
  same arrays.
- The right side of `&&` and `||` may not run, so it cannot consume
  anything.
- Shadowing a live array with `let` is an error, because the old one
  would leak.

## Passing ownership

```tygin
fn grow(a: arr(int, n), extra: nat) -> arr(int, n + extra) {
  let b = arr_new(n + extra, 0);
  copy(a, b, 0);             // borrows both
  free(a);
  b                          // ownership moves to the caller
}
```

## Lengths

`len(a)` is the array's length index, and inside a static expression you
write `len(a)` too. A parameter `n` that is the length of a live array can
be used directly at runtime (see [Indexed types](indexed-types.md#static-lengths-at-runtime)).
`arr_new(n, v)` requires `n >= 0`.
