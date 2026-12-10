# Arrays

`arr(T, n)` is a heap array of `n` elements of type `T`. Arrays are
**linear**: each owned array must be used up exactly once, by `free`,
by being returned, or by being passed to a function that takes it by
value. Every index is proved in bounds at compile time, so the generated
C has no bounds checks.

```tygin
fn main() {
  let a = arr_new(10, 0);  // arr(int, 10)
  a[3] = 7;                // proved: 0 <= 3 < 10
  println(a[3] + len(a));
  free(a);  // leaving this out is an error: "array 'a' is never freed"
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
  if i < n {
    a[i] = v;
    fill(a, i + 1, v)
  }
}
```

Rules:

- A borrowed array cannot be freed or moved: "cannot move borrowed array".
- An argument cannot be moved and borrowed in the same call.
- A call that may write one of its `&` arguments cannot get the same
  array twice (`f(a, a)`), nor a record together with an array inside it
  (`f(r, r.items)`): through the other parameter it would read stale
  contents. An argument cannot write into an array an earlier argument
  borrowed.
- An array inside a record can be written in place, `r.items[i] = v` or
  `f(r.items)` (see [Writing through fields](records.md#writing-through-fields)).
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
  copy(a, b, 0);  // borrows both
  free(a);
  b  // ownership moves to the caller
}
```

## Lengths

`len(a)` is the array's length index, and inside a static expression you
write `len(a)` too. A parameter `n` that is the length of a live array can
be used directly at runtime (see [Indexed types](indexed-types.md#static-lengths-at-runtime)).
`arr_new(n, v)` requires `n >= 0`.

## Arrays in `var`

A `var` can hold an array, so a loop can replace the array it works on,
for example to grow a buffer:

```tygin
fn grow(a: arr(int, n)) -> arr(int, 2 * n + 1) {
  let b = arr_new(2 * n + 1, 0);
  free(a);
  b
}

fn main() {
  var buf = arr_new(2, 0);
  var size = 0;
  while size < 10
    invariant 0 <= size && size <= len(buf) && size <= 10
    decreases 10 - size
  {
    if size == len(buf) {
      buf = grow(buf);  // moves the old array into grow, stores the new one
    }
    buf[size] = size;
    size = size + 1;
  }
  println(len(buf));
  free(buf);
}
```

A `var` array is still linear. The rules:

- `buf = e;` needs the old array to be used up first: freed, moved, or
  moved by `e` itself, as in `buf = grow(buf);`. Otherwise it is an
  error: "assigning to 'buf' would leak the array it holds". Write
  `free(buf); buf = arr_new(8, 0);` to replace it.
- After it is used up, `buf` cannot be read until it gets a new array:
  "'buf' was already used up".
- At the end of its block, `buf` must hold no array (it was freed,
  returned or passed on): "array 'buf' is never freed".
- Both branches of an `if` (every arm of a `match`) must leave `buf` in
  the same state: "'buf' gets a new array in the 'then' branch but not in
  the 'else' branch".
- A loop body may use up a `var` array from outside the loop only if it
  gives it a new array before the iteration ends (and before a `break`
  or `continue`). A loop that reassigns `buf` forgets its length and
  contents, so say what you need in the invariant (`len(buf) >= 4`).
- The checker tracks the length and, for `int` and `bool` elements, the
  contents of the array `buf` holds now. `len(buf)` is the current
  array's length.
- A `var` array takes no type annotation, since its length may change.

In C a `var` array is a local array struct, and assignment copies the
struct (the pointer and length), not the elements.
