# 5. Ownership

**Goal:** understand linear values (used exactly once), moves, `free`,
borrows and `var` arrays that are refilled, and why these rules give
memory safety with no garbage collector and no data races.

## One owner, used once

Arrays (and, later, records, lists, texts, files and channel
endpoints) are **linear**: each value has exactly one owner, and the
owner must *use it up* exactly once. Using up means one of:

- `free(a)`: release it;
- returning it from the function;
- passing it to a function that takes it **by value** (`a: arr(int,
  n)`, without `&`): ownership moves to that function;
- (later) sending it to another task, storing it in a record, ...

After a value is used up, its name is gone: reading it is an error.
And a value that is never used up is an error too, a *leak*.

Plain values (ints, bools, `str`s, simple enums) are not linear: they
are copied freely and never freed.

Why bother? Because the checker can then prove, for every program,
that each allocation is freed exactly once, never used after it is
freed, and never freed twice. The generated C calls `malloc` and
`free` directly, with no garbage collector and no reference counts, and
it still cannot leak or crash on a dangling pointer.

## Moves

Here is a pipeline over sensor readings. Each stage says in its
signature whether it takes the buffer, gives one back, or only looks:

```tygin
// Sensor readings flow through a pipeline; each stage owns the buffer
// while it works on it.

// Makes a new array and gives it to the caller.
// 'checked': the sum may overflow, so it is tested at run time.
checked fn read_batch(n: nat, base: int) -> arr(int, n) {
  let a = arr_new(n, 0);
  for i in 0..n {
    a[i] = base + 3 * i;
  }
  a
}

// Takes the array and gives it back changed: a move in, a move out.
checked fn calibrate(a: arr(int, n), offset: int) -> arr(int, n) {
  for i in 0..n {
    a[i] = a[i] - offset;
  }
  a
}

// Uses up both arrays and returns a new one.
checked fn concat_arrays(a: arr(int, n), b: arr(int, m)) -> arr(int, n + m) {
  let r = arr_new(n + m, 0);
  for i in 0..n {
    r[i] = a[i];
  }
  for j in 0..m {
    r[n + j] = b[j];
  }
  free(a);
  free(b);
  r
}

// Only looks: the caller keeps the array.
fn report(a: &arr(int, n)) {
  for x in a {
    print(x);
    print(" ");
  }
  println();
}

fn main() {
  let morning = read_batch(3, 100);
  let evening = read_batch(2, 200);
  let morning = calibrate(morning, 1);        // the old 'morning' moved into calibrate
  let day = concat_arrays(morning, evening);  // both used up here
  report(day);                                // borrowed: still ours
  println(len(day));
  free(day);
}
```

```text
99 102 105 200 203 
5
```

Follow each array through `main`:

| Array | Created by | Used up by |
|---|---|---|
| first `morning` | `read_batch` | moved into `calibrate` |
| second `morning` | `calibrate` (returns it) | moved into `concat_arrays` |
| `evening` | `read_batch` | moved into `concat_arrays` |
| `day` | `concat_arrays` | `free` |

Every array has exactly one "used up" entry, and that is what the
checker verifies. Note the lengths travel too: `concat_arrays` returns an
`arr(int, n + m)`, so `main` knows `day` has length 5.

Shadowing with `let morning = calibrate(morning, 1);` is fine because
the old `morning` is used up by the call before the new name is bound.

## Borrows

A parameter `&arr(int, n)` *borrows*: the function may read and write
the array, but cannot free it, return it or move it on. When the call
returns, the caller still owns the array. Borrowing is what you want
for most helper functions: `total`, `best_day` and `cap` in chapter 4
all borrowed.

How the checker keeps borrows safe:

- A borrowed array cannot be freed or moved by the borrower.
- One call cannot both move and borrow the same array (`both(x, x)`):
  the callee could free it while still reading it.
- A call that may write one of its `&` arguments cannot get the same
  array twice (`f(a, a)`), so there is no aliasing to worry about.
- A borrow lasts only for the call; there are no references stored in
  variables or data structures, so there is nothing like a dangling
  reference.

That is also why an array that is made for one call needs no name:
`total(arr_new(3, 5))` frees it when `total` returns
([Values without a name](../language/arrays.md#values-without-a-name)).

## Every path, the same values

Both branches of an `if` (and all arms of a `match`) must use up the
same linear values. Otherwise, after the `if`, the checker could not
say whether the array still exists:

```text
let maybe = arr_new(2, 0);
if read_int() > 0 {
  free(maybe);
}
```

```text
error: 'maybe' is used up in the 'then' branch but not in the 'else' branch
  = both branches must use up the same linear values (use it in the other branch too)
```

The same idea applies to loops: a loop body may run many times, so it
may not use up a value from outside the loop (`'t' is used up inside
the loop, which may run many times`). It can create and free its own,
and it can refill a `var` array, which is next.

When a block has many exits, `defer free(a);` right after `a` is made
frees it at each of them, as if you had written every `free` yourself
([chapter 10](10-errors.md#cleanup-with-defer-and-errdefer)).

## `var` arrays: refilling

A `var` can hold an array, and get a new array once the old one is
used up. The classic use is a buffer that grows:

```tygin
// Doubles the capacity, keeping the first 'used' entries.
fn grow(a: arr(int, n), used: int) -> arr(int, 2 * n + 1)
  requires 0 <= used && used <= n && n <= 1000000
{
  let b = arr_new(2 * n + 1, 0);
  for i in 0..used {
    b[i] = a[i];
  }
  free(a);
  b
}

// Collects the order ids that need review.
fn flagged(orders: &arr(int, n)) -> int requires n <= 100000 {
  var buf = arr_new(1, 0);
  var used = 0;
  for i, x in orders
    invariant 0 <= used && used <= len(buf) && used <= i && len(buf) <= 2 * i + 1
  {
    if x % 7 == 0 {
      if used == len(buf) {
        buf = grow(buf, used);  // moves the old buffer in, stores the new one
      }
      buf[used] = x;
      used = used + 1;
    }
  }
  print("capacity ");
  println(len(buf));
  free(buf);
  used
}

fn main() {
  let orders = arr_new(40, 0);
  for i in 0..40 {
    orders[i] = 1000 + i;
  }
  println(flagged(orders));
  free(orders);
}
```

```text
capacity 7
6
```

- `buf = grow(buf, used);` first moves the old array into `grow`, then
  stores the result. Assigning while the old array is still there is
  an error (`assigning to 'buf' would leak the array it holds`); write
  `free(buf); buf = arr_new(8, 0);` to replace it outright.
- The loop body uses up `buf` but refills it in the same iteration,
  which is allowed.
- Because the loop reassigns `buf`, the checker forgets its length at
  the loop head. The invariant `used <= len(buf)` is what keeps
  `buf[used] = x` in bounds after the `if`.

## Why no garbage collector, and no data races

Each linear value has one owner at a time and is freed exactly once,
at a point the checker knows. So memory is managed by the program's
structure, as in C, but with a proof instead of discipline: no leaks,
no use-after-free, no double free, no GC pauses.

The same rule is what makes concurrency safe. In
[chapter 14](14-concurrency.md) you will `spawn` tasks and send arrays
between them over channels. Sending *moves* the array: the sender
loses it, the receiver owns it. Two tasks can never hold the same
array, so they can never race on it, and no locks are needed.

## When it goes wrong

One run of the checker on a file full of ownership mistakes:

```text
fn peek_first(batch: arr(int, n)) -> int requires n > 0 {
  let s = batch[0];
  free(batch);
  s
}

fn drop_it(b: &arr(int, n)) {
  free(b);
}

fn both(a: arr(int, n), b: &arr(int, m)) {
  free(a);
}

fn main() {
  let batch = arr_new(3, 1);
  println(peek_first(batch));
  println(batch[0]);
  let leak = arr_new(2, 0);
  let x = arr_new(2, 0);
  both(x, x);
}
```

```text
error: cannot move borrowed array 'b'
  --> own.tgn:8:8
  |
8 |   free(b);
  |        ^
  = 'b' is a '&' parameter: you may read it, but the caller still owns it
  = for an owned copy write slice(b, 0, len(b)); to take it over from the caller, declare 'b: arr(int, n)' without the '&'

error: 'batch' was already used up at line 17:22
  --> own.tgn:18:11
   |
18 |   println(batch[0]);
   |           ^
  = arrays, texts, files, records and recursive enums are linear: once freed, closed, matched, returned or passed by value, they are gone

error: array 'leak' is never freed
  --> own.tgn:19:7
   |
19 |   let leak = arr_new(2, 0);
   |       ^
  = owned arrays are linear: call free(leak), return it, or pass it on before it goes out of scope

error: 'x' is both moved and borrowed in this call
  --> own.tgn:21:8
   |
21 |   both(x, x);
   |        ^
  = the callee could free it while still reading the borrowed copy
```

(and a follow-up `'x' was already used up` for the second `x`.) The
fixes:

| Error | Fix |
|---|---|
| `cannot move borrowed array` | The function does not own it. Let the caller free it, or take it by value |
| `was already used up` | The value was moved. If the callee only needs to look, make its parameter `&arr(...)` so it borrows |
| `is never freed` | `free` it, return it or pass it on, on every path |
| `both moved and borrowed` | Pass two different arrays, or borrow both |
| `assigning to 'buf' would leak the array it holds` | `free(buf);` (or move it) before the assignment |
| `this 'let' shadows 'a' while it is still live` | Use up the old `a` first, or pick another name |

## Exercises

1. Change `peek_first` above so `main` can still use `batch` after the
   call. Which single character changes?
2. Write `fn reversed(a: &arr(int, n)) -> arr(int, n)` that returns a
   new reversed copy and leaves `a` alone, and use it in `main`.
3. Write `fn keep_positive(a: arr(int, n)) -> arr(int, m)` (an
   existential length `m`) that returns a new array of just the positive
   elements and frees `a`. Hint: count first, then copy, keeping a
   write position `w` with an invariant `0 <= w && w <= ...`.

<details><summary>Solution</summary>

1. Borrow instead of taking ownership: `batch: &arr(int, n)`, and drop
   the `free(batch);` inside.

2. and 3.:

```tygin
fn reversed(a: &arr(int, n)) -> arr(int, n) {
  let r = arr_new(n, 0);
  for i in 0..n {
    r[n - 1 - i] = a[i];
  }
  r
}

fn count_positive(a: &arr(int, n)) -> (c: int) ensures 0 <= c && c <= n {
  var c = 0;
  for i, x in a {
    if x > 0 {
      c = c + 1;
    }
  }
  c
}

fn keep_positive(a: arr(int, n)) -> arr(int, m) {
  let c = count_positive(a);
  let r = arr_new(c, 0);
  var w = 0;
  for i, x in a invariant 0 <= w && w <= c {
    if x > 0 && w < c {
      r[w] = x;
      w = w + 1;
    }
  }
  free(a);
  r
}

fn main() {
  let a = arr_new(5, 0);
  for i in 0..5 {
    a[i] = 2 * i - 3;  // -3 -1 1 3 5
  }
  let b = reversed(a);
  println(b[0]);
  free(b);
  let p = keep_positive(a);
  println(len(p));
  free(p);
}
```

```text
5
3
```

The `w < c` test in `keep_positive` is needed because the checker does
not know that the second loop finds exactly as many positive elements
as `count_positive` counted (that would need an invariant over the
contents). With the test, every write is proved in bounds anyway.

</details>

## What's next

[Chapter 6](06-enums-and-match.md) introduces enums, which can stand
for states and can be type indices, and `match`, whose coverage is
proved.

Reference: [Arrays](../language/arrays.md) (borrowing, `var` arrays),
[Loops](../language/loops.md), [Concurrency](../language/concurrency.md)
(why no data races).
