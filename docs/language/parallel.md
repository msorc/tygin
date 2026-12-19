# Parallel loops

`parallel for` runs the iterations of a loop on every core and leaves
exactly the bits that the ordinary loop would leave, floats included,
whatever the number of threads (float `+` and `*`
[reductions](#reductions) are the same for any number of threads but
grouped differently from the ordinary loop). The checker proves that no iteration can
see or disturb another one. So there are no locks, no data races, and no
tasks or channels to set up.

```tygin
import "std/vec3f"

// The normal of each triangle of an index buffer.
fn normals(v: &arr(vec3f, nv), idx: &arr(u32, 3 * nt), out: &arr(vec3f, nt))
  requires nt <= 1_000_000_000
  requires forall k :: 0 <= k && k < 3 * nt ==> idx[k] < nv
{
  parallel for t in 0..nt owns out[t] {
    let a = v[idx[3 * t]];
    let b = v[idx[3 * t + 1]];
    let c = v[idx[3 * t + 2]];
    out[t] = vec3f_cross(b - a, c - a);
  }
}

fn main() {
  let v = arr_new(3, vec3f_zero());
  v[1] = vec3f_new(1.0f32, 0.0f32, 0.0f32);
  v[2] = vec3f_new(0.0f32, 1.0f32, 0.0f32);
  let idx = arr_new[T = u32](3, 0);
  idx[1] = 1;
  idx[2] = 2;
  let out = arr_new(1, vec3f_zero());
  normals(v, idx, out);
  println(out[0].z);  // 1.0
  free(v);
  free(idx);
  free(out);
}
```

More examples are in
[`examples/parallel.tgn`](../../examples/parallel.tgn): particles, image
rows, a sum in blocks, and parts read from a table; and in
[`examples/parallel_reduce.tgn`](../../examples/parallel_reduce.tgn):
[reductions](#reductions).

Use it when iterations do not need each other and there is a lot of
work. Use [tasks and channels](concurrency.md) when the jobs differ, wait
for something, or hand values to each other.

## `owns`

`owns` says which part of which array each iteration may touch. A loop
needs it unless it only computes a [reduction](#reductions). A part is one element or a range:

```tygin
parallel for i in 0..n owns a[i] { .. }
parallel for y in 0..h owns img[y * w..(y + 1) * w] { .. }
parallel for i in 0..n owns w.pos[i], w.vel[i] { .. }  // fields of a record
parallel for k in 0..n owns a[p[k]] { .. }             // p has no duplicates
```

Two things are proved about it, for all iterations at once:

- every part lies **inside the array** (for a range, `0 <= lo <= hi <=
  len(a)`);
- **no two iterations own the same cell**, also across the parts of one
  array in different places of the clause.

The index can be any expression over the counter and values that the loop
does not change, as in a contract. For `a[p[k]]` the caller has to know
that `p` has no duplicates (`requires forall i, j :: 0 <= i && i < j && j
< n ==> p[i] != p[j]`). An error shows two iterations that collide:

```text
error: two iterations may own the same cell: 'owns a[i..i + 2]'
  = iterations 'i' and 'other i' run at the same time, so what they own must not overlap
  = cannot prove: i + 2 <= other i || other i + 2 <= i
  = counterexample: i = 0, other i = 1
```

`owns g[y]` on an array of arrays gives the iteration the whole row `y`.
A part of one row cannot be owned (`g[0][i]`); borrow the row in a
function and loop there.

## What an iteration may do

- **Its own parts**: read and write them, and lend an element to a `&`
  parameter (`f(g[y])`, `f(a[i].items)`), or swap it with `replace(a, i,
  v)`. That each index is in the part is proved,
  for reads too: `a[i - 1]` may already have been written by another
  iteration, or not. To read neighbours, write into a second array.
- **A range of its own part**: lend it as a [view](arrays.md#lending-a-part-aij),
  `fill(img[y * w..(y + 1) * w], 7)`. It is proved to lie inside one part
  ("this part of 'img' may reach elements of another iteration").
- **The owned array as a whole**: only `len(a)`. `f(a)` is an error, since
  `f` could read the rest.
- **Everything else from outside the loop**: read it. Nothing outside can
  be assigned, written or used up, not even a ghost var, except a
  [reduction](#reductions)'s var through its update.
- **Its own locals**: anything, allocating included. What it allocates it
  must use up.
- `continue` ends the iteration. `break` and `?` are errors: other
  iterations are already running.

The body, and everything it calls, may **only compute**. It cannot print,
read input, use files, sockets or channels, start a task, wait, read a
clock, draw random numbers, `expect`, call a function value or
a trait object's method, or call C, except for an extern fn that [says it
is safe](ffi.md#c-in-parallel-loops-parallel). Calls are followed through
functions, operators and trait impls:

```text
error: a parallel loop may only compute, but it calls 'area[disk]', which prints ('println')
```

A function called from the body may contain a parallel loop; it then runs
on that iteration's thread. A parallel loop cannot stand directly inside
another one, or in a closure.

In a [`checked fn`](gradual.md) the runtime checks work as usual and stop
the program, and so do `abort` and `todo`. If several iterations fail, which one the message names can
differ from run to run. `owns` is always proved.

## What is known after the loop

A parallel loop has no `invariant`: there is no "so far". Say with
`ensures` what one iteration does. It is proved at the end of the body
(and at each `continue`), and after the loop it holds for every iteration:

```tygin
fn squares(a: &arr(int, n))
  requires n <= 1000
  ensures forall k :: 0 <= k && k < n ==> a[k] == k * k
{
  parallel for i in 0..n owns a[i] ensures a[i] == i * i {
    a[i] = i * i;
  }
}
```

- In the body and the `ensures`, **`old(a)` is `a` when the loop
  started**: `ensures p[i].alive == old(p)[i].alive`. (In a function's own
  `ensures` it is still `a` on entry.)
- At its start an iteration finds its own part as it was before the loop.
  About the rest of the array it knows nothing but the length, so an
  `ensures` can only speak of the part.
- Without an `ensures`, the contents are unknown afterwards, as after an
  ordinary loop without an invariant. What lies **below the first part and
  above the last** is known to be unchanged if the parts follow each other
  in order. Cells **between** the parts are not (`owns a[2 * i]` says
  nothing about the odd cells). Lengths never change.
- An array inside a record can be owned unless the record's invariant, or
  that of a record around it, speaks of its contents.

## Reductions

`reduce s with op` lets every iteration add to a `var` declared before
the loop: a sum, a count, a minimum, a maximum, an "all" or an "any".
The result is the same with any number of threads, floats included.

```tygin
fn dot(a: &arr(float, n), b: &arr(float, n)) -> float {
  var s = 0.0;
  parallel for i in 0..n reduce s with + {
    s += a[i] * b[i];
  }
  s
}

fn count_above(a: &arr(int, n), t: int) -> (c: int)
  requires n <= 1_000_000_000
  ensures 0 <= c && c <= n
{
  var c = 0;
  parallel for i in 0..n reduce c with + ensures 0 <= c && c <= 1 {
    if a[i] > t {
      c += 1;
    }
  }
  c
}

fn main() {
  let a = arr_new(1000, 0.5);
  let b = arr_new(1000, 2.0);
  let c = arr_new(1000, 0);
  c[7] = 3;
  println(dot(a, b));          // 1000.0
  println(count_above(c, 0));  // 1
  free(a);
  free(b);
  free(c);
}
```

| Operator | On | Update in the body |
|---|---|---|
| `+` | int, u64, float, f32 | `s = s + e`, `s += e` |
| `*` | float, f32 | `s = s * e`, `s *= e` |
| `min`, `max` | int, u64, float, f32 | `s = min(s, e)`, `s = max(s, e)` |
| `&`, `\|`, `^` | int, u64 | `s = s & e`, `s &= e`, ... |
| `&&`, `\|\|` | bool | `s = s && e`, `s = s \|\| e` |

Several vars are separated by commas: `reduce lo with min, total with
+`. A loop may have `reduce` without `owns`, or both.

- In the body, **`s` is the iteration's own share**. It starts at the
  operator's identity (0, 1, the largest or smallest value, `true` or
  `false`; `-0.0` for a float sum), and the body may only update it in
  the form above, with an `e` that does not mention `s`, as often as it
  likes, in branches and inner loops too. Reading it otherwise is an
  error: at run time it is only the share. In an `assert`, an inner
  loop's `invariant` and the loop's `ensures`, `s` means the share.
- `min` and `max` are those of [`std/order`](generics.md#bounds) (`b`
  unless `b < a`), built into the reduction: no import is needed.
- `s` must be a plain `var`: not a `nat` or `u8` one (declare `var s:
  int = ...`), not a ghost, not of a type parameter. `*` on ints is
  not offered: a product overflows too easily to be proved.

### What it computes

The range is cut into blocks of the same size, the smallest power of two
that makes at most 4096 of them. Each block combines its iterations'
shares in index order, starting from the identity; then the blocks'
results are combined in pairs of neighbours, those in pairs, and so on;
and last the var's value before the loop with that. Blocks and tree
depend only on the number of iterations, not on the threads, so the
result is the same on every run and machine. For `+` and `*` on floats
it may still differ from the ordinary loop's: the additions are grouped
differently, so they round differently. With NaNs, float `min` and
`max` give what `std/order` gives for that grouping.

### What is proved and what is known

An int or u64 `+` is proved not to overflow **for any grouping**, also
in a `checked fn`: with `n` iterations, `n * share` and `s + n * share`
(`s` before the loop) must fit, for every iteration's share. Then every
partial sum does too. Bound the inputs and the count with `requires`,
or the share with the loop's `ensures`:

```text
error: the sum in 's' may overflow int64
  = cannot prove: n * share >= -9223372036854775808 && ... && s + n * share <= 9223372036854775807
  = counterexample: n = 2, s = 0, share = 4611686018427387905
```

After the loop the loop's `ensures` hold for every iteration, with `s`
there meaning that iteration's share. On an empty range `s` keeps its
value (but for floats nothing is known). Besides:

| Operator | Known of `s` after the loop |
|---|---|
| int, u64 `+` | between `s + n * L` and `s + n * H` (`s` before the loop) for each bound `L <= s` and `s <= H` (also `<`, `==`) that a conjunct of an `ensures` states of the share; `L` and `H` may not mention the counter, `s` or an owned array |
| int, u64 `min`, `max` | at most (at least) its old value and every share, and equal to one of them |
| `&&`, `\|\|` | exactly: the old value and all shares (and any share) |
| floats, `*`, `&`, `\|`, `^` | only its type |

So `count_above` above proves `c <= n` from the share's `0 <= c && c <=
1`, and a maximum states its share:

```tygin
fn largest(a: &arr(int, n)) -> (m: int)
  requires n > 0
  ensures forall k :: 0 <= k && k < n ==> a[k] <= m
{
  var m = a[0];
  parallel for i in 0..n reduce m with max ensures m == a[i] {
    m = max(m, a[i]);
  }
  m
}

fn main() {
  let a = arr_new(10, 1);
  a[4] = 9;
  println(largest(a));  // 9
  free(a);
}
```

More in [`examples/parallel_reduce.tgn`](../../examples/parallel_reduce.tgn),
whose test writes the blocks and the tree out as an ordinary loop and
gets the same bits.

For a reduction that is none of these (a histogram, a sum of records),
give each block an element of an array and combine them after the loop:

```tygin
let part = arr_new(blocks, 0.0);
parallel for b in 0..blocks owns part[b] {
  part[b] = sum_block(a, b);
}
var total = 0.0;
for s in part { total = total + s; }
```

## How it runs

The body becomes a C function over a range of iterations, with an ordinary
loop inside that the C compiler can vectorize. A pool of threads runs the
ranges:

- The loop **starts alone**. After 5 microseconds it estimates the rest
  from its own speed, and only wakes as many helpers as pay off: one per 10
  microseconds of remaining work. A short loop never touches the pool, so
  making it parallel costs less than a microsecond.
- Iterations may **differ in cost**. Each thread takes a share of what is
  left, about 2 to 100 microseconds of work at a time, and wakes more
  helpers when the rest turns out to take longer than estimated. A few
  expensive iterations right after many that take nanoseconds may still
  end up on one thread: give such a loop larger iterations, or put the
  expensive ones first.
- The pool has **one thread for each CPU the process may use**, the caller
  included. `TYGIN_WORKERS=N` changes that; with 1 every loop runs on the
  caller. The threads start at the first loop that wants help, and sleep
  between loops without using any CPU time.
- Helpers have stacks as large as `main`'s (`TYGIN_STACK`).
- In a program with [tasks](concurrency.md) the pool comes on top of the
  tasks' workers. **One loop at a time** gets help; a loop that another
  task starts meanwhile runs alone. The task waits for its loop and keeps
  its worker.

How much it helps depends on the work. On 16 cores (32 threads), the
normals above take, in microseconds (best times):

| Triangles | `for` | `parallel for` |
|---|---|---|
| 1,000 | 3 | 3 |
| 10,000 | 35 | 19 |
| 100,000 | 364 | 59 |
| 1,000,000 | 3671 | 248 |
| 4,000,000 | 14796 | 4935 |

The last row is limited by the memory, not by the cores. Loops that
compute more per element scale further.

## Limits

- Reductions only of ints, u64s, floats, f32s and bools with the
  operators above; no `rev` or `step` (compute the index), no lists, no
  parallel loops in closures or directly inside each other.
- A view must lie inside *one* part that the iteration owns, also when two
  of its parts are neighbours.
- A fact about rows of a flat array, `a[y * w + x] == ..`, rarely helps to
  prove one about `a[k]`. State results by row, as `a[y * w + x]`.
- A proof about `y * w + x` sometimes needs a hint, like `assert y * w + x
  < (y + 1) * w;`.
