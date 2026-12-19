# Borrowed slices

Proposal for step 3.4 of [LLM_PLAN.md](LLM_PLAN.md): lend a part of an array or
text to a function without a copy. A view exists only as an argument of one
call, so no lifetimes are needed. Two related steps use the same machinery:
string literals as `&text` arguments, and a local name for a borrowed place.

## Decisions for you

1. **Spelling:** `f(a[i..j])` for any `&` array or text parameter. It is the
   notation of specifications. No `&` at the call, as for `f(a)` today.
   Default: **yes**.
2. **Views can be written through** when the parameter is an array, under the
   rule that applies to whole arrays today. Default: **yes**.
3. **Literals:** a `str` is accepted where a `&text` parameter is expected:
   `text_find(t, ",")`. Default: **yes**.
4. **Remove `text_is`**, since `text_eq(t, "GET")` then does the same.
   Default: **yes**.
5. **Borrowed local:** `let t = &v.data[i];`, read-only. The owner cannot be
   changed until the block ends. A separate, second step. Default: **yes**.
6. **Parallel loops** may lend a view of the iteration's own part. Default:
   **yes**.
7. **Views in records, as results or in `var`s** stay impossible. Default:
   **yes**; decide again if the evals show a need.

## The problem

Every search for a fixed string needs a text of its own. From
`examples/text_tools.tgn:63`:

```
let space = text_of(" ");
let r = text_join(words, space);
free(space);
```

`std/`, `examples/` and `apps/` have about 107 places that bind a literal this
way and free it later, and about 25 that do the same with `slice` (counted
with a pattern, not by the compiler). `word_end` in `std/json.tgn:577` does
both, two allocations to compare four bytes.

The other way out is to pass bounds along: `last_slash(out, keep, w)` in
`std/path.tgn:99`. Then every function exists for "a whole text" and for
"a part", or only for one of them. `std/order`'s `sort` sorts whole arrays, so
nobody can sort half of one.

Today's messages:

```
text_find(t, ",")       expected an array or record, found str
sum(a[0..5])            the slice 'a[0..5]' is a contents value for
                        specifications, not an array
let t = v.data[0];      cannot move an element out of the array 'v.data'
```

## The proposal

```
fn halfsort(a: &arr(int, n)) {
  let m = len(a) / 2;
  sort(a[0..m]);
  sort(a[m..len(a)]);
  assert in_order(a[0..m], m);
  assert in_order(a[m..len(a)], len(a) - m);
}

fn rows(a: &arr(int, n), w: int, h: int)
  requires 0 <= w && 0 <= h && w <= 100 && h <= 100 && n == w * h
  ensures forall k :: 0 <= k && k < n ==> a[k] == 7
{
  for y in 0..h
    invariant y * w <= n && forall k :: 0 <= k && k < y * w ==> a[k] == 7
  {
    assert (y + 1) * w <= h * w;
    fill(a[y * w..(y + 1) * w], 7);
  }
}

let c = text_find(t, ",");
if c >= 0 {
  let d = text_find(t[c + 1..len(t)], ",");
}
```

I built a throwaway prototype of array views and literals, about 70 lines, to
test this. All of the above verifies and runs with `std/order`, `std/text` and
the other callees unchanged. The first assert in `halfsort` needs nothing
from the user: the checker knows that sorting one half left the other alone.

## Exact rules

### Where a view may stand

- `x[i..j]` is an argument for a parameter `&arr(T, n)` or `&text(n)`. `x` is
  anything that can be lent today: a variable, a field `b.d`, an element
  `v.data[i]`, a row `g[y]`.
- `0 <= i && i <= j && j <= len(x)` is proved at the call. In a `checked fn` an
  unproved bound becomes a runtime check, as for `slice`.
- In the callee the parameter is an ordinary borrowed array of length `j - i`,
  with index 0 at `x[i]`. The callee can take a view of it again.
- Everywhere else the rules stay: `let p = a[i..j];`, a result, a field and a
  captured value are errors, and the message suggests `slice` for a copy. In
  specifications `a[i..j]` keeps its meaning.
- `spawn` takes no borrowed arguments, so no view reaches a task. Closures
  cannot capture borrowed values, so none keeps a view.

### Aliasing

Today a call may not get overlapping places when it may write one of them. That
check compares names. For views it also compares ranges:

| Call, where the callee may write the first | |
|---|---|
| `copy(a[0..m], a[m..2 * m])` | allowed: proved `m <= m` |
| `copy(a[0..3], a[2..5])` | error: "two views may overlap" |
| `copy(a[0..3], a)` | error: overlap, as today |
| `copy(a[0..i], a[j..n])` | needs `i <= j` from the facts |
| `copy(r.x[0..3], r.y)` | allowed: different fields |

- The goal is `j1 <= i2 || j2 <= i1`, or one view is empty. There is no runtime
  check for it in a `checked fn`: write an `if`. Views only read may overlap.
- Which parameters a function may write is known already (`writeSets`). A call
  through a function value counts as writing every array, as today.
- A view together with an element of the same array (`f(a[0..3], a[5])`) is an
  error if one is written and the element is borrowed. Lend `a[5..6]` instead.

### What the caller knows afterwards

Let `a` be lent as `a[i..j]` to a callee that may write it:

1. The caller gets fresh contents `a'`.
2. Cells outside the view are unchanged:
   `forall k :: k < i || j <= k ==> a'[k] == a[k]`.
3. The callee's `ensures` are assumed with its parameter replaced by the slice
   `a'[i..j]`, and `old(p)` by `a[i..j]`.

`bump(a[2..4])` with `ensures a[k] == old(a)[k] + 1` gives
`a[2]` and `a[3]` their new values and keeps `a[1]` and `a[4]`. The prototype
proves exactly that.

If the array is a record field, the record's invariant is proved again after
the call, as for `f(r.items)` today. A callee that only reads changes nothing.

### Literals

- An argument of type `str` for a parameter whose type is `&text(..)` is lent as
  a text. For a literal the length and bytes are known, as after `text_of`:
  `four("GET ")` fits a `&text(4)`.
- For other `str` values the length is measured at the call and unknown to the
  checker, as with `text_of(s)`.
- A generic `&T` parameter still takes a `str` as a `str`.
- Built-ins with borrowed texts follow the same rule: `text_eq(t, "GET")`,
  `append_text(out, ", ")`.

### Borrowed locals

```
let t = &v.data[i];        // an element, a field or a view
if text_starts_with(t, "#") { .. }
println(len(t));
```

- The right side is `&` and a place that holds a linear value. `&` is written
  because the line does not take ownership.
- `t` is read-only. To write, use the place itself.
- Until the end of `t`'s block, the variable at the root (`v`) cannot be
  written, moved, freed or assigned; reads are fine. A borrowed `match` on an
  element has this rule today (`matchElemWrites`).
- `t` cannot be returned, stored, captured by a closure or assigned to a `var`,
  and is never freed.

This also helps proofs. Each read of an element of a record array is a new
unknown value, so `if v[0].qty > 0 { half(v[0].qty) }` fails today ("cannot
prove: v[...].qty > 0"). With `let o = &v[0];` both reads name one value.

### Parallel loops

```
parallel for y in 0..h owns img[y * w..(y + 1) * w] {
  fill(img[y * w..(y + 1) * w], 7);
}
```

Today this is rejected because the body names `img` as a whole. The new rule:
a view of an owned array must be proved to lie inside one part that the
iteration owns. This is `inRegion` for a range instead of an index. The callee
must only compute, as any callee in a parallel loop.

## Why it is sound

- **Lifetime.** The view lives for one call. During it the caller cannot free
  or move the array: "moved and borrowed in this call" is an error today.
- **Bounds.** The callee proves its indices against `j - i`; the caller proved
  that those cells exist.
- **Stale facts.** A callee could be fooled only if a write through one
  parameter changed what it knows of another. The overlap goal excludes it.
- **The frame fact.** The callee can write only through its parameter, and only
  within its length. So the cells outside keep their values.
- **Borrowed locals.** Nothing writes or moves the root while the name is
  visible, so the pointer stays valid and the facts stay true.

## C representation

`&arr(T)` passes a struct by value: length, pointer, capacity. A view is
another such struct, and the callee is compiled as before:

```c
fill((tl_arr_int){ .len = j - i, .data = a.data + i }, 7);
```

Capacity is used only to grow an owned array, and a borrowed one never grows.

**The zero after a text.** A `tl_text` promises `data[len] == 0`, and the
built-ins that call the operating system (`open_read`, `mkdir`, `get_env`,
`connect_tcp`, ...) rely on it, as do `extern fn`s with a `&text` parameter. A
view in the middle of a text breaks the promise. All built-in uses go through
`cstr` in `internal/cgen/text.go`, with one more place for process arguments.
There:

- If `data[len]` is 0, pass the pointer. This byte can always be read: it is a
  later byte of the same text or its final zero.
- Otherwise make a terminated copy for the duration of the call.

`extern fn` calls get the same treatment, so the rule in
[the FFI page](docs/language/ffi.md) stays true. Pure Tygin code does not look
at the byte.

A literal is `{ 5, (uint8_t *)"hello" }`. It is never written, because texts
are immutable.

## Other features

- **Generics:** `&arr(T, n)` works for every `T`; `sort(a[0..m])` uses the same
  instance as `sort(a)`. An `arr(text)` can be lent in part: `v[1..n]`.
- **Arrays of rows:** the lengths of rows are known through a view. For writes
  into rows through a view, the first version forgets the contents of all rows
  and keeps their lengths.
- **Loops:** a loop that lends `a[i..j]` to a writing callee forgets `a` except
  for its invariant, as for `f(a)`.
- **Formatter, LSP:** `a[i..j]` exists; `&` after `let x =` is new. Hover on a
  view shows its type, `&arr(int, j - i)`.

## Cost

- **Solver:** in the prototype, the file with all examples above plus a nested
  view, `bump` and `copy` needed 43 obligations and 0.4 s including startup.
  The encoding of slices in specifications (`internal/static/seg.go`) is used
  as it is. A callee whose `ensures` contains a multiset of its parameter can
  make a *failing* proof end in "gave up" instead of a counterexample;
  that is known for `mset(a[i..j], n)`.
- **Run time:** a view saves the copy and its allocation. Measured with
  `tygin bench` on a busy machine, so only roughly: making and freeing a
  one-byte needle costs about 15 ns, and reading 8-byte cells through `slice`
  took 1.3 to 1.8 times as long as reading them by index.
- **Compiler:** more than the prototype's 70 lines, which leave out rows,
  terminators, checked fns and parallel loops.

## Rejected

- **A view type (`slice[T]`, `&[T]`)** that can be stored and returned. It needs
  lifetimes in types. It would also
  split libraries into functions for arrays and functions for views.
- **Reference counts for texts.** A cost on every text.
- **Texts without the final zero.** Every `open_read` would copy its path.
- **A borrowed local until its last use,** as in Rust. Blocks are simpler to
  explain, and `{ }` shortens one.
- **Implicit borrowing in `let t = v.data[i];`.** `let t = v;` moves.

## Implementation steps

1. **Literals.** Done (`internal/check/lend.go`, `Node.AsText`;
   [docs](docs/language/text-and-files.md#a-str-where-a-text-is-borrowed)).
   `borrowIn` (`internal/check/infer.go`) and the text built-ins
   (`check/text.go`) accept a `str` for a text; mark the node; `cgen.go` prints
   the struct. Replace needles in `std/`, `examples/`, `docs/` and the skill,
   and delete `text_is`.
2. **Reading views.** `borrowIn` takes a `SliceE`: prove the bounds, give length
   `j - i` and contents `static.Seg(data, i, j)`. Add `SliceE` to `rootVar`,
   `placePath` (`linarr.go`) and `walkRun` (`effects.go`). Terminators in
   `cstr`, `tl_argv_texts` and extern calls.
3. **Writing views.** `noOverlap` and `writtenArgs` (`slots.go`): ranges, the
   new contents with the frame (`assumeSame`), fields, rows, invariants.
   `writableArg`, `assignedIn` and `computeWrites` follow from `rootVar`.
4. **Checked fns:** an `RTCheck` mark on `SliceE`, and the test in
   `cgen/gradual.go`.
5. **Parallel loops:** a range version of `inRegion` (`parallel.go`).
6. **Borrowed locals:** parse `let x = &place;`; a binding that is `borrowed`
   and `view` with `loan` set to the root; at the end of the block, reject
   writes to the root since the `let` (`fs.wrote`, `fs.consumed`, assignments).

## Tests

- `examples/borrowed_slices.tgn`: the examples above.
- `tests/fail/`: each row of the aliasing table that is an error, a view out of
  bounds, a stored, returned, captured and spawned view, a claim about a cell
  the callee may have changed, a write to the owner of a borrowed local.
- A view as a path for `open_read` and as an argument of an `extern fn`, in the
  middle and at the end of a text, under ASan.
- Empty views; a view of a view; views of fields, rows and `arr(text)`.
- `parallel for` that lends its part, under TSan; one that lends a neighbour's
  cell is rejected.
