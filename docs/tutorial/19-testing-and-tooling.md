# 19. Testing and tooling

**Goal:** test what the solver cannot see, split a program into files,
keep it formatted, get help from your editor, debug the compiled
program, and keep checking fast.

Proofs cover a lot, but not everything: float results, C functions,
input, output. Tests cover the rest. This chapter is the practical
toolbox around the language.

## `test fn`

A test is a function marked `test`, written next to the code it tests:

```tygin
import "std/order" as order

// The smallest and the largest element.
fn range(a: &arr(int, n)) -> (lo: int, hi: int)
  requires n > 0
  ensures lo <= hi
{
  var lo = a[0];
  var hi = a[0];
  for x in a invariant lo <= hi {
    lo = order.min(lo, x);
    hi = order.max(hi, x);
  }
  (lo, hi)
}

// 'checked': the sum may overflow, so it is tested at run time.
checked fn mean(a: &arr(int, n)) -> float requires n > 0 {
  var s = 0;
  for x in a {
    s = s + x;
  }
  to_float(s) / to_float(n)
}

fn sample() -> arr(int, 4) {
  let a = arr_new(4, 0);
  a[0] = 3;
  a[1] = -2;
  a[2] = 9;
  a[3] = 4;
  a
}

fn main() {
  let a = sample();
  let (lo, hi) = range(a);
  println(f"{lo}..{hi}, mean {mean(a)}");
  free(a);
}

test fn range_of_sample() {
  let a = sample();
  let (lo, hi) = range(a);
  expect_eq(lo, -2);
  expect_eq(hi, 9);
  free(a);
}

test fn range_of_one() {
  let a = arr_new(1, 7);
  let (lo, hi) = range(a);
  assert lo <= hi;  // proved: costs nothing at run time
  expect(lo == 7 && hi == 7);
  free(a);
}

test fn mean_of_sample() {
  let a = sample();
  expect_eq(mean(a), 3.5);
  free(a);
}
```

```sh
$ tygin run stats.tgn
-2..9, mean 3.5
$ tygin test stats.tgn
ok range_of_sample
ok range_of_one
ok mean_of_sample
3 passed
$ tygin test stats.tgn -run mean -v
ok mean_of_sample
1 passed
```

The rules:

- A test takes no parameters and cannot be called. It returns nothing, or
  a `result` or `option`: `test fn t() -> result[unit, E] { .. Ok(()) }` can
  use `?`, and an `Err` fails it and is printed. It is **verified like any function**: indices, linearity (free what you
  allocate), termination. `tygin check` and `run` verify tests too, but
  `run` and `build` leave them out of the binary.
- `expect(cond)` and `expect_eq(got, want)` check at run time.
  `expect_eq` takes ints, bools, floats, strs, records or enums, and
  prints both values on a mismatch.
- **Prove what you can, test what you cannot.** `assert lo <= hi` is
  checked once, at compile time, for all inputs; `expect_eq(mean(a),
  3.5)` is needed because the solver knows only bounds of rounding, not
  the exact result of a float sum.
- Each test runs in its own process, so a test that crashes, deadlocks
  or hits a runtime check (exit 4, [chapter 17](17-gradual-verification.md))
  fails only itself. `-timeout` (default one minute) bounds each test.
  Tests may spawn tasks, use channels and call `extern fn`s.
- `-run RE` picks tests by a regular expression; `-v` shows the output
  of passing tests too. The exit status is 1 if any test fails.

A failure says where, and what was expected:

```text
FAIL range_of_sample
    test 'range_of_sample' failed at stats.tgn:45:3: expected 8, got 9
ok range_of_one
ok mean_of_sample
2 passed, 1 failed
```

## Imports

A program can span several files. `import` lines go at the top:

```
import "lib/geometry"      // lib/geometry.tgn, relative to this file
import "std/vec"           // the standard library, from anywhere
import "std/order" as order // qualified: order.min, order.max
```

- A plain import brings every top-level declaration of the file into
  one shared namespace. Imports are not transitive: a file imports
  every module whose names it writes. Each file is loaded once, cycles and duplicate names are errors.
- `as name` keeps the file behind a prefix: `order.min(...)`, `geo.point`,
  `geo.Circle` in a `match`. Your own names never clash with the file's,
  which is why `stats.tgn` above could define its own `range` or `max`.
- `std/...` names the standard library embedded in the `tygin` binary:
  `vec`, `map`, `set`, `deque`, `hashmap`, `hash`, `order`, `mset`,
  `json`.
- A file without `fn main` is a library: `tygin check lib.tgn` checks it
  on its own, and it is checked again as part of every program that
  imports it. Its `test fn`s run only when you name it to `tygin test`.

## `tygin fmt`

There is one canonical layout, and the formatter writes it:

```sh
$ tygin fmt -check ugly.tgn   # lists files that would change, exit 1
ugly.tgn
$ tygin fmt ugly.tgn          # rewrites in place
```

turns

```
fn clamp(x:int,lo:int,hi:int)->(r:int) requires lo<=hi ensures lo<=r&&r<=hi {
    if x<lo {lo} else if x>hi {hi} else {x}
}
```

into

```tygin
fn clamp(x: int, lo: int, hi: int) -> (r: int)
  requires lo <= hi
  ensures lo <= r && r <= hi
{
  if x < lo { lo } else if x > hi { hi } else { x }
}
```

The formatter only moves whitespace and comments, never changes the
program, and is idempotent. Short constructs you wrote on one line stay
on one line if they fit in 80 columns; a header that does not fit gets
one clause per line, as here. Run `tygin fmt -check` in CI.

## The language server

`tygin lsp` speaks the Language Server Protocol on stdin and stdout. Any
editor that can start a server from a command works; for Neovim 0.11:

```lua
vim.filetype.add({ extension = { tgn = "tygin" } })
vim.lsp.config("tygin", { cmd = { "tygin", "lsp" }, filetypes = { "tygin" }, root_markers = { ".git" } })
vim.lsp.enable("tygin")
```

(VS Code, Helix and Emacs setups are in [Tooling](../tooling.md#language-server).)
What you get:

- **Diagnostics as you type**, with the notes and counterexample of each
  error. Checks are debounced, so a burst of typing costs one check.
- **Hover on a local** shows the type the checker inferred and the facts
  it knows there. In

  ```
  fn f(a: &arr(int, n), k: nat) -> int requires k < n {
    let j = k + 1;
    a[k] + j
  }
  ```

  hovering over `j` in the last line shows `j: int(j)` and *known here:
  `j == k + 1`*. This is the fastest way to see why a proof fails: hover
  over the variables in the failing goal and read what the checker
  knows. Hover on a function, type or variant shows its declaration.
- **Go to definition** and **find references**, across imported files,
  for functions, types, variants, fields, parameters and locals (scoped
  by block, so a shadowing `let` is a different symbol).
- **Rename**, checked before it is applied: the server reloads the
  program with the edit and refuses a new name that would clash with or
  capture another one. It keeps the `order.` of qualified uses and
  refuses built-ins and std names.
- **Quick fixes** for common diagnostics: insert `free(a);` (or
  `close_file(f);`) for a value that is never used up, replace a
  misspelt name with a close one, and add an `invariant` skeleton to a
  `while` loop whose index may be out of bounds.
- **Completion** of locals with their types, declarations, fields after
  `v.`, and the declarations of a qualified import after `order.`.
- Formatting, document outline and workspace symbols.

## Looking at the C: `tygin emit-c`

`tygin emit-c prog.tgn` prints the C that `build` compiles. It is the
place to confirm that proofs really are erased:

```
fn get(a: &arr(int, n), i: int) -> int requires 0 <= i && i < n = a[i]
```

becomes

```c
static int64_t tf_get(tl_arr_int v_a_1, int64_t v_i_2) {
	return v_a_1.data[v_i_2];
}
```

No bounds check, no trace of the `requires`. In a checked fn, the
unproved operations show up as `tl_check_` calls, which `tygin audit`
lists by source line ([chapter 17](17-gradual-verification.md)).

## Debugging with `-g`

`tygin build -g` (and `run -g`, `emit-c -g`) compiles with `-g -O0` and
`#line` directives, so a debugger shows Tygin source:

```sh
$ tygin build -g stats.tgn -o stats
$ gdb -batch -ex 'break stats.tgn:11' -ex run -ex bt -ex 'info locals' ./stats
Breakpoint 1, tl_range (v_a_1=...) at stats.tgn:11
11	    lo = order.min(lo, x);
#0  tl_range (v_a_1=...) at stats.tgn:11
#1  0x0000555555557fcd in tf_main () at stats.tgn:36
...
v_x_6 = 3
v_lo_2 = 3
v_hi_3 = 3
```

Breakpoints, stepping and backtraces use `.tgn` files and lines. Local
names are the generated C names: `v_lo_2` is `lo`, `tl_range` is
`range`. A statement is one C line, so `step` and `next` move statement
by statement.

## Checking fast: the proof cache and `-j`

Every proof obligation is a query to Z3. Two things keep re-checking
cheap:

- **The proof cache.** Answers are stored on disk, keyed by the query
  itself (with variables renamed canonically), by default under your
  user cache directory (`~/.cache/tygin/smt` on Linux). An unchanged
  function costs nothing on the next check:

  ```text
  $ tygin check examples/permutation.tgn
  ok: examples/permutation.tgn verified with 1 imported file(s) (132 proof obligations sent to the solver)
  $ tygin check examples/permutation.tgn
  ok: examples/permutation.tgn verified with 1 imported file(s) (0 proof obligations sent to the solver)
  ```

  `TYGIN_CACHE=/some/dir` moves it, `TYGIN_CACHE=off` disables it (to
  time the solver, or to rule out the cache when something looks odd).
  Solver timeouts are never cached.
- **Parallel checking.** Function bodies are checked in parallel, one per
  CPU by default, with a pool of Z3 processes. `-j N` sets the number;
  `-j 1` checks one declaration at a time, which makes the order of
  slow proofs easy to follow.

If checking is slow, the culprit is almost always one function with a
quantifier-heavy invariant or nonlinear arithmetic: see "Keeping proofs
fast" in [chapter 15](15-specifications.md#keeping-proofs-fast).

## When it goes wrong

A test is verified like any function, so a leak in a test is a compile
error, not a test failure:

```
test fn leaks() {
  let a = arr_new(2, 0);
  expect_eq(a[1], 0);
}
```

```text
error: array 'a' is never freed
  --> t.tgn:2:7
  |
2 |   let a = arr_new(2, 0);
  |       ^
  = owned arrays are linear: call free(a), return it, or pass it on before it goes out of scope
```

Forgetting the prefix of a qualified import:

```text
error: 'min' is declared in std/order.tgn, which is imported as 'order'
  --> stats.tgn:11:10
   |
11 |     lo = min(lo, x);
   |          ^
  = write 'order.min'
```

A misspelt standard module lists the real ones:

```text
error: unknown standard library module "vecs"
  --> app.tgn:1:1
  |
1 | import "std/vecs"
  | ^
  = available: deque, hash, hashmap, json, map, mset, order, set, vec
```

## Exercises

1. Add a test `range_of_negatives` for an array of three negative
   numbers, and run only it with `-run`.
2. Write `median3(a: int, b: int, c: int) -> int` with an `ensures` that
   says the result is one of the three and lies between the others.
   Which `expect_eq`s are still worth writing once the `ensures` is
   proved?
3. Build `stats.tgn` with `-g`, put a breakpoint in `mean`, and print `s`
   at each iteration.

<details><summary>Solution</summary>

```tygin
fn median3(a: int, b: int, c: int) -> (m: int)
  ensures m == a || m == b || m == c
  ensures (a <= m || b <= m || c <= m) && (m <= a || m <= b || m <= c)
  ensures a <= b && b <= c ==> m == b
{
  if a <= b {
    if b <= c { b } else if a <= c { c } else { a }
  } else {
    if a <= c { a } else if b <= c { c } else { b }
  }
}

fn main() {
  println(median3(5, 1, 3));
}

test fn median_of_sorted() {
  let m = median3(1, 2, 3);
  assert m == 2;  // proved by the third ensures: no runtime check needed
}

test fn median_of_unsorted() {
  // not covered by the ensures: test it
  expect_eq(median3(5, 1, 3), 3);
  expect_eq(median3(2, 9, 4), 4);
}

test fn median_of_negatives() {
  expect_eq(median3(-3, -9, -1), -3);
}
```

```sh
$ tygin test median.tgn -run negatives
ok median_of_negatives
1 passed
```

Exercise 1, added to `stats.tgn` and run with `tygin test stats.tgn -run
negatives`:

```
test fn range_of_negatives() {
  let a = arr_new(3, -4);
  a[1] = -10;
  let (lo, hi) = range(a);
  expect_eq(lo, -10);
  expect_eq(hi, -4);
  free(a);
}
```

The proved `ensures` makes tests about sorted inputs redundant; the
unsorted cases are only partly pinned down by the contract, so they
still deserve `expect_eq`. For exercise 3: `tygin build -g stats.tgn -o
stats`, then `gdb -ex 'break stats.tgn:20' -ex run ./stats` and
`print v_s_...` (the name `info locals` shows) after each `continue`.

</details>

## What's next

[Chapter 20](20-capstone.md) puts it all together in a verified
key-value store served over TCP. Reference: [Tooling](../tooling.md).
