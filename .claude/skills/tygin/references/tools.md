# Commands, tests, audit, debugging

The compiler is `tygin` on PATH; inside the Tygin repository build it with `go
build -o tygin ./cmd/tygin`. It needs `z3` beside it or on PATH, and `cc` (gcc
or clang).

| Command | What it does |
|---|---|
| `tygin init [DIR]` | start a project: `tygin.pkg`, `main.tgn` with a test, `.gitignore` and this skill; files that exist are kept. `tygin init -service [DIR]` writes a whole REST service over SQLite in place of `main.tgn`. `tygin init -skill` updates only the skill |
| `tygin doc [MODULE] [NAME]`, `tygin doc -search WORDS` | signatures, contracts and comments of std, of your own file (`tygin doc lib/x.tgn`) or of a package |
| `tygin check [-json] [FILE...]` | prove; without a file, the package of `tygin.pkg`. `-j N` parallel, `-stability 5` finds slow and brittle proofs |
| `tygin run FILE [-- ARGS]`, `tygin build FILE [-o OUT]` | compile with `cc -O2`; `-g` builds for gdb/lldb with breakpoints on `.tgn` lines. `--cflags`, `--ldflags`. `--hardened` (also for `test`, `bench`, `emit-c`) tests indices, views, divisors and `match`es at run time although they are proved: for programs that take input from strangers or call C; it slows vectorized loops. `build -target linux/arm64` (`linux/amd64`, `darwin/arm64`, `windows/amd64`) builds for another platform with `$CC`, a cross compiler or `zig`; for Windows, sockets, TLS, child processes, signals and `chmod` are errors |
| `tygin test [FILE...] [-run RE] [-v] [-json]` | verify, then run each `test fn` in its own process |
| `tygin bench FILE [-run RE] [-time 1s]` | time each `bench fn` |
| `tygin audit FILE...` | what the program relies on beyond proofs |
| `tygin trace PROGRAM [LOG]` | functions and lines of the `tygin: trace ...` line that a built program prints when it stops (`run` and `test` show them at once) |
| `tygin mutate [-run RE] [-proofs] [-json] [FILE...]` | small changes to the code that no contract or test notices |
| `tygin fmt [-check] FILE...` | format in place; `-check` lists files that would change |
| `tygin emit-c FILE` | the generated C |
| `tygin emit-derive FILE` | the impls that `derive Json` lines stand for |
| `tygin pkg get\|tidy\|verify` | versioned packages: [modules.md](modules.md) |

`--no-color` gives plain diagnostics. The overflow flags are in
[integers.md](integers.md#overflow).

## Unfinished code: todo

`todo("why")` fits where a value of any type is expected, so a program can be
checked with bodies missing: `fn f(a: &arr(int, n)) -> arr(int, n) {
todo("f") }`. `tygin check` counts the todos left; at run time one stops the
program. Write the contracts first, check that the callers verify against them,
then fill in the bodies one by one.

## Tests

```tygin
fn half(x: int) -> (r: int) ensures r == x / 2 = x / 2

fn main() {
  println(half(8));
}

test fn half_rounds_toward_zero() {
  expect_eq(half(7), 3);
  expect(half(-7) == -3);
  let h = half(10);
  assert h == 5;  // from the contract: proved, costs nothing at run time
}

bench fn halves() {
  let k = black_box(1000);  // a value neither the checker nor -O2 knows
  var last = 0;
  for i in 0..k {
    last = half(i);
  }
  black_box(last);
}
```

- A test prints `ok name` or `FAIL name`; `tygin test` exits 1 on a failure. It
  takes no parameters, cannot be called, and is verified like any
  fn: free what it allocates. `run` and `build` ignore tests; `main` is
  optional for `tygin test`. It returns unit, or a `result`/`option` so that it
  can use `?`: `test fn t() -> result[unit, E] { .. Ok(()) }`; an `Err` or
  `None` fails it, and the error is printed.
- `expect_eq(got, want)` compares ints, bools, floats, strs, enums and records;
  two texts: `expect(text_eq(a, b))`, with a literal `expect(text_eq(a, "x"))`.
- Test what the solver cannot know: floats, `extern fn` results, input, and
  that a contract says what you meant. `assert` in a test that a caller learns
  the fact it needs from `ensures`.
- A `bench fn` repeats its body until the time is used and prints `ns/op`. Pass
  the result of the work to `black_box(x)` (int, bool or float) and write
  constant inputs as `black_box(1000)`; the checker then knows nothing about the
  value, so guard preconditions with an `if`. Array loops vectorize by default;
  a float sum does not (keep four running sums), nor does int `/` (use `>>`).

## Audit

`tygin audit` lists by line:

| Kind | Meaning |
|---|---|
| `runtime` | a check left in a `checked fn` or `trusted fn` |
| `abort` | calls of `abort`: the program stops there |
| `trusted` | `trusted fn` and `assume` |
| `axiom`, `extern` | facts that nothing proves; contracts of C functions |
| `overflow` | a file or flag that turns overflow errors off |
| `partial` | an `ensures` on a fn not proved to terminate |
| `dropped` | clauses of a generic's contract that this instance does not prove |
| `todo` | unfinished code |

`-deny runtime,trusted` exits 1 on those kinds (for a server: `-deny runtime,abort,todo`, since each of
these stops all requests); `-baseline FILE` (an earlier
`-json` output) on new entries. Run it when you are done and tell the user what
is left.

## What contracts leave open: tygin mutate

`check` is green for a contract that says too little. `tygin mutate f.tgn f_test.tgn`
lists changes that still verify and pass the tests:

```text
f.tgn:1:5: withdraw: nothing notices '0', 'balance' or 'amount' as the whole body
f.tgn:20:9: search: nothing notices 'if v != key {' for 'if v == key {'
f.tgn:31:5: total: pub, but has no 'ensures', and nothing notices that 's += x;' is left out
```

Answer each with a stronger `ensures` (`r == balance - amount`; `r == -1 ==>
(forall k :: 0 <= k && k < n ==> a[k] != key)`), else with a `test fn`, else tell the user. A change that is as right as
the code (another way to split the range) needs nothing.

`the 'ensures' allow 'r' to be -2, and none of their cases is about it` means that
callers must reckon with that result, even if your tests pass: split the
cases on the parameters (`n > free ==> r == -1`, `n <= free ==> r == free - n`), or bound
`r`. Only a result that means "cannot tell" is right as it is.

`-run RE` tries one
function again; `-proofs` ignores tests. Tests that use a fixed port or
path disturb each other here.
