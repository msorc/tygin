---
name: tygin
description: Write, fix and verify programs in Tygin, the verified language with Z3-checked indexed types, linear (use-exactly-once) arrays, records and lists, erased proofs and compilation to C (.tgn files, the `tygin` compiler). Use it whenever a task involves a .tgn file, the tygin CLI (check, run, fmt), or a Tygin diagnostic such as "array index may be out of bounds", "the loop invariant may not hold" or "array 'a' is never freed", even for a one-line change. Tygin's syntax and proof rules differ from Rust, Dafny and every other language, so load this before writing the first line.
---

# Writing Tygin

Tygin looks like a small Rust, but every program is *proved* before it
compiles: array indices, preconditions, postconditions, loop invariants
and termination go to the Z3 solver, and arrays, records, lists, texts,
files and channel endpoints are **linear** (each owned value is used up
exactly once). The generated C has no runtime checks, so anything the
checker cannot prove is a compile error. Expect to iterate with the
checker; the diagnostics are designed to tell you the fix. When a proof
is out of reach, use gradual verification (below) instead of weakening
the program.

## Workflow

1. Find the compiler: `tygin` on PATH, or build it inside the Tygin
   repository with `go build -o tygin ./cmd/tygin` and use `./tygin`.
   It needs `z3` on PATH and `cc` (gcc or clang).
2. Write the program (start from the skeleton below when it reads
   input) and run `tygin check prog.tgn`. A file without `fn main` is
   checked as a library.
3. Read each error fully: the `=` notes name the rule and often the fix,
   `cannot prove:` is the exact goal, and `counterexample:` gives values
   (in your names) that break it. Fix the cause the counterexample
   shows, then check again. All independent errors are reported at once,
   so fix them in order and re-check. `tygin check a.tgn b.tgn` takes
   several files, `tygin check` the whole package (`tygin.pkg`), and
   `-json` gives a line per diagnostic with `goal`, `counterexample` and
   `verdict` fields.
   For a larger program write the signatures and contracts first with
   `todo("why")` as bodies: callers verify against the contracts, `check`
   counts the todos left, and you fill them in one by one.
4. `tygin run prog.tgn < input.txt` builds with `cc -O2` and runs
   (`tygin run prog.tgn -- a b` passes `a b` to `arg(i)`).
   `tygin emit-c` shows the C; `-g` (`run -g`, `build -g`)
   builds for gdb/lldb with breakpoints on `.tgn` lines.
   `tygin audit prog.tgn` lists by line what the program relies on
   beyond proofs: `runtime` checks, `trusted` fns and `assume`s,
   `axiom`s, `extern` contracts, `overflow` off or warn, `partial` (an
   `ensures` on a fn not proved to terminate), `dropped` clauses, `todo`s. Run it
   when you are done and tell the user what is left; `-deny
   runtime,trusted` exits 1 on those kinds, `-baseline FILE` (an earlier
   `-json` output) on new entries.
5. `tygin fmt prog.tgn` formats in place (`fmt -check` lists files
   that would change). Keep code fmt-clean. **Look APIs up, do not guess
   them**: `tygin doc -search WORDS` finds std names, `tygin doc std/vec`
   lists a module's signatures and contracts (`tygin doc std/vec vec_push`
   one of them, `tygin doc NAME` by name, `tygin doc lib/x.tgn` your own
   files). An "unknown function" error says which `std/` module to import.
6. `tygin test [prog.tgn ...] [-run RE] [-v]` verifies the file, then runs each
   `test fn name() { ... }` in its own process (`ok name` / `FAIL name`,
   exit 1 on a failure). **Write `test fn`s for the code you write**, next
   to it, and run them. In a test, `expect_eq(got, want)` (ints, bools,
   floats, strs, records, enums) and `expect(cond)` check at run time
   what the solver cannot know (floats, `extern fn` results, input);
   prove what you can with `assert` instead. A test takes no parameters,
   returns unit, cannot be called, is verified like any fn (free what it
   allocates), and `run`/`build` ignore it; `main` is optional for
   `tygin test`.
   `bench fn name() { ... }` (same shape as a test) is timed by
   `tygin bench prog.tgn [-run RE] [-time 1s]`: the body repeats until the
   time is used and `ns/op` is printed. Pass the result of the work to
   `black_box(x)` (int, bool or float; opaque to checker and optimizer),
   and write constant inputs as `black_box(1000)` so `-O2` cannot fold
   them (the checker then knows nothing about the value: guard
   preconditions with an `if`). Array loops vectorize by default; a float
   sum does not (keep four running sums), nor does int `/` (use `>>`).

**Overflow is an error by default**: every runtime `+ - * / % <<` must be
proved to stay in int64 ("this '+' may overflow int64"). Bound the
arithmetic: `requires` on sizes and inputs, element bounds and running
sums in loop invariants (`s <= 1000 * i`), guards on input (`if 0 <= x
&& x <= 1000000`), fixed-width types (`u8`, `u32`), or `wrap_u32`/
`wrap_u64` where wrapping is meant. No header line is needed for this
(an `overflow check` line is the default and redundant). A file header
line `overflow off` turns the checks off for that file (demos with
unbounded arithmetic: many examples in this skill and in `references/`
start with it to stay on their topic; do not use it to silence real
code), `overflow warn` makes failures warnings. Flags go before or after
the file: `--warn-overflow` / `--no-check-overflow` (every file),
`--check-overflow` (errors even in files that say `off`/`warn`), `-j N`,
`--no-color`.

When stuck on a proof, see [references/diagnostics.md](references/diagnostics.md):
it maps each message to its usual fix and lists debugging moves
(`assert` to locate the gap, strengthen the invariant, add an `ensures`).
For slow or flaky quantifier proofs use the proof hints (`assert P by {
lemma(x); }`, triggers `forall k {a[k]} :: ...`, `opaque spec fn` +
`reveal f;`; [references/syntax.md](references/syntax.md#proof-hints)) and
find them with `tygin check -stability 5 prog.tgn`.

## Mental model

- **Every int and bool has a static index** (a `float` has a static
  value too, but is never an index). `int(n + 1)` is an int equal
  to `n + 1`; `nat` is an int proved `>= 0`; `bool(x < y)` equals `x < y`.
  `u8`, `u16`, `u32`, `i8`, `i16`, `i32` are ints with a range in the
  same way: the range is proved where a value is stored as one
  (argument, result, field, annotated `let`/`var`, array write) and
  known where it is received; `a + b` on two `u8`s is an int that may be
  510, and nothing wraps unless you write `wrap_u8(x)`. A `var` set
  from a `u8` (`var m = px[0];`) is a `u8`: its assignments must fit
  (write `var m: int = ...` otherwise). Bitwise `& | ^ ~ << >> >>>` work on
  ints (`x & 0xff == wrap_u8(x)` is known exactly; `h & (n - 1)` is in
  `0..n-1` for `n >= 1`; identities between unknowns such as `(x ^ y)
  ^ y == x`, the xor swap or bit `k` of `s | 1 << k` are proved for
  int64/u64 values, so in a lemma bound its ints in `requires`;
  shift amounts must be proved in `0..63`; `x >> k` keeps the sign,
  `x >>> k` shifts the 64 bits as unsigned, `-1 >>> 60 == 15`;
  `x & 1 == 0` parses as `(x & 1) == 0`); literals `0xff`, `0o644`, `0b1010`.
  `u64` is different: unsigned 64-bit (`0..2^64 - 1`) with C's own
  arithmetic, never mixed with `int` (`to_u64(x)` proves `x >= 0`,
  `to_int(u)` proves `u <= 2^63 - 1`); `+ - * <<` are proved in range
  unless wrapped on purpose with `wrap_u64(a * b)` (hashes, PRNGs), `>>`
  is logical, and literals take the type from context (`let h: u64 =
  0xcbf2_9ce4_8422_2325`).
  `i128` (signed 128-bit) holds any product of two ints exactly:
  `to_i128(a) * to_i128(b)` needs no bounds (not `to_i128(a * b)`, whose
  int product overflows first). It never mixes with `int` either;
  `to_int(w)`/`to_u64(w)` are proved to fit; no bit operators; constants
  above 2^64 - 1 are products (`const TWO_64: i128 = 4294967296 *
  4294967296`).
  A parameter `x: int` names its value, so `requires 0 <= x` works, and
  any other unbound name in a parameter type (`n` in `a: &arr(int, n)`)
  is an implicit universal fixed by the caller. In code, `n` then means
  `len(a)`.
- **Floats are IEEE doubles, for the checker too.** `float` is a C
  double (`1.5`, `2.0e10`). Contracts may compare floats (`requires x >=
  0.0 && !is_nan(y)`, `ensures lo <= r && r <= hi`), with IEEE rules:
  every comparison with NaN is false (`x == x` too), `inf` is above every
  number, and every `+ - * /` is rounded: the checker knows the rounding
  error is small and monotone, never that it is zero. So `x - 1.0 >=
  0.0` does not follow from `x >= 0.0`, `x + y >= 0.0` does from both
  non-negative, and a clamp needs `!is_nan(x)`. `x % y` is C's `fmod`
  (exact, sign of `x`, NaN for an infinite `x` or a zero `y`: nothing to
  prove; `a % 360.0` of a finite `a` is in `-360.0 < r < 360.0`, `>=
  0.0` for `a >= 0.0`; same in contracts). `to_int(x)` is exact
  (`0.0 <= x && x < 10.0` gives an index in `0..9`), and for finite
  floats `a != b` gives `a - b != 0.0`; in proofs `real(x)` is the exact
  value (`+ - *`, no `/`, never rounded), so `real(a * b) - real(a) *
  real(b)` is a rounding error to bound (with constant bounds on every
  input, `-1.0 <= x && x <= 1.0`, the checker proves a whole formula's
  finiteness, range and error itself: `ensures near(real(r), real(a) *
  real(b) * real(c), 1.0e-12)`; a quotient is stated multiplied out,
  `real(m) * real(w)` near the numerator); spec fns and lemmas take
  `float`, `f32` and `real` parameters; floats themselves
  are never indices, lengths or measures. Float fields and payloads
  carry their values (`ensures r.x == a.x + b.x`, `old(p.x)`, record
  invariants on them; a function must `ensures` what callers need of the
  fields it writes through `&`; the others they keep), and float arrays are known like int arrays (`forall
  k :: 0 <= k && k < n ==> 0.0 <= a[k] && a[k] <= 1.0`). Code that moves
  floats states `same_value(r[k], a[k])` (proofs only), not `==`, which is
  false for NaN. An `arr(vec3f, n)` is known field by field (`p[k].x`,
  `old(p)[k].pos.x`, `same_value(p[k], old(p)[k])` for whole structs, also `same_value(o.value, s)`, `same_value(r.at, old(r.at))`). Ints and
  floats never mix implicitly (also in contracts: `x >= 0.0`, not
  `x >= 0`): `to_float(i)`,
  `to_int(x)` (truncates, saturates, NaN is 0); `is_nan(x)`,
  `is_finite(x)`. Math: `sqrt`, `pow`, `exp`,
  `log`, `sin`, `cos`, `tan`, `atan2`, `round`, `pi()`, `inf()`
  (`-inf()`), `nan()` (exact, also in contracts; f32: `inf_f32()`,
  `nan_f32()`; only `sin`/`cos` in -1..1 for a finite argument and
  `atan2` in -pi()..pi() are known of the libm ones), `parse_float(t)`
  (decimal, hex `0x1.8p3`, `inf`, `nan`), `float_to_text(x)`; `random_int(lo, hi)` needs `lo < hi` proved.
  `f32` is the 32-bit C `float`: literals need the suffix (`0.5f32`;
  `x * 2.0` with an f32 `x` is an error), f32 and float never mix
  (`to_f32(x)` rounds a float or int, exact up to `2^24`; `to_float(x)`
  widens exactly), the same model with f32 rounding (overflow above
  `3.4e38`), math built-ins take f32s, `parse_f32`/`f32_to_text`.
- **Formatting**: `println(f"total {n}, mean {m:.2}")`. `f"..."` is an
  owned `text` (free it, or pass it straight to `print`/`println`/
  `write_text`, which free it); holes take int, float, bool, str,
  borrowed texts, enums and records (shown like `print` does), not
  bare arrays.
- **Contracts are the only interface.** A caller knows a callee's
  `requires` (which it must prove), its `ensures` and its result type,
  and nothing about its body. `fn inc(x: int) -> int = x + 1` tells the
  caller nothing; write `-> int(x + 1)` or `ensures result == x + 1`.
- **Loops are checked once, for an arbitrary iteration.** After a loop
  the checker knows only the invariant, the exit condition (or a
  `break`'s facts) and nothing else about vars and arrays the loop
  wrote. Whatever you need after the loop goes in the `invariant`.
- **Linear values**: arrays `arr(T, n)`, records (`type`), recursive or
  linear enums (lists, trees, slots), `text(n)`, `file`, channel
  endpoints. Each owned one must be `free`d / `close`d / `close_file`d,
  returned, moved into a call by value, or (records, enums) taken apart,
  exactly once. `&T` parameters *borrow* (read and, for arrays, write;
  the caller keeps ownership). Both branches of every `if`/`match` must
  use up the same values.
- **Proofs are erased**: `assert`, `requires`, `ensures`, `invariant`,
  `decreases`, `spec fn`, `lemma`, `axiom`, `forall`/`exists`, `old(a)`,
  `a[i := v]` and `ghost let` cost nothing at runtime and cannot call
  runtime functions.
- **Untrusted input** (`read_int()`, `read_byte()`, `read_line()`,
  `recv`, files) has no known value. Check it with an `if` and the
  branch knows the condition. For a property of a whole array, write a
  checking function whose `ensures` states the fact (`ok ==> P`), so
  later code can `requires` it.

## Program skeleton: n, then n ints on stdin

```tygin
overflow off
// Reads n, then n ints from stdin; prints their sum and their largest.
// Input is untrusted: check it, then let the checker carry the fact.

// Index of a largest element: the ensures says exactly what "largest" means.
fn argmax(a: &arr(int, n)) -> (r: int)
  requires n > 0
  ensures 0 <= r && r < n
  ensures forall k :: 0 <= k && k < n ==> a[k] <= a[r]
{
  var r = 0;
  for i in 1..n
    invariant 0 <= r && r < i && (forall k :: 0 <= k && k < i ==> a[k] <= a[r])
  {
    if a[i] > a[r] {
      r = i;
    }
  }
  r
}

fn sum(a: &arr(int, n)) -> int {
  var s = 0;
  for i in 0..n {
    s = s + a[i];
  }
  s
}

fn main() {
  let n = read_int();  // any int: may be negative
  if n <= 0 {
    println("need a positive count");
  } else {
    let a = arr_new(n, 0);  // proved: n >= 0
    for i in 0..n {
      a[i] = read_int();  // proved: 0 <= i < n == len(a)
    }
    println(sum(a));
    println(a[argmax(a)]);  // in bounds by argmax's ensures
    free(a);                // every array is used up exactly once
  }
}
```

`read_int()` stops the program at the end of input or on a non-number.
For input of unknown length, read lines until `Eof` with `read_line()`
and `parse_int(t)`, or parse bytes until `read_byte()` is `-1`
(a ready `next_int()` helper is in
[references/patterns.md](references/patterns.md#ints-until-the-end-of-input)).

## Writing loops that verify

- Prefer `for i in lo..hi invariant P { }` for counted loops: it supplies
  `lo <= i < hi` in the body and the termination measure, and after the
  loop `P` holds with `i == hi` (when `lo <= hi`). It takes no
  `decreases`, and `i` cannot be assigned. `for x in a` / `for i, x in a`
  walk an array or text (x is a copy, `x == a[i]` known; the body may
  write `a` but not free or reassign it); `for x in l` / `for i, x in l`
  walk a list (an enum like `Nil | Cons(head, tail)`), borrowing it,
  with `i` the count so far (`i < n` known and no `decreases` needed when
  the enum is `list(n)` with `n` its length); `for x in it` / `for i, x
  in it` walk an iterator (a type with an `impl Iter`, `import
  "std/iter"`: `iter_range(lo, hi)`, `iter_arr(a)`, `iter_vec(v)`,
  `iter_drain(v)`, `iter_map_keys(m)`, `iter_set(s)`, adapters
  `iter_map`/`iter_filter`/`iter_filter_map`/`iter_take`/
  `iter_enumerate`/`iter_zip`/`iter_chain` (predicates are `fn(&I.Item)
  -> bool`: `&` on a copied type is a copy, so `fn odd(x: int) -> bool`
  fits at int items), consumers `iter_sum`/
  `iter_fold`/`iter_collect`/`iter_count`/`iter_any`/`iter_all`): it is
  `for i in 0..left(it) { match next(it) { Some(x) => body, None =>
  break } }`, so it always ends, the body owns `x` (free a linear one),
  `it` stays borrowed (free it after), and an iterator owns its source
  (`arr_iter_done(it)` gives the array back; see
  [references/patterns.md](references/patterns.md#iterators-stditer-and-for-x-in-it));
  `for i in lo..hi rev` runs
  `hi-1` down to `lo` (invariant proved first at `i == hi - 1`; write it
  as "all above `i` done"), `step k` needs `k > 0`.
- Heavy independent iterations over arrays: `parallel for i in 0..n owns
  out[i] ensures Q(i) { out[i] = f(a[i]); }` runs them on every core, same
  bits as the plain loop. `owns` (required) lists cells or ranges
  (`img[y * w..(y + 1) * w]`, `r.xs[i]`, whole rows `g[y]`), proved in
  bounds and disjoint between iterations; each iteration may read and
  write only its own part of those arrays (not `a[i - 1]`, not `f(a)`,
  only `len(a)`), everything else outside is read-only except a
  reduction: `parallel for i in 0..n reduce s with + ensures 0 <= s &&
  s <= 1 { if p(a[i]) { s += 1; } }` (ops `+ * min max & | ^ && ||`;
  `s = max(s, e)` needs no import). In the body (and its `ensures`) `s`
  is the iteration's share from the identity, updated only as `s = s op
  e`, never read; int `+` proves `n * share` and `s + n * share` fit;
  afterwards `ensures` bounds on the share bound the sum (`0 <= s <= n`
  here), min/max/&&/|| are exact, a float sum is only a float (the same
  bits with any thread count, not the sequential loop's rounding). No `invariant`, `break`,
  `?`, `rev`, `step`, printing, I/O, clocks, random, tasks, closures, fn
  values or `dyn` in the body or its callees; extern fns only if declared
  `parallel`. `old(a)` there is `a` at the loop's start; after the loop
  `Q` holds for all `i`.
- `while c invariant P decreases m { }` for everything else. `m` must be
  `>= 0` and shrink on **every** path that goes on to the next
  iteration: an early exit uses `break`, never a path that leaves the
  counter unchanged. Count up with `decreases n - i`, not `decreases i`.
  `decreases a, b` is a lexicographic tuple (Ackermann: `decreases m, n`):
  the first component that changes must shrink and be `>= 0`; members of
  a mutually recursive group need tuples of equal length.
  A `while` without `decreases` is allowed but unproved to terminate
  (fine for input loops like `while b >= 0`).
- State bounds in the invariant (`0 <= i && i <= n`) and every fact about
  vars or array contents you need later: `forall k :: 0 <= k && k < i
  ==> a[k] == v`. A loop that writes an array forgets its contents
  except what the invariant says.
- Several `invariant` clauses are allowed; they are conjoined. Guard
  quantifiers with ranges (`0 <= k && k < i ==> ...`) so Z3 instantiates
  them well.
- After `break`, the code after the loop knows that break's facts, not
  the invariant plus `!cond`. A `continue` must re-establish the
  invariant.
- No `return`, no `loop`: end with an expression, use `var` and
  `break`; `x += 1` is sugar for `x = x + 1`.

## Top pitfalls and their fixes

| Symptom | Fix |
|---|---|
| `array index may be out of bounds` on input | Guard with `if 0 <= i && i < len(a)`, or validate once with a checking function (`ensures ok ==> P`) and `requires P` downstream |
| `array length may be negative` | `arr_new(n, v)` needs `n >= 0`: check `n` first (`if n < 0 { ... } else { ... }`) |
| `... may not hold` after calling your own helper | The caller sees only contracts: add an `ensures` (or an index in the result type) to the helper |
| `assertion may not hold` after a loop | Put the fact in the loop `invariant` |
| `cannot show this loop terminates` | Change the counter on every path that continues, or `break` on that path |
| `array 'a' is never freed`, `list 'l' is never used up`, `channel endpoint ... is never closed`, `file 'f' is never closed`, `conn 'c' is never closed` | Use it up on every path: `free(a)`, `close(tx)`, `close_file(f)`, `close_conn(c)`, return it, or pass it by value |
| `'a' was already used up` | It was moved (passed by value, sent, matched, freed). Borrow instead: make the callee take `&arr(...)`/`&T` |
| `this temporary text would be leaked` | An argument to a borrowing parameter must be a name: `let s = text_of("x"); f(s); free(s);` (the note gives the lines) |
| `only functions inside 'impl T' can create a T` | Build and destructure records only in `impl T { }` functions; elsewhere read fields (`r.f`, a borrow) and call impl functions |
| `cannot move the field` | `let x = r.f;` would move it; use it in place (`r.f[i]`, pass `r.f` to a `&` param) or take the record apart inside its impl |
| `arr_new cannot fill an array with order: one value cannot fill every slot` | Records and texts start empty and grow: `var a = arr_empty[T = order](n); a = arr_push(a, x);` (or `vec_empty[T = order]()`) |
| `cannot move an element out of the array` | `a[i]` of a linear enum borrows; `match replace(a, i, Empty) { ... }` takes it out |
| `calls to 'f' are not allowed here` | `assert`/contracts cannot call runtime functions: bind the result with `let` first, or state the property with a `spec fn` |
| `'==' compares ints, bools, enums, texts or records, not str` | A text against a str: `text_is(t, "GET")` (`std/text`). Two strs: `let ta = text_of(a); let tb = text_of(b);`, then `ta == tb` and free both; or use an enum |
| `expected index Paid, got Created` | A typed transition was skipped: call the transition function first (this is the point of state-indexed records) |
| `'x' would leak if this '?' returns early` | Write `defer free(x);` right after `x` is made (or `errdefer free(x);` if `x` is returned on success), or free it before the `?` |
| `'?' cannot be used in a loop's invariant or measure` | bind the value with `let v = e?;` before the loop and state the fact about `v` |
| `'x' would leak if this '?' returns early` (in a loop) | a `?` in a loop returns from the function: values owned before the loop leak too; `defer free(x);` after its declaration covers the loop's `?`s too; or borrow it (`&` param) |
| `'x' was already used up ..., before the 'defer' on line N runs` | A deferred value must stay owned until its block ends: borrow it (`&`), don't pass it by value or return it |
| `'x' is used up by this 'errdefer' when a '?' returns early, but it is still owned when no '?' does` | On success the value must still be used up: return it, hand it on, or use `defer` instead |
| `Tygin has no 'return'` | Make the body an `if`/`match` expression, or use a `var` and `break` |
| `this place is evaluated twice by '+='...` | `let k = f(i);` first, then `a[k] += 1;` |
| `cannot prove: r == 4` with `'f' (called on line N) has no 'ensures' about its result` | Callers see only contracts: add `ensures` to `f`, or an index on its result (`-> int(x + 1)`) |

The full message table is in [references/diagnostics.md](references/diagnostics.md).

## When a proof is out of reach: checked and trusted

Prefer real proofs. When the task needs working code now (a port, a
prototype, input whose shape is not worth proving), keep it safe with:

- `try_get(a, i)` → `maybe[T]` (`Just(v)` / `Nothing`), `try_set(a, i,
  v)` → `bool` (wrote or not), `try_div(a, b)` → `maybe[int]`: tested at
  run time, no proof needed, usable anywhere. Where the index is proved,
  `match try_get(a, i) { Just(v) => v }` needs no `Nothing` arm.
- `checked fn f(...)`: indices, divisors, `match` coverage, overflow
  (where it is an error), shift amounts, `slice`/`byte_at`/`arg`/
  `arr_new` bounds, `to_u8`/`to_u64`/`to_int` conversions, fixed-width
  stores and the plain parts of callee `requires` (conditions
  over argument values, `len`, fields: not array contents, quantifiers
  or spec fns) that the checker cannot prove get a runtime check
  (status 4 with `tygin: runtime check failed at file:line:col: ...`);
  proved ones cost nothing, and loops need no invariant for them.
  Everything else (`ensures`, written invariants, `requires` parts over
  contents, termination, linearity) is still proved. **Default choice**
  for unverified code. A line `checked` alone at the top of a file
  makes every `fn` in that file checked: the way to prototype or port
  a whole file.
- `trusted fn f(...) ensures Q`: a checked fn whose own `ensures` and
  result-type indices are not proved; callers rely on them, like an
  axiom. Everything else (callee `requires`, record invariants, loop
  invariants, termination) is still proved or, as in a checked fn,
  tested. `assume e;` is allowed
  only here and removes runtime checks. Use only for a contract you are
  sure of (often nonlinear arithmetic), keep it small, and say so to the
  user: a wrong `ensures` breaks safety elsewhere.

Then add invariants and `requires` until `tygin audit prog.tgn` lists no
`runtime` entries in the function, and drop `checked` (the fn's word or
the file's line). See
[references/syntax.md](references/syntax.md#gradual-verification).

## Modelling domain rules

- **State machines**: a simple enum (`enum State { Created, Paid }`) is
  indexed by its variant, so a record `type order(s: State, p)` with a
  field `state: State(s)` carries its state in its type. Transition
  functions in `impl order` take `order(Created, p)` and return
  `order(Paid, p)`; a guard like `requires s != Shipped` restricts a
  generic transition. Calling a transition in the wrong state is a type
  error. Reading `o.state == Created` in an `if` refines `s` in that
  branch.
- **Invariants on data**: `type t(n) requires P { fields }` proves `P`
  at every construction and every write through a field, and assumes it
  everywhere else. `P` may mention array fields by name (`sorted(items, n)`).
- **Decisions that carry their reason**: `enum reply(ok: bool) {
  Fail(code: int) where !ok, Done(value: int) where ok }` and a result
  type `reply(b != 0)`; a `match` under `requires b != 0` needs no
  `Fail` arm.
- **Properties of arrays**: `spec fn sorted(a: arr(int), n: int) -> bool
  = forall i, j :: ...`, then `requires sorted(a, n)` /
  `ensures sorted(a, n)`. `old(a)` is the contents on entry in
  `ensures` and invariants. Permutations: import the multiset library
  `std/mset.tgn` (`import "std/mset"`: `std/...` is the standard
  library built into `tygin`, found from any directory) and use
  `swap(a, i, j)` and `perm(a, old(a), n)` (`swap_bool` and `bperm`
  for bool arrays). For floats, extern structs and generic code:
  `import "std/perm"`, `perm_swap(a, i, j)` and `perm_of(a, old(a), n)`;
  `perm_from(a, b, n)` says each element of `a` is one of `b`, which
  carries a bound on all elements over a `sort`. A complete verified sort is
  in [references/patterns.md](references/patterns.md#sorting-and-binary-search).
- **Naming a value mid-body**: `ghost let s = a;` is a snapshot of `a`'s
  contents (later writes change `a`, not `s`); `ghost let k = i + 1;`
  names an int. Use ghosts in asserts, invariants and lemma arguments
  (never in runtime code): `invariant perm(a, s, n)` for a loop that
  rearranges what an earlier step left, `assert perm(a, input, n)` in
  `main` (which has no `old`), or `mset_store(s, n, i, v)` after the
  write `a[i] = v`. Ghosts hold ints, bools and int/bool/float/simple-enum
  array contents only. A `ghost let` cannot be assigned; a `ghost var k = 0;` changes
  only by the erased `ghost k = k + 1;` (never plain `k = ...`) and is
  kept through loops by invariants like a `var`: use it to count steps
  or keep a running multiset the program never needs.
- **Part of an array in a spec**: `a[lo..hi]` is the contents `a[lo]`,
  ..., `a[hi - 1]` from index 0. Declare a spec fn or lemma parameter
  `s: seq(int)` (contents with their length: `len(s)`, `s[k]`,
  `s[i..j]`) and pass the slice alone: `spec fn sorted(s: seq(int)) ->
  bool = forall i, j :: 0 <= i && i <= j && j < len(s) ==> s[i] <=
  s[j]`, `requires sorted(a[lo..hi])` (an array `a` or `old(a)` passes
  its own length). `std/mset` has seq forms: `ensures
  perm_seq(a[lo..hi], old(a)[lo..hi])`, `mset_swap_seq(a[lo..hi], p -
  lo, q - lo)` before `swap(a, p, q)`; functions taking contents and a
  length need it written (`perm(a[lo..hi], old(a)[lo..hi], hi - lo)`). Every slice is proved `0 <= lo <= hi <= n` where written: put
  `0 <= lo && lo <= hi && hi <= n` in the `requires`, and in a loop the
  bounds invariant *before* the one with the slice. Works for
  simple-enum arrays too (their tags). Erased only (at run time copy
  with `slice(a, i, j)`).
- **Collections: import them, do not hand-roll them.** For a growable
  list, a dictionary, a set or a queue, import the verified library from
  the standard library (`import "std/vec"` and so on, from any file; the repository's checks run the skill's programs as if one level inside it, but `std/` needs no path):
  `vec.tgn` (`vec[T](n, c)`: `vec_new(fill)`, `vec_push`, `vec_pop`,
  `vec_try_pop`, `vec_get`, `vec_set`, `vec_len`; for int, bool, float and
  simple-enum elements they also state contents: `vec_push` puts `x` at
  `v.data[n]`, `vec_get` gives `v.data[i]`, `vec_set` leaves
  `old(v.data)[i := x]`), `map.tgn` (ordered `map[K, V]`: `map_new(k0,
  v0)`, `map_insert`, `map_get` -> `option[V]`, `map_get_or`, `map_has`,
  `map_remove`, `map_size`, `map_key(m, i)`), `set.tgn` (`set_add`,
  `set_has`, `set_remove`, `set_size`, `set_at`), `deque.tgn`
  (`deque_push_back/front`, `deque_pop_front/back`, `deque_get`),
  `hashmap.tgn` (`hashmap[K, V]`: `hashmap_new(k0, v0)` or
  `hashmap_empty[K = text, V = order]()`, `hashmap_insert`,
  `hashmap_get`, `hashmap_get_or`, `hashmap_has`, `hashmap_remove`;
  keys need `impl Hash`, given for int, u64, i128, bool, text and option[T];
  an impl must be deterministic and its type hold no float, which the
  checker enforces), and `slotmap.tgn` (objects that refer to each other: `slotmap[T](n, c)`,
  `let (h, m) = slotmap_insert(slotmap_empty[T = unit_t](), u);` gives a
  copyable `slotmap_handle[unit_t]` to keep in fields and arrays (of `unit_t` itself too; another type's handle is a type error); `slotmap_has(m,
  h)`, `slotmap_get(m, h)` (option, Copy), `slotmap_index(m, h)` (-1 when
  stale) then `m.vals[i].hp = 5` in place, `slotmap_take(m, h)` ->
  `(option[T], map)`, `slotmap_remove(m, h)`, `slotmap_none()` (`slotmap_none[T = unit_t]()` where no type is expected); walk
  `for i in 0..slotmap_len(m) { .. slotmap_handle_at(m, i) .. m.vals[i] .. }`,
  remove in a walk with `rev` and `slotmap_take_at(m, i)`; loop invariants
  `slotmap_in(m.gens, m.c, h.slot, h.gen)` / `slotmap_stale(..)`; compare
  handles with `a == b`). With **int or simple-enum keys** maps and sets also prove
  membership: `map_has(m, k)` / `set_has(s, x)` equal
  `map_in_keys(m.keys, n, k)` / `map_in_keys(s.items.keys, n, x)`,
  inserts add and keep keys (and the other keys' values), removals take
  one out, `map_get_or` gives the stored value, so does `map_get`'s
  `Some` (`match map_get(m, k) { Some(v) => ..` knows `v`, for int, bool,
  float and simple-enum values; contracts name it `o.value`), and the keys are sorted (`map_key(m, i) <
  map_key(m, i + 1)`); float keys in `map`/`set` do not verify
  (NaN; float values do). Hash maps
  with int, bool or simple-enum keys state theirs through the key set
  `hashmap_dom(m.keys, n)` (an array indexed by key):
  `hashmap_has(m, k) == hashmap_dom(..)[k]`, `hashmap_insert` gives
  `dom(r) == dom(m)[k := true]`, `hashmap_remove` `[k := false]`,
  `hashmap_get_or` the value `hashmap_at(m.keys, m.vals, n)[k]` (so
  does `hashmap_get`'s `Some`), other keys keep theirs, and sizes are
  exact (`(p == n) == dom(m)[k]` for an insert; `h.n` is a var map's
  size); float, bool and extern struct values are stated like int ones. A text or array kept in
  a `vec`, `map` or `hashmap` keeps its length: `len(v.data[i])` after
  `vec_push`, `len(o.value)` inside the `Some` of `map_take`/`map_put`/
  `hashmap_take`/`hashmap_put` (so `a[15]` of an `arr(int)` taken back
  needs no check); its contents are not stated. They
  are linear records: `var v = vec_new(0); v = vec_push(v, x); ...
  free(v);`, with `v.n` (the length index) in loop invariants. Map keys
  and set elements are `Ord`: scalars, simple enums, texts (by bytes) and
  records (field by field); a `vec`, a `deque` and map values hold any
  type, records and texts too: `var v =
  vec_empty[T = order](); v = vec_push(v, o);`, read in place with
  `v.data[i].price`, written in place with `v.data[i].price = 5` (or
  pass `v.data[i]` to a `&` parameter), taken out with `vec_pop` /
  `vec_replace(v, i, x)`; `vec_get` and `vec_set` need `Copy`. A map of
  records: `map_empty[K = int, V = order]()`, `map_put(m, k, o)` and
  `map_take(m, k)` (both give `(option[V], map)`), `map_index(m, k)`
  then `m.vals[i]`; `deque_empty[T = order]()`; text keys: `var m =
  map_empty[K = text, V = int](); m = map_insert(m, t, 1);` (moves `t`
  in), `map_has(m, u)` / `map_index(m, u)` / `map_remove(m, u)` borrow
  `u`, keys read in place `m.keys[i]`, `set_empty[T = text]()`;
  `free(x)` drops a value of any type (copyable ones: nothing to do).
  Hash maps take the same: `hashmap_empty[K = text, V = order]()`,
  `hashmap_insert(m, t, o)` moves both in, lookups and
  `hashmap_remove`/`hashmap_take` borrow the key, `hashmap_put`/
  `hashmap_take` give `(option[V], map)`, `hashmap_index(m, k)` then
  `m.vals[i]` in place (valid until the next removal: the last entry
  moves into a removed one's place); walk the entries with `for i in
  0..hashmap_size(m) { .. m.keys[i] .. m.vals[i] .. }`; `hashmap_get`,
  `hashmap_get_or` need `V: Copy`. `vec_try_pop`,
  `vec_try_get` and `map_get` give the built-in `option`, so `?` works
  on them (free any collection still alive before the `?`). In a
  `checked fn` their plain preconditions (`vec_get`'s `i < n`) are
  tested at run time where unproved; the `try` functions return `None`
  instead of stopping. See
  [references/patterns.md](references/patterns.md#collections-vec-map-set-deque).
- **C libraries**: `extern fn f(x: int) -> (r: int) requires P ensures Q
  = "c_symbol"` binds a C function (requires proved, ensures trusted);
  `writes a, b` names the `&arr` params C may change (images, meshes,
  out-params as `&arr(i32, 1)`): contents are forgotten, length kept;
  a trailing `parallel` (trusted: thread-safe, pure, never waits) lets
  parallel loops call it;
  `extern type session drop "session_close"` is a linear handle;
  `extern struct vec2 { x: f32, y: f32 }` is a C struct by value
  (copyable; contracts name its fields: `ensures r.quot * d + r.rem == n`, `s.a.x`; `s.n = 3` works through `&s`, and callers keep what they know of fields the function never writes; generic: `extern struct point[T: type] { x: T, y: T }`, `id[T: type] { n: u32 }` for typed ids;
  float/f32 fields carry their values like a record's; `a == b` is known
  field by field, also in contracts (`ensures r == a`); `operator + = vec2_add` beside the struct makes
  `a + b` that call);
  a param `f: fn(int) -> bool` is a C callback (pass a top-level fn's
  name, no closures, no `requires`; `&h` param = C's `void *` user
  data); `link "m"` /
  `link "glue.c"` at the top adds a library or C file to the build. See
  [references/syntax.md](references/syntax.md#calling-c).
- **Fallible steps**: return `result[T, E]` (built in: `Ok(v)`,
  `Err(e)`, with your own error enum `E`) or `option[T]`, and chain with
  `let x = step(a)?;`: on `Err` the function returns it at once. The
  function's `E` must equal each operand's, or a `convert fn from_perr(e:
  perr) -> app_error = Parse(e)` must exist (one per pair of types, by
  value, no `requires`), which `?` then applies; no owned linear value may be
  alive at a `?` (free it first, and in a loop nothing owned from before
  the loop either) unless `defer free(x);` (every exit of the block) or
  `errdefer free(x);` (only a `?`'s early return; for a value returned on
  success) right after `x` frees it; `?` works in loops and their
  conditions, in branches and right of `&&`/`||`, not in invariants.
  `import "std/errors"`: `f(x).err_text("doing x")?` in a function
  returning `result[T, text]`. See
  [references/syntax.md](references/syntax.md#errors-result-option-and-).
- **Unproved code**: `checked fn` (runtime checks where proofs fail),
  `try_get`/`try_set`/`try_div`, and `trusted fn` + `assume` as the
  explicit, loud trust escape; see the section above.
- **Concurrency**: `spawn f(args);` moves owned values into a task.
  For one result per task use a join handle: `let t = spawn f(x);` is a
  linear `task[T]` (T = f's result) that must be joined once, and
  `let r = join(t);` waits and gives the result, with f's `ensures` for
  those arguments (only while `t` is the handle that `spawn` made; via a
  `task[int]` parameter, a `var` after a loop or a join of branches,
  only the type). Use a *counted* channel `channel[T = int, n = k](cap)`
  when the number of messages is known: then every `recv` is proved to
  get a message. Tasks are not preempted: call `yield_now()` now and
  then in long CPU loops. Cancel cooperatively: give the worker a
  `done: receiver[bool]`, check `select { closed(done) => true, after(0)
  => false }` between steps, and `close` the sender to stop it.
- **Dates**: `import "std/time"`: `date(y, mo, d, h, mi, s)` is a linear
  record that is always a real UTC moment (leap years proved).
  `date_from_unix(t)` needs `-62135596800 <= t < 253402300800` (check
  `wall_time_s()` or a file's `mtime_s` first; fixed UTC offsets:
  `date_from_unix_at(t, off)`, `date_format_at`, `time_parse_unix`; named zones: `import "std/tz"`, `tz_load(&name)` -> `result[zone, tz_error]`, `tz_offset(&z, t)` seconds (needs `tz_time_ok(t)`), `tz_abbrev(&z, t)` (owned text `CET`), `date_in_zone(&z, t)`, `instant_in_zone(&z, &date)` (`Unique(t)` | `Ambiguous(first, second)` | `Skipped(before, after)`; needs `tz_local_ok(unix_of(..))`: test `-62135435200 <= date_unix(d) < 253402135200` first), `free(z)`; read from `$TZDIR` or `/usr/share/zoneinfo`), `date_unix(&d)` is its
  inverse, `date_format(&d)` is `2026-12-11T10:00:00Z`, `date_parse(&t)`
  gives `result[date, time_error]`, `date_check(y, mo, ...)` validates
  parts, `date_add_days(d, n)` uses `d` up. `free(d)` when done.
  `file_info(path)` gives `Info(size, kind, mtime_s)` or `InfoFailed(code)`;
  `file_exists(path)` a bool.
- **Math**: `import "std/math"` (f32: `std/mathf`, names `acosf`, ...):
  `acos`, `asin`, `atan`, `hypot`, `cbrt`, `fmod`, `trunc`,
  `math_clamp(x, lo, hi)`; ensures give ranges and when a result is NaN
  (`acos(math_clamp(c, -1.0, 1.0))` is in `0.0..pi()` for a non-NaN `c`).
- **Geometry**: `import "std/vec3"`, `import "std/mat4"` (f32:
  `std/vec3f`, `std/mat4f`, names `vec3f_..`, `mat4f_..`): copyable
  `vec3 { x, y, z }` and column-major `mat4 { c0..c3 }` of `vec4`
  columns (no `free`). Operators in code: `p + v * dt`, `a - b`, `-v`,
  `2.0 * v`, `m1 * m2`, `m * v4`, `q1 * q2`, `-q` (not in contracts: name
  the fields; no `v * v`, no `mat4 * vec3`). `vec3_add`, `vec3_sub`, `vec3_scale`, `vec3_dot`,
  `vec3_cross`, `vec3_length`, `vec3_lerp`, `vec3_clamp`, `vec3_near`,
  `mat4_mul`, `mat4_mul_point`/`_dir`, `mat4_translation`, `mat4_scale`,
  `mat4_rotation_x/y/z`, `mat4_perspective`, `mat4_ortho` (`_zo`: depth
  0..1 for Vulkan, D3D, Metal), `mat4_look_at` (option),
  `mat4_inverse` (option); each ensures states every component "unless
  NaN" (`is_finite` inputs give exact equations). `vec3_normalize`
  needs `v.x * v.x + v.y * v.y + v.z * v.z > 0.0` and finite: check
  `vec3_length2(v)` or use `vec3_try_normalize`. `std/vec2` is the 2D
  version (`vec2_cross` is a number; `vec2_perp`, `_rotate`, `_angle`).
  `std/quat`: rotations `quat { x, y, z, w }`, `w` last;
  `quat_from_axis_angle` (option), `quat_mul(a, b)` (b first),
  `quat_rotate`, `quat_slerp`, `quat_to_mat4`, `quat_from_mat4` (option),
  `quat_from_to` (option). `std/mat3` (f32 `std/mat3f`): `mat3 { c0..c2 }`
  of `vec3` columns, `m1 * m2`, `m * v3`; `mat3_from_columns`,
  `_transpose`, `_determinant`, `_inverse` (option), `_outer`,
  `_from_mat4`, `_from_quat`, `_to_quat` (option),
  `mat3_normal_matrix(mat4)` (option); 2D: `mat3_translation_2d(vec2)`,
  `_rotation_2d`, `_scale_2d`, `_mul_point_2d`, `_mul_dir_2d`.
  `std/geom`: `ray3 { origin, dir }`,
  `plane3`, `aabb3 { lo, hi }`, `sphere3`; `ray3_hit_plane`/`_aabb`/
  `_sphere` (`option[float]`, finite, `>= 0.0`), `ray3_hit_triangle`,
  `aabb3_contains`/`_overlaps`/`_expand`/`_closest`.
  Many items: `std/bvh` (`let tree = bvh_new(boxes); var c =
  bvh_start(tree); while c.left > 0 decreases c.left { c =
  bvh_ray_next(tree, c, r, best); if c.item >= 0 { .. } }`, also
  `bvh_box_next`, `bvh_point_next`, `bvh_refit`) and `std/grid3`
  (`grid3_new(points, bounds, cell)`, `grid3_near(grid, p, radius)`,
  `grid3_next(grid, c)`); `c.item < n` is proved, no invariant needed.
  f32: `bvhf_..`, `grid3f_..`. Exact signs (triangulation, clipping):
  `import "std/predicates"` on `int` coordinates, float input snapped
  once with `to_int(round(x * scale))`: `orient2d(ax, ay, bx, by, cx,
  cy) > 0` (c left of a b), `incircle(.., dx, dy) > 0` (d inside, a b c
  counterclockwise), `orient3d`, `insphere`, `segments_cross`,
  `point_in_triangle`; i128 results; each needs `coord_in(x,
  ORIENT2D_MAX)` (`INCIRCLE_MAX`, ..), tested with `coord_ok(x, m)`.
  Floats that must not move: `std/predicates_float`, `orient2d_sign(ax,
  ..)` (1, 0, -1; also `incircle_sign`, ..), each coordinate
  `float_coord(x)`, tested with `float_coord_ok(x)`; keep them in records
  with that as their invariant (`examples/hull.tgn`), or in float arrays
  with a `forall` about them. See
  [references/patterns.md](references/patterns.md#geometry-vectors-and-matrices).
  A mesh record with `idx: arr(u32, ni)` and `requires (forall k :: 0 <=
  k && k < ni ==> idx[k] < nv)` makes `m.verts[m.idx[k]]` proved.
- **Text tools: import them, do not hand-roll them.** `import "std/text"`
  (borrows its arguments, results are owned): `text_find(t, p)` gives
  `-1` or `r` with `0 <= r <= n - len(p)`, so after `if r >= 0` both
  `slice(t, 0, r)` and `slice(t, r + len(p), len(t))` prove themselves;
  `text_find_from(t, p, i)`, `text_contains`, `text_starts_with`,
  `text_ends_with`, `text_is(t, "GET")` (a text against a str),
  `text_trim`, `text_replace(t, p, by)`, `text_lower_ascii`,
  `text_upper_ascii`, `text_repeat(t, k)`; `text_words(t)`,
  `text_lines(t)` and `text_split(t, sep)` (needs `len(sep) > 0`) give
  a `vec[text]` (`import "std/vec"` for `vec_len(v)`; read `v.data[i]`,
  one `free(v)`), `text_join(v, sep)` undoes a split. Needles are
  texts: `let comma = text_of(",");`, freed after use.
  `import "std/path"`: `path_join(a, b)`, `path_clean`, `path_dir`,
  `path_base`, `path_ext` (Go's results). `import "std/args"`:
  `var a = args_new("tool [options] FILE", "About."); a = args_flag(a,
  "help", "h", "show this help"); a = args_option(a, "out", "o", "FILE",
  "where to write");`, then `match args_parse(a) { Err(e) => {
  println(args_error_text(e)); free(e); } Ok(a) => { .. free(a); } }`
  with `args_has(a, "help")`, `args_value(a, "out")` (`option[text]`),
  `args_value_or(a, "out", "-")`, positionals `a.rest[i]` for `i <
  len(a.rest)`, `args_usage(a)`; tests use `args_parse_from(a, argv)`.
  See [references/patterns.md](references/patterns.md#text-tools-words-lines-options).
- **Service tools: import them, do not hand-roll them.** Arguments are
  borrowed, results owned, errors are values with an `_error_text(e)`.
  `import "std/base64"`: `base64_encode(t)`, `base64_decode(t)` ->
  `result[text, base64_error]` (strict), `base64_url_encode`/`_decode`
  (`-_`, no padding); `import "std/hex"`: `hex_encode(t)`, `hex_decode(t)`.
  `import "std/sha256"`: `sha256(t)`, `sha256_hmac(key, t)` (a `text(32)` of
  raw bytes: `hex_encode` it), in pieces `let s = sha256_new();
  sha256_update(s, part); let d = sha256_final(s);`; check a signature with
  `sha256_equal(a, b)`, never `==`. `import "std/url"`: `url_parse(t)` /
  `url_parse_ref(t)` (`/a?b` too) -> `u.scheme`, `u.host` (texts),
  `u.port` (`-1`: none), `u.path`, `u.query` (`option[text]`),
  `url_host_name(u)`, `url_text(u)`, `url_resolve(base, u)`, `url_encode(t)`, `url_decode(t)`,
  `url_query_parse(q)` -> `vec[url_param]` (`v.data[i].name`, `.value`),
  `url_query_value(v, "q")`, `vec_push(v, url_param_new(name, value))`,
  `url_query_text(v)`. `import "std/csv"`: `let r = csv_file(f);` (owns
  `f`) or `csv_text(t)`, `r.width = 3;`, then `while more invariant r.width
  == 3 { match csv_next(r) { CsvRow(row) => { .. row.data[2] ..
  free(row); } CsvFailed(e) => .., CsvEnd => { more = false; } } }`,
  `write_text(f, csv_row_text(row))`. `import "std/log"`: `let out =
  log_new(LogInfo);` (copied: pass it to tasks and functions),
  `out.log_info("request").log_text("path", p).log_int("status",
  200).log_end();` (stderr; `log_end` is required). See
  [references/patterns.md](references/patterns.md#services-signatures-urls-tables-logs).
- **HTTP**: `import "std/http"`, `"std/http_server"`, `"std/http_client"`.
  A handler is `fn(r: &http_request) -> result[http_response, http_error]`:
  `if http_route(r, "GET /orders/{id}") { let id = http_path_int(r, "id")?;
  Ok(http_json(200, v)) } else { Err(http_no_route(r)) }`; `http_text(200,
  t)`, `http_empty(204)`, `http_fail(404, f"no order {id}")`,
  `http_read_json(r)?`, `http_require(json_get_int(doc, "n"), "n")?`,
  `http_query_int(r, "page", 1)?`, `json_object().json_with("id", JInt(id))`.
  Serve with `http_run(l, http_options_new(), handler)`; with state,
  `http_run_state(l, o, closure)`, where the closure only does `let (next, a)
  = answer(s, r); s = next; a`: never assign captured state inside an `if`
  or `match` (a hole in the checker). Client: `http_get(url)`,
  `http_send(http_request_new("POST", url).http_with_json(v),
  http_client_new())`. Test a handler by calling it. See
  [references/patterns.md](references/patterns.md#an-http-service).
- **SQLite**: `import "std/sqlite"`. `let db = sql_open(path,
  sql_defaults())?; defer free(db);` (or `sql_memory()?` in tests;
  `var o = sql_defaults(); o.wal = true;`), `db.sql_exec("CREATE ..")?`,
  `let st = db.sql_prepare("INSERT INTO t (a) VALUES (?)")?; defer
  free(st); st.sql_bind_text(1, name); st.sql_run(db)?` (binds have no `?`:
  their errors come with the next step or run), `let q =
  db.sql_query("SELECT id, name FROM t", 2)?; defer free(q); while
  q.sql_step(db)? { let id = q.sql_int(0)?; let t = q.sql_text(1)?; defer
  free(t); .. }` (2 is the number of columns; `sql_text_opt` etc. for NULL),
  `let tx = db.sql_begin()?; defer free(tx); ..; tx.sql_commit(db)?` (rolls
  back otherwise). Helpers: `db: &sql_db(d)`, `q: &sql_stmt(d, 2)`. SQL is a
  str literal on one line: **bind values, never build SQL from them**. The
  error is linear: `e.code == SQL_UNIQUE`, `sql_is_duplicate(e)`,
  `free(e)`, or `r.sql_err_text("adding")?` in a function returning
  `result[T, text]`. One connection per task. See
  [references/patterns.md](references/patterns.md#sqlite).
- **UTF-8**: texts are bytes; `import "std/utf8"` reads them as code
  points. `match utf8_decode(t, i) { Char(c) => ..., Invalid => ... }`
  (any `i`; `c` is proved a scalar value) and `i = utf8_next(t, i)`
  (`requires i < n`, `i < result <= n`) walk a text with `decreases n -
  i`; `utf8_check(t)` (`== utf8_valid(t, n)`), `utf8_count(t)`,
  `utf8_append(t, c)` (needs `utf8_scalar(c)`, check input with
  `utf8_is_scalar(c)`; keeps a valid text valid), `utf8_encode(c)`.
  `utf8_char(t, i)` needs `utf8_width(t, n, i) > 0`: test
  `utf8_width_at(t, i) > 0` first. Literals are UTF-8 already
  (`text_of("é")` is a `text(2)`). See
  [references/patterns.md](references/patterns.md#utf-8-code-points-of-a-text).
- **Files, directories, sockets**: `file`, `conn`, `listener` and `udp`
  are linear handles (`close_file`, `close_conn`, `close_listener`,
  `close_udp`); every fallible call returns an enum to `match`
  (`Opened(f)`, `Listed(names)`, `Listening(l)`, `Accepted(c)`,
  `Connected(c)`, `Data(t)`). File writes are buffered (`flush(f)`;
  `close_file` flushes). A server spawns a task per connection:
  `Accepted(c) => { spawn serve(c); }`. Timeouts: `read_text_within(c,
  max, ms)` (`TimedOut`), `wait_readable(h, ms)`, `write_text_within(c, x,
  ms)` and `connect_tcp_within(host, port, ms)`; UDP: `bind_udp`,
  `send_to(u, host, port, x)`, `recv_from(u, max)`. TLS (system
  OpenSSL): `connect_tls(host, port)` (certificate and host name
  verified; `TlsFailed(why)` arm, free `why`), `connect_tls_ca(host,
  port, ca_file)`, `listen_tls(host, port, cert, key)`
  (`CertFailed(why)`); the result is an ordinary `conn`/`listener`.
  Client certificates, ALPN and a handshake timeout:
  `connect_tls_with(host, port, ca, cert, key, alpn, ms)` and
  `listen_tls_with(host, port, cert, key, client_ca, require, alpn)`
  (`""`/0/`false` for an option not used), then `tls_alpn(c)`
  (`Protocol(name)` / `NoProtocol`) and `tls_peer_verified(c)`. Unix
  sockets: `connect_unix(path)`, `listen_unix(path)` (same enums);
  `set_nodelay(c, on)`, `set_keepalive(c, on)`.
  Binary data: `import "std/files"`, `read_file(path, max)` ->
  `result[text, file_error]`; `import "std/bytes"`, `put_u32le(b, at,
  x)` / `get_u32le(b, at)` (`arr(u8)`), `text_u32le(t, at)` (offset
  proved), and for untrusted input `let (x, q) = next_u32le(t, p);` (`q`
  is `-1` past the end and stays so: test once; invariant `-1 <= p && p
  <= n`); `write_bytes(f, b)`, `match read_bytes(f, b, i, j) {
  ReadSome(k) => .., ReadEnd => .., ReadFailed(code) => .. }`,
  `seek_file(f, pos)`, `file_pos(f)`, `file_size(f)` (-1: none).
  `open_append(p)`, `open_update(p)` (read and write in place, no
  truncation), `open_new(p)` (fails with 17 if it exists) give `opened`
  too; `lock_file(f, exclusive)`, `try_lock_file`, `unlock_file(f)`
  (whole-file `flock`; unlock flushes); `file_perms(p)` gives
  `Perms(mode, uid, gid)`, `chmod(p, 0o644)` (mode proved in
  `0..0o7777`). See
  [references/syntax.md](references/syntax.md#sockets-and-directories).
- **Child processes and signals**: `match spawn_process(argv, Discard,
  Piped, Inherit) { SpawnFailed(code) => .., Spawned(p, i, o, e) => {
  free(i); free(e); match o { PipeEnd(f) => { ..; close_file(f); } }
  let st = wait_process(p); } }` (`argv` an `&arr(str, n)`/`&arr(text,
  n)`, `n >= 1`; each stream `Inherit`/`Discard`/`Piped`; a piped one is
  `PipeEnd(f)`, a plain `file`, the others `NoPipe`: one arm each).
  `process` is linear: `wait_process(p)` (exit status, `-s` after
  signal `s`) uses it up; `kill_process(p, SigTerm)`;
  `spawn_process_with(argv, env, dir, ..)`. `watch_signals(SigTerm,
  SigInt)` is a `receiver[signal]` to `select` on for a clean shutdown.
  See [references/syntax.md](references/syntax.md#processes-and-signals).

- **Files and visibility**: `import "lib/x"` sees only the `pub`
  declarations of `lib/x.tgn`; everything is private to its file unless
  written `pub` (`pub fn`, `pub type`, `pub enum`, `pub trait`,
  `pub const`; in `impl T { pub fn f(..) }`; record fields `pub id:
  int`: without it a field is used only in its record's file and `impl`
  blocks, contracts included). Imports are not
  transitive: import every module whose names you write (a file using
  `impl Hash` imports `std/hash`; one writing `vec_push` imports
  `std/vec`, even with `std/iter` imported); "which this file does not
  import" names the import to add. `pub import "x"` re-exports `x`.
  When writing a library file, mark its API `pub` and leave helpers
  private; a pub fn's signature may use only pub types. See
  docs/tooling.md.

- **Packages**: `import "github.com/u/lib/file" as lib` reads a file of
  a versioned package. The project needs a `tygin.pkg` (`tygin pkg init
  NAME`, then `tygin pkg get github.com/u/lib` or `...@v1.2.0`, which
  writes `require` lines and `tygin.lock`); `replace PATH => ../dir`
  uses a local directory. `check`/`run` never fetch: "not in the module
  cache" or "has no lock file" means run `tygin pkg get`; "do not match
  tygin.lock" means the cached copy changed. `tygin pkg tidy` drops
  unused requires, `tygin pkg verify` checks hashes offline.

## What Tygin does not have (do not fight it)

- No exceptions: failure is a `result`/`option` value, propagated with
  `?`.
- No `return`, `loop` or global variables. `x op= e;` (`+= -= *= /= %= &= |= ^= <<= >>= >>>=`) is sugar for `x = x op e;` on a var, `a[i]` or a field (the place may not contain a call). Constants exist:
  `const CELLS = WIDTH * HEIGHT` at the top level (int, `: u8`,
  `: u64`, `: i128`, bool, float, f32, str; literals, operators, other constants,
  `pi()`, `to_float`/`to_f32`/`to_int`/`to_u64`/`to_i128`, no function calls) is its
  value in code, contracts and types (`&arr(u8, CELLS)`); the name starts
  with a capital letter and cannot be reused for a local, parameter or
  field, nor as a `match` pattern. Method-call syntax is sugar: `x.f(a)` is `f(x, a)`
  (`r.area()`, `a.len()`, `v = v.vec_push(x)`, `a.free()`), `x` passed as
  `f`'s first parameter says; names are not derived from the type
  (`v.push` is not `vec_push`) and not for functions of an `as` import
  (`m.f(x)`). Functions of different `impl T` blocks, and methods of
  different traits, may share a name (`fn area` in `impl square` and
  `impl rect`): `area(x)`/`x.area()` picks by `x`'s type (a local, field,
  literal, or call with a written result type; else bind it with `let`),
  `rect.area(r)` / `Weight.size(x)` names one (needed when a type
  implements two traits that share it); a plain fn cannot share a name
  with methods, and a shared name cannot be passed as a function value.
  Function values exist
  (`f: fn(int) -> int`, pass a top-level function by name, or a closure
  `|x| x + k`), and `b.on_click(x)` calls a field's function (a field of
  function type, `own fn`/`once fn` too, wins over a method; a name that
  is both is an error). A closure
  with at most four small copyable captures (ints, bools, floats, strs,
  payload-free enums; a tuple of them counts one per part) is a
  copyable `fn`. One that captures an array,
  record, text, list, function value or more is *linear*: an `own
  fn(int) -> int` (the values move in at the closure; its body reads
  them, or changes them as its state; call it any number of times, pass it as `&own fn(..)`,
  `free(f)` when done) or, where that type is expected, a `once fn() ->
  int` (its one call uses it up; its body owns and must use up what it
  captured: a job for a task). Arrays and channels hold function values
  (`arr_new(n, double)`; `arr_empty[T = own fn(int) -> int](k)` +
  `arr_push`; `channel[T = once fn() -> int](4)`), and so do generic
  types (`option[fn() -> int]`, `vec_empty[T = own fn(int) -> int]()`,
  and with a contract: `option[fn(x: int) -> int requires x > 0]` is its
  own instance, and `Some(f) => f(v)` proves `v > 0`). A `fn` value fits where an `own fn` or
  `once fn` is expected, an `own fn` where a `once fn` is. State between
  calls: `let next: own fn() -> int = || { n = n + 1; n };` with `var
  n` changes the closure's own copy of `n` (nothing is known about it
  at a call; the outer `n` stays); a captured array or record is changed
  in place (`hist[k] = ..`, `t.sum = ..`) or replaced (`v = vec_push(v,
  x);` for a captured `var`), alive again at every return; such a
  closure cannot take `own fn`/`once fn`/`dyn` parameters. Floats follow
  IEEE in proofs too (NaN, infinities, rounding; float `%` is C's
  `fmod`, sign of the dividend; no float indices). A `str` is a
  literal only: to compare or build strings use `text` (`text_eq`,
  `append_text`). Field assignment `x.f = v` works on copyable fields:
  in an element of an array of records (`a[i].price = 5`, invariant
  proved, may change the indices only that field carries), on a local
  record (`o.id = 7`; `o.state = Paid` turns `order(Created, p)` into
  `order(Paid, p)`, invariant proved), and on a `&` record parameter's
  unindexed fields (`r.count = k` reaches the caller; its indexed
  fields keep their value). Unindexed int, fixed-width, u64, bool and
  enum fields carry their values like float fields: `o.id = 7; assert
  o.id == 7`, contracts name `o.id`, `old(o.id)`, `j.st == Failed &&
  j.st.code > 0` (an enum field's variant and payloads); a function
  that writes `&` record fields must `ensures` what callers need of
  them (fields it never writes are kept); elements of record arrays are
  read fresh. `==`, `!=`, `<` on whole records and payload enums are
  known field by field (floats by IEEE `==`, arrays by length and
  elements, an enum by variant and payloads): `if a == b` gives `a.x ==
  b.x`, `ensures result == p`, `ensures result == (a.x < b.x || a.x ==
  b.x && a.y < b.y)` for `a < b`, `same_value(r, old(r))` (NaN equal to
  itself). A part the checker does not track (array of records, text
  field bytes, a list's tail, an indexed enum) makes such a contract an
  error naming it: compare the parts instead. Calls may write inside an element
  (`fill(a[i].items, 0)`). Otherwise rebuild the record in its impl.
- `var` holds ints, bools, strs, enums, arrays, texts, lists, records,
  function values (`own fn` too), tuples and channel endpoints. A record `var` changes by `r =
  add(r, x);` (the call uses up the old one); `r.n` names its index `n`
  in invariants. A counted endpoint in a `var` keeps its count:
  `var tx = out; for i in 0..k invariant len(tx) == k - i { tx =
  put(tx, i); }` with `fn put(tx: sender[int](k), x: int) ->
  sender[int](k - 1) requires k > 0`.
- A constructor takes indices its payload and `where` don't fix from the
  expected type: in `fn p(..) -> pval(i, n)`, `PFail(e)` is a
  `pval(i, n)`; elsewhere annotate (`let r: pval(i, n) = ...`) or write
  `PFail[i = i, n = n](e)`.
- Tuples: `-> (a: int, b: int)`, `let (a, b) = f();`, parameters
  `fn span(r: (int(lo), int(hi))) -> int(hi - lo)` (unbound names in the
  parts are implicit indices), nested `((a, b), c)` and `let ((a, b), c)
  = e;`. A tuple holding an array/record/list is linear: take it apart
  with `let (..)` and use each part up (`_` drops only copyable parts).
  `t.0`, `t.1.0.2` read a part (a copy; a linear part is borrowed in
  place, `len(t.1)`, `t.1[i]`, `f(t.1)`, and owned only by `let (..)`),
  and in invariants/contracts `t.0` is its value, `len(t.1)` an array
  part's length. A `var` may hold a tuple, reassigned whole (`st = (st.1,
  st.0 + st.1);`, `acc = step(acc);`) or by part (`st.0 = 5`, `t.1[i] =
  v`; a linear part cannot be overwritten): a loop forgets the parts it
  writes except what the invariant says about `st.0`, `st.1`. `p:
  &(arr(int, n), int)` borrows a tuple variable (writes reach the
  caller; `ensures p.1 == old(p.1) + 1`). Tuples are record fields and
  payloads (`ends: (int, int)`, `s.ends.0` in contracts, `s.ends.0 = 1`),
  array elements written without indices (`arr((int, int), n)`: scalar
  parts are tracked, `forall k :: .. e[k].0 <= e[k].1`, `e[i] = (x, y)`,
  `e[i].1 = v`, `arr_new(n, (0, 0))`; linear ones via `arr_empty[T =
  (text, int)](k)` + `arr_push`), type arguments (`vec_empty[T = (int,
  bool)]()`), channel messages and task results; `==`, `<` and print
  work part by part (`println((1, true))` shows `(1, true)`).
- Arrays hold records and texts (`arr(order, n)`, `arr(text, n)`), but
  no value can fill every slot, so they start empty and grow:
  `var a = arr_empty[T = order](8); a = arr_push(a, new_order(1, 30));`,
  `let (last, rest) = arr_pop(a);` (needs `len(a) > 0`). Elements are
  linear: `a[i].price` and `f(a[i])` (a `&` param) borrow in place,
  `a[i].price = 5` and `a[i].items[k] = v` write in place (the record's
  invariant proved for the new value),
  `let x = a[i];` is an error, `replace(a, i, v)` swaps one out, and
  `free(a)` frees all. Each read knows the record's invariant, not which
  indices it had. Array elements and channel
  messages are written without indices (`arr(order, n)`, `sender[part]`,
  `sender[arr(int)]`); a message cannot be an array of records or texts.
- Arrays of arrays: `arr(arr(int), n)` holds rows of any lengths (rows
  of texts, records and lists too: `arr(arr(text))`, `arr(arr(order))`,
  whose elements `g[i][j]` borrow in place). Build with `var g =
  arr_empty[T = arr(int)](h); g = arr_push(g, arr_new(w, 0));`; `g[i][j]`
  reads and `g[i][j] = v` writes in place, `len(g[i])` is the row's
  length, `f(g[i])` lends a row to a `&arr(int, m)` param, `replace(g, i,
  r)` swaps a row, `free(g)` frees all. Every row's length is tracked
  (state it as `forall i :: 0 <= i && i < n ==> len(g[i]) == w`; writes
  into rows keep it), and so are the contents of rows of ints, fixed
  widths, simple enums and texts (their lengths): `g[i][j] = v` then
  `g[i][j] == v`, `ensures forall i, j :: 0 <= i && i < h && 0 <= j && j
  < w ==> g[i][j] == 0`, `old(g)[i][j]`, `spec fn rect(g: arr(arr(int)),
  h: int, w: int) -> bool`. Like a plain array, a loop or a callee that
  writes into rows forgets their contents (not lengths) except what its
  invariant or `ensures` states; `f(g[i])` changes only row `i`. Rows of
  bools, floats, records and rows are unknown at each read (lend the row
  to a `&` param). `vec[arr(int)]` works too (`vec_empty[T = arr(int)]()`).
- Generic type arguments are index-free plain types (int, bool, str,
  float, enums, records, `text`, and arrays written without a length:
  `option[arr(int)]`, `keep[T = arr(int)]`; the length comes through as
  an index, contents do not; `vec[arr(int)]` is a vec of rows).
  `option[text]`, `option[arr(int)]`, `result[order, E]`, `pair[order, int]`
  are linear like what they hold (free them or match them; no `Copy`),
  and so are `vec[order]`/`vec[text]`. Give type parameters bounds for what the body does:
  `[T: Eq]` for `==`, `[T: Ord]` for `<` (int, float, simple enums,
  texts by bytes, records field by field; not str or bool), `[T: Show]`
  for `print`, `[T: Copy]` to use a value twice or drop it; join with
  `+`. **Only `Copy` copies**: with `[T: Ord]` alone each `T` value is
  used exactly once (`==`, `<`, `print` only borrow), so a generic that
  copies (`var best = a[0]`, `if b < a { a } else { b }`) needs `[T:
  Ord + Copy]` ("'T' is only 'Ord' here" says so). A
  bounded generic is checked once against its bounds and at each call;
  with only `T: type` it is checked per instance (so `==` fails there for
  str and enums or records holding one). Texts, and records and enums
  whose fields have `Eq`/`Ord`/`Show`, satisfy those bounds; they are
  linear, so take `&T` (a plain copy at an int) and drop a `T` you no
  longer need with `free(x)` (any type; nothing happens for a copyable
  one): `fn max[T: Ord](a: T, b: T) -> T { if b < a { free(b); a } else
  { free(a); b } }` works for ints and texts. In a bounded
  generic a `T` has no arithmetic, `match` or static value. Generic
  `max`, `min`, `clamp` (any `Ord`), `index_of(a, &x)`, `is_sorted`,
  and `max_of`, `min_of`, `sort` (`Ord + Copy`) are in `std/order.tgn`
  (`sort`, a heapsort, ensures `perm_of(a, old(a), n)` and `in_order(a, n)`, i.e. `a[i]
  <= a[j]` for `i <= j`: for ints and enums with nothing to show, so
  `requires in_order(a, n)` on a binary search takes a sorted array as it
  is; for floats only when `no_nan(old(a), n)`, no element a NaN).
- **Traits** are bounds you define: `trait Shape { fn area(s: &Self) ->
  int ensures result >= 0 }` (a method with a body is a default, used
  by impls that leave it out),
  `impl Shape for rect { fn area(r: &rect(w, h)) -> int ensures result
  == w * h = r.w * r.h }` (one impl per type; it may require less and
  ensure more than the trait, never the reverse), then `fn total[T:
  Shape](a: &T, b: &T) -> int = area(a) + area(b)`. A call `area(x)`
  picks the impl from `x`'s type at compile time. A trait bound alone is
  not `Copy` (nor is `Eq`/`Ord`/`Show`): borrow (`&T`) or add `Copy`. `trait Sized2: Measure`
  makes Measure a supertrait (every impl's type needs both; `T: Sized2`
  can call Measure's methods). A *static method* takes no `Self` and
  makes one: `trait Zero { fn zero() -> Self ensures result == 0 }`;
  call it `zero[Self = int]()`, by the expected type (`let z: int =
  zero();`, `var s: T = zero();`, a result or argument type), or in a
  generic as `T.zero()` (T a type parameter or `Self`; a local may not
  be named like a type parameter); `import "std/default"` gives
  `Default` (`default()`) for int, bool, float, str, text, unit,
  option, vec, and `arr_default[T = int](n)`. Contracts may speak about
  `Self` values (`ensures result == 0`, `requires a + b < 100` over
  `Self` params): each impl must refine them at its type (and restate a
  `requires` it relies on), a bounded generic's own check drops them,
  and each concrete instance proves them with the impl's contract.
  *Associated types*: `trait Iter { type Item; fn next(it: &Self) ->
  option[Self.Item] }`, each impl binds it (`type Item = int;`, a
  generic impl `type Item = T;`), generic code writes `I.Item` (`(I as
  Iter).Item` if two bounds declare it) and bounds it in the brackets:
  `fn sum[I: Iter, I.Item: Add + Copy](it: &I) -> I.Item`. Without
  `Copy` an `I.Item` is linear in the generic (free it); each instance
  sees the impl's type. Fix it in the bound to use it as that type in
  the body: `fn total[I: Iter[Item = int]](it: &I) -> int` adds items
  with `+` (each call checks the impl binds `int`; `[T: type, I:
  Iter[Item = T]]` infers `T`); on a function's type parameters and a
  generic impl's (`impl[A: Iter, B: Iter[Item = A.Item]] Iter for
  chained[A, B]`: the type has the trait only when they agree), not a
  generic type's.
  `impl[T: Hash] Hash for option[T] { ... }`
  is a generic impl for every instance (impls may not overlap; the
  library already has this one, so option keys hash). Generic types take
  bounds too: `type map[K: Ord, V: Copy]`. For run-time dispatch (a
  mixed collection of shapes) use a *trait object*: `dyn Shape(r)` packs
  `r` into a linear `dyn Shape` (free it), `area(d)` calls the packed
  type's impl and knows only the trait's contract; `&dyn Shape` borrows;
  the mixed array is `arr(dyn Shape, n)`, built with `var a =
  arr_empty[T = dyn Shape](k);` and `a = arr_push(a, dyn Shape(x));`
  (`area(a[i])` borrows in place, `replace` swaps one out). The
  trait must be object safe (each method takes `Self` once, first, and
  no `requires` names it: no static methods; associated types only
  fixed in the type: `dyn Iter[Item = int]`, packed by `dyn Iter(c)`
  (fixed from `c`'s impl) or `dyn Iter[Item = int](c)`). See
  [references/syntax.md](references/syntax.md#traits).
- Contents are tracked for `int`, `bool`, `float`, `f32`, extern struct (`a[k].x`) and *simple enum* arrays
  (`enum Color { Red, Green }`: no payloads; contents are the tags, so
  `a[1] = Blue; assert a[1] == Blue;`, `spec fn f(a: arr(Color), n:
  int)`, `perm`/`swap` and `map[Color, V]` membership all work); a read
  from a str or payload-enum array is "some value". Lemmas take
  contents `arr(int)` (or `arr(Color)`, which knows nothing of the tag
  range) plus a separate length, never arrays or lists. An array
  *inside* a payload (`Numbers(a: arr(int))`, a record payload,
  `Some(a)`) keeps its contents and length from the constructor to the
  `match` that takes it out, also through a record's field; a payload
  changes only by an owned `match` and a new value. Contracts name it by
  a path: `requires c == Full && len(c.xs) > 0`, `ensures r == Full &&
  r.xs[0] == 7` (`c.Full.xs` when several variants have `xs`; nested
  `h.b.items`, `o.value` of an `option[arr(int)]`); int, bool and float
  payloads and the indices of a record payload are named too: `ensures
  r == At ==> r.at < n`, `o.value.n` of an `option[box]`; proofs only (at run
  time `match`), and meaningless unless the variant is stated beside it.
  Without one, a `&parcel` parameter may hold any array: check `len(a)`.
- A loop body cannot use up a linear value created outside the loop
  (unless it is a `var` refilled in the same iteration).
- `print` works on ints, bools, floats, strs, texts, enums and records
  whose fields can all be shown (not files, conns, functions or a bare array).
- Built-in names (`close`, `free`, `len`, `send`, `recv`, `slice`,
  `replace`, `print`, `try_get`, `try_set`, `try_div`, ...) cannot be redefined: name a transition
  `close_account`, not `close`.

## References

- [references/syntax.md](references/syntax.md): the language in complete,
  verified programs: declarations, types, statements, built-ins,
  enums, generics, records, function values, proofs, tasks, texts and files,
  calling C, gradual verification (checked/trusted fns). Read it
  before using a feature you have not used yet.
- [references/patterns.md](references/patterns.md): verified idioms:
  input validation, binary search, sorting with `sorted` + `perm`, lists
  with lengths in their types, a state machine kept in a slot array,
  word count over `read_byte`, line input into a growing buffer, a
  parallel sum over a counted channel of records, parsing and printing
  JSON (`std/json.tgn`).
- [references/diagnostics.md](references/diagnostics.md): every common
  error message, what it means, and the usual fix; how to debug a proof.
