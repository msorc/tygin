# Gradual verification

Tygin proves every array index, divisor and `match` before it compiles a
program, so the C it emits has no runtime checks. That is the goal, but
it is a lot to ask of code that is being written, ported or prototyped.
Gradual verification gives such code a way in without giving up safety:

| Tool | What is not proved | What keeps it safe |
|---|---|---|
| `try_get(a, i)`, `try_set(a, i, v)`, `try_div(a, b)` | the index or divisor | the operation tests it at run time and tells you |
| `checked fn` (or a `checked` line for a whole file) | array indices, divisors, `match` coverage, overflow, shift amounts, built-in bounds and the plain `requires` of callees | a runtime check where the proof failed |
| `trusted fn` | its own `ensures` and result-type indices (everything else as in a checked fn) | **you** vouch for its contract; callers rely on it |
| `assume e;` (trusted fns only) | `e` | **you** do |

Verification is then something you add step by step: write a `checked
fn` (or start the file with a `checked` line), see where runtime checks
remain ([`tygin audit`](../tooling.md#audit) lists them), and add
invariants and `requires` until none do; then drop `checked`
([Prototype first](#prototype-first) walks through it). Complete
examples are [examples/checked.tgn](../../examples/checked.tgn) and
[examples/prototype.tgn](../../examples/prototype.tgn).

Loops get [inferred invariants](loops.md#what-you-need-not-write) first:
the index and the counter of a plain loop are proved, not tested.

## Checked operations

Three built-ins test their precondition at run time instead of needing
it proved. They can be used in any function.

```tygin
fn first_or(a: &arr(int, n), d: int) -> int = match try_get(a, 0) {
  Just(v) => v,
  Nothing => d,
}

fn main() {
  let a = arr_new(3, 7);
  println(first_or(a, -1));  // 7
  if try_set(a, 5, 1) {      // false: 5 is out of bounds, nothing written
    println("written");
  }
  match try_div(10, 0) {
    Just(q) => println(q),
    Nothing => println("no quotient"),
  }
  free(a);
}
```

- `try_get(a, i)` borrows the array (or text) `a` and returns
  `maybe[T]`, a built-in enum `enum maybe[T: type] { Nothing, Just(value: T) }`:
  `Just(a[i])` when `0 <= i < len(a)`, else `Nothing`. The checker knows
  exactly that, so where the index *is* proved the `Nothing` arm can be
  left out, and for int, bool and simple-enum arrays `Just(v)` gives `v == a[i]`
  (`same_value(v, a[i])` for floats).
  Elements are copied out, so arrays of linear enums are rejected (look at
  `a[i]` in place after testing `i < len(a)`).
- `try_set(a, i, v)` writes `a[i] = v` when `i` is in bounds and returns
  whether it did (a `bool` the checker knows is `0 <= i && i < len(a)`;
  the contents are updated on that condition). `a` is an array variable
  or a `&` parameter; a field (`p.items`) is rejected; use a write in a
  checked fn there. Texts are immutable and arrays of linear enums use
  `replace`.
- `try_div(a, b)` is `Just(a / b)` (truncating, like `/`), or `Nothing`
  when `b == 0` or when the quotient does not fit (`INT64_MIN / -1`).
  `Just(q)` gives `b != 0` and `q == a / b`.

`maybe` is added only to programs that use these built-ins or mention
it; such a program cannot declare its own `maybe`, `Nothing` or `Just`.
`maybe[int]` can be written in signatures like any generic enum.
`maybe` is a separate enum from the built-in `option` (`?` works on
`option` and `result`, not on `maybe`); convert with one `match`:
`match try_get(a, i) { Just(v) => Ok(v), Nothing => Err(OutOfRange(i)) }`,
then chain with `?` ([Error handling](errors.md)).

## `checked fn`

```tygin
checked fn sum_first(a: &arr(int, n), k: int) -> int {
  var s = 0;
  var i = 0;
  while i < k {    // no invariant: nothing here needs proving
    s = s + a[i];  // tested at run time: i < n, and that the sum fits
    i = i + 1;
  }
  s
}

fn main() {
  let a = arr_new(3, 5);
  println(sum_first(a, 2));
  free(a);
}
```

In a `checked fn` the checker still tries every proof. When the proof of

- an array index (`a[i]` read or written, `p.items[i]`, `replace(a, i, v)`),
- a divisor (`/` and `%`),
- a `match`'s coverage (a variant without an arm, not proved impossible),
- an overflow: a runtime `+`, `-`, `*`, `<<`, `/`, `%` or unary `-` of
  ints, `u64` or `i128` values whose result may leave its type (where
  overflow is an error, the default; see [Overflow](#overflow) below),
- a shift amount (`<<`, `>>` by `0..63`),
- the range of a [view](arrays.md#lending-a-part-aij), `f(a[i..j])` (that two
  views do not overlap is always proved),
- a built-in's bounds: `slice(a, i, j)`, `byte_at(t, i)`, `arg(i)`,
  `append_byte(t, b)` and the length of `arr_new(n, v)`, or
- a callee's `requires` (and the range of a parameter's type, `x: u8`),
  where it is a plain condition over the call's arguments (see
  [Callee preconditions](#callee-preconditions) below),
- a conversion that must fit: `to_u8`, `to_u16`, `to_u32`, `to_i8`,
  `to_i16`, `to_i32` of an int, `to_u64` of an int or an `i128`, and
  `to_int` of a `u64` or an `i128` (`to_int` of a float has no
  obligation: it saturates), or
- a value stored in a fixed-width array element, record field, `var` or
  annotated `let` (`a[i] = n` into an `arr(u8, k)`, `px { r: n }`,
  `var v: u8`) whose range is not proved

fails, it is not an error: that one operation gets a runtime check
instead, and after it the checker assumes the fact (the program would
have stopped otherwise). Operations it does prove get no check, so the
verified parts of a checked fn cost nothing at run time. The
solver gets a small, fixed amount of work for each of these proofs, so a
hard one becomes a check rather than a long wait; an `assert` of the
step in between brings it back.

A failed check prints the position and what went wrong on stderr, after
flushing what the program printed so far, and stops the program with
**exit status 4**:

```
tygin: runtime check failed at prog.tgn:7:15: index 3 is out of bounds for length 3
tygin: runtime check failed at prog.tgn:3:59: division by zero
tygin: runtime check failed at prog.tgn:5:39: no arm of this 'match' covers 'Circle'
tygin: runtime check failed at prog.tgn:6:9: this '+' overflows int64
tygin: runtime check failed at prog.tgn:9:3: precondition of 'pick' does not hold: i < j (i = 5, j = 3)
tygin: runtime check failed at prog.tgn:4:36: to_u8(...): 300 does not fit in u8
tygin: runtime check failed at prog.tgn:10:3: value 256 does not fit in u8
tygin: runtime check failed at prog.tgn:4:11: the bounds of slice(t, i, j) are out of range: 0 <= i <= j <= len(t) is false
```

(Status 1 is bad input to `read_int`, 2 out of memory (or an array too large for memory), 3 a deadlock or
a `recv` with no sender left; see [concurrency](concurrency.md).)

Everything else is still proved in a checked fn, and a failure is an
error as anywhere else, with a note saying the function is checked:

- its own `ensures`, the result type, loop invariants that are written,
  record invariants, `assert`s, `nat` annotations, a fixed-width part
  of a tuple stored in an array, a fixed-width value sent on a channel,
  and `f32_from_bits`'s argument;
- the parts of a callee's `requires` that cannot be tested at run time
  (below);
- counted channels;
- termination of recursive calls and loops with `decreases` (loops
  without `decreases` are allowed, as everywhere);
- linearity, borrowing and types.

Erased code never runs, so it cannot be tested: an index in an `assert`,
a lemma argument or a `spec fn` must be proved even in a checked fn.

Loops without invariants work as anywhere: the checker forgets what the
body changes, so nothing is known about `i` after the loop head, and
every index that depends on it is tested. Write an invariant (or use
`for i in 0..n`) and the tests go away.

### Overflow

Where overflow is an error (the default, `overflow check`), an
operation of a checked fn whose result the checker cannot prove in range
is computed with a test: `+`, `-` and `*` with the C compiler's
`__builtin_add_overflow` (`sub`, `mul`) in the operation's own type
(`int64_t`, `uint64_t`, `__int128`), `x << k` by comparing `x` with the
type's limits shifted right by `k`, `x / y` and `x % y` against the one
quotient that does not fit (`MIN / -1`), and `-x` against `-MIN`. The
result is then the mathematical one, as the checker assumes. A u64 `-`
that would go below 0 stops with `this '-' goes below 0`. Operations
under `wrap_u64(...)` wrap on purpose and are not tested. In a file with
`overflow warn` or `overflow off` nothing changes: a failure there is a
warning, or not checked at all ([Overflow](overflow.md)).

```tygin
checked fn total(a: &arr(int, n)) -> int {
  var s = 0;
  for x in a {
    s = s + x;  // tested: nothing bounds the elements
  }
  s
}

fn main() {
  let a = arr_new(3, 5);
  println(total(a));
  free(a);
}
```

### Conversions and fixed-width stores

`to_u8(x)` and the other conversions that prove `x` fits are tested the
same way: the argument is evaluated once, compared with the target's
range (`to_int` of a `u64` against `2^63 - 1`, `to_u64` of an int
against 0, of an `i128` against `0..2^64 - 1`, `to_int` of an `i128`
against the int range), and the program stops with `to_u8(...): 300
does not fit in u8` (the target is `int` or `u64` for those). Where a
stored value must fit a fixed width, the expression that supplies it
is tested and the message reads `value 256 does not fit in u8`. Only
the node whose proof failed gets a test, and the range holds after it.
Fixed-width parts of a tuple stored in an array of tuples are still
proved. `wrap_u8(x)` never needs one: it reduces on purpose.
`low_byte` and `put_byte` in
[examples/checked.tgn](../../examples/checked.tgn) show both.

### Callee preconditions

A callee's `requires` is split at its top-level `&&`s, and each part the
checker cannot prove becomes a test before the call, if it is a plain
condition over the call's arguments:

- int, bool, `u64` and `i128` parameters, literals and constants;
- `len` of an array or text argument (and the static lengths that name
  it: `n` in `a: &arr(int, n)`), int and bool fields of a record
  argument (and the indices they carry), the variant of a simple enum
  (`s != Shipped`);
- `+`, `-`, `*`, unary `-`, comparisons, `==`/`!=`, `&&`, `||`, `!`,
  `==>`, `<==>` and `if c { x } else { y }`.

The arguments are evaluated once, left to right, into temporaries; each
failed part is tested on those values; then the function is called.
The test computes the condition exactly as the proof reads it, with
mathematical integers: the C code evaluates it in `__int128`, and the
checker admits only conditions whose every intermediate value provably
fits there (an int or a length is at most `2^63` in size, a product of
two of them at most `2^126`). A condition with more arithmetic than
that (`x * y * z < 100`) is not tested: test it with an `if` before
the call. The range of a parameter's type (`x: u8`, `n:
nat`) is tested the same way.

```tygin
fn pick(a: &arr(int, n), i: int, j: int) -> int
  requires 0 <= i && i < j && j < n
{
  j - i
}

// Each part of pick's 'requires' that is not proved is tested before
// the call: here all of them.
checked fn spread(a: &arr(int, n), i: int, j: int) -> int = pick(a, i, j)

fn main() {
  let a = arr_new(4, 0);
  println(spread(a, 1, 3));
  free(a);
}
```

A part that mentions what does not exist at run time stays a proof
obligation, and its error says why it cannot be a check: array contents
(`a[i] > 0`, `sorted(a, n)`), quantifiers, spec fns, division, `old`,
ghost values, or a static index no argument carries. The same holds for
calls through a function value or a trait object and for `spawn f(x)`:
their preconditions are proved as anywhere.

```text
error: precondition of 'first' may not hold
  --> prog.tgn:11:42
   |
11 | trusted fn bad(a: &arr(int, n)) -> int { first(a) }
   |                                          ^
  = 'first' (line 6) requires forall k :: 0 <= k && k < n ==> a[k] >= 0 (part of n > 0 && (forall k :: 0 <= k && k < n ==> a[k] >= 0))
  = this part cannot become a runtime check: it has a quantifier ('forall' or 'exists')
  = cannot prove: forall k :: 0 <= k && k < n ==> a[k] >= 0
  = counterexample: a = [others: -1], n = 1
```

## `checked` files

A line `checked` at the top of a file, with the imports (and the
`overflow` line), makes every `fn` of that file a checked fn: `main`,
`impl` functions and `test fn`s too. A `trusted fn` stays trusted;
lemmas, axioms, spec fns, `extern fn`s and `convert fn`s are not
affected. The line applies to its own file only, like `overflow`: an
imported file keeps its own setting.

```tygin
checked

fn mean(a: &arr(int, n)) -> int {
  var s = 0;
  for x in a {
    s = s + x;  // overflow tested
  }
  s / n  // divisor tested
}

fn main() {
  let a = arr_new(4, 3);
  println(mean(a));
  free(a);
}
```

The word must be alone on its line (a `checked fn` declaration starts
with the same word); `tygin fmt` keeps the line where it is.

## Prototype first

Start a new program, or a port, with a `checked` line, and it runs as
soon as it type-checks and its resources are used up correctly. What
the checker cannot prove is tested at run time; nothing is unsafe.

1. **Write it checked.** [examples/prototype.tgn](../../examples/prototype.tgn)
   counts scores into buckets with no `requires` and no invariant:

   ```
   checked

   fn histogram(scores: &arr(int, n), buckets: int) -> arr(int, buckets) {
     let h = arr_new(buckets, 0);
     for s in scores {
       let b = s * buckets / 100;
       h[b] = h[b] + 1;
     }
     h
   }
   ```

2. **See the checks.** `tygin audit` lists each one with its position:

   ```text
   $ tygin audit prototype.tgn
   prototype.tgn:14:19: runtime: histogram: the array length is negative
   prototype.tgn:16:13: runtime: histogram: overflow of s * buckets
   prototype.tgn:17:7: runtime: histogram: bounds of h[b]
   prototype.tgn:17:13: runtime: histogram: overflow of h[b] + 1
   prototype.tgn:38:5: runtime: show: precondition of 'bar': 0 <= width
   prototype.tgn:38:5: runtime: show: precondition of 'bar': width <= 60
   prototype.tgn:38:10: runtime: show: overflow of h[i] * 10
   7 entries: 7 runtime
   ```

   Each is a question the code does not answer yet: can `buckets` be
   negative? Are the scores in `0..99`? Can a count reach `2^63`?

3. **Answer them in the contract.** `requires 1 <= buckets && buckets <=
   100`, `requires forall k :: 0 <= k && k < n ==> 0 <= scores[k] &&
   scores[k] <= 99`, `requires n <= 1000000` and an invariant on the
   counts (`h[b] <= i`), or `if` tests at the edge of the program where
   the input comes in. Each one removes checks; `tygin audit` shows
   which remain.

4. **Drop `checked`.** When a function has no `runtime` entries left,
   the proofs are complete: delete the `checked` line (or write
   `checked fn` only on the functions still in progress). From then on
   a change that breaks a proof is a compile error again.

[Tutorial chapter 17](../tutorial/17-gradual-verification.md) does the
same with a longer example.

## `trusted fn`

```tygin
trusted fn isqrt(x: nat) -> (r: int)
  requires x <= 1000000000000
  ensures r >= 0 && r * r <= x && x < (r + 1) * (r + 1)
{
  var r = 0;
  while (r + 1) * (r + 1) <= x
    invariant 0 <= r && r <= 1000000
    decreases x - r
  {
    r = r + 1;
  }
  r
}

fn main() {
  let r = isqrt(17);
  assert r == 4 || r * r <= 17;  // callers rely on the ensures
  println(r);
}
```

**A trusted fn is an escape hatch, and it is loud on purpose.** It is
a checked fn whose **own contract is not proved**: exactly two kinds of
obligation are skipped, without a report:

1. its `ensures` clauses, and
2. the indices of its result type (`-> arr(int, k)`, `-> reply(true)`,
   `-> int(x + 1)`), which are a contract in the same way.

Callers rely on both as stated, the way they rely on an
[axiom](proofs.md) or an [extern fn](ffi.md). Everything else in the
body is checked as in a checked fn: indices, divisors, `match`
coverage, overflow, built-in bounds and testable callee `requires` get
runtime checks where unproved, and every other obligation is proved,
with an error if it fails:

- the `requires` of every function it calls (the callee was verified
  assuming them, so skipping one could break memory safety inside
  verified code); a part that can be tested at run time is tested, as
  in a checked fn;
- record invariants at construction and after writes through fields,
  and enum `where` clauses (other code reads those values relying on
  them);
- loop invariants (they are assumed at the loop head, so an unproved
  one could remove a runtime check), `assert`s and annotations;
- counted channels (`slice`/`byte_at`/`arg` bounds, `arr_new` lengths
  and overflow are tested at run time where unproved, as in a checked
  fn);
- termination (a recursive call or a loop with `decreases`), linearity,
  borrowing and types.

What that means:

- **A wrong `ensures` or result index on a trusted fn makes the checker
  believe something false about every call.** Callers' array accesses
  and `match`es proved from it are then unchecked and may go out of
  bounds or reach a missing arm. That is the whole trust, and the only
  way a trusted fn can harm code outside it.
- Inside the body, the only other unproved facts are the `assume`s you
  write (below).
- The `requires` of the trusted fn itself is assumed in its body and
  proved at each call, as for any function.

Prefer `checked fn` when the goal is safety; use `trusted fn` for code
whose contract you are sure of but cannot prove yet (nonlinear
arithmetic is the usual case), and keep each one small.

## `assume`

```tygin
trusted fn at(a: &arr(int, n), i: int) -> int {
  assume 0 <= i && i < n;
  a[i]  // no runtime check: the fact was assumed
}

fn main() {
  let a = arr_new(3, 1);
  println(at(a, 2));
  free(a);
}
```

`assume e;` adds `e` as a fact without proof, like `assert` but without
the check. It is erased (no runtime code) and is allowed **only in a
trusted fn**, so every unproved fact in a program sits in a function
marked `trusted`. A lemma cannot use it (state an [axiom](proofs.md)
instead). Assuming something false removes runtime checks that would
have caught it: the program may then read out of bounds.

## Rules at a glance

- `checked` and `trusted` come before `fn`, also inside `impl`; not on
  `lemma`, `axiom`, `spec fn` or `extern fn`, and not both. They are
  keywords only there, so `checked` and `trusted` stay usable as names.
- A `checked` line alone at the top of a file makes every plain `fn` of
  that file checked (not trusted, extern or convert fns); one per file.
  Generic functions may be checked or trusted; each instance is.
- `assume` is a keyword.
- A runtime check stops the whole program (status 4), also from a task.
- Outside checked and trusted fns and the three `try_` built-ins, the C
  code has no runtime checks.

## Known gaps

- Callee `requires` over array contents, quantifiers or spec fns, and
  counted channels, must still be proved in a checked fn (use `try_`
  operations or `if` tests), as must the `to_u32` argument of
  `f32_from_bits`, a fixed-width part of a tuple stored in an array and
  a fixed-width value sent on a channel.
- A failed `requires` check prints the values of the int, bool, `u64`
  and `i128` parameters and the lengths its failed part mentions, not
  of other things (fields, enum variants).
- `try_set` writes array variables and `&` parameters, not fields.
- `try_get`/`try_set` do not work on arrays of linear enums.
- A trusted fn's skipped contract proofs are not reported as warnings;
  `tygin audit` lists every `trusted fn` and `assume`, and `tygin audit
  -deny trusted` fails if there are any.
