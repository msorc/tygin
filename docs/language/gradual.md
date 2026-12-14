# Gradual verification

Tygin proves every array index, divisor and `match` before it compiles a
program, so the C it emits has no runtime checks. That is the goal, but
it is a lot to ask of code that is being written, ported or prototyped.
Gradual verification gives such code a way in without giving up safety:

| Tool | What is not proved | What keeps it safe |
|---|---|---|
| `try_get(a, i)`, `try_set(a, i, v)`, `try_div(a, b)` | the index or divisor | the operation tests it at run time and tells you |
| `checked fn` | array indices, divisors and `match` coverage | a runtime check where the proof failed |
| `trusted fn` | its own `ensures` and result-type indices (everything else as in a checked fn) | **you** vouch for its contract; callers rely on it |
| `assume e;` (trusted fns only) | `e` | **you** do |

Verification is then something you add step by step: write a `checked
fn`, see where runtime checks remain (`tygin emit-c` shows them as
`tl_check_*` calls), and add invariants and `requires` until none do;
then drop `checked`. A complete example is
[examples/checked.tgn](../../examples/checked.tgn).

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
overflow off

checked fn sum_first(a: &arr(int, n), k: int) -> int {
  var s = 0;
  var i = 0;
  while i < k {    // no invariant: nothing here needs proving
    s = s + a[i];  // tested at run time: i < n is not known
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
- a divisor (`/` and `%`), or
- a `match`'s coverage (a variant without an arm, not proved impossible)

fails, it is not an error: that one operation gets a runtime check
instead, and after it the checker assumes the fact (the program would
have stopped otherwise). Operations it does prove get no check, so the
verified parts of a checked fn cost nothing at run time.

A failed check prints the position and what went wrong on stderr, after
flushing what the program printed so far, and stops the program with
**exit status 4**:

```
tygin: runtime check failed at prog.tgn:7:15: index 3 is out of bounds for length 3
tygin: runtime check failed at prog.tgn:3:59: division by zero
tygin: runtime check failed at prog.tgn:5:39: no arm of this 'match' covers 'Circle'
```

(Status 1 is bad input to `read_int`, 2 out of memory (or an array too large for memory), 3 a deadlock or
a `recv` with no sender left; see [concurrency](concurrency.md).)

Everything else is still proved in a checked fn, and a failure is an
error as anywhere else, with a note saying the function is checked:

- its own `ensures`, the result type, loop invariants that are written,
  record invariants, `assert`s, `nat` annotations;
- the `requires` of the functions it calls (a callee's own safety rests
  on them; test the condition with `if` first);
- slice and byte bounds (`slice`, `byte_at`, `arg`), array lengths of
  `arr_new`, counted channels, and overflow checking;
- termination of recursive calls and loops with `decreases` (loops
  without `decreases` are allowed, as everywhere);
- linearity, borrowing and types.

Erased code never runs, so it cannot be tested: an index in an `assert`,
a lemma argument or a `spec fn` must be proved even in a checked fn.

Loops without invariants work as anywhere: the checker forgets what the
body changes, so nothing is known about `i` after the loop head, and
every index that depends on it is tested. Write an invariant (or use
`for i in 0..n`) and the tests go away.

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
body is checked as in a checked fn: indices, divisors and `match`
coverage get runtime checks where unproved, and every other obligation
is proved, with an error if it fails:

- the `requires` of every function it calls (the callee was verified
  assuming them, so skipping one could break memory safety inside
  verified code);
- record invariants at construction and after writes through fields,
  and enum `where` clauses (other code reads those values relying on
  them);
- loop invariants (they are assumed at the loop head, so an unproved
  one could remove a runtime check), `assert`s and annotations;
- counted channels, `slice`/`byte_at`/`arg` bounds, `arr_new` lengths;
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
  Generic functions may be checked or trusted; each instance is.
- `assume` is a keyword.
- A runtime check stops the whole program (status 4), also from a task.
- Outside checked and trusted fns and the three `try_` built-ins, the C
  code has no runtime checks.

## Known gaps

- Only indices, divisors and `match` coverage become runtime checks;
  `slice`, `byte_at`, `arg`, `arr_new` lengths and callee `requires` must
  still be proved in a checked fn (use `try_` operations or `if` tests).
- `try_set` writes array variables and `&` parameters, not fields.
- `try_get`/`try_set` do not work on arrays of linear enums.
- Overflow checking stays a proof in checked fns (no overflow checks at
  run time).
- A trusted fn's skipped contract proofs are not reported as warnings;
  search for `trusted fn` and `assume`.
