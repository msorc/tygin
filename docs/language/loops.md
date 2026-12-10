# Loops and mutable locals

## `var`

```tygin
fn count_down(n: nat) -> int {
  var k = n;          // a mutable local
  var steps = 0;
  while k > 0 invariant k >= 0 decreases k {
    k = k - 1;        // assignment
    steps = steps + 1;
  }
  steps
}

fn main() { println(count_down(5)); }
```

- `var x = e;` declares a mutable local holding an `int`, `bool`, `str`
  or enum. Arrays and records are linear and are passed along instead of
  stored in a `var`.
- `x = e;` assigns. Assigning to a `let` binding is an error.
- `var k: nat = 0;` keeps `nat` on every assignment: each new value is
  proved `>= 0`, and loops may assume it.
- The checker tracks a `var` in SSA style: each assignment gives it a new
  index, so `x = x + 1` is understood exactly.
- After `if` or `match`, a var holds whichever value the path that ran
  gave it (an `ite` over the conditions).
- The right side of `&&` and `||` may not assign.

## `while`

```tygin
fn sum(a: &arr(int, n)) -> int {
  var i = 0;
  var s = 0;
  while i < n
    invariant 0 <= i && i <= n     // may be given several times
    decreases n - i                // optional: proves termination
  {
    s = s + a[i];                  // in bounds: from the invariant and i < n
    i = i + 1;
  }
  s
}

fn main() { let a = arr_new(4, 2); println(sum(a)); free(a); }
```

A loop is checked once, for an arbitrary iteration:

1. Every `invariant` is proved when the loop is reached.
2. Every var assigned anywhere in the body is *forgotten*: it gets an
   arbitrary value, and only the invariant is assumed about it.
3. The body is checked assuming the condition. At its end the invariant
   is proved again, and the `decreases` measure is proved `>= 0` and
   smaller than at the start of the iteration.
4. After the loop the checker knows the invariant and the negated
   condition, and nothing else about the assigned vars.

So **whatever you need after the loop must be in the invariant**:

```tygin
fn triangle(n: nat) -> (r: int) ensures 2 * r == n * (n + 1) {
  var k = 0;
  var acc = 0;
  while k < n invariant 0 <= k && k <= n && 2 * acc == k * (k + 1) decreases n - k {
    k = k + 1;
    acc = acc + k;
  }
  acc            // k == n follows from the invariant and !(k < n)
}

fn main() { println(triangle(10)); }
```

Rules:

- The body must produce unit.
- The body may not use up a linear value created outside the loop,
  since it may run many times. It may create and use up its own.
- The condition may not consume linear values or assign vars.
- A loop without `decreases` may run forever, like a recursive function
  without one. Loops in lemmas must have `decreases`.
- There is no `break` or `continue`; put the exit test in the condition.

Errors: "the loop invariant may not hold when the loop starts", "...may
not be preserved by the loop body", "cannot show this loop terminates".

## In C

`var` is a C local, assignment is C assignment, and `while` is a C
`while` loop. Invariants and measures are erased.
