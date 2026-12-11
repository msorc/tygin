# Diagnostics

Every failed proof names what failed in your terms, shows where, and gives
a counterexample in your own variable names:

```
error: precondition of 'get' may not hold
  --> tests/fail/pre.tygin:3:64
  |
3 | fn main() { let a = arr_new(4, 7); let k = read_int(); println(get(a, k)); free(a); }
  |                                                                ^
  = 'get' (line 2) requires (0 <= i) && (i < n)
  = cannot prove: (0 <= k) && (k < 4)
  = counterexample: k = -1
```

| Line | Meaning |
|---|---|
| `error:` | What could not be shown |
| `=` notes | The rule involved, often with a suggested fix |
| `cannot prove:` | The exact goal sent to the solver, with your names substituted |
| `counterexample:` | Values that satisfy everything known but break the goal. Enum indices print as variant names |
| "the solver gave up" | Z3 timed out or hit nonlinear arithmetic; add an `assert` or a lemma |

## More than one error

No error stops the check of its declaration, so one run reports every
independent problem:

- **A failed proof** is reported and then *assumed*, so Tygin goes on to
  find the next one: each later error in the same declaration holds "if
  the earlier ones are fixed". (A goal shown to be false, like
  `assert v == 6` when `v` is 5, is not assumed, since that would make
  everything after it trivially true.)
- **A type error or a wrong call** (a mismatch, a wrong number of
  arguments, a missing field, ...) skips the rest of its *statement*;
  checking goes on with the next one. A name the statement would have
  bound (`let x = ...`) stands for "some value": using it later gives no
  further errors.
- **An unknown variable or function** is reported once per name; the
  expression that used it stands for "some value" too.
- **A linearity error** (a value used after it was moved, a leak, a value
  both moved and borrowed, branches that use up different values) is
  reported where it is found, and checking continues as if the use were
  fine.

Errors that only follow from an earlier one are left out: Tygin does not
complain about using a broken `let`, about leaking an array that a broken
statement mentions (it may have been meant to use it up), or about proofs
that depend on a value whose checking failed. Fixing the reported errors
may reveal a few more of those.

```
error: expected bool, found int
  --> tests/fail/multi_structural.tygin:7:21
error: unknown variable 'totl'
  --> tests/fail/multi_structural.tygin:9:13
error: array 'tmp' is never freed
  --> tests/fail/multi_structural.tygin:11:7
```

Errors are listed in source order, at most 10 per declaration. Errors in
different declarations are all reported, and the last line counts them
all. The editor (`tygin lsp`) shows all of them.

Common messages:

| Message | Cause |
|---|---|
| `array index may be out of bounds` | No proof that `0 <= i < n` here |
| `array 'a' is never freed` / `order 'o' is never used up` | A linear value reaches the end of its scope |
| `'a' was already used up at line L` | A linear value is used after it was moved or freed |
| `used up in the 'then' branch but not in the 'else' branch` | The branches consume different linear values |
| `assigning to 'buf' would leak the array it holds` | A `var` array gets a new array before the old one was freed or moved |
| `assigning to 'cur' would leak the list it holds` | A `var` list gets a new list before the old one was matched, freed or moved |
| `'cur' is used up inside the loop, which may run many times` | A loop body matched or freed an outside list or array without giving the `var` a new one |
| `'i' cannot be assigned: it is the counter of a 'for' loop` | A `for` body assigned its counter; copy it into a `var`, or use `while` |
| `a 'for' loop needs no 'decreases'` | `for` loops always end; their measure is `hi - i` |
| `'p' borrows a list, so it can only be set to another borrowed list` | A `var` set from a `&` parameter was given an owned value |
| `'cur.n' is an index of 'cur': it exists only in proofs` | An enum index was used as a runtime value |
| `tygin: stack overflow` (at runtime) | Recursion deeper than `main`'s stack (`TYGIN_STACK`, default 1 GiB) |
| `'break' leaves array 'tmp' alive, so it would leak` | A linear value made in the loop body is still live at a `break` or `continue` |
| `cannot show this recursive call terminates` | The `decreases` measure does not shrink, at a direct call or at a call between mutually recursive functions |
| `'g' needs a 'decreases' clause: it is mutually recursive with 'f', and 'f' has one` | In a cycle of calls either every function has `decreases` or none has |
| `mutually recursive lemma 'a' needs a 'decreases' clause` | Lemmas that call each other must all have a measure that shrinks at each call |
| `this 'match' does not cover 'X'` | A missing arm could be reached |
| `only functions inside 'impl T' can create a T` | A record was built outside its impl block |
