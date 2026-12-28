# Diagnostics

Every failed proof names what failed in your terms, shows where, and gives
a counterexample in your own variable names:

```
error: precondition of 'get' may not hold
  --> tests/fail/pre.tgn:3:64
  |
3 | fn main() { let a = arr_new(4, 7); let k = read_int(); println(get(a, k)); free(a); }
  |                                                                ^
  = 'get' (line 2) requires 0 <= i && i < n
  = cannot prove: 0 <= k && k < 4
  = counterexample: k = -1
```

| Line | Meaning |
|---|---|
| `error:` | What could not be shown |
| `=` notes | The rule involved, often with a suggested fix |
| `cannot prove:` | The exact goal sent to the solver, with your names substituted, printed as Tygin source |
| `that is:` | The goal with the spec fns it calls written out, when that is short |
| `counterexample:` | Values that satisfy everything known but break the goal. Enum indices print as variant names |
| "the solver gave up without a counterexample" | Z3 cannot decide the goal (nonlinear arithmetic, quantifiers, a spec fn of a slice); add an `assert` or a lemma |
| "the solver ran out of time (5s)" | the goal may hold but is too hard as stated: `assert` intermediate facts, move the hard step into a lemma, guard `forall`s by their range |

`tygin check -json` gives the same as fields: `message`, `goal`,
`counterexample`, `verdict` and the other notes
([Tooling](tooling.md#json-output)).

Goals and facts print the way you would write them: `/` and `%` as
written (the solver sees C's truncating division spelled out), only the
parentheses precedence needs, a join of two paths as `if c { a } else {
b }`, and the variant of an indexed enum like the test `l != Nil`. A
spec fn's call prints as the call (`sorted(a, n)`). A note longer than
about 1,000 characters is cut, with `... [cut here: N characters in all]`
at the end.

Names in a goal are yours. An index the checker introduced is shown
through what it belongs to: `cur.n` for a list `var`, `len(a)` for an
array's length, and for the own index of a variant (`m` in `Cons(head:
int, tail: list(m)) where n == m + 1`) the field that carries it, named
as your `match` binds it:

```
error: precondition of 'first' may not hold
  = 'first' (line 9) requires n > 0
  = cannot prove: t.n > 0
  = counterexample: t.n = 0
```

When a goal speaks of two values that one name had, the earlier ones are
numbered, in the goal and in the counterexample, and a note says where
each comes from (here `b` is replaced on lines 17 and 22):

```
error: assertion may not hold
  --> tests/fail/goal_versions.tgn:24:10
   |
24 |   assert b.n > 3;
   |          ^
  = cannot prove: (if x { b.n#1 + 1 } else { b.n#2 }) > 3
  = 'b.n' stands for more than one value here: b.n#1 is the value after line 17, b.n#2 is the value after line 22
  = counterexample: b.n#1 = 0, b.n#2 = 0, x = true
```

`b.n#1` is only a way to print it. To speak of an earlier value in the
program, name it there: `ghost let before = b.n;`.

When no field carries the index itself (`rest: pairs(m + 1)`), it keeps
its declared name and a note says what it is: `'m' is the index of that
name in the declaration of variant 'Two', for 'p' matched on line 8;
'r.n' is m + 1`.

### Calls to functions without `ensures`

A caller sees only a function's contract. When a goal fails on the
result of a call to a function with no `ensures`, a note says so:

```
error: assertion may not hold
  --> tests/fail/no_ensures_note.tgn:7:10
  |
7 |   assert r == 4;
  |          ^
  = 'assert' is checked at compile time and erased from the program
  = cannot prove: r == 4
  = 'inc' (called on line 6) has no 'ensures' about its result, so the caller knows nothing of it; add 'ensures' to 'inc' (like '-> (r: int) ensures r == ...') or give the result an index ('-> int(x + 1)')
  = counterexample: r = 2
```

### Ranges, constant calls and borrowed frees

A `nat` or fixed-width (`u8`, `i32`, ...) parameter has its own message
apart from the written `requires`, and a `-> u8` result names its range:

```
error: argument of 'lw' may be outside the range of its type
  --> tests/fail/fixed_arg_range_requires.tgn:3:21
  |
3 | fn main() { println(lw(300)); }
  |                     ^
  = 'lw' (line 2): 'x: u8' must be in 0..255; in this call x = 300, so it is false
```

When a call's `requires` is false for the values at hand there is nothing
to take a counterexample from; the note shows the values instead. `free`
of a borrowed value says "cannot free borrowed array 'a'", and a part
bound by a borrowed `match` says so rather than calling itself a `&`
parameter. A missing file is reported without a source line.

### Contracts that can never hold

A `requires` that contradicts itself or the parameter types makes every
proof in the body succeed, so a wrong body would verify in silence. Such
a contract is a **warning**; it never fails the check:

```
warning: 'f' can never be called: its 'requires' can never hold
  --> tests/warn/contract_impossible.tgn:5:21
  |
5 |   requires x > 0 && x < 0
  |                     ^
  = 'x < 0' cannot hold together with 'x > 0'
  = every proof in its body succeeds only because of this, whatever the body does
  = correct the clause; if the case is meant to be impossible, say so: 'ensures false' (or 'requires false')

1 warning(s)
```

Functions, lemmas, axioms, `extern` and `trusted` functions and trait
methods with a `requires` are examined, and so are records: `no value of
type 'span' can exist: its 'requires' can never hold`. A generic is
reported once, and only if its contract is impossible in every instance.
A lemma that proves a case impossible says `ensures false`, and
gets no warning. No warning does not mean the contract can hold: when the
solver has no quick answer, nothing is said.

### Habits from other languages

`return`, `==` on `str` and
redefining a built-in (`fn close`) each get a message that says what to
write instead: the result is the body's last expression; `s = s + 1;`;
`text_eq` on texts; another name, since built-in names (`free`, `len`,
`close`, `send`, `recv`, `slice`, `replace`, `print`, ...) are reserved.

A word that starts a declaration elsewhere gets the Tygin form, with the
name you wrote: `struct point` is `type point { x: int, y: int }`; `class`,
`data`, `func`, `def`, `interface`, `let`, `var` and others likewise
(`expected a declaration at top level, found 'struct'`,
`top_struct.tgn`). The fields of a record literal are written
`name: value`, not `name = value` (`record_equals.tgn`).

### Termination

A `decreases` failure names the measure's two values apart, and in a
loop says which path through the body fails and what it leaves
unchanged:

```
error: cannot show this loop terminates
  --> tests/fail/loop_term_path.tgn:11:15
   |
11 |     decreases n - i {
   |               ^
  = each iteration must keep the 'decreases' measure >= 0 and make it smaller
  = cannot prove: n - i >= 0 at the start of the iteration, and n - i smaller at its end than at its start
  = counterexample: i = 1, n = 2
  = the measure n - i is 1 at the start of the iteration and still 1 at its end
  = on the path where a[i - 1] > a[i] (line 12), 'i' is not changed
  = change 'i' on every path that goes on to the next iteration, or leave the loop on that path with 'break'
```

A measure that grows (`decreases i` in a loop counting up) gets a note
to use the distance left. When the loop's condition gives a measure that
the checker can prove, the note states it: `a measure that works here:
'decreases n - i'`. At a recursive call the note
compares the measure on entry with its value for the call (`the measure
n is 1 on entry and still 1 for this call`).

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
- **An error in a `requires`, `ensures` or `decreases` clause** (an
  unknown name, a float, a call of a runtime function, `result` in a
  function whose result has a name) drops that clause only: the rest of
  the signature, the function's body and its callers are still checked.
  Callers neither prove nor assume a dropped clause, so they see no
  errors because of it: goals in the body that depend on what a dropped
  `requires` was about, and goals at a call that depend on what a
  dropped `ensures` was about (the result, arrays the call writes), are
  not reported; a dropped measure skips the termination check of its
  recursive calls.
- **An error in a parameter or result type** (a float as a length, an
  unknown type name, a misplaced `&`) is reported, and that parameter
  (or the result) becomes "some value of unknown type": the function's
  body and every other function are still checked. Callers pass
  anything for such a parameter (a linear variable is still moved or
  borrowed as the declaration says), and a call of a function whose
  result type failed gives an unknown value. Clause errors that follow
  from the broken type (a `requires` naming its index) are not
  reported again. Only duplicate names and the like still stop the
  check before bodies.

Errors that only follow from an earlier one are left out: Tygin does not
complain about using a broken `let`, about leaking an array that a broken
statement mentions (it may have been meant to use it up), about leaking
the result of a call that failed a check (`let d = deliver(p);` with `p`
in the wrong state: fix the call, and the leak, if any, shows on the next
check), or about proofs that depend on a value whose checking failed.
Fixing the reported errors may reveal a few more of those.

In a counterexample, the result of a call is shown as the call
(`pos(...) = 1`), also when the callee names its result (`-> (r:
int)`): that name means nothing where the call is.

```
error: expected bool, found int
  --> tests/fail/multi_structural.tgn:7:21
error: unknown variable 'totl'
  --> tests/fail/multi_structural.tgn:9:13
error: array 'tmp' is never freed
  --> tests/fail/multi_structural.tgn:11:7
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
| `tygin: stack overflow` (at runtime) | Recursion deeper than the stack of `main` (`TYGIN_STACK`, default 1 GiB) or of a task (`TYGIN_TASK_STACK`, default 64 MiB) |
| `'break' leaves array 'tmp' alive, so it would leak` | A linear value made in the loop body is still live at a `break` or `continue` |
| `cannot show this recursive call terminates` | The `decreases` measure does not shrink, at a direct call or at a call between mutually recursive functions |
| `'g' needs a 'decreases' clause: it is mutually recursive with 'f', and 'f' has one` | In a cycle of calls either every function has `decreases` or none has |
| `mutually recursive lemma 'a' needs a 'decreases' clause` | Lemmas that call each other must all have a measure that shrinks at each call |
| `this 'match' does not cover 'X'` | A missing arm could be reached |
| `only functions inside 'impl T' can create a T` | A record was built outside its impl block |

## Messages by feature

Each area of the language has its own family of messages; the pages
linked below explain the rules behind them. Every message here is the
first line of a test in `tests/fail/` (the file name is given), so it is
what `tygin check` prints today.

### Fixed-width integers ([page](language/overflow.md))

```
error: 'b' is annotated 'u8' but may not fit in 0..255
  --> tests/fail/fixed_annot.tgn:5:7
  |
5 |   let b: u8 = x + 1;
  |       ^
  = bound it, or reduce it on purpose with wrap_u8(x)
  = cannot prove: x + 1 >= 0 && x + 1 <= 255
  = counterexample: x = 255
```

| Message | Fix |
|---|---|
| `field 'level' is u8 but the value may not fit in 0..255` | Prove the range first (`if`, `requires`), convert with `to_u8(x)` (which proves it) or reduce on purpose with `wrap_u8(x)` |
| `the initial value may not fit in u8 (0..255)` / `build it with arr_new[T = u8](n, v)` | A compact array is made with an explicit element type |
| `'v' is declared u16 but the new value may not fit in 0..65535` | Each assignment to a fixed-width `var` is a store |
| `'m' is a u8 (from its initial value) but the new value may not fit in 0..255` (`fixed_var_keeps_range.tgn`) | A `var` set from a `u8` is a `u8`: bound the new value, or declare `var m: int = ...` to hold any int |
| `this '*' may overflow int64` (also `+ - / %` and unary `-`; `overflow_default.tgn`) | An error by default: every runtime result must fit in int64. Bound the operands with `requires`, a loop invariant (`0 <= s && s <= 1000 * i` for a sum) or a runtime test, wrap on purpose (`wrap_u32`, `wrap_u64`), or let a `checked fn` test it at run time ([Overflow checking](language/overflow.md#overflow-checking)) |
| `warning: this '*' may overflow int64` | The same in a file that says `overflow warn` (or with `--warn-overflow`): printed, never fails the check |
| `this '+' may overflow u64 (above 18446744073709551615)` / `this '-' may go below 0: a u64 has no negative values` (`u64_overflow.tgn`, `u64_underflow.tgn`) | Bound the operands, or wrap on purpose: `wrap_u64(a + b)` |
| `this '+' may overflow i128` (`i128_overflow.tgn`) | The result may leave `-2^127..2^127 - 1`: bound the operands. Products of two ints always fit; products of three need bounds |
| `the result is computed as an int before to_i128 sees it` (a note of `this '*' may overflow int64`; `i128_late_widening.tgn`) | Widen the operands: `to_i128(a) * to_i128(b)`, not `to_i128(a * b)` |
| `'*' on int and i128: the two do not mix implicitly` (`i128_mix.tgn`), `expected i128, found int` | Convert the int with `to_i128(x)`, which always fits |
| `w may not fit in an int (-2^63..2^63 - 1)` (`i128_to_int_range.tgn`), `... in a u64` | `to_int(w)` and `to_u64(w)` need a proof: bound `w` in `requires`, or test it first |
| `the closure cannot capture 'w': an i128 takes two words` (`i128_capture.tgn`) | A copyable `fn` holds one-word copies: expect an `own fn`, or pass `w` as a parameter |
| `'<' with a real needs reals on both sides, found int` (`real_int_literal.tgn`, `real_mix.tgn`), `expected a real here, found float` (`real_lemma_arg.tgn`) | Write `1.0` for `1`, and `real(a)` for a float or an int `a` |
| `reals have no '/'` (`real_divide.tgn`) | Multiply the other side (`r * b == a`), or multiply by a literal (`0.5`) |
| `'real' can only be used in proofs` (`real_runtime.tgn`), `'real' is a type of proofs only` (`real_runtime_type.tgn`) | A real has no run-time value: keep it in contracts, asserts, spec fns and lemmas, or name it with `ghost let` |
| `--check-overflow and --warn-overflow contradict each other` | Give at most one of `--check-overflow`, `--warn-overflow`, `--no-check-overflow` |
| `this file already has an 'overflow' line` | A file has one `overflow off\|warn\|check` line |
| `the shift amount k may be out of range (0..63)` (`bits_shift_range.tgn`) | Shifting by a negative amount or by 64 or more is undefined in C: test `k` first, or mask it (`k & 63`) |
| `this '<<' may overflow int64` (`bits_shl_overflow.tgn`) | `x << k` is `x * 2^k`: bound `x` and `k` |
| `'&' works on ints, not bools` (`bits_on_bools.tgn`), `'~' works on ints, not bools` | Bitwise operators are for ints; for bools write `&&`, `\|\|`, `!=`, `!` |
| `'^' works on ints only, not floats` (`bits_on_floats.tgn`) | Convert with `to_int(x)` first |
| `integer literal 0x8000_0000_0000_0000 out of range` (`hex_out_of_range.tgn`) | Ints are signed 64-bit: the largest literal is `0x7fff_ffff_ffff_ffff` |
| `cannot prove: x & y >= 0` with a huge counterexample | Without a literal mask `x & y` is known only through facts (signs, `0 <= x & y <= y` for `y >= 0`); state a sign with `requires`, or use a literal mask |

### Floats ([page](language/floats.md#what-the-checker-knows-about-floats))

| Message | Fix |
|---|---|
| `counterexample: ... x = nan` (`float_clamp_nan.tgn`, `float_nan_eq.tgn`) | Every comparison with NaN is false (`x == x` too): add `requires !is_nan(x)`, or test `is_nan(x)` at run time |
| `counterexample: x = inf, y = inf` (`float_inf_div.tgn`) | `inf / inf`, `inf - inf` and `0.0 * inf` are NaN: exclude infinities with `is_finite(x)` |
| `cannot prove: x - 1.0 >= 0.0` (`float_sub_sign.tgn`), `cannot prove: x * y <= 1.0` (`float_prod_bound.tgn`) | The arithmetic does not give it: strengthen the `requires` |
| `cannot prove: sqrt(x) >= 0.0` (`float_sqrt_neg.tgn`) | `sqrt` of a negative number is NaN: `requires x >= 0.0` |
| `cannot prove: 1.0 / x > 0.0` (`float_static_division.tgn`) | Division by `0.0` is an infinity of either sign (the sign of the zero): `requires x > 0.0` |
| a counterexample with `~` (`x = ~0.3333333333333333`) | The checker picked an exact real that is not a double; it knows rounding only by its error bound, so the goal may still hold. Strengthen the contract, or test at run time |
| `counterexample: x = 10.0` for `to_int(x) < 10` (`float_to_int_range.tgn`) | `to_int` truncates: bound `x` strictly (`x < 10.0`) |
| `'>=' on float and int: ints and floats do not mix implicitly` / `write the literal as a float: 0.0` (`float_int_literal.tgn`) | In a contract too, compare a float with a float literal |
| `'x' is a float: a float cannot be an index, a length or a measure` (`float_length.tgn`) | Lengths, indices and `decreases` are ints: convert with `to_int(x)` |
| `assertion may not hold` about a float field or array element (`float_field_unknown.tgn`, `float_field_frame.tgn`) | A field that a called function writes is known from its contract only: add an `ensures` about `r.x` to the function that builds or writes the record (with `!is_nan`: NaN is not equal to itself); a float array is known like an int array, so a loop or a callee that writes it must state what it leaves |
| `NaN is not == to itself: exclude it with !is_nan(x), or write same_value(a, b)` (`float_arr_nan.tgn`) | The counterexample holds a NaN and the goal an `==` of floats. Code that moves or stores values states `same_value(a[k], v)`; code that needs real numbers says `requires !is_nan(v)` |
| `'a[0]' is a whole pt; in a static expression name a field, like 'a[0].x'` (`struct_arr_eq.tgn`, `struct_arr_part.tgn`) | Contracts have no `==` on structs: compare fields, or write `same_value(a[0], a[1])` for every field at once |
| `'r == a' has no static value: the length of the text 'r.orders[k].note.value' is not tracked`, `'a == old(a)' has no static value: 'a[k].tag' is str, ..` (`struct_eq_contract_untracked.tgn`, `elem_part_str_eq.tgn`, `struct_eq_recursive.tgn`, `struct_eq_indexed_enum.tgn`) | A contract or `assert` compares whole values whose type has a part the checker does not track. Compare the parts you need, or state the fact with a spec fn |
| `'a[0].x' has no static value: the elements of 'a' are not tracked` (`struct_arr_record.tgn`, `struct_arr_str.tgn`) | The elements are records of which no part has a static value (only strs or functions), or structs with a `str`. Bind the element's field with `let` and test it |
| `same_value compares two values of one type, not float with int` (`same_value_types.tgn`), `the elements of 'a' are of type f32, and this value is of type float` (`float_arr_width.tgn`) | Write the literal of the element's type: `1.0`, `1.0f32` |
| `assertion may not hold` after a loop (`float_loop_havoc.tgn`) | A loop forgets a float `var` it assigns: state what you need in the `invariant` (`invariant s >= 0.0`) |

### Errors as values: `result`, `option` and `?` ([page](language/errors.md))

```
error: 'buf' would leak if this '?' returns early
  --> tests/fail/try_leak.tgn:6:17
  |
6 |     let v = g(x)?;
  |                 ^
  = 'buf' (declared on line 5) is linear: use it up before the '?', or write 'defer free(buf);' (or 'errdefer free(buf);' to free it only when a '?' returns early) after its declaration
```

| Message | Fix |
|---|---|
| `'?' can only be used in a function that returns result[T, E] or option[T], but 'f' returns int` | Change the result type, or `match` the value |
| `a '_' arm would drop this shape without freeing it` | An owned value is used up by its `match`: write the arms the note shows (`Text(t) => { free(t); ... }`), or borrow the value (`enum_wildcard_arms.tgn`) |
| `'?' would return an error of type low, but 'f' returns errors of type high` | Declare `convert fn low_to_high(e: low) -> high = ...` (then `?` applies it), or convert with `match` first |
| `'b.on(...)' is ambiguous: 'on' is a function, and a field of 'button' that holds a function value` | Call the function as `on(b, ..)`, or the field through `let g = b.on; g(..)`, or rename one |
| `unknown function 'f' in the method call '.f(...)'` | `x.f(a)` is `f(x, a)`: declare `f`, fix the name, read a plain field without `(...)`, or call a qualified import's function as `m.f(x)` |
| `no 'get' for type 'int'` | `get` is a method of several types or traits, none for this argument: pass a value of one of them, or call another function |
| `'size' is a method of both 'A' and 'B' for type 'int'` | The argument's type implements both traits: name one, `A.size(x)` |
| `cannot tell which 'get' to call from the type of 'f(...)'` | Bind the argument with a type first (`let x: T = ...;`), or name the method, `T.get(x)` |
| `'get' names several methods here: 'p.get', 'q.get'` | A shared method name must be called; to pass one as a function value, wrap the call in a closure |
| `'get' is a method of 'p', and this file also declares 'get' outside it` | Only methods may share a name: rename the function |
| `the type 'p' has no method 'put'` | `p.put(..)` names a method of `p`'s `impl` block or trait: fix the name |
| `'?' needs option[T] here, since 'first' returns option[int], but this is maybe[int]` | `try_get` gives a `maybe`: `match` it |
| `'?' cannot be used in a loop's invariant or measure` (also `assert`, `requires`, lemmas, `ghost let`) | `?` returns at run time; it can only stand in a statement of the body |

### Gradual verification ([page](language/gradual.md))

| Message | Fix |
|---|---|
| `'assume' is allowed only in a 'trusted fn'` | Mark the function `trusted`, or state the fact as an `axiom` |
| `'checked' applies only to 'fn'` | Lemmas and trusted functions cannot be `checked` |
| `this 'match' does not cover 'Nothing'` | `try_get`/`try_div` results must be matched in full |
| `try_set writes into an array variable or a '&' parameter` | Fields are written with a proved index |
| `this part cannot become a runtime check: it reads array contents` (or `has a quantifier`, `divides`, `may not fit in 128 bits`; a note in a checked fn) | That part of a callee's `requires` does not exist at run time: prove it (a checking function with `ensures ok ==> P`, then `if ok`), or test a plain condition with `if` |
| `a 'checked' line must come at the top of the file` | Move the line up to the imports, or write `checked fn` on one line |
| `this file already has a 'checked' line` | Keep one |
| `tygin: runtime check failed at prog.tgn:7:15: index 3 is out of bounds for length 3` (or `this '+' overflows int64`, `precondition of 'f' does not hold: i < n (i = 5, n = 3)`, `to_u8(...): 300 does not fit in u8`, `value 256 does not fit in u8`, ...; at run time, status 4) | A `checked fn` reached a check it could not prove; prove it, or test with `if` |
| `tygin: the checker had proved this. Either a contract taken on trust is false ...` (after the line above, in a [hardened build](tooling.md#hardened-builds)) | Look at the contracts that `tygin audit` lists, those of `extern fn`s first; if they are true, the checker has a bug: report it with the program |

A `trusted fn`'s callers still prove its `requires`, so `precondition of
'get' may not hold` can point into trusted code too.

### Ghost lets ([page](language/proofs.md#ghost-lets))

```
error: 'k' is a ghost: it exists only in proofs
  --> tests/fail/ghost_runtime.tgn:6:11
  |
6 |   println(k);
  |           ^
  = use it in an assert, a loop invariant, 'decreases' or a lemma argument; for a runtime value, use 'let k = ...'
```

Also `'g' cannot be assigned: it is a ghost` (declare a `ghost var`),
`'g' is a ghost var: assign it with 'ghost g = ...;'`, `'ghost x = ...'
assigns only a ghost var` (a runtime `var` is assigned without
`ghost`), `'g' cannot be assigned: it is a 'ghost let'`, `a ghost's
contents change as a whole: write 'ghost s = s[i := v];'` and `a ghost
cannot hold 'l' (list ...)` (ghosts hold ints, bools and the contents of
int, bool, float and simple-enum arrays).

### Parts and borrowed locals ([page](language/arrays.md#lending-a-part-aij))

```
error: two views may overlap: 'a[0..3]' and 'a[2..5]', and 'copy' may write 'a[0..3]'
  --> tests/fail/view_overlap.tgn:10:18
   |
10 |   copy(a[0..3], a[2..5]);
   |                  ^
  = through the other parameter it would see stale contents: prove that one range ends where the other starts, or before ('requires'), or pass the two in separate calls
```

Also `'a[2..7]' may not be a range of 'a'` (prove `0 <= i <= j <=
len(a)`), `'a[1..3]' borrows a part of 'a', so it can only be lent` (as a
value, a result or a captured part; `slice(a, 1, 3)` copies) and `the
bounds of 'a[1..set(a)]' change 'a' itself` (compute them with `let`
before).

```
error: 'a' cannot be written here: 't' borrows 'a' (line 5) until the end of its block
```

`let t = &a;` keeps `a` as it is while `t` is in scope: put the two in a
block, `{ let t = &a; ... }`, or write before. `'a[0]' is int, which is
copied rather than borrowed` (leave out the `&`) and `this assigns 'a'
while 'a' is being used` (an argument or index that frees `a` and gives it
a new value: compute it with `let` first). `this changes 't' while 't' is
being compared` is the same for the right side of `t == u`. `this may
replace elements of 'g' while 'g[0]' is being used` is the same for a row or an
element that the index or the value swaps out (`g[0][5] = f(g)`).

### Function values and closures ([page](language/functions.md))

```
error: the closure cannot capture 'a': it is arr(int, _), which is linear, and the expected type fn(int) -> int is a copyable 'fn'
  --> tests/fail/closure_capture_array.tgn:4:31
  |
4 |   let f: fn(int) -> int = |i| a[0] + i;
  |                               ^
  = a copyable 'fn' holds at most 4 word-sized copies (ints, bools, floats, strs, enums without payloads; a tuple of them takes a word per part)
  = expect an 'own fn' (or a 'once fn') instead, which owns what it captures; or pass 'a' as a parameter of the closure
```

| Message | Fix |
|---|---|
| `'half' cannot be used as a value of type fn(int) -> int: its precondition may not hold` | The function must accept every argument the type allows; give the type a `requires` or use a function with a weaker one |
| `'id' is generic: name the instance to use it as a value` | Write `id[T = int]` |
| `'total' cannot be assigned in the closure: the closure has its own copy of it` | Return the new value instead, or give the closure an `own fn` type to keep its own changing copy (the outer var does not change) |
| `'count' cannot be assigned in the closure: it is not a 'var'` / `... a closure keeps changing copies only of ints, ...` / `... a copyable 'fn', whose copies would each change their own state` | An `own fn` keeps state only in captured scalar `var`s: declare it `var`, keep arrays read-only, expect an `own fn` |
| `this closure keeps state between calls, so its parameter 'c' cannot hold a linear function value or a trait object` | A closure that changes what it captured could be reached again through such a parameter (`c.f(c)`) in the middle of a call: return the new state instead, or take plain `fn` values |
| `the closure keeps 'buf' between calls, but this call leaves it used up` | A linear value the closure changes is its state: give it a new value (`buf = ...;`) before every return, `?` included |
| `this closure captures 5 values (...), but a copyable 'fn' holds at most 4 words` | A tuple counts one word per part. Expect an `own fn` instead, group them in a parameter or compute them inside |
| `function value 'f' (own fn(int) -> int) is never used up` | A closure that captured linear values owns them: `free(f)` when done (a `once fn` is used up by its call) |
| `cannot write into this array: 'a' is captured by an 'own fn' closure, which only reads it` | An `own fn` is called many times and keeps `a` for each call; return the new values instead, or make it a `once fn` |
| `cannot free borrowed array 'a'` with `'a' is captured by an 'own fn' closure` | Only a `once fn` may use up what it captured: `let f: once fn() -> int = \|\| { ...; free(a); ... };` |
| `the 'once fn' closure owns the array 'a' it captured, but does not use it up` | Free it, return it or pass it on in the closure's body |
| `'f' is a 'once fn', which its call uses up, but 'f' is borrowed` | Take a `once fn` by value; to call through a borrow, use an `own fn` |
| `the closure cannot capture 'a': it is borrowed, and the closure would keep it after the borrow ends` | Pass `a` to the closure as a parameter at each call |
| `argument 'f' of 'apply' should be fn(int) -> int, found own fn(int) -> int` | `fn`, `own fn` and `once fn` are different types: write the closure in place, or take an `own fn` |
| `the type of the closure's parameter 'x' is not known here` | Annotate it: `\|x: int\| x + 1` |
| `'spawn' needs a named function, but 'f' is a function value` | Spawn a named function that takes `f` as an argument |

### Bounds and traits ([generics](language/generics.md), [traits](language/traits.md))

```
error: the impl of 'inv' may require more than trait 'Inv' allows
  --> tests/fail/trait_impl_requires.tgn:6:3
  |
6 |   fn inv(x: int) -> int requires x != 0 = 100 / x
  |   ^
  = 'inv' requires x != 0, which the trait's 'requires' does not imply
  = a generic function bounded by 'Inv' calls 'inv' knowing only the trait's contract; weaken this 'requires', or add it to the trait
  = cannot prove: x != 0
  = counterexample: x = 0
```

| Message | Fix |
|---|---|
| `type 'str' does not satisfy 'Ord' required by 'max'` | Call it with a type that has the bound (or implement the trait) |
| `'<' needs the bound 'Ord' on type parameter 'T'` | Add the bound: `[T: Ord]` |
| `'a' is used up in the 'then' branch but not in the 'else' branch` (or `never used up`, `already used up`) with the note `'T' is only 'Ord' here, so its values must be used exactly once` | Only `Copy` lets a generic copy or drop a `T`: add `+ Copy` to the bound (`[T: Ord + Copy]`; the editor's quick fix) when the generic is meant for scalars, or take `&T` and `free` the values it drops so it works for texts and records too |
| `type 'Color' does not implement trait 'Hash'` | Add `impl Hash for Color { ... }` |
| `this Hash impl may not be deterministic: it calls '...'` | Equal keys must hash alike: compute the hash from the key alone (no input, clocks, random numbers, files, extern fns or function values) |
| `a type that holds a float cannot implement Hash` | `0.0 == -0.0`, so a float key could hash two ways: use a key type without floats |
| `the 'ensures' of 'f[Color]' ... speak about array contents that are not tracked at this instance` | Contents clauses of a generic hold only at int/bool instances; at others they are dropped, so prove with int keys or test at run time |
| `the impl of 'pos' may not promise what trait 'Pos' does` | The impl's `ensures` must imply the trait's |
| `the impl of trait 'Two' for 'int' is missing 'two'` | Every trait method needs an impl |
| `trait 'Same' cannot be used as 'dyn Same': method 'same' takes Self again` | Only object-safe traits make trait objects (each method takes `Self` once, first): split the method off, or use a bound instead of `dyn` |
| `trait 'Zero' cannot be used as 'dyn Zero': method 'zero' takes no Self value` (or `requires something of its Self value`) | A static method, or a `requires` about the packed value, cannot go through a table: keep such methods in a trait of their own, or use a bound instead of `dyn` |
| `cannot tell which type's 'zero' to call` | A static method gets `Self` from the call: `zero[Self = int]()`, or give the result a type (`let z: int = zero();`) |
| `'T' is a type parameter of 'f', so it cannot name a value here` | `T.m()` calls a static trait method on the type `T`: rename the value |
| `'T.f(...)' calls a trait method on the type 'T', but 'f' is not a method of a trait` | `T.f()` is only for static trait methods: call `f(...)` directly |
| `trait method 'count' never mentions Self; make it a function` | A trait method takes or makes a `Self`; one that does neither is an ordinary `fn` |
| `the impl of trait 'Iter' for 'ctr' is missing 'type Item'` | Bind every associated type of the trait in the impl: `type Item = int;` |
| `trait 'Iter' has no associated type 'Elem'`, `'type Item' is bound twice in this impl` | An impl binds exactly the trait's associated types, once each |
| `'type Key = text' does not satisfy 'Copy', which trait 'Keyed' requires of 'Key'` | The binding must have the bounds of the trait's `type Key: ...;` |
| `'type Item = option[Self.Item]' names Self, so it is defined in terms of itself` | Bind to a type without `Self`: concrete, or the impl's own type parameters |
| `'I' has no associated type 'Item'` | `I.Item` needs a bound on `I` whose trait declares `type Item;` |
| `'T.Item' is ambiguous: traits 'Iter' and 'Seq' both declare 'Item'` | Name the trait: `(T as Iter).Item` |
| `'ctr' is not a type parameter, so 'ctr.…' names no associated type` | Projections start from `Self` or a type parameter; for a concrete type write the bound type itself |
| `type 'text' does not satisfy 'Copy' required by 'f' for 'I.Item'` | The bracket bound `I.Item: Copy` fails for this argument's impl: relax the bound (borrow and free items) or pass another type |
| `the associated type 'Item' of 'w[int]' does not resolve` | Resolving went through more than 32 bindings in turn: a binding leads back to itself, or the type is nested too deeply |
| `trait 'Iter' cannot be used as 'dyn Iter': its associated type 'Item' depends on the packed type` | Fix the associated type in the type, `dyn Iter[Item = int]`, or use a bound `[T: Iter]` |
| `type parameter 'v' has the name of an import ('as v')` | Rename the parameter: `v.x` would mean the import's `x` |
| `type 'color' does not implement trait 'Shape', so it cannot be packed into 'dyn Shape'` | Add `impl Shape for color { ... }` |
| `'match' cannot take apart a 'dyn Shape' value` | A trait object has only its trait's methods: call one, or add one to the trait |
| `trait object 'd' (dyn Shape) is never freed` | `free(d)` (frees the packed value too), or pass it on |
| `arr_new cannot fill an array with dyn Shape` | Start from `arr_empty[T = dyn Shape](cap)` and add each shape with `arr_push(a, dyn Shape(x))` |
| `type 'shape' does not satisfy 'Eq' required by 'same'` / `not every part of it has '=='` | Structural `==` and `print` need every field to have them (files, channels and function values do not) |

### Loops: `for` forms and lexicographic measures ([page](language/loops.md))

| Message | Fix |
|---|---|
| `the step of a 'for' loop must be positive, and this one may not be` | Prove `step > 0` before the loop |
| `write 'rev' before 'step'` | `for i in lo..hi rev step 2` |
| `'for x in ...' walks an array, a text, a list or an iterator, but this is int` | Use a range `lo..hi`; for a record, give its type an `impl Iter` ([Iterators](language/iterators.md)) |
| `'for x in ...' walks an iterator from its next item: 'rev' and 'step' are for ranges and arrays` | Collect the items first (`iter_collect`) |
| `a parallel loop cannot walk an iterator` | Collect the items into an array first |
| `'for x in ...' walks a list, but tree is not shaped like one` | `for x in l` takes enums with one empty variant and one (element, rest) variant; walk others with a `var` and `match` |
| `'x' points into 'l', which a 'for' loop borrows only while it runs, so 'p' ... cannot keep it` | Declare the borrowing `var` inside the loop, or take `l` as a `&` parameter |
| `cannot copy the elements of this array: they are linear (slot)` | Walk the indices and borrow `a[i]` |
| `the component that shrinks is negative on entry` | In `decreases a, b` the component that goes down must be `>= 0` |
| `has a 'decreases' tuple of ...` | Every member of a recursive group needs a tuple of the same length |
| `this place is evaluated twice by '+=', so it cannot contain a call, '?' or block` | Bind the index first: `let k = f(i); a[k] += 1;` ([Compound assignment](language/loops.md#compound-assignment)) |

### Calling C ([page](language/ffi.md))

| Message | Fix |
|---|---|
| `precondition of 'isqrt' may not hold` | An extern fn's `requires` is proved at every call like any other |
| `session 'c' is never released` | An `extern type` handle is linear: `free(c)` calls its drop function |
| `'link' must come before all declarations` | Put `link "m"` lines after the imports, before any `fn` |
| `cannot find the C file` | `link "glue.c"` is relative to the `.tgn` file |
| `an extern fn cannot be generic` / `has no body` / `has no 'decreases'` | Extern fns are a C symbol and a contract only |
| `no operator 'vec3 * int' is declared` | No `operator` line fits the operands; nothing is converted, so write `2.0` (`operator_convert.tgn`) |
| `this operator must be declared in the file of 'vec3'` | `operator` lines stand beside the struct; call the function by name (`operator_foreign.tgn`) |
| `two operators fit 'p[int] + p[int]'` | A generic function's operator and another one both take these operands: call one by name, or remove a line (`operator_generic_two.tgn`) |
| `extern struct 'box[T]' needs a copyable T` | A struct is copied as a whole: write the bound with `Copy`, `[T: Eq + Copy]` (`struct_generic_copy.tgn`) |
| `cannot infer type parameter 'T' of 'id' from the fields` | No field says what `T` is and no type is expected there: write `id[T = node] { .. }`, or annotate (`struct_generic_infer.tgn`) |
| `'f' needs itself at ever larger types` | A generic function, impl or lemma calls itself at a type that holds its own parameter (`f(Some(x), n - 1)` in `f[T]`); each instance is compiled, so this never ends, whatever `n` is. Call it at the same types, or put the growing part in a recursive enum or an array (`generic_fn_growing.tgn`) |
| `generic type 'tree' contains itself`, `needs ever larger types` | Refer to the other value by a handle or an index, or put the recursive part in an enum (`generic_type_recursive.tgn`, `generic_type_growing.tgn`) |
| `'p + p' on extern structs works in code only` | Contracts and proofs name the fields: `r.x == a.x + b.x` (`operator_assert.tgn`) |
| `this '+' calls 'add', the function it is written in` | The recursion hides in the operator: compute the fields, or write the call by name (`operator_recursion.tgn`) |

### Texts, files, sockets and arguments ([texts](language/text-and-files.md), [network](language/network.md))

| Message | Fix |
|---|---|
| `this 'match' does not cover 'OpenFailed'` / `... 'AcceptFailed'` | A failed open, listen, accept or connect is a value that must be handled |
| `file 'f' is never closed` / `conn 'c' is never closed` / `listener 'l' is never closed` | `close_file`, `close_conn`, `close_listener` |
| `entries 'names' is never used up` | A `list_dir` result is a linear list: walk it with `match` or `free` it |
| `a TCP port must be in 1..65535` (`a UDP port ...` for `bind_udp`, 0..65535, and `send_to`, 1..65535) | Prove the port's range (`connect_tcp`; `listen_tcp` also takes 0) |
| `read_text needs max >= 1` (`read_text_within`, `recv_from`) | Read at least one byte at a time |
| `read_text_within needs a timeout >= 0` | Prove `ms >= 0` (a `nat` parameter does) |
| `udp 'u' is never closed` | `close_udp(u)` |
| `process 'p' is never waited for` | A spawned child must be waited for on every path: `wait_process(p)` ([processes](language/processes.md); `process_not_waited.tgn`) |
| `this 'match' does not cover 'NoPipe'` | Only a `Piped` stream has a `PipeEnd`: match `NoPipe` (or `free` it) for the others (`pipe_not_asked.tgn`) |
| `'spawn_process' needs the program's name in argv[0]: len(argv) >= 1` | argv holds at least the program (`spawn_empty_argv.tgn`) |
| `SigKill cannot be watched` | The system never delivers SIGKILL to a handler: watch other signals (`signal_kill_watched.tgn`) |
| `'serve' borrows 'c', so it cannot be spawned` | Move the connection into the task: `fn serve(c: conn)` |
| `argument index may be out of range` | `arg(i)` needs `0 <= i < arg_count()` |
| `text 't' is never freed` | Texts from `f"..."`, `float_to_text`, `get_env`, `arg` are owned; `print`/`println`/`write_text` free an `f"..."` argument themselves |

### Tests ([page](tooling.md#testing))

| Message | Fix |
|---|---|
| `test 't' cannot be called` | A `test fn` is run by `tygin test` only |
| `test 't' cannot take parameters` / `cannot return a value` / `has no contract` | `test fn name() { ... }` |
| `expect_eq compares values of one type` | Both sides must have the same type |
| `calls to 'expect' are not allowed here` | `expect` is a runtime check: not in an `assert` or a lemma |

### Parallel loops

See [Parallel loops](language/parallel.md).

| Message | Fix |
|---|---|
| `two iterations may own the same cell: 'owns ...'` | The counterexample shows two iterations that collide. Own a smaller part, or state in `requires` why the parts differ (a table that only grows, indices without duplicates); for `y * w` ranges bound `w` from below |
| `this element of 'a' may belong to another iteration` | Reads count too: to read neighbours write into a second array; for a range, help with `assert y * w + x < (y + 1) * w;` |
| `'a' cannot be used as a whole here: other iterations are writing their parts of 'a'` | Use only `a[..]` inside the part and `len(a)`; do the call before or after the loop, or write into a second array |
| `'s' is shared by the iterations of a parallel loop, so none may change it` | An array needs `owns`; a sum, count, minimum or maximum is named in the loop: `reduce s with +` ([Reductions](language/parallel.md#reductions)) |
| `'s' is the reduction of this parallel loop ('reduce s with +'), so it may only be updated as 's = s + e'` | Update it only with the reduction's own operator (`s += e` is the same), with an operand that does not mention `s` |
| `the body cannot read 's': it is the reduction of this parallel loop, and an iteration holds only its own share` | Read it after the loop, or keep what you need in a separate local |
| `a parallel loop needs 'owns' or 'reduce'` | Say which part of an array each iteration writes (`owns a[i]`) or which var it adds to (`reduce s with +`) |
| `an iteration may not do what the parallel loop 'ensures'` | Only the iteration's own part is known; `old(a)` is `a` when the loop started |
| `a parallel loop may only compute, but it calls 'f', which ...` | Move printing, I/O, clocks, random numbers and calls of function values out of the loop; end an `extern fn` that is pure and thread-safe with `parallel` |
| `a parallel loop cannot own this array: the invariant of 't' speaks of the contents of 'r.xs'` | Fill a plain array in parallel and build the record from it |

### Files and imports ([page](tooling.md#files-and-imports))

| Message | Fix |
|---|---|
| `'f' is private to lib/x.tgn` | Only `pub` declarations cross a file: write `pub fn f` in `lib/x.tgn` (`visibility_private.tgn`) |
| `'f' is declared in lib/y.tgn, which this file does not import` | Imports are not transitive: add the import the note names (`visibility_transitive.tgn`) |
| `'f' is declared in both lib/a.tgn and lib/b.tgn` | Two imported files make `f` visible: import one with `as` and write `m.f` (`visibility_ambiguous.tgn`) |
| `'f' is also declared in lib/x.tgn, which this file imports` | Rename one, or import `lib/x` with `as` (`import_duplicate.tgn`) |
| `the pub fn 'f' names the private type 't' in its signature`, `the pub field 'f' of 't' has the private type 'u'`, the same for a payload of a `pub enum` and a method of a `pub trait` | Mark the type `pub`, or keep the declaration private. A library (no `fn main`) reports them when it is checked itself (`visibility_private_type.tgn`, `visibility_library.tgn`) |
| `an impl takes no 'pub'` / `a trait's methods take no 'pub'` | Impls and trait methods are visible with their trait and type; write `pub` before each fn of `impl T { .. }` (`pub_impl.tgn`) |
| `'balance' is a private field of 'account'` | Fields without `pub` are used only in their record's file and `impl` blocks: call the type's functions, or mark the field `pub` (`field_private_read.tgn`) |
| `unknown function 'f'` with `'f' is in std/vec: add import "std/vec"` | The name is a pub declaration of a std module: add the import the note gives (`unknown_std_import.tgn`). `tygin doc -search WORDS` finds names |
| `the type of 'x' is not known: 'todo' never gives a value` | `todo`, `abort` and `exit` take their type from the context: write `let x: int = todo(..);` (`todo_type_unknown.tgn`) |
| `exit needs a status in 0..255` | Test or bound the code first (`exit_range.tgn`) |
| `unknown function 'f'` with `did you mean 'g'?` | A typo, or the name another language has for it (`vec_append` for `vec_push`); the note gives the signature, and the import when `g` is in std (`unknown_name_typo.tgn`, `unknown_std_typo.tgn`, `hint_synonym.tgn`). Fields, variants, types, bounds and modules get it too |
| `'f' takes 3 argument(s), got 2`, `'f' expects ..., found ...` with `signature: fn f(..)` | Pass what the signature asks for (`arity_signature.tgn`, `argument_signature.tgn`) |
| `'pub import' takes no 'as'` | A re-export is unqualified; import with `as` without `pub` (`pub_import_as.tgn`) |

## Runtime messages

A verified program has no runtime checks, but a few things can still stop
it:

| Message (stderr) | Exit status | Cause |
|---|---|---|
| `tygin: stack overflow (set TYGIN_STACK ... to a larger size, e.g. TYGIN_STACK=4G)` | killed by SIGSEGV (SIGBUS on macOS) | Recursion deeper than the stack of `main` (`TYGIN_STACK`) or of a task (`TYGIN_TASK_STACK`) |
| `tygin: out of memory` | 2 | `malloc` failed |
| `tygin: out of memory: array too large` | 2 | An array, text or buffer size does not fit in the address space (the byte count overflows); never a short buffer |
| `tygin: aborted at FILE:L:C: <message>` | 4 | The program called `abort("<message>")` |
| `tygin: the system gives no random bytes` | 2 | `getrandom` or its like failed, for `random_bytes` or a seed |
| `tygin: todo at FILE:L:C: <why>` | 4 | The program reached `todo("<why>")`: this code is not written yet |
| nothing | `0..255` | The program called `exit(code)` |
| `tygin: expected an integer on stdin` | 1 | `read_int` met something else |
| `tygin: recv on a channel with no senders left ...` | 3 | A plain `recv` on an uncounted channel after every sender closed |
| `tygin: deadlock: every task is waiting on a channel` | 3 | No task can go on |
| `tygin: runtime check failed at FILE:L:C: ...` | 4 | A runtime check of a `checked fn` (or `trusted fn`) failed ([gradual](language/gradual.md)) |
| `expectation failed at FILE:L:C: ...` | 1 | An `expect`/`expect_eq` in a test (`tygin test`) |

Each of them but the stack overflow first writes everything the program
printed before it, also what tasks printed (the task runtime buffers
output), and only one stops the program when several tasks fail at once.
After those with status 2 and 4, the stack overflow and the plain `recv` comes a line
`tygin: trace ...`, of which [`tygin trace`](tooling.md#traces) makes the functions and lines that led there.
