# Tygin diagnostics: what they mean and how to fix them

## Reading a diagnostic

```
error: array index may be out of bounds
  --> oob.tgn:4:13
  |
4 |   println(a[i]);
  |             ^
  = 'a' has length 4
  = cannot prove: 0 <= i && i < 4
  = counterexample: i = -1
```

- `error:` what could not be shown. The caret is the exact place.
- `=` notes: the rule involved, often with the fix spelled out. Read them
  all; they are written for you.
- `cannot prove:` the goal, with your names. `len(a)` is an array's
  length, `cur.n` a list var's index, `t.n` the index of a matched tail.
- `that is:` the same goal with its spec fns written out, when short.
- `x#1` in a goal or counterexample is an earlier value of `x`; a note
  says from which line or loop iteration. It is not syntax: to state
  facts about it, write `ghost let before = x;` at that place.
- `counterexample:` values that satisfy every fact the checker has but
  break the goal. Ask "why does the checker think this is possible?"
  The answer is usually a missing `requires`, a missing `ensures` on a
  helper, a missing loop `invariant`, or input that was never checked.
  Array values print as `[0: 4, others: 2]` (index 0 holds 4, every
  other index 2).
- A failed proof is assumed afterwards, so later errors in the same
  function hold "if the earlier ones are fixed". A type error skips the
  rest of its statement. Errors are listed in source order, at most 10
  per declaration; fix from the top and re-check.

## Debugging a proof that fails

1. **Locate the gap**: put `assert X;` lines before the failing point for
   each fact you believe holds. The first assert that fails is the
   missing fact.
2. **After a loop**: anything not in the `invariant` (or the exit
   condition) is forgotten, including array contents the loop wrote.
   Add it to the invariant.
3. **After a call**: the caller knows only the callee's `ensures` and
   result type. Add the `ensures` (also for "does not change": e.g.
   `ensures forall k :: ... a[k] == old(a)[k]`), or put the value in the
   result type (`-> int(x + 1)`).
4. **From input**: check the value with `if` first, or validate the
   whole array once with a checking function `-> (ok: bool) ensures ok
   ==> P`.
5. **Nonlinear arithmetic, "the solver gave up" or "the solver ran out
   of time"**: give intermediate facts with `assert`, or prove a `lemma`
   by induction and call it. "Ran out of time" means the goal may hold
   but is too hard as stated; "gave up" means Z3 cannot decide it.
6. **Quantifiers**: guard them (`forall k :: 0 <= k && k < n ==> ...`),
   keep them small, and split big invariants into several `invariant`
   clauses. State each about the element the goals read (`a[k] == ...`
   over `0 <= k < i` and again over `n - i <= k < n`, not `a[k] == ...
   && a[n - 1 - k] == ...` over `0 <= k < i`): the solver instantiates
   on terms it sees, so the second form can time out on goals about the
   far end.
7. **Slow or flaky proofs** (pass on one machine, time out on another;
   `tygin check -stability 5 f.tgn` lists them): name the quantifier's
   trigger (`forall k {a[k]} :: ...`), make a big definition `opaque
   spec fn` and `reveal` it only where needed, and wrap a lemma call
   used for one fact in `assert P by { lemma(..); }` so its facts do not
   reach later goals.

## Proof failures

| Message | Meaning | Usual fix |
|---|---|---|
| `'MAX' is a constant, so it cannot name anything else here` | A parameter, local, field or pattern binding reuses a constant's name | Rename the binding; to compare with a constant use `if x == MAX` |
| `'f()' is not known at compile time` | A `const` value calls a function | Use literals, operators and other constants, or a `fn` without parameters |
| `array index may be out of bounds` | No proof that `0 <= i < len(a)` here | Loop bounds in the invariant, a guard `if`, or a `requires` |
| `read_bytes may go outside the array` / `write_bytes may go outside the array` | `i`, `j` not proved within the array (a read needs `i < j`) | `requires`, or test `len(a)` first |
| `chmod needs a mode in 0..0o7777` | A mode that may have bits above the permission bits (or be negative), such as one computed from `file_perms` | Write an octal literal (`0o644`), or mask: `chmod(p, m & 0o7777)` |
| `a file position must be >= 0` | `seek_file(f, file_size(f))`: the size may be -1 | Bind it and test `>= 0` |
| `array length may be negative` | `arr_new(n, v)` with `n` not known `>= 0` | Check `n` first; use `nat` parameters |
| `slice bounds may be out of range` / `byte index may be out of bounds` | Same, for `slice` / texts | Prove `0 <= i <= j <= len(a)` / `0 <= i < len(t)` |
| `the slice 'a[i..j]' may be out of bounds` | A spec slice needs `0 <= i <= j <= len(a)` where it is written | State the bounds in `requires`, or in a loop as an invariant written *before* the one with the slice |
| `'x' is passed as the seq 's' of 'f', but its length is not known` | A `seq(int)` parameter needs contents with a length | Pass a slice `c[0..n]`, an array or `old(a)`, not a lemma's `arr(int)` parameter |
| `precondition of 'f' may not hold` | A `requires` of `f` is not proved at this call (the note shows it, `(line N)`) | Establish it before the call; propagate it as your own `requires` |
| `postcondition may not hold` | The body does not prove the `ensures` on some path | Read the counterexample for the path; fix code or weaken/strengthen invariants |
| `assertion may not hold` | `assert P` not provable | See "Debugging" above |
| `this trigger cannot be used: ...` | A `{...}` trigger is not a pattern the solver takes | Use array reads or opaque/uninterpreted spec fn calls that together name every bound variable |
| `a trigger cannot hold a slice a[i..j]` | `{text_at(t[0..n], p[0..m], k)}` | Pass whole sequences in the trigger and the body: `{text_at(t, p, k)}` |
| `'f(i)' cannot be a trigger: a spec fn with a body is replaced by its body` | Defined spec fns are expanded | Declare it `opaque spec fn` (and `reveal f;` where its body is needed) |
| `an 'assert ... by' block holds only proof steps` / `'f' is not a lemma` | The block is erased | Only lemma/axiom calls, `assert`, `ghost let`, `reveal` there |
| `'f' is not opaque` | `reveal` of a plain spec fn | Its body is already known; drop the `reveal` or make it `opaque` |
| `the loop invariant may not hold when the loop starts` | Initial values violate it | Fix initial values or the invariant (e.g. `i = 1` vs `0 <= i <= n` with `n = 0`) |
| `the loop invariant may not be preserved by the loop body` | Some iteration breaks it (in a `for`, the note "the next iteration has 'i' one larger" means it is proved for `i + 1`) | The counterexample is one iteration's start state; strengthen the invariant with what makes the step work, or fix the body (e.g. `read_byte() % 10` can be `-1`) |
| `cannot show this loop terminates` | The `decreases` measure does not shrink on some path; notes name the path (`on the path where ...`, `at the 'continue' on line 5`) | Change the counter on that path, or `break`. Counting up: `decreases n - i`; a note `a measure that works here: 'decreases ...'` is proved, so paste it |
| `cannot show this recursive call terminates` | The call's measure is not smaller (`the measure n is 1 on entry and still 1 for this call`) | Recurse on smaller arguments; a `nat` or `n: nat` index gives `>= 0` |
| `'g' needs a 'decreases' clause: it is mutually recursive with 'f', and 'f' has one` | In a call cycle all or none have measures | Add `decreases` to all |
| `lemma 'a' is declared later; lemmas may only use earlier lemmas` | Lemma order matters (functions may be in any order) | Move the called lemma above the caller |
| `this 'match' does not cover 'X'` | Variant `X` is reachable | Add an arm or `_`, or a `requires` that rules it out |
| `variant 'Done' cannot be built with these indices` | Its `where` fails | Prove the condition before building |
| `possible division by zero` | Divisor not proved `!= 0` | Guard or `requires b != 0` |
| `'k' is declared nat but may become negative` / `field 'r' is nat but may be negative` | A `nat` gets a possibly negative value | Guard the subtraction |
| `writing 'b.limits' may break the invariant of 'b' (book)` | A write through a field breaks the record's `requires` | Write only values that keep it; for multi-step changes take the record apart in its impl |
| `this '+' may overflow int64` | An error by default: a runtime result may leave int64 (a warning in a file that says `overflow warn`) | Bound the operands with `requires` / a loop invariant (sum: `s <= 1000 * i`; counters need none) / an `if` on input, wrap on purpose (`wrap_u32`, `wrap_u64`), or make it a `checked fn` (tested at run time). Never answer it with `overflow off` |
| `warning: 'f' can never be called: its 'requires' can never hold` / `no value of type 'r' can exist: ...` | The clause contradicts what the note names, so the body is proved from nothing | Fix the clause (often a swapped `<`); a lemma that shows a case impossible says `ensures false` |
| `this '+' may overflow u64 (above 18446744073709551615)` / `this '-' may go below 0: a u64 has no negative values` | A u64 result may leave `0..2^64 - 1` | Bound it, or `wrap_u64(a + b)` when wrapping is meant |
| `... may overflow int64` with the note `the result is computed as an int before to_i128 sees it` | `to_i128(a * b)` widens too late | `to_i128(a) * to_i128(b)` |
| `'*' on int and i128: the two do not mix implicitly` | An int beside an i128 | `to_i128(x)` (always fits) |
| `w may not fit in an int` | `to_int(w)` of an unbounded i128 | `requires` or an `if` on `w` first |
| `'b' is annotated 'u8' but may not fit in 0..255` / `field 'r' is u8 but the value may not fit` / `x may not fit in u8 (0..255)` / postcondition `cannot prove: r >= 0 && r <= 255` | A value stored as a fixed-width int is not proved in range (arithmetic on `u8`s gives an int, which may be 256) | Bound it (`if x <= 255`), widen the type (`-> u16`), or wrap on purpose: `wrap_u8(x)` |
| `'m' is a u8 (from its initial value) but the new value may not fit in 0..255` | A `var` set from a `u8` value is a `u8` | Keep it in range, `wrap_u8(...)` on purpose, or declare `var m: int = ...` |
| `the shift amount k may be out of range (0..63)` | `x << k` / `x >> k` / `x >>> k` with `k` not proved in `0..63` (undefined in C) | Guard (`if 0 <= k && k < 64`), `requires`, or mask: `x << (k & 63)` |
| `'&' works on ints, not bools` / `'~' works on ints, not bools` | Bitwise operators are for ints | `&&`, `\|\|`, `!=` (xor), `!` |
| `cannot prove: x & y >= 0` (huge counterexample values) | `&` of two non-literal operands is known only by facts (signs, `0 <= x & y <= y` for `y >= 0`) | `requires y >= 0`, or a literal mask (`x & 0xff` is exact) |
| `argument 'a' of 'f' should be arr(u8, _), found arr(int, _)` | `arr(u8, n)` is a compact array, not an `arr(int, n)` | Build it with `arr_new[T = u8](n, v)` or an annotated `let` |
| `'out' may still owe messages when it is closed` | Counted sender closed with `len(out) > 0` | Send all messages first; track `len(out)` in the loop invariant |
| `send on 'out', which may have no message left to send` / `recv on 'rx', which may have no message left to receive` | Count not proved `> 0` | Invariant `len(rx) == k - got` and a loop bound |
| `a loop forgets len(out) unless its invariant states it` | A counted endpoint used in a loop | Add `len(out) == ...` to the invariant |

## Linearity (use exactly once)

| Message | Meaning | Usual fix |
|---|---|---|
| `array 'a' is never freed` (`text 't' is never freed`, `list 'l' is never used up`, `customer 'c' is never used up`, `file 'f' is never closed`, `conn 'c' is never closed`, `listener 'l' is never closed`, `channel endpoint 'rx' (receiver[int]) is never closed`) | An owned value reaches the end of its scope on some path | `free(a)` / `close(rx)` / `close_file(f)` / `close_conn(c)` / `close_listener(l)` / return it / pass it by value / take it apart |
| `a TCP port must be in 0..65535` (`1..65535` for `connect_tcp`; `a UDP port ...` for `bind_udp`/`send_to`) | The port argument is not known to be in range | Check it first (`if 1 <= p && p <= 65535 { ... }`) or add a `requires` |
| `read_text_within needs a timeout >= 0` / `udp 'u' is never closed` | `ms` may be negative / a `bind_udp` socket not closed | Prove `ms >= 0` (take a `nat`) / `close_udp(u)` |
| `process 'p' is never waited for` / `SigKill cannot be watched` / `needs the program's name in argv[0]` / `does not cover 'NoPipe'` | a spawned child not waited for on some path / `watch_signals(SigKill)` / an empty argv / a `match` on a stream that was not `Piped` | `wait_process(p)` (also in records: freeing waits) / watch catchable signals only / `arr_new(1, "prog")` / match `NoPipe` (or `free(o)`) for streams that are `Inherit` or `Discard` |
| `read_text needs max >= 1` | `read_text(c, max)` with a `max` that may be 0 or negative | Pass a positive literal or prove `max >= 1` |
| `'close_file' expects a file, found conn` | Sockets have their own closers | `close_conn(c)` / `close_listener(l)`; `flush` is for files only |
| `'a' was already used up at line L` | Moved earlier (passed by value, freed, matched, sent) | Make the earlier use borrow (`&` parameter), or use the value returned by that call |
| `'a' is used up in the 'then' branch but not in the 'else' branch` (also `in the 'X' arm but not in the 'Y' arm`) | Branches consume different linear values | Use it up in every branch (or in none, and after the `if`) |
| `'a' is both moved and borrowed in this call` | Same value passed by value and by `&` | Pass it once |
| `'a' and 'a' overlap, and 'f' may write 'a'` | Aliased arguments to a writing callee | Pass disjoint arrays/fields |
| `cannot move borrowed array 'a'` / `cannot move borrowed list 't'` | A `&` parameter (or a part of a borrowed match) used by value | Return a copy (`slice(a, 0, len(a))`), take ownership in the signature (`a: arr(int, n)`, no `&`), or only read it |
| `cannot move the field 'b.items' out of 'b': reading a field only borrows it` | `let x = b.items;`, `free(b.items)`, returning a field | Use in place, or `let bag { items } = b;` inside `impl bag` |
| `cannot move an element out of the array 'a'` | `a[i]` of a linear enum used by value | `match a[i]` to look; `replace(a, i, Empty)` to take it |
| `this slot result is dropped and would leak` | `replace(...)` result ignored | `free(replace(...))` or `match replace(...) { ... }` |
| `assigning to 'buf' would leak the array it holds` | `buf = e` while `buf` still holds a value | `free(buf); buf = ...;` or `buf = grow(buf);` |
| `'buf' is used up inside the loop, which may run many times` | Loop body consumes an outside value | Refill the `var` in the same iteration, or free it after the loop |
| `'break' leaves array 'tmp' alive, so it would leak` | A body-local value is live at a jump | Free it before `break`/`continue` |
| `a '_' arm would drop this list without freeing it` / `'_' would drop the field 'tail'` | `_` on an owned linear enum | Name every variant and field; `free` the parts |
| `'x' was already used up ..., before the 'defer' on line N runs` | A deferred value must stay owned until its block ends | Borrow it (`&`), don't pass it by value or return it |
| `'x' is used up by this 'errdefer' when a '?' returns early, but it is still owned when no '?' does` | On success the value must still be used up | Return it, hand it on, or use `defer` instead |
| `the 'errdefer' on line n runs only where a '?' returns early` (a note) | A branch has `Err(x)` as its value | `Err(x)?` there, or free the value in that branch |
| `the text 'm.t' cannot be named here: the type that holds it records neither its bytes nor its length` | A contract about a text that a variant of an enum holds | `match` and speak of the text that the arm names, or let the variant hold a record with the text in a field |
| `a counted endpoint cannot be borrowed` | Every `send` or `recv` changes its count | Take it by value and return it: `-> sender[int](k - 1)` |
| `this temporary log would be leaked; bind it with 'let' first` | A value made where it is only borrowed is freed after that if it is made of memory; this one holds a file, a connection, a task, an `own fn`, ... (a note says which), or has a name in a branch: `len(if c { a } else { b })` | `let l = open(p);`, pass `l`, then use it up |
| `'sum' borrows 'a', so it cannot be spawned` | Spawned function has a `&` parameter | Take it by value and use it up in the task |
| `task 't' (task[int]) is never joined` | A `let t = spawn f(x);` handle is never used up | `let r = join(t);` (also for a `task[unit]`), or pass `t` to a function that joins it |
| `a spawned function must return nothing, but 'f' returns int` | The statement `spawn f(x);` would drop a result | `let t = spawn f(x);` and later `join(t)` |
| `'recv' needs a channel endpoint, but 't' is a task[int]` | Channel operations (`recv`, `close`, `select` arms) on a task handle | `join(t)`; to wait with a timeout, send the result over a channel and `select` on it |
| `'buf' would leak if this '?' returns early` | An owned linear value is alive where `?` may return `Err`/`None` | `defer free(buf);` right after `buf` is made (`errdefer free(buf);` if it is returned on success), or use it up before the `?` |
| `the text of 'get(n)?' would leak if this '?' returns early` | A value that a `?` gave has no name yet when a later `?` of the statement may return: `pair { a: get(n)?, b: get(m)? }` | Name it first: `let a = get(n)?; errdefer free(a);`, then `pair { a: a, b: get(m)? }` |
| `session 'c' is never released` | An `extern type` handle reaches the end of its scope | `free(c)` (calls its drop function), or pass it by value to an extern fn that takes it over |

## Structure and types

| Message | Meaning | Usual fix |
|---|---|---|
| `comparisons do not chain` | `(r == Ok) == n < 9`, `a < b < c` | `r == Ok <==> n < 9`; `a < b && b < c` |
| `'<==>' stands between two conditions, and 'r' is not one` | `r <==> n > 0` with an option or an int `r` | `r == Some <==> n > 0`; compare values with `==` |
| `expected an expression, found '&'` | `f(&x)`: a call does not mark what it borrows | `f(x)`; the `&` is in the parameter's type |
| `an array type needs a length here: arr(T, n)` | A named result or parameter `r: arr(int)` | `-> (r: arr(int, m))`, and say what is known of `m` in `ensures` |
| `in a static expression, '.0' names an index of an enum or record variable` | `result.0` in a contract of a function that returns a tuple | Name the parts: `-> (a: int, b: int) ensures a == ..` |
| `'checked' applies only to 'fn', found 'pub'` | Word order | `pub checked fn f(..)` |
| `expected a declaration at top level, found 'requires'` | Clauses after the body | `fn f(..) -> (r: int) requires P ensures Q { .. }` |
| `a byte must be in 0..255` | `append_byte(t, b)` with an unbounded `b` | Test it, or add `ensures 0 <= r && r <= 255` to the function that made it |
| `'n' is a static index, not a runtime value` | An index of a record's type used in code | Read a field, keep the number in one (`cap: int(n)`), or use `len(r.buf)` |
| `'close' is a built-in and cannot be redefined` | Built-in names (`close`, `free`, `len`, `send`, `recv`, `slice`, `replace`, `print`, ...) are reserved | Rename (`close_account`) |
| `only functions inside 'impl box' can create a box` | Construction/destructuring outside the impl | Add a constructor function in `impl box` |
| `argument 'o' of 'ship' has the wrong index` + `expected index Paid, got Created` | Wrong state (or other index) for this call | Call the transition that produces the needed state first |
| `the body produces unit, but 'f' returns int` + `remove the trailing ';'` | Last expression ended with `;` | Remove the `;` |
| `'x' cannot be assigned: it was bound with 'let'` | Assignment to a `let` | `var x = ...` |
| `'i' cannot be assigned: it is the counter of a 'for' loop` | `for` counters are read-only | Copy into a `var`, or use `while` |
| `a 'for' loop needs no 'decreases'` | `for` always terminates | Remove the `decreases` |
| `'break' cannot be used inside an expression` / `this code never runs: it comes after 'break'` | `break` placement | `break;` as the last statement of its block |
| `calls to 'f' are not allowed here: this expression is erased at compile time` | A runtime function in `assert`/contracts | Bind its result with `let` first; use a `spec fn` for properties |
| `'assume' is allowed only in a 'trusted fn'` | `assume` outside a trusted fn (in a lemma: use an `axiom`) | Prove it with `assert`/lemmas, or mark the function `trusted fn` |
| `'checked' applies only to 'fn'` | `checked`/`trusted` before `lemma`, `spec`, `extern` or each other | Put it before `fn` only |
| `... 'f' is a checked fn: only array indices, divisors, 'match' coverage, overflow, ... become runtime checks` (a note) | A checked fn still proves its contract, invariants and the parts of callee `requires` that do not exist at run time | Prove it, test it with `if`, or (as a last resort) make the fn `trusted` |
| `this part cannot become a runtime check: it reads array contents` / `has a quantifier` / ... (a note) | In a checked fn, a callee's `requires` part over array contents, quantifiers, spec fns or division cannot be tested at run time | Prove it (an `ensures` of a checking function: `ensures ok ==> P`, then `if ok`), or test a plain condition instead |
| `a 'checked' line must come at the top of the file` | The file line `checked` is a header, with the imports | Move it to the top, or write `checked fn` on one line |
| `try_get copies an element out, but the elements of 'a' are linear` | `try_get`/`try_set` on an array of linear enums | Test `i < len(a)` and `match a[i]` / `replace` |
| `the extern fn 'f' cannot be called in erased code` / `... in a static expression` | A C function in an `assert`, lemma, contract or `spec fn` | Call it with `let` first; to name what C computes, declare an uninterpreted `spec fn g` and write `ensures r == g(x)` on the extern fn |
| `extern fn 'f' cannot take a parameter of type T` / `cannot return T` | Only scalars (int, fixed widths, u64, i128, bool, float, f32), str, texts, scalar arrays, extern types, extern structs (and arrays of them) and callbacks cross to C (results: scalars, str, unit, extern type, extern struct) | Declare the C struct with `extern struct`, pass the parts as ints, or wrap the C function in glue C code |
| `'writes' needs a borrowed array, but 'a' is ...` / `'writes' applies only to 'extern fn'` | `writes` names an owned array, a text or a scalar, or is on a Tygin fn | Borrow an array: `a: &arr(T, n)` (`&arr(i32, 1)` for one value, `&arr(u8, n)` for bytes); on a Tygin fn drop the clause (found from the body) |
| `'old(a)' in an extern fn that does not say it writes 'a'` | An `ensures` describes a change the checker does not expect | Add `writes a` |
| `the callback 'f' of extern fn 'g' must be the name of a top-level function` | A closure or a local function value passed where C expects a function pointer | Declare `fn name(..)` at the top level and pass `name`; keep state behind an extern handle passed as C's user data (`&h` parameter) |
| `'f' has a 'requires', so it cannot be the callback` | C may call the callback with any values | Drop the `requires` and test the arguments in the body (`if 0 <= x && x < 100 { .. } else { .. }`) |
| `extern fn 'f' cannot take a callback with ...` | A callback type with a contract, `own`/`once`, or a parameter that owns memory | Use a plain `fn` type over ints, bools, floats, f32s, extern structs and `&h` |
| `no operator 'vec3 * int' is declared` | No `operator` line fits the operands' types; nothing is converted | Write `2.0` (or `2.0f32`); call the function by name (`vec3_dot`, `mat4_mul_point`) |
| `this operator must be declared in the file of 's'` | `operator` lines stand beside the struct they are for | Call your function by name |
| `'p + p' on extern structs works in code only` / `operators on a whole record or struct ... do not work in contracts` | An operator or `==` on structs in a contract or proof | Name the fields: `r.x == a.x + b.x` |
| `this '+' calls 'f', the function it is written in` | The operator's function recurses through the operator | Compute the fields, or write the call by name |
| `extern struct 's' cannot hold a field of type T` | A C struct member Tygin cannot lay out (array, text, record, enum) | Keep such members in C behind an `extern type`, or split the struct in glue |
| `an extern fn has no body` | `extern fn f(..) { ... }` | End the declaration after its clauses, optionally `= "c_symbol"`; write a normal `fn` around it for Tygin code |
| `cannot find the C file "x.c" to link` | `link "x.c"` is relative to the `.tgn` file | Fix the path; libraries are `link "m"` (no extension) |
| `no parameter of 'f' has the type parameter 'T'` / `the type parameter 'T' is used as 'T', 'arr(T)', ...` | A generic spec fn, lemma or axiom finds `T` from its arguments | Give it a parameter of type `T`, `arr(T)`, `arr(arr(T))` or `seq(T)` |
| `'T' of 'f' cannot be str: its values have no static value` | Proofs know no strs, texts, records or payload enums | Use an int type, bool, float, f32, a simple enum or an extern struct without a str |
| `the 'spec fn' sq can only be used in erased code` / `a quantifier can only be used in erased code` | Spec-only feature in runtime code | Compute it with a runtime function |
| `'s' is a ghost: it exists only in proofs` | A `ghost let` read by runtime code | Use it only in asserts, invariants and lemma arguments; for a runtime value use plain `let` |
| `'c.xs' names an array in a payload of 'c': it exists only in proofs` | A payload path read at run time | `match c { Full(xs) => xs[0], ... }`; keep `c.xs` for `requires`/`ensures`/`assert` |
| `'p.xs' is ambiguous: the variants Left and Right each have a field 'xs'` | Several variants declare the field | Name the variant: `p.Left.xs` |
| `'j.r.ok' has no static value: the type 'job' does not record ...` | An indexed enum in a record's *field* written without indices (`type job { r: reply }`); a record there is known (`s.b.n`, `len(s.opts)`) | Give the holder an index for it: `type job(ok: bool) { r: reply(ok) }` |
| `'r.at' names a payload of 'r': it exists only in proofs` | A scalar payload path read at run time | `match r { At(i) => i, ... }`; after `if r == At` that one arm is enough |
| `'f' (called on line N) may write 'o.id', so the caller knows of it only what the 'ensures' of 'f' says` | A callee writes a plain field of a `&` record and promises nothing about it | Add `ensures o.id == ...` to `f` (fields it never writes are kept without one) |
| `the record literal 'p { ... }' needs parentheses here` | A record literal at the top level of a `match`/`if`/`while`/`for` head | `match (p { x: 1 }) { .. }`; inside brackets (`f(p { x: 1 })`, `a[..]`) it needs none |
| `a ghost cannot hold 'l' (...)` | `ghost let` of a list, record, file or str/payload-enum array | Name an index or `len(a)` instead; ghosts are ints, bools and int/bool/float/simple-enum array contents |
| `'a[0]' is a whole pt; ... name a field` | `==` on struct elements in a contract | Name fields (`a[0].x == b.x`) or `same_value(a[0], b)` |
| `'r == a' has no static value: 'r.orders[k].tag' is str, ..` (also a list's tail, an indexed enum, a text in a variant) | `==`/`<`/`same_value` on whole values in a contract or `assert` whose type has a part the checker does not track | Compare the parts you need (`r.id == a.id`, `len(r.orders) == len(a.orders)`), or state the fact with a spec fn |
| `'a[0].x' has no static value: the elements of 'a' are not tracked` | Elements of an array of extern structs with a `str`, or of records of strs only | `let x = a[0].x;` and test `x` |
| `NaN is not == to itself: ...` under a failed `==` of floats | The code moves or stores a float that may be NaN | `same_value(a[k], v)` instead of `a[k] == v`, or `requires !is_nan(v)` |
| `'g' cannot be assigned: it is a ghost` | Assigning a `ghost let` | Bind a new ghost (`ghost let g2 = ...;`), or declare `ghost var g = ...;` |
| `'g' is a ghost var: assign it with 'ghost g = ...;'` | Plain `g = e;` on a ghost var | Write `ghost g = e;` (the assignment is erased) |
| `'ghost x = ...' assigns only a ghost var` | `ghost x = e;` on a runtime `var` | Drop `ghost`, or keep the value in a `ghost var` |
| `'a[0..2]' borrows a part of 'a', so it can only be lent` | `a[i..j]` as a value: bound, returned, stored, captured or moved | Pass it to a `&` parameter, or `slice(a, i, j)` for an owned copy |
| `'a[i..j]' may not be a range of 'a'` | `0 <= i <= j <= len(a)` is not known at the call | An `if`, a `requires` or an invariant that bounds `i` and `j` |
| `two views may overlap: 'a[0..i]' and 'a[j..n]', ...` | A call that may write one of two parts of an array | Prove that one ends before the other starts (`requires i <= j`), or make two calls |
| `'a' cannot be written here: 't' borrows 'a' (line 5) until the end of its block` (also `used up`, `assigned`) | `let t = &a;` is still in scope | `{ let t = &a; ... }` around the uses of `t`; `defer free(a);` before the `let` |
| `this assigns 'a' while 'a' is being used` | An index or argument frees `a` and gives it a new value | Compute it with `let` before |
| `this may replace elements of 'g' while 'g[0]' is being used` | The index or value swaps out the row or element that is being read or written | Compute it with `let` before |
| `old(...) is only allowed in 'ensures', on a borrowed array parameter` | `old` on a scalar or an owned value | Name the old value differently (scalars do not change) |
| `'==' compares ints, bools, enums, texts or records, not str` | `==` does not take a str | `text_eq(a, "x")`, `text_cmp(a, b) < 0`; or an enum |
| `'*' on float and int: ints and floats do not mix implicitly` / `expected float, found int` | No implicit conversion | `to_float(i)`, or `to_int(x)` the other way |
| `expected int, found float` | A float as an index, length or int argument | `to_int(x)` (truncates toward zero) |
| `'x' is a float: a float cannot be an index, a length or a measure` | A float as an array length, index or `decreases` | Convert with `to_int(x)`; floats may appear in contracts as values (`x >= 0.0`) |
| `'>=' on float and int: ints and floats do not mix implicitly` with `write the literal as a float: 0.0` | `requires x >= 0` on a float | Write float literals: `x >= 0.0` |
| `counterexample: x = nan` on a float contract | NaN compares false with everything (`x == x` fails) | `requires !is_nan(x)`, or test `is_nan(x)` at run time |
| `counterexample: x = inf, ...` | `inf - inf`, `inf / inf`, `0.0 * inf` are NaN; sums overflow to `inf` | `requires is_finite(x)` |
| `cannot prove: x - 1.0 >= 0.0` (or another bound on rounded arithmetic) | The arithmetic does not give it, or only exact reals would | Strengthen the `requires`; leave room for rounding (`<=` rather than `<`); test at run time |
| a counterexample value with `~` (`x = ~0.333`) | The checker picked a real that is not a double; rounding is known only by bounds, so the goal may hold | Strengthen the contract, or test at run time |
| `a 'var' holds an int, bool, str, enum, array or record, not sender[int]` | Channel endpoints cannot be `var`s | Pass the endpoint along, or rebind with `let` |
| `assigning to 'v' would leak the vec[int] it holds` | A record `var` reassigned while it still holds one | Use the old one up in the new value: `v = vec_push(v, x);`, or `free(v)` first |
| `'v.n' is an index of 'v': it exists only in proofs` | A record's index used at run time | Write the field or function its note names (`vec_len(v)`); `v.n` is for invariants and `assert` |
| `arr_new cannot fill an array with box: one value cannot fill every slot` | `arr_new(n, mk())` for a record or text | `var a = arr_empty[T = box](n);` then `a = arr_push(a, mk());` |
| `cannot move an element out of the array` | `let x = a[i];` on an array of records, texts or linear enums | read in place (`a[i].f`, `f(a[i])` for a `&` param), or `replace(a, i, v)` / `arr_pop(a)` to own it |
| `... is inside the array element 'a[i]', which a call cannot change through a field` | `replace(a[i].items, k, v)` on an array inside an element | take the element out with `replace(a, i, ..)`, change it and put it back |
| `writing 'a[i].items' may break the invariant of 'a[i]' (bin)` | a call writes an array inside an element (`fill(a[i].items, v)`) and its `ensures` do not show the element's invariant still holds | strengthen the callee's `ensures` (say what it writes) or require what the invariant needs |
| `'o' is borrowed, so its type is fixed by the signature (the caller keeps it) and a field it indexes keeps its value` | `o.price = v` where `price: int(p)` on a `&` record parameter | unindexed fields (`o.id = v`) are fine; to change an index take the record by value and return it |
| `the type of 'b.o' is fixed by the record holding it, so a field it indexes keeps its value` | `b.o.price = v`: an indexed field of a field | build a new record in its impl; a local record written directly (`o.price = v`) takes the new index |
| `writing 'o.price' may break the invariant of order` | a field write on a local record (or an element) gives indices that break the record's `requires` | check the value first (`if v >= 0 { o.price = v; }`) |
| `the value of field 'lo' does not match ...; this one is shared with another field` | `a[i].lo = v` where another field carries the same index | write both through a new record (`replace`) |
| `writing 'a[i].price' may break the invariant of order` | a field write in an element that breaks `requires` | check the value first (`if v >= 0 { a[i].price = v; }`) |
| `cannot assign the field 'b.items': it holds arr(int, _)` | assigning a linear field | write into it (`b.items[k] = v`) or rebuild the record in its impl |
| `arr_pop needs a non-empty array` | `arr_pop(a)` with `len(a)` unknown | test `len(a) > 0` first or `requires n > 0` |
| `tuple 'p' (...) is never used up` | A tuple holding an array, record or list was not taken apart | `let (a, b) = p;` and use each part up |
| `a part of a tuple cannot be borrowed` | `(&arr(int, n), int)` | Pass the borrowed value as a parameter of its own |
| `cannot assign the part 't.1': it holds arr(int, _), and the old value would be dropped` | `t.1 = new_array` on a linear part | Take the tuple apart (`let (a, b) = t;`) and build a new one, or write into the part (`t.1[i] = v`); for an element, `replace(a, i, v)` |
| `a '&' parameter borrows a tuple held in a variable, and this one is built on the spot` | `f((a, 1))` for a `&(..)` param, or a `&T` param with `T` a tuple | `let t = (a, 1); f(t);` |
| `a channel of the record 'part' is written without its indices: part` | `sender[part(1)]` | `sender[part]` (likewise `sender[arr(int)]`) |
| `cannot infer the index of this pval` | A variant's payload and `where` equations don't fix every enum index, and no expected type gives them | Return it from a fn whose result type names the indices (`-> pval(i, n)`), annotate `let r: pval(i, n) = ...`, or write `PFail[i = i, n = n](e)` |
| `cannot pass arr(int, _) as type parameter 'T'` | Arrays are not type arguments | Write `arr(T, n)` in the generic signature |
| `type 'str' does not satisfy 'Ord' required by 'max'` | The type argument lacks a bound (str has no `==`/`<`, bool no `<`; texts and records have `Eq`/`Ord`/`Show` but no `Copy`; lists and payload enums have no `<`) | Use another type (a `text` instead of a `str`), or for `Copy` take `&T` |
| `'<' needs the bound 'Ord' on type parameter 'T'` (also `'=='` / Eq, `'println'` / Show) | A bounded generic uses an operation its bounds do not allow | Add the bound: `[T: Eq + Ord]` |
| `type 'Color' does not implement trait 'Hash', so 'hash' cannot be called on it` | No `impl Hash for Color` (or, for `T`, no `Hash` bound) | Write the impl, or add the bound `[T: Hash]` |
| `this Hash impl may not be deterministic: it calls 'now_ms' ...` / `a type that holds a float cannot implement Hash` | Equal keys must hash alike: `hash` may compute only from its argument, and floats break `==` (`0.0 == -0.0`) | Hash only the key's own fields with pure code (no input, clocks, random, files, extern fns, function values); use a key type without floats |
| `the 'ensures' of 'map_has[Color, int]' ... not tracked at this instance` | Contents specs of generics hold only for int/bool/simple-enum arrays; with text or record keys they are dropped | Use int keys for proofs about membership, or check `map_has` at run time with `if` |
| `the impl of 'm' may require more than trait 'Tr' allows` / `may not promise what trait 'Tr' does` | An impl's contract is weaker than the trait's | Drop the extra `requires`, or prove the trait's `ensures` in the impl |
| `trait 'Tr' is implemented twice for 'T'` / `the impl of trait 'Tr' for 'T' is missing 'm'` | One impl per trait and type, with every method | Merge the impls; add the method |
| `the impl of trait 'Sub' for 'T' needs 'Super' for 'T' too` | `trait Sub: Super`: every type with Sub must have Super | Write `impl Super for T` (for a generic impl, add the bounds Super's impl needs to the impl's parameters) |
| `the impls of trait 'Tr' for 'pair[A, int]' and 'pair[int, B]' overlap` / `trait 'Tr' is implemented twice for 'option[int]'` (with a generic impl) | Two impls cover one type; bounds do not separate them | Make the patterns disjoint, or drop the concrete impl and rely on the generic one |
| `a generic impl is for a generic type with type arguments` / `type parameter 'U' of the impl does not appear in ...` | `impl[T] Tr for T`, or a parameter not in the type | Write `impl[T: B] Tr for box[T]`; one impl per type otherwise |
| `trait 'Same' cannot be used as 'dyn Same': method 'same' takes Self again` (or `returns Self`, `does not take Self as its first parameter`, `takes no Self value`, `requires something of its Self value`) | Only object-safe traits make trait objects: each method takes `Self` once, first, and no `requires` names it (so no static methods) | Split the method into a trait of its own, or use a bound `[T: Same]` (static dispatch) instead of `dyn` |
| `the impl of trait 'Iter' for 'ctr' is missing 'type Item'` | A trait's associated type (`type Item;`) must be bound in every impl | Add `type Item = int;` (a plain type without indices; a generic impl may use its own parameters) |
| `'I' has no associated type 'Item'`, `'T.Item' is ambiguous` | `T.Item` needs a bound on `T` whose trait declares `type Item;`, exactly one | Add the bound (`[I: Iter]`), or write `(T as Iter).Item` |
| `type 'text' does not satisfy 'Copy' required by 'f' for 'I.Item'` | The call's iterator yields a type without the bound `f` puts on `I.Item` | Drop the bound and borrow/free the items, or call it with another type |
| `trait 'Iter' cannot be used as 'dyn Iter': its associated type 'Item' depends on the packed type` | A trait object must fix every associated type of its trait (and supertraits) | Write `dyn Iter[Item = int]`, or use a bounded generic `[T: Iter]` |
| `type 'words' does not satisfy 'Iter[Item = int]' required by 'f' for 'I': its 'Item' is text, not int` | The argument's impl binds the associated type to another type than the bound fixes | Call it with a matching type; in a generic caller, fix it in its own bound too (`[J: Iter[Item = int]]`) |
| `cannot pack 'words' into 'dyn Iter[Item = int]' with 'Item = int': its impl of 'Iter' has 'type Item = text'` | A trait object's associated types are its packed type's | Pack a value whose impl binds `int`, or use `dyn Iter[Item = text]` |
| `cannot tell which type's 'zero' to call` | A static method (`fn zero() -> Self`) has no argument to find the impl from | `zero[Self = int]()`, an annotation `let z: int = zero();`, or `T.zero()` in a generic |
| `'T' is a type parameter of 'f', so it cannot name a value here` | `T.m()` is the static call `m[Self = T]()`, so no local may be named `T` | Rename the local |
| `'T.f(...)' calls a trait method on the type 'T', but 'f' is not a method of a trait` | `T.f()` works only for trait methods | Call `f(...)` |
| `trait method 'count' never mentions Self; make it a function` | A trait method must take or return a `Self` | Make it a plain `fn` |
| `type 'color' does not implement trait 'Shape', so it cannot be packed into 'dyn Shape'` | `dyn Shape(x)` needs an impl for x's type (and for each supertrait) | Write `impl Shape for color` |
| `'match' cannot take apart a 'dyn Shape' value` / `println cannot be used on 'dyn Shape'` / `'==' cannot be used on 'dyn Shape'` | A trait object has only its trait's methods | Call a method; add one to the trait that tells or shows what you need |
| `trait object 'd' (dyn Shape) is never freed` | Trait objects are linear (they own the packed value) | `free(d)`, pass it on by value, or call a method taking `s: Self` |
| `arr_new cannot fill an array with dyn Shape` | One trait object cannot fill every slot | `var a = arr_empty[T = dyn Shape](cap);` then `a = arr_push(a, dyn Shape(x));` |
| `type 'bool' does not satisfy 'Ord' required by type 'map'` | A generic type's bound is not met | Use a key type with the bound |
| `'x' of type parameter 'V' is never used up` / `'x' was already used up` in a bounded generic | A `V: type` parameter there may be linear | Give it a bound (`V: Copy`), or return/pass the value on |
| `... is used up in the 'then' branch but not in the 'else' branch` / `never used up` / `cannot move an element out` with the note `'T' is only 'Ord' here, so its values must be used exactly once` | Only `Copy` lets a generic copy or drop a `T` (`Eq`/`Ord`/`Show` and traits do not: texts and records have them) | Add `+ Copy` (`[T: Ord + Copy]`) for scalar-only code, or take `&T` and `free(x)` the values it does not return (`if b < a { free(b); a } else { free(a); b }`) |
| `expected int, found T` / `'match' cannot take apart a value of type parameter 'T'` | Arithmetic or `match` on a bounded `T` | Make the function non-generic, or take an `int` |
| `'half' cannot be used as a value of type fn(int) -> int: its precondition may not hold` | A function with a `requires` (or `nat` param) passed where the function type promises less | Use a type that requires as much (`fn(nat) -> int`, `fn(x: int) -> int requires x > 0`), or drop the precondition |
| `'grow' cannot be used as a value of type ...: the type's 'ensures' may not hold` | The function does not promise the type's `ensures` | Add that `ensures` to the function |
| `... is a function value of type fn(int) -> int, which promises nothing about its result` (a note) | Calls through a value know only the type's contract | Put an `ensures` in the function type |
| `argument 'f' of 'apply' should be fn(int) -> int, found fn(nat) -> int` / `'if' branches have different function types` | Values of different function types never convert | Pass the named function directly, or annotate one type for both branches |
| `'id' is generic: name the instance to use it as a value` | A generic function used as a value | `id[T = int]` |
| `lemmas and axioms cannot take function values` / `... function values exist only at run time` | Function values in erased code | Keep them in runtime code |
| `'spawn' needs a named function, but 'f' is a function value` | `spawn f(x)` with a value | Spawn a named function that takes `f` and calls it |
| `the closure cannot capture 'a': it is arr(int, _), which is linear, and the expected type fn(int) -> int is a copyable 'fn'` (also function values, enums with payloads) | A plain `fn` holds only small copies | Take an `own fn(int) -> int` (or `once fn`) instead, or `let n = len(a);` before the closure, or pass `a` as a parameter |
| `this closure captures 5 values (...), but a copyable 'fn' holds at most 4 words` | Too many captured locals for a plain `fn` (a tuple counts one word per part) | Expect an `own fn`, or combine them first (`let base = a * k + b;`) |
| `function value 'f' (own fn(int) -> int) is never used up` | The closure owns captured linear values | `free(f)` after the last call |
| `cannot write into this array: 'a' is captured by an 'own fn' closure, which only reads it` / `cannot free borrowed array 'a'` (captured) | An `own fn` body changes or frees a capture | Return new values instead; to use it up, make it a `once fn` (`let f: once fn() -> int = \|\| ...`) |
| `the 'once fn' closure owns the array 'a' it captured, but does not use it up` | A `once fn` body leaves a capture alive | `free(a)` (or return/pass it on) in the body |
| `'f' is a 'once fn', which its call uses up, but 'f' is borrowed` / `'f' was already used up` | Calling a `once fn` through `&` or twice | Take it by value and call it once; use an `own fn` to call it many times |
| `the closure cannot capture 'a': it is borrowed, ...` / `... the channel endpoint 'tx'` | Capturing a `&` parameter or an endpoint | Pass it to the closure as a parameter at each call |
| `argument 'f' of 'apply' should be fn(int) -> int, found own fn(int) -> int` | Kinds differ (`fn`, `own fn`, `once fn`) | Write the closure in place as the argument, or take an `own fn` |
| `'total' cannot be assigned in the closure: the closure has its own copy of it` | Assigning a captured local | Return the new value and assign it outside, or (to keep state between calls) give the closure an `own fn` type and capture a scalar `var` |
| `this closure keeps state between calls, so its parameter 'c' cannot hold a linear function value or a trait object` | A closure that changes a capture (scalar `var` copy or linear value) takes an `own fn`/`once fn`/`dyn` parameter (it could be called again through it mid-call) | Return the new state instead, or take plain `fn` parameters |
| `the closure keeps 'buf' between calls, but this call leaves it used up` | A closure body frees or moves a linear capture it changes without a new value | Assign it again (`buf = arr_new(..);`) before every return, `?` included |
| `the type of the closure's parameter 'x' is not known here` | `\|x\| ...` where no function type is expected | Write `\|x: int\|`, or annotate: `let f: fn(int) -> int = \|x\| ...` |
| `the closure's result may not satisfy the 'ensures' of its type` | The body does not prove the expected type's `ensures` | Strengthen what the captured values know before the closure, or the body |
| `the closure's contract cannot mention 'k', a value of the function around it` | A closure's `requires`/`ensures` names a captured local | Check it in the body, or pass `k` as a parameter |
| `'?' in a closure needs the closure's result type written as result[T, E] or option[T]` | `?` in `\|x\| ...` | `\|x: int\| -> result[int, E] { ... }` |
| `cannot tell which 'option' this 'None' is` | No expected type, and no other branch that has it (`Ok(1)` and `Err("x")` are each only half) | `None[T = int]` or a type annotation: `let r: result[int, str] = if ..` |
| `argument 'body' should be str, found text` | A `str` parameter takes only literals of the source | Write helpers with `body: &text`: they take a literal, an `f"..."` and an owned text |
| `bad format spec ':{n}'`, `unknown escape \{` | JSON in an f-text: `{` starts a hole | Double the literal braces: `f"""{{"id": {n}}}"""` |
| `'?' can only be used in a function that returns result[T, E] or option[T], but 'f' returns int` | `?` returns early from the function, so the function must return the same kind | Change the result type to `result[..]`/`option[..]`, or `match` the value |
| `'?' would return an error of type low, but 'f' returns errors of type high` / `'?' needs result[T, E] here ... but this is option[int]` | Error types (or result vs option) differ | Declare `convert fn low_to_high(e: low) -> high = Wrap(e)`, which `?` applies; or convert first with a `match` |
| `'b.on(...)' is ambiguous: 'on' is a function, and a field of 'button' that holds a function value` | `x.f(..)` is a field call when a record has a function-typed field `f`, else `f(x, ..)`; both exist | Call `on(b, ..)`, or `let g = b.on; g(..)`, or rename one |
| `unknown function 'f'` + note `'f' is in std/vec: add import "std/vec"` | `f` is a pub std name | add that import; `tygin doc -search WORDS` finds names |
| `unknown function 'f'` + note `did you mean 'g'?` and a signature | A typo, or another language's name (`vec_append`) | Use `g`, as its signature says |
| `'f' takes 3 argument(s), got 2` / a wrong argument type + note `signature: ..` | | Pass what the signature asks for |
| `unknown function 'f' in the method call '.f(...)'` | `x.f(a)` means `f(x, a)` and no `f` exists | Fix the name; a plain field is read without `(...)`; a qualified import's function is called `m.f(x)` |
| `no 'get' for type 'int'` | `get` is shared by several types or traits, none of them this argument's | Pass a value of one of them |
| `'size' is a method of both 'A' and 'B' for type 'int'` | The type implements both traits | Name one: `A.size(x)` |
| `cannot tell which 'get' to call from the type of ...` | The argument's type cannot be read without checking it | `let x: T = ...;` first, or `T.get(x)` |
| `'get' names several methods here` | A shared method name used as a value | Call it, or wrap the call in a closure |
| `'f' is a private field of 't'` | A record field without `pub`, used outside its record's file and `impl` | Call the type's functions, or write `pub f: ...` in the record |
| `'f' is private to lib/x.tgn` | Only `pub` declarations are visible to importers | Write `pub fn f` in that file (std: use its public API instead) |
| `'f' is declared in X, which this file does not import` | Imports are not transitive | Add the `import` the note names |
| `'f' is declared in both A and B` | Two imports export `f` | Import one with `as`, write `m.f` |
| `'f' is also declared in X, which this file imports` | A local declaration shadows an imported one | Rename it, or import X with `as` |
| `the pub fn 'f' names the private type 't'`, `the pub field 'f' of 'u' has the private type 't'` | Pub signatures, fields and payloads need pub types | Mark `t` `pub`, or make `f` private |
| `'?' cannot be used in a loop's invariant or measure` / `'?' cannot be used here: ...` / `... in an 'assert'` / `... in a lemma` | `?` works in code that runs (also branches, `&&`/`\|\|`, loop conditions), not in erased code | `let v = e?;` before the loop or expression, and state the fact about `v` |
| `the step of a 'for' loop must be positive, and this one may not be` | `step k` needs `k > 0` proved | `requires k > 0`, or `rev` to count down |
| `'for x in ...' walks a list, but T is not shaped like one` | `for x in l` needs one variant without fields and one with exactly two (element, rest of type `T`) | walk other enums (trees) with a `var` and `match` |
| `'x' points into 'l', which a 'for' loop borrows only while it runs` | a borrowing `var` from outside the loop was set to an element of an owned list | declare that `var` inside the loop, or take `l` as a `&` parameter |
| `'for x in ...' walks an array, a list or an iterator named by a variable or a field` / `... cannot copy the elements of this array` / `'a' cannot be given a new array inside a loop over it` | `for x in a` reads `len(a)` once and copies elements | bind the array first; for linear elements `for i in 0..len(a) { match a[i] { ... } }`; use `while` if the loop reassigns `a` |
| `'Ok' is a variant of the built-in enum 'result', which this program uses` | Your enum has a variant `Ok`/`Err`/`Some`/`None` and the program uses the built-in `result`/`option` | Rename your variant, or declare your own `result`/`option` |
| `Tygin has no 'return': ...` | `return` does not exist | Make the body an expression; use `var` + `break` in loops |
| `this place is evaluated twice by '+=', so it cannot contain a call, '?' or block` | `a[f(i)] += 1;` would call `f` twice | `let k = f(i);` then `a[k] += 1;` |
| `... 'f' (called on line N) has no 'ensures' about its result, so the caller knows nothing of it` (a note on a failed proof) | Callers see only contracts, not bodies | Add `ensures` to `f`, or give its result an index (`-> int(x + 1)`) |
| `'cur.n' is an index of 'cur': it exists only in proofs` (or `list has no fields`) | An enum index used at runtime | Count at runtime with a `var`, or call `length` |

## Parallel loops

| Message | Fix |
|---|---|
| `two iterations may own the same cell: 'owns ...'` | The counterexample shows two iterations that collide. Own a smaller part, or state in `requires` why the parts differ (a table that only grows, indices without duplicates); for `y * w` ranges bound `w` from below |
| `this element of 'a' may belong to another iteration` | Reads count too: to read neighbours write into a second array; for a range, help with `assert y * w + x < (y + 1) * w;` |
| `'a' cannot be used as a whole here: other iterations are writing their parts of 'a'` | Use only `a[..]` inside the part and `len(a)`; do the call before or after the loop, or write into a second array |
| `'s' is shared by the iterations of a parallel loop, so none may change it` | An array needs `owns`; a sum, count, min or max needs `reduce s with +` (`min`, `max`, ...) in the loop header |
| `the body cannot read 's': it is the reduction of this parallel loop` | In the body `s` is only the iteration's share: update it as `s = s + e` / `s += e` / `s = max(s, e)` with an `e` without `s`; read it after the loop (asserts and the loop's `ensures` may name the share) |
| `'s' is the reduction of this parallel loop ('reduce s with max'), so it may only be updated as 's = max(s, e)'` | Write the update in that form; for another operator change the clause |
| `'reduce s with *' does not work on int` | The note lists the operators of the type: ints `+ min max & \| ^`, floats `+ * min max`, bools `&& \|\|`; multiply ints in an ordinary loop |
| `the sum in 's' may overflow int64` | Every grouping of the shares must fit: bound the inputs and the count with `requires` (`n * share` and `s + n * share` must fit), or the share with the loop's `ensures` |
| `'s' is a u8, but a reduction holds a plain int` | Declare `var s: int = ...` |
| `an iteration may not do what the parallel loop 'ensures'` | Only the iteration's own part is known; `old(a)` is `a` when the loop started |
| `a parallel loop may only compute, but it calls 'f', which ...` | Move printing, I/O, clocks, random numbers and calls of function values out of the loop; end an `extern fn` that is pure and thread-safe with `parallel` |
| `a parallel loop cannot own this array: the invariant of 't' speaks of the contents of 'r.xs'` | Fill a plain array in parallel and build the record from it |

## Runtime messages

| Message | Meaning |
|---|---|
| `tygin: expected an integer on stdin` | `read_int()` met the end of input or a non-number; read lines, or bytes ([patterns.md](patterns.md#ints-until-the-end-of-input)), when EOF is possible |
| `tygin: stack overflow` | Non-tail recursion too deep for the 1 GiB main stack (`TYGIN_STACK`); use a loop or a tail call |
| `tygin: recv on a channel with no senders left` (status 3) | Plain `recv` on an uncounted channel after every sender closed; use `closed(rx)` arms or a counted channel |
| `tygin: deadlock: every task is waiting on a channel` (status 3) | Every task blocked; not ruled out statically |
| `tygin: runtime check failed at f.tgn:L:C: index I is out of bounds for length N` / `division by zero` / `no arm of this 'match' covers 'V'` / `this '+' overflows int64` / `precondition of 'f' does not hold: i < n` (status 4) | A runtime check of a `checked fn`/`trusted fn` failed; fix the logic, or prove the index so the check goes away |
