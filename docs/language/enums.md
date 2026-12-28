# Enums and `match`

## Simple enums

```tygin
enum State { Created, Paid, Shipped }
```

An enum without index parameters is **indexed by its variant**:

- `State(s)` is a `State` whose variant is `s`, and `State(Paid)` is
  "a `State` that is `Paid`".
- Variant names are static constants, usable in types and clauses:
  `order(Paid, p)`, `requires s != Shipped`.
- A parameter `s: State` names its variant statically, as `x: int` names
  its value.
- An enum can be the sort of an index: `type order(s: State, p)` or
  `fn f[s: State](...)`. This brings the fact that `s` is one of the
  variants, and writing a bare number where a `State` is expected is an
  error.
- Simple enums support `==`, `!=` and `print` (which prints the variant
  name), and `<`, `<=`, `>`, `>=` by declaration order (`Created < Paid`).
  Enums with payloads compare and print structurally (see below).

Enum values are copied freely; they are not linear (unless the enum is
[recursive](recursive-types.md)).

Enums with payloads also support `==`, `!=` and `print`, field by field
([Equality and printing](#equality-and-printing) below).

## Payloads

```tygin
enum shape { Circle(r: nat), Rect(w: nat, h: nat), Dot }

fn area3(s: shape) -> (a: int) ensures a >= 0 =
  match s {
    Circle(r) => 3 * r * r,
    Rect(w, h) => w * h,
    Dot => 0,
  }
```

Payload fields are named (`Circle(r: nat)`) or positional (`Pair(int, int)`).
They can be `int`, `nat`, `bool`, `str`, any enum (declared before or
after, or the enum itself), an array or a record. An enum whose payload
holds an array, a record or a linear enum, or that is part of a cycle of
types (like `list`, or `tree` and `forest` naming each other), is linear
and lives on the heap: see [Recursive enums](recursive-types.md).

### Arrays in payloads

A payload never changes in place: a `match` on a borrowed value binds
its parts read-only, and a `match` on an owned one moves them out. So
what an array in a payload holds is part of the enum value, like an
index nobody writes: the contents of an `int`, `bool` or simple-enum
array, and the length of an array written without one (`arr(int)`),
are known from the constructor to the `match` that takes them out. The
same goes for the arrays inside a record payload (`Ordered(o: order)`
keeps `o.items`), and for the built-in `option` and `result` and every
other generic enum (`Some(arr_new(2, 4))`).

```tygin
enum parcel { Nothing, Numbers(a: arr(int)) }

fn main() {
  let p = Numbers(arr_new(3, 7));
  match p {
    Numbers(a) => {
      assert len(a) == 3 && a[2] == 7;  // what the constructor got
      a[0] = 1;                         // an owned match: 'a' is ours
      let q = Numbers(a);               // it goes back with its new contents
      match q {
        Numbers(b) => {
          assert b[0] == 1 && b[1] == 7;
          println(b[0]);
          free(b);
        }
        Nothing => {}
      }
    }
    Nothing => {}
  }
}
```

The contents travel with the value inside one function, through record
fields (`s.p` of a record that holds a `parcel`; see
[Records](records.md#writing-through-fields)) and through generic
functions that pass a value on (`tag(x)` in `tagged { v: x, ... }`).
Contracts name them too (next section); without one, a function that
takes or returns a `parcel` says nothing about its arrays, and a
borrowed `p: &parcel` may hold any array: check `len(a)` before
indexing. To change an array in a
payload, match the value as an owned one and build a new value; through
a borrowed `match` the error is "'a' is part of a borrowed value, which
is read-only". An enum held in an array element or received from a
channel has fresh contents at each read. See
`examples/payload_contents.tgn`.

### Payload scalars

The value of an int, `nat`, fixed-width, `u64`, `i128`, bool or float payload is
part of the enum value too, and so are the variant of an enum payload
and the indices of a record payload. `At(i)` records `i`, a `match` hands
it back, and contracts name it like an array, `r.at`:

```tygin
enum found { At(at: int), Missing(code: u8) }

fn find(a: &arr(int, n), x: int) -> (r: found)
  ensures r == At ==> 0 <= r.at && r.at < n && a[r.at] == x
  ensures r == Missing ==> r.code == 4
{
  var r = Missing(4);
  for i in 0..n rev
    invariant r == At ==> i < r.at && r.at < n && a[r.at] == x
    invariant r == Missing ==> r.code == 4
  {
    if a[i] == x {
      r = At(i);
    }
  }
  r
}

fn main() {
  let a = arr_new(3, 5);
  match find(a, 5) {
    At(i) => println(a[i]),  // in bounds by the 'ensures'
    Missing(c) => println(c),
  }
  free(a);
}
```

The path goes on through what the payload holds:

| Payload | Path |
|---|---|
| `At(at: int)`, `bool`, `u8`, `float`, ... | `r.at` |
| `Set(c: Color)`, an enum | `r.c == Red`, and its payloads: `r.c.x` |
| a record `type box(n)`, also written without its indices | `r.b.n`, `len(r.b.items)`, `o.value.n` of an `option[box]` |
| an [extern struct](ffi.md) | its int, bool and float fields: `o.value.tri` |

A part that the value does not record is an error that says what to
write:

- "'j.r.ok' has no static value: the type 'job' does not record what
  its field 'r' holds": an indexed enum in a record's field written
  without its indices (`r: reply` for `enum reply(ok: bool)`) does not
  carry them. Give the holder an index
  for it (`type job(ok: bool) { r: reply(ok) }`). Plain fields
  (`o.value.id`), the indices of a record in a field (`s.b.n` for `type
  shelf { b: box }`) and the variant and payloads of a tag-indexed enum
  in a field (`j.st.code`) are known.
- "'l.tail.head' is inside another list held by 'l'": only the outer
  value's payloads are known.

The range of a `nat` or `u8` payload is proved when the value is built
and known in the `match` arm that binds it. A contract that needs it
states it (`r == Missing ==> r.code <= 255`).

### Payload arrays in contracts

In a static expression (`requires`, `ensures`, `assert`, invariants,
`ghost let`) `c.xs` names the array `xs` in a payload of the enum value
`c`: `len(c.xs)`, `c.xs[i]`, and `c.xs` as contents (`sorted(c.xs, n)`).
`c.Full.xs` names the variant too; a field name that several variants
declare must be written that way (`p.Left.xs`). Paths go on through a
record payload (`h.b.items`), an enum payload, a record field holding an
enum (`s.top.xs`) and generic enums (`o.value` of an
`option[arr(int)]`). So the arrays cross function boundaries:

```tygin
spec fn all_eq(a: arr(int), n: int, v: int) -> bool =
  forall i :: 0 <= i && i < n ==> a[i] == v

enum cell { Empty, Full(xs: arr(int)) }

fn filled(k: nat, v: int) -> (r: cell)
  requires k < 1000
  ensures r == Full && len(r.xs) == k + 1 && all_eq(r.xs, k + 1, v)
{
  Full(arr_new(k + 1, v))
}

fn first(c: &cell) -> int
  requires c == Full && len(c.xs) > 0
  ensures result == c.xs[0]
{
  match c {
    Full(xs) => xs[0],  // no 'Empty' arm, no length check
  }
}

fn main() {
  let c = filled(3, 7);
  assert c.xs[3] == 7;
  println(first(c));
  match c {
    Empty => {}
    Full(xs) => {
      free(xs);
    }
  }
}
```

- `c.xs` means the array of the `Full` payload *when `c` is `Full`*. For
  any other variant it is an unconstrained value, so state the variant
  with it (`c == Full && ...`, or a `where` of an indexed enum): an
  `ensures r.xs[0] == 1` on a function returning `Empty` cannot be
  proved, and a `requires` about `c.xs` is never met by an `Empty`.
- What is reachable is what the value's type tracks: the contents of
  int, bool, float and simple-enum arrays, a length left out of the type
  (`arr(int)`), and a length written over the enum's own indices
  (`Full(xs: arr(int, n))` in `enum cell(n)`). Other arrays have a
  length only (`len(w.ws)` of an `arr(str)`: "the contents of 'w.ws' are
  not tracked"), and an array in an indexed enum held in a *field*
  written without indices (`type shelf { c: cell }`) has none: write the
  index (`type shelf(n) { c: cell(n) }`).
- The paths exist only in proofs: at run time reach the payload with a
  `match` ("'c.xs' names an array in a payload of 'c'").
- See `examples/payload_specs.tgn`.

## Indexed enums

```tygin
enum reply(ok: bool) {
  Fail(code: int) where !ok,
  Done(value: int) where ok,
}

fn safe_div(a: int, b: int) -> reply(b != 0) =
  if b == 0 { Fail(1) } else { Done(a / b) }
```

- Each variant's `where` clause is proved when the variant is built and
  known inside its `match` arm.
- Indices are inferred from payload fields (`Many(count: int(n))` fixes
  `n`) or from `where` conjuncts like `n == e`, `ok` or `!ok`. An index
  still unknown is taken from the expected type, when the value is the
  function's result (or a branch, arm or block result leading to it) or
  a `let x: T(...) = ...` with indices written out:

  ```tygin
enum step(i, n) {
  Stop(code: int),
  Next(at: int(m)) where i < m && m <= n,
}

fn advance(i: int, n: int) -> step(i, n) requires i < n =
  if i + 1 < n { Next(i + 1) } else { Stop(0) }  // i, n from '-> step(i, n)'
```

  Otherwise give them: `None[some = false]`, `Stop[i = 0, n = 5](1)`.
- A name in a payload type that is not an index of the enum is the
  variant's own index: in `Pair(a: int(x), b: int(y)) where n == x + y`,
  `x` and `y` come from the fields when the value is built, and are fresh
  in each `match` arm.
- `n: nat` declares an index that is never negative.
- `r: reply`, without arguments, means a reply with any index.

## `match`

```tygin
match e {
  Circle(r) => ...,        // bind payload fields by position
  Rect(w, _) => ...,       // '_' ignores a field
  _ => ...,                // catch-all: must be last
}
```

`match` is **exhaustive by proof**: every variant without an arm must be
shown impossible from the facts at that point. Preconditions and indices
can make arms unnecessary:

```tygin
fn div_nz(a: int, b: int) -> int requires b != 0 =
  match safe_div(a, b) { Done(v) => v }  // Fail is impossible: b != 0

fn next(s: State) -> State requires s != Shipped =
  match s { Created => Paid, Paid => Shipped }
```

Like the branches of `if`, every arm must use up the same linear values,
and the result's index records which arm produced it.

Errors you may see:

- "this 'match' does not cover 'Shipped'", with a counterexample
  showing how the missing case can happen.
- "variant 'X' is matched twice", or "this arm can never run" for an arm
  after `_`.
- "variant 'Done' cannot be built with these indices" when a `where`
  clause fails.

For values that may be missing or failed, the generic `option[T]` and
`result[T, E]` are built in, and `e?` stands for the `match` that passes
the `None`/`Err` on to the caller: see [Error handling](errors.md).

## Testing the variant

`x == V` and `x != V` ask whether `x` is the variant `V`, whatever its fields
hold. With fields, `x == Circle(3)`, it is a comparison of whole values
([below](#equality-and-printing)).

```tygin
// No Err arm: it cannot happen there.
fn value_or(r: &result[int, text], other: int) -> int {
  if r == Ok {
    match r { Ok(v) => v }
  } else {
    other
  }
}
```

- The test reads the tag only. `x` may be owned or borrowed, a variable, a
  field (`r.state == Failed`) or an array element (`a[i] != None`), and is
  still there afterwards.
- Both branches know the answer, also under `&&`, `||` and `!`, in a `while`
  condition and after a `break` or `continue`: a `match` may leave out the arms
  that cannot run, and contracts may use the fields (`r.value`). A write to `x`
  ends that. An array element is read anew each time, so name it to keep the
  fact: `let e = &a[i]; if e == Some { .. }` (`let e = a[i];` if it is copied).
- In code `r.value` stays an error: `match` gets at the fields.
- To deal with one variant of an owned enum and pass the others on, test it
  first: `if j == Failed { match j { Failed(why) => { free(why); Waiting } } }
  else { j }`.
- A call can be tested as it is: `parse_int(t) != IsInt`, `store_add(s, x) ==
  Ok`. A linear value is freed after the test
  ([Values without a name](arrays.md#values-without-a-name)), so bind it with
  `let` if its fields matter, such as the text of an `Err`.
- The variant of an indexed enum is not part of its type. The branches know the
  `where` clause of `V`, or that one of the others holds, so a `match` can leave
  out an arm if these clauses exclude each other, as in `reply` above.

See `examples/variant_tests.tgn`.

## Equality and printing

`a == b` and `a != b` work on any enum whose payloads all have `==`: the
tags are compared first, then the payload fields of that variant, deep
into nested enums, records and arrays (same length, same elements). Ints,
bools, floats (IEEE, so a NaN is never equal to anything), texts (same
bytes), arrays of these, and enums and records built from them can be
compared, and payloads of type `unit` (all equal); `str` (use a text),
files, connections and function values cannot. A [recursive](recursive-types.md) enum is compared in a
loop along its last field of the same type, so a long list takes no stack.

Both sides are only *looked at*: a list, record or other linear value
named by a variable, a field or an array element is borrowed in place,
not moved, and can be used afterwards. One that is made there (`a ==
make()`) is freed after the comparison
([Values without a name](arrays.md#values-without-a-name)). Statically the result
is known through the tracked parts: for an enum without indices, the
tags are equal and, under each variant, its payloads are (so after `if s
== Circle(3)` a `match` knows `r == 3`), with the same rules as records
([Records](records.md#structural-equality-and-order)). The inner node of
a recursive enum and the variant of an indexed enum (`reply(ok)`) are
not tracked: in code the result is then partly unknown, and in a
contract such a comparison is an error. The order of records is known
the same way, field by field.

`<`, `<=`, `>` and `>=` order simple enums by declaration, texts by
their bytes (a proper prefix first: `"ab" < "abc" < "b"`) and records
whose fields all have an order (int, nat, float, simple enums, texts and
such records; not bool, str, arrays or enums with payloads) field by
field in declaration order, the first difference deciding. Both sides
are borrowed, as for `==`; that is the `Ord` that makes texts and
records keys of a `map` ([Collections](collections.md)). Enums with
payloads have no order.

`print` and `println` show such a value like source text, again borrowing
it: `Circle(2)`, `Rect(4, 5)`, `Dot`, `Cons(1, Cons(2, Nil))`. A record
shows as `order { id: 3, price: 10 }` (`name {}` when it has no fields).
Inside, ints and bools are written plainly, floats with the shortest
round-trip digits, `str` and `text` values as double-quoted strings
(`"` `\` newline and tab escaped, other bytes as `\xNN`), and arrays as
`[1, 2, 3]`. The same text goes into an f-text hole and into the failure
message of `expect_eq`. Types with a file, connection or function value
field cannot be shown.

```tygin
enum shape { Dot, Circle(r: int), Rect(w: int, h: int) }

fn main() {
  let c = Circle(2);
  println(c);                // Circle(2)
  println(c == Circle(2));   // true
  println(c != Rect(2, 2));  // true
  println(f"shape: {c}");
}
```

See `examples/structural.tgn` for lists, nested records, arrays and texts.

## In C

An enum compiles to a struct holding an `int32_t` tag and a union of
payload structs. A linear (for example recursive) enum is a pointer to
such a struct on the heap. `match` becomes a `switch` whose default case is
`__builtin_unreachable()`, which is safe because the checker proved it can't
be reached. `==` and `print` on a payload enum are generated functions
(`tl_eq_<T>`, `tl_show_<T>`), emitted only for the types a program
compares or prints.
