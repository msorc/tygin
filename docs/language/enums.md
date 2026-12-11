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

Enum values are copied freely; they are not linear (unless the enum is
[recursive](recursive-types.md)).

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
    if i + 1 < n { Next(i + 1) } else { Stop(0) }   // i, n from '-> step(i, n)'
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

## In C

An enum compiles to a struct holding an `int32_t` tag and a union of
payload structs. A linear (for example recursive) enum is a pointer to
such a struct on the heap. `match` becomes a `switch` whose default case is
`__builtin_unreachable()`, which is safe because the checker proved it can't
be reached.
