# Derived JSON encode and decode

Proposal for step 3.3 of [LLM_PLAN.md](LLM_PLAN.md). One line gives a record
or enum both directions of JSON. The compiler writes ordinary Tygin functions,
and the ordinary checker verifies them, so a mistake in the generator is a
compile error and not a hole.

## Decisions for you

1. **Spelling:** a top-level item, `derive Json for order { .. }`, next to the
   type. Default: **yes**.
2. **Unknown fields** are ignored, as Go's `encoding/json` does; `strict` in
   the item makes them an error. Default: **ignore**.
3. **Duplicate fields** are always an error. Default: **yes**.
4. **Missing fields** are an error, unless the field is an `option`: missing
   and `null` both give `None`, and `None` is written as `null`. There are no
   default values. Default: **yes**.
5. **Enums with payloads** are written `{"Paid": {"at": 5}}`; variants without
   payload are written `"Open"`. The other common form, `{"type": "Paid",
   "at": 5}`, waits for a need. Default: **yes**.
6. **Invariants that cannot be tested at run time** make the `derive` a
   compile error; that type gets a hand-written impl. Default: **yes**.
7. **Big integers:** `std/json` gets a variant for integers outside int64, so
   that `u64` survives a round trip. It breaks every full `match` on `json`.
   Default: **yes**.
8. **First version decodes from the parsed tree**, not directly from the text.
   Default: **yes**.

## The problem

Today a program reads JSON field by field. `examples/json.tgn:79` does this
for a name and an age:

```
match json_get_int(user, "age") {
  None => println("no age"),
  Some(age) => println(f"age: {age}"),
}
```

`None` means "missing" and also "wrong type". To build a record with linear fields, the program must also free the
fields it already has on each error path. I wrote the decoder below by hand
for a record with seven fields, three of them linear: it takes 74 lines.

## The proposal

```
import "std/json"

enum State { Open, Paid }

type order(p)
  requires 1 <= qty && qty <= max_qty
  requires forall k :: 0 <= k && k < p ==> items[k] >= 0
{
  id: int,
  qty: int,
  max_qty: int,
  state: State,
  name: text,
  note: option[text],
  items: arr(int, p),
  weights: arr(int, p),
}

derive Json for State { Open as "open", Paid as "paid" }
derive Json for order { max_qty as "maxQty" }
```

A program calls two library functions:

```
match json_decode[T = order](input) {
  Ok(o) => { let out = json_encode(o); println(out); free(out); free(o); }
  Err(e) => { let msg = decode_error_text(e); println(msg); free(msg); free(e); }
}
```

Errors name the place and the rule. Only the first one is reported:

```
.qty: missing
.items[3]: expected an integer
.state: expected one of "open", "paid"
(top level): must satisfy 1 <= qty && qty <= max_qty
(top level): items and weights must have the same length
```

The braces may hold `field as "name"` or `Variant as "name"`, which sets the
name in JSON, and `strict`. `derive Json for T;` has no options. Two fields
with the same JSON name are a compile error.

### What it generates

`std/json` declares the trait:

```
pub trait Json {
  fn to_json(x: &Self) -> json
  fn from_json(v: &json) -> result[Self, decode_error]
}
```

It has impls for the scalars, `text`, `option[T]`, `vec[T]` and `map[text, V]`
(an object). A `derive` adds one impl; derived types also use hand-written ones.

The decoder for `order` is this, shortened:

```
fn from_json(v: &json) -> result[order, decode_error] {
  var id: option[int] = None;        // one option per field
  var name: option[text] = None;
  var bad: option[decode_error] = None;
  // Walk the members once and fill the options; filled already: duplicate.
  // Take the options apart; None: missing. Then test the type's rules:
  if len(weights) != len(items) {
    free(name); free(items); free(weights);
    Err(..)
  } else if !(1 <= qty && qty <= max_qty) { ..
  } else if !order_rule_2(items) { ..
  } else { Ok(order { id: id, qty: qty, .. }) }
}
```

I wrote this form out by hand, with seven of the fields and a simpler error
type, and today's compiler verifies it with 48 proof obligations. Without the
test of the `forall` it is rejected with "this order breaks the type's
invariant", without the length test with "field 'weights' does not match the
order's index".

## Exact rules

### Values

| Tygin | JSON | Decoding rejects |
|---|---|---|
| `int`, `nat`, `u8`..`i32` | integer | fractions and exponents, also `1.0`; values outside the type |
| `u64` | integer | the same |
| `float`, `f32` | number | `null`; an `f32` that rounds to infinity |
| `bool`, `text` | `true`/`false`, string | other kinds |
| simple enum | string | other names |
| enum with payloads | `{"V": {..}}` or `"V"` | an object without exactly one member |
| record, tuple | object, array | a wrong number of tuple parts |
| `arr(T, n)`, `vec[T]` | array | |
| `option[T]` | `null` or the value | |

- `parse_number` in `std/json` turns an integer outside int64 into a float
  today: `18446744073709551615` becomes `1.8446744073709552e+19`. A new
  variant `JBig(t: text)` keeps its digits. `u64` fields read it.
- An integer above 2^53 is written exactly, but a JavaScript reader rounds it.
  Use a `text` field where that matters.
- The printer writes a NaN or an infinity as `null`, so such a value cannot be
  read back. `option[option[T]]` is a compile error: `null` would be ambiguous.

These types cannot be derived, and the error names the field: `str` (it must
live for the whole run), `i128`, functions, `dyn`, files, sockets, channels
and C handles (`extern type`). An extern struct can be derived like a record.

### Record invariants

The decoder tests each `requires` clause and builds the record only when all
hold; the checker then proves the invariant from the tests.

- Comparisons, `&&`, `||`, `!`, `==>`, `if`, field names, `len` and element
  reads are copied into an `if`.
- `+`, `-` and `*` on integers are computed in `i128`. With `int`, the test
  `lo + w <= hi` is rejected, because `lo + w` may overflow. With `i128` it
  verifies and proves the invariant; I checked both.
- `forall k :: lo <= k && k < hi ==> P` becomes a loop in a generated function
  with `ensures ok ==> forall ..`. The shared library
  design (SHARED_LIB_DESIGN.md) needs the same translation of a contract into
  a test, so both should use one piece of code.
- Everything else is a compile error that names the clause: two bound
  variables, `exists`, spec functions without a body, multisets. If the
  generated tests do not prove the invariant, the `derive` fails as well.

### Indices

A decoded value has an unknown index: the result type is `result[order, ..]`,
without one. Each index must follow from the fields, as it does for a record
literal today:

- The first array with length `p` fixes `p`. Other arrays with length `p` get
  a length test, and a field `n: int(p)` a comparison.
- `state: State(s)` fixes `s` from the value.
- `type ph(n) { x: int }` cannot be derived: nothing fixes `n`. The compiler
  already reports "cannot infer the index of this ph".
- An enum's `where` must follow from the chosen variant (`Fail(code: int)
  where !ok`) or be testable on its payload.

### Linear fields and failed decodes

`from_json` borrows the JSON value. After an error the caller still has it,
for example to try another type. Texts are copied out of it.

The decoder stops at the first error and frees every field it has decoded. The
checker rejects the generated code if a path leaks a field or frees it twice.

### Recursion and depth

```
enum tree { Leaf, Node(l: tree, v: int, r: tree) }
derive Json for tree;
```

- Decoding ends because the JSON value shrinks: `json(s)` carries its size, and
  the generated functions say `decreases s`.
- `json_parse` rejects nesting deeper than 512, which bounds the stack. A
  `json` value built by hand has no such limit.
- Encoding has no measure when the type has no size index, so that function is
  not proved to terminate. `tygin audit` will list it as `partial`. A value
  nested deeper than 512 can be written but not read back.

### Generics

```
type page[T: type] { pub items: vec[T], pub next: option[int] }
derive[T: Json] Json for page[T];
```

This gives `impl[T: Json] Json for page[T]`. The hand-written equivalent
verifies today, including `errdefer` for the part already decoded.

A trait cannot be implemented for `arr(T)` ("a trait is implemented for int,
bool, ..., not for arr(int)"). The generator therefore calls library functions
for arrays, `json_from_arr[T: Json]` and `json_to_arr[T: Json]`; I verified a
version of the first. As a consequence `json_decode[T = arr(int)]` does
not work; decode a `vec[int]` or a record.

### Visibility

The `derive` must be in the file that declares the type, because it reads
private fields and builds the record. Private fields are encoded too, since
dropping them would break the round trip. The impl is as public as the type.

## Why it is sound

There is no new trusted code. The generator's output goes through the same
checker as source text: bounds, invariants, ownership and overflow. What it
does not prove is meaning: a generator that swapped two `int` fields would
pass. Round-trip tests cover that.

## Other features

- **Checked fns:** a `checked` line in the file does not apply to generated code.
- **Closures, tasks, channels, C generation:** no changes. A decoded record is
  an ordinary owned value.
- **Borrowed slices:** comparing a key with a name needs a text today, so each
  comparison would allocate. With the string literals of
  [BORROWED_SLICES_DESIGN.md](BORROWED_SLICES_DESIGN.md) it does not. Do that
  step first.
- **Formatter:** prints the item, one option per line when it does not fit.
- **LSP:** hover on `derive` shows the generated signatures; rename of a field
  follows `field as`, and warns without `as`, because the JSON changes.

## Cost

- Compile time: 48 obligations for the example, cached like others.
- Run time: one tree and one copy; each key is compared with the names in order.
- Compiler: an estimated 500 lines, plus the parser, formatter and LSP.

## Rejected

- **Compile-time reflection or macros.** A much larger language for one use.
- **`derives Json` on the type.** It has no place for options and bounds.
- **Decoding in C support code.** The invariants would be trusted, not proved.
- **Taking `json` by value.** Every error path must then free the unread rest.
- **Decoding straight from the text.** Possible later, behind `json_decode`.

## Implementation steps

1. `std/json.tgn`: `JBig`; `decode_error` (`path: text`, `why`) and
   `decode_error_text`; the trait, its impls, `json_encode`, `json_decode`,
   the array functions. A failing level adds its own part to the front of the
   path, so a successful decode builds none. `json_decode` reports the syntax
   errors of `json_parse` as a `decode_error` too.
2. `internal/syntax`: `DeriveDecl` in `ast.go` and in `Program.Items`; parse
   it in `parser.go`; handle it in `rename.go`. `internal/format/format.go`
   prints it.
3. `internal/check/derive.go`: `expandDerives(prog)` makes the `impl` as AST.
   Call it in `checkProgram` (`check.go`) before `desugarTry`, so `?` and
   traits work unchanged. Positions point at the `derive` line or the field.
4. `internal/check/exectest.go`: turn a contract clause into a runtime test
   (`i128` arithmetic, loops for `forall`), shared with exported functions of
   libraries.
5. Errors for fields and clauses, as above. A failed obligation inside
   generated code gets a note that names the clause.
6. `tygin emit-derive FILE` prints the generated impl through the formatter.
   It is a start for a hand-written impl.
7. LSP, docs (`docs/language/json.md`, `docs/reference.md`), skill.

## Tests

- `examples/json_derive.tgn`: the types above with `test fn`s for the round
  trip, each kind of error and its path.
- `tests/fail/`: a `str` field, an index nothing fixes, two fields with one
  name, an untestable invariant, `derive` in another file,
  `option[option[T]]`.
- Every integer type at its limits and one past them; `1.0` for an `int`.
- A failed decode at each field in turn, under ASan; random round trips.
- Nesting 512 and 513; a `tree` decoded in a task, whose stack is smaller.
