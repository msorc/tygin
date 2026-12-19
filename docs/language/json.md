# JSON

`std/json.tgn` parses, inspects, builds and prints JSON. It is
ordinary Tygin code, verified like the rest: every byte read is proved in
bounds, the parser and the printers are proved to terminate, and a
parsed value is linear, so it is freed exactly once.

```tygin
import "std/json"

fn main() {
  match json_parse("{\"name\": \"Ana\", \"tags\": [\"a\", \"b\"], \"age\": 31}") {
    Err(e) => {
      let msg = json_error_text(e);
      println(msg);
      free(msg);
    }
    Ok(doc) => {
      match json_get_int(doc, "age") {
        Some(age) => println(f"age {age}"),
        None => println("no age"),
      }
      let compact = json_to_text(doc);
      println(compact);
      free(compact);
      json_free(doc);
    }
  }
}
```

## The value type

```
enum json(s: nat) {
  JNull, JBool(b: bool), JInt(n: int), JBig(t: text), JNum(x: float), JStr(t: text),
  JArr(items: jlist(m)), JObj(fields: jfields(m)),
}
enum jlist(n: nat)   { JNil, JCons(head: json(a), tail: jlist(b)) }
enum jfields(n: nat) { JFNil, JFCons(key: text, val: json(a), rest: jfields(b)) }
```

These are recursive, linear enums ([Recursive enums](recursive-types.md)),
so they own their texts and children. The index is a size: a `json(s)`
has `s` nodes below the root. That is what lets `json_clone`, the printers
and the accessors say `decreases s`. Written without an index (`v: &json`)
a value is "some json". Objects are association lists in source order and
may repeat a key; lookups find the first.

The variants carry a `J` prefix because a plain `import` shares one
namespace. You can build values by hand:
`JObj(JFCons(text_of("id"), JInt(7), JFNil))`.

A number with no fraction or exponent is a `JInt`, or a `JBig` with its digits
when it does not fit an `int` (a large `u64`); any other is a `JNum`.

## Functions

| Function | Result |
|---|---|
| `json_parse(t: &text(n))` | `result[json, json_error]`: exactly one value with optional whitespace around it. The text is only borrowed |
| `json_error_at(e)`, `json_error_text(e)` | byte offset of the error; an owned text such as `unexpected end of input at 5` |
| `json_to_text(v)` | compact owned text (`{"a":[1,2]}`) |
| `json_to_pretty(v)` | owned text with two spaces per level, `[]` and `{}` for empty ones |
| `json_free(v)` | the same as `free(v)` |
| `json_clone(v)` | a deep copy with the same size index |
| `json_len(v)` | elements of an array, members of an object, bytes of a string; 0 otherwise |
| `json_is_null(v)`, `json_has(v, "key")` | `bool` |
| `json_get(v, "key")`, `json_get_key(v, k)` | `option[json]`: a **copy** of the member (a `str` or a borrowed text key) |
| `json_at(v, i)` | `option[json]`: a copy of element `i` of an array |
| `json_as_int(v)`, `json_as_float(v)`, `json_as_bool(v)` | `option` of the scalar (`json_as_float` also accepts a `JInt` and a `JBig`, rounded) |
| `json_as_text(v)`, `json_get_string(v, "key")` | `option[text]`: `Some(t)` with an owned copy, or `None` |
| `json_get_int(v, "key")`, `json_get_float`, `json_get_bool` | `option` of the member's scalar |

## Building

`json_object()` is an empty object and `json_with(v, "key", x)` adds a member
at its end, using `v` and `x` up:
`json_object().json_with("id", JInt(7)).json_with("ok", JBool(true))`. Each
call walks the members, so build a large object from `JFCons` instead.

## Records and enums

`derive Json for T;`, in the file that declares `T`, gives a record or an
enum both directions:

```tygin
import "std/json"

enum State { Open, Paid }

type order(p)
  requires 1 <= qty && qty <= max_qty
{
  id: int,
  qty: int,
  max_qty: int,
  state: State,
  note: option[text],
  items: arr(int, p),
  weights: arr(int, p),
}

derive Json for State { Open as "open", Paid as "paid" }

derive Json for order { max_qty as "maxQty" }

fn main() {
  let src = """{"id": 1, "qty": 2, "maxQty": 5, "state": "paid", "items": [7], "weights": [3]}""";
  match json_decode[T = order](src) {
    Ok(o) => {
      assert o.qty <= o.max_qty;
      let out = json_encode(o);
      println(out);
      free(out);
      free(o);
    }
    Err(e) => {
      let msg = decode_error_text(e);
      println(msg);
      free(msg);
      free(e);
    }
  }
}
```

`json_decode[T = order](text)` gives `result[order, decode_error]` and
`json_encode(o)` an owned text. `derive` writes an `impl Json for order`, so
the methods of the trait `Json` work on parts of a document too: `o.to_json()`
is a `json`, and `from_json[Self = order](v)` reads a borrowed one.

The braces may hold `field as "name"` (or `Variant as "name"`) and `strict`.
For a generic type, the `derive` says what its type parameters have:
`derive[T: Json] Json for page[T];`.

| Type | JSON | Decoding rejects |
|---|---|---|
| `int`, `nat`, `u8`..`i32`, `u64` | integer | a fraction or an exponent, also `1.0`; a value outside the type |
| `float`, `f32` | number | `null`; a number outside the range of an `f32` |
| `bool`, `text` | `true`/`false`, string | other kinds |
| record, extern struct | object | a missing field, a field given twice; with `strict`, a member that is no field |
| `option[T]` | `null` or the value | in a record, a missing field is `None` too |
| `arr(T)`, `vec[T]`, tuple | array | for a tuple, another number of elements |
| `map[text, V]` | object | a name given twice |
| variant without fields | `"Open"` | other names |
| variant with fields | `{"Paid": {"at": 5}}` | an object without exactly one member |

A field with a type of yours needs a `derive` or an impl for that type.
Private fields are encoded too.

**Rules.** The decoder tests each `requires` of the type, and the `where` of
the variant, and gives an error when one does not hold; so every `order` that
`json_decode` gives keeps its rules, and the checker knows them. Sums and
products in a test are computed in 128 bits. A `forall k :: lo <= k && k < hi
==> ..` becomes a loop. Arrays that share a length must have the same length.

**Errors.** `decode_error_text(e)` says where and what, for the first error:

```text
.qty: missing
.items[3]: expected an integer
.state: expected one of "open", "paid"
(top level): must satisfy 1 <= qty && qty <= max_qty
(top level): items and weights must have the same length
```

`e.path` is the place and `e.why` a `decode_why` to match on. A text that is
no JSON gives an error as well. In a service, `http_decode[T = order](r)` and
`http_encode(200, o)` do both directions ([HTTP](http.md)).

**What cannot be derived** is an error at the field or the rule: a `str`
(it lives for the whole run), `i128`, functions, `dyn`, files, sockets,
channels and C handles; an index that no field gives; `option[option[T]]`,
where `null` would mean two values; a rule with two bound variables,
`exists`, or a spec fn without a body. Write the impl by hand then.
`tygin emit-derive FILE` prints what the derives of a file stand for, as a
start. An impl that decodes parts with `json_item` or `json_field` takes
`v: &json(s)` and says `decreases s, 0`, as the derived ones do: these
functions may lead back to any type.

```tygin
import "std/json"
import "std/vec"

// A point is written as [x, y].
type point {
  x: int,
  y: int,
}

impl point {
  fn point_new(x: int, y: int) -> point = point { x: x, y: y }
}

impl Json for point {
  fn to_json(p: &point) -> json =
    JArr(JCons(JInt(p.x), JCons(JInt(p.y), JNil)))

  fn from_json(v: &json(s)) -> result[point, decode_error]
    decreases s, 0
  = match v {
      JArr(items) => {
        json_count(items, 2, "a point [x, y]")?;
        Ok(point_new(json_item[T = int](items, 0)?, json_item[T = int](items, 1)?))
      }
      _ => json_wrong("a point [x, y]"),
    }
}

type path {
  points: vec[point],
}

derive Json for path;

fn main() {
  match json_decode[T = path]("""{"points": [[1, 2], [3]]}""") {
    Ok(p) => free(p),
    Err(e) => {
      let msg = decode_error_text(e);
      println(msg);  // .points[1]: expected a point [x, y]
      free(msg);
      free(e);
    }
  }
}
```

The decoder works on the parsed tree, whose depth `json_parse` bounds
(512 levels). A value nested deeper can be written but not read back. A NaN
and an infinity are written as `null`, which is not read back as a float.
JavaScript reads integers above 2^53 rounded: use a `text` where that matters.

See [`examples/json_derive.tgn`](../../examples/json_derive.tgn).

## Errors

`json_error` is an enum, each variant with the byte offset `at`:
`UnexpectedEnd`, `UnexpectedChar`, `BadNumber`, `BadEscape`,
`BadUnicode` (a lone surrogate or a bad `\uXXXX`), `ControlChar` (a raw
byte below 32 in a string), `TrailingData` and `TooDeep` (nesting past
512 levels, `json_max_depth()`). Match on the variant, or print
`json_error_text(e)`. The library is checked for overflow (the default mode): the pretty printer's nesting level is at most 2^32 (an `abort` beyond it, unreachable in practice), and `json_at` of a negative index is `None`. A number such as `01` is read as `0` followed by
trailing data.

Strings decode `\" \\ \/ \b \f \n \r \t` and `\uXXXX` (surrogate pairs
too) into UTF-8; bytes outside escapes are copied as they are (the
parser does not validate UTF-8). The printers write the escapes back,
control characters as `\u00XX`, and write a NaN or infinite `JNum` as
`null`.

## Looking inside in place

A lookup cannot return a reference into a linear value, so `json_get`
copies what it finds. To read without copying, write a function over a
borrowed value: `match` on a borrowed `json` binds the parts as borrowed
too.

```tygin
import "std/json"

// The sum of the ints of an array, reading the elements in place.
// 'checked': the sum may overflow, so it is tested at run time.
checked fn total(l: &jlist(n)) -> int decreases n =
  match l {
    JNil => 0,
    JCons(h, rest) => {
      let x = match h {
        JInt(k) => k,
        _ => 0,
      };
      x + total(rest)
    }
  }

fn sum_items(v: &json) -> int =
  match v {
    JArr(items) => total(items),
    _ => 0,
  }

fn main() {
  match json_parse("[1, 2, [3], 4]") {
    Ok(v) => {
      println(sum_items(v));  // 7
      json_free(v);
    }
    Err(_) => println("bad json"),
  }
}
```

## How the parser is proved

Each parse function takes the text and a position `i` and returns an
enum whose success variant carries the next position `m`, with
`i < m && m <= n` in its `where` clause. So the caller knows the parser
advanced, and the recursion between `parse_value`, `parse_array` and
`parse_object` has the lexicographic measure `decreases n - i, k`. Every
`byte_at` has a proved bound. Failing paths free what they built, and the
checker verifies that too.

Limits: arrays and objects are built by recursion, some stack
per element on the 1 GiB main stack (300 000 elements parse and print in
under a second). Index construction
(`JArr`, `JObj`) is by lists, so `json_at` is linear in the index.

See [`examples/json.tgn`](../../examples/json.tgn) (also `tygin test`).
