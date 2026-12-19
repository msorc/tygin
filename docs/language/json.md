# JSON

`std/json.tgn` parses, inspects, builds and prints JSON. It is
ordinary Tygin code, verified like the rest: every byte read is proved in
bounds, the parser and the printers are proved to terminate, and a
parsed value is linear, so it is freed exactly once.

```tygin
import "std/json"

fn main() {
  let src = text_of("{\"name\": \"Ana\", \"tags\": [\"a\", \"b\"], \"age\": 31}");
  match json_parse(src) {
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
  free(src);
}
```

## The value type

```
enum json(s: nat) {
  JNull, JBool(b: bool), JInt(n: int), JNum(x: float), JStr(t: text),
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

A number with no fraction or exponent that fits an `int` is a `JInt`; any
other is a `JNum`.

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
| `json_as_int(v)`, `json_as_float(v)`, `json_as_bool(v)` | `option` of the scalar (`json_as_float` also accepts a `JInt`) |
| `json_as_text(v)`, `json_get_string(v, "key")` | `option[text]`: `Some(t)` with an owned copy, or `None` |
| `json_get_int(v, "key")`, `json_get_float`, `json_get_bool` | `option` of the member's scalar |

## Building

`json_object()` is an empty object and `json_with(v, "key", x)` adds a member
at its end, using `v` and `x` up:
`json_object().json_with("id", JInt(7)).json_with("ok", JBool(true))`. Each
call walks the members, so build a large object from `JFCons` instead.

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
  let t = text_of("[1, 2, [3], 4]");
  match json_parse(t) {
    Ok(v) => {
      println(sum_items(v));  // 7
      json_free(v);
    }
    Err(_) => println("bad json"),
  }
  free(t);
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
