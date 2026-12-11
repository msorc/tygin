# UTF-8

A `text(n)` is `n` bytes ([Texts and files](text-and-files.md)).
`std/utf8` (Tygin code, `import "std/utf8"`) reads those bytes as UTF-8
and writes code points back as bytes, with the rules of the Unicode
standard (Table 3-7, "Well-Formed UTF-8 Byte Sequences") stated as
specs and proved: a decoded code point is in `0..0x10FFFF`, never a
surrogate (`0xD800..0xDFFF`) and never an overlong form, and encoding
then decoding gives the code point back.

String literals already hold UTF-8: a source file is read as bytes, so
`text_of("é")` is a `text(2)` whose two bytes (`0xC3 0xA9`) the checker
knows, and `print` writes texts and strs byte for byte. Nothing else in
the language needs to know about UTF-8, so the module is ordinary Tygin
code over `byte_at`, `append_byte`, masks and shifts; there are no new
built-ins.

```tygin
import "std/utf8"

// The code points of a line, one per line; a byte that starts no
// sequence prints as "?" (as U+FFFD would show).
fn show(t: &text(n)) {
  var i = 0;
  while i < n invariant 0 <= i && i <= n decreases n - i {
    match utf8_decode(t, i) {
      Char(c) => println(f"{i}: {c}"),
      Invalid => println(f"{i}: ?"),
    }
    i = utf8_next(t, i);
  }
}

fn main() {
  let t = text_of("añ€");
  println(f"{len(t)} bytes, {utf8_count(t)} code points, UTF-8 {utf8_check(t)}");
  show(t);
  let u = utf8_append(t, 0x1F600);  // uses t up; the encoding is proved
  println(u);
  free(u);
}
```

prints

```
6 bytes, 3 code points, UTF-8 true
0: 97
1: 241
3: 8364
añ€😀
```

## Functions

| Function | Result | Notes |
|---|---|---|
| `utf8_decode(&t, i)` | `utf8_decoded(w, c)`: `Char(cp)` or `Invalid` | any `i`; `Char` carries `cp == utf8_cp(t, n, i)`, a scalar value of `utf8_size(cp) == w` bytes, `w == utf8_width(t, n, i)` |
| `utf8_char(&t, i)` | `int` | `requires utf8_width(t, n, i) > 0`; the code point, a scalar value |
| `utf8_width_at(&t, i)` | `int(utf8_width(t, n, i))` | `0` where no sequence starts (a bad lead byte, a bad or missing continuation, an overlong form, a surrogate, past `U+10FFFF`, outside the text), else `1..4` |
| `utf8_next(&t, i)` | `int` | `requires 0 <= i < n`; the next boundary: `i + width`, or `i + 1` past an invalid byte; `i < result <= n` |
| `utf8_check(&t)` | `bool(utf8_valid(t, n))` | the whole text is UTF-8 |
| `utf8_count(&t)` | `int` | `== utf8_length(t, n)`: code points, an invalid byte counting one; `0 <= result <= n` |
| `utf8_append(t, c)` | `text(n + utf8_size(c))` | uses `t` up; `requires utf8_scalar(c)`; keeps the bytes of `t`, decoding at byte `n` gives `c`, and a valid `t` stays valid with `utf8_length` one more |
| `utf8_encode(c)` | `text(utf8_size(c))` | `requires utf8_scalar(c)`; a valid text holding `c` |
| `utf8_is_scalar(c)` | `bool(utf8_scalar(c))` | check a code point from input before `utf8_append` |
| `utf8_byte_at(&t, j)`, `utf8_is_cont(b)` | | byte `j` or `-1` outside the text; `b` is `10xxxxxx` |

## Specs

Every fact is per position and quantifier-free, so proofs about texts
are fast and failed ones give counterexamples:

| Spec | Meaning |
|---|---|
| `utf8_scalar(c)` | `0 <= c <= 0x10FFFF` and not a surrogate |
| `utf8_size(c)` | bytes of `c`'s encoding: 1 below `0x80`, 2 below `0x800`, 3 below `0x10000`, else 4 |
| `utf8_width(t, n, i)` | `0..4`: the length of the well-formed sequence at byte `i` of `t[0..n)`, `0` if none |
| `utf8_cp(t, n, i)` | the code point that sequence encodes |
| `utf8_step(t, n, i)` | `utf8_width`, or 1 where it is 0 |
| `utf8_valid_from(t, n, i)`, `utf8_valid(t, n)` | `t[i..n)` (all of `t`) is a sequence of well-formed sequences |
| `utf8_count_from(t, n, i)`, `utf8_length(t, n)` | the number of steps from `i` (from 0) to `n` |

`utf8_width` and `utf8_cp` are uninterpreted names for the formulas
`utf8_width_bytes` and `utf8_cp_bytes` over the bytes, so a failed proof
says `cannot prove: utf8_width(t, n, 0) > 0` rather than printing the
whole table. To let the solver look at the bytes (for a literal, say),
call the defining axiom first:

```
let t = text_of("é");
utf8_width_def(t, 2, 0);
utf8_cp_def(t, 2, 0);
assert utf8_width(t, 2, 0) == 2 && utf8_cp(t, 2, 0) == 0xE9;
```

`utf8_valid_from` and `utf8_count_from` are defined by recursion on
`n - i` with the axioms `utf8_valid_step(t, n, i)` and
`utf8_count_step(t, n, i)` (call them to unfold one step, as with
`mset_step` in [Specifications](specs.md#multisets-and-permutations)).
These four axioms are the module's trusted facts; each is a definition
with exactly one solution. The lemma `utf8_width_facts(t, n, i)` gives
what a sequence that starts at `i` means (it fits in the text, its code
point is a scalar value of that many bytes), and
`utf8_keep_valid(t, n, r, m, i)` shows that bytes added after a valid
text keep it valid, adding up the code points; `utf8_append` uses it, so
a loop that appends can carry `utf8_valid(r, len(r))` in its invariant:

```
fn encode_all(cps: &arr(int, k)) -> (r: text(m))
  requires forall j :: 0 <= j && j < k ==> utf8_scalar(cps[j])
  ensures utf8_valid(r, m) && utf8_length(r, m) == k
{
  var r = text_of("");
  utf8_valid_step(r, 0, 0);
  utf8_count_step(r, 0, 0);
  for j in 0..k invariant utf8_valid(r, len(r)) && utf8_length(r, len(r)) == j {
    r = utf8_append(r, cps[j]);
  }
  r
}
```

See [`examples/utf8.tgn`](../../examples/utf8.tgn) (with `test fn`s for
every width, the encoding's boundary cases and rejected bytes).

## Limits

- Texts stay bytes: `len`, `slice` and `byte_at` count bytes, and
  `print` writes the bytes as they are (valid or not). Slicing at a
  code point boundary is up to the program (`utf8_next` gives them).
- No decoding backwards (a previous boundary), no normalization, case
  mapping, grapheme clusters or character classes, and no `\u{...}`
  escape in string literals (write the character itself, or build the
  text with `utf8_append`).
- The validity of a `slice` or a `concat` of valid texts is not proved
  by the module (only appending code points is); check it with
  `utf8_check`.
