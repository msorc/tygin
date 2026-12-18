# 18. Calling C

**Goal:** call C functions from Tygin with contracts that make their
preconditions proof obligations, hold C resources in linear handles, and
wrap a C API so the rest of the program cannot misuse it.

Tygin compiles to C, so calling C costs nothing extra: no marshalling
layer, no runtime. What needs care is *trust*. The checker cannot see
inside C, so every C function you bind comes with a contract that is
half proved and half believed.

## `extern fn`

An `extern fn` is a declaration without a body. The optional `=
"symbol"` names the C function (without it, the C name is the Tygin
name). Its contract works like this:

- **`requires` is proved at every call**, like any function's. This is
  where you write down C's preconditions, the ones that are undefined
  behaviour when broken.
- **`ensures` is assumed**, like an axiom's ([chapter 17](17-gradual-verification.md)
  calls this trust). Write only what the C code really guarantees.

The C standard library has plenty of functions with sharp edges. The
`<ctype.h>` functions are undefined for arguments outside `-1..255`;
`labs` overflows on the most negative int64:

```tygin
// <ctype.h>: the argument must be EOF (-1) or an unsigned char value;
// anything else is undefined behaviour in C. The 'requires' makes that
// a proof obligation at every call.
extern fn c_toupper(c: i32) -> (r: i32)
  requires -1 <= c && c <= 255
  ensures c >= 0 ==> 0 <= r && r <= 255
  = "toupper"
extern fn c_isdigit(c: i32) -> i32 requires -1 <= c && c <= 255 = "isdigit"

// <stdlib.h>: labs(INT64_MIN) overflows, so it is excluded.
extern fn labs(x: int) -> (r: int)
  requires x > -9_223_372_036_854_775_807 - 1
  ensures r >= 0 && (r == x || r == -x)

fn shout(t: &text(n)) -> text(n) {
  var r = text_of("");
  for i in 0..n invariant len(r) == i {
    r = append_byte(r, c_toupper(byte_at(t, i)));  // a byte is in 0..255
  }
  r
}

fn digits(t: &text(n)) -> int {
  var k = 0;
  for i in 0..n invariant 0 <= k && k <= i {
    if c_isdigit(byte_at(t, i)) != 0 {
      k = k + 1;
    }
  }
  k
}

fn main() {
  let t = text_of("route 66, exit 9");
  let loud = shout(t);
  println(loud);
  println(digits(t));
  let d = labs(-42);
  let table = arr_new(d + 1, 0);  // d >= 0 from labs's ensures
  println(len(table));
  free(table);
  free(loud);
  free(t);
}
```

```text
ROUTE 66, EXIT 9
3
43
```

Contracts flow both ways. `byte_at` gives a value known to be in
`0..255`, which proves `c_toupper`'s `requires`; `c_toupper`'s `ensures`
gives a result in `0..255`, which proves `append_byte`'s. `labs`'s
`ensures` makes `arr_new(d + 1, 0)` a valid length.

An extern fn is a runtime function, so erased code (asserts, contracts,
lemmas) cannot call it. To reason about what C computes, declare an
uninterpreted `spec fn` and mention it in the `ensures` (`ensures h ==
hash_of(x)`). Extern fns are trusted to terminate and cannot be
generic.

## Types across the boundary

cgen writes the C prototype for you (declared under a private name with
an asm label, so it never clashes with a system header), so getting the
*types* right is your job. The mapping:

| Tygin | C |
|---|---|
| `int`, `nat` | `int64_t` (C `long` on 64-bit Linux and macOS) |
| `i32`, `u8`, `u32`, ... | `int32_t` (C `int`), `uint8_t`, `uint32_t`, ... |
| `bool` | `bool` |
| `float` | `double` |
| `str` | `const char *` (a returned one must live for the whole run) |
| `&text(n)` | `const char *data, int64_t len` (two parameters) |
| `&arr(int, n)` | `const int64_t *data, int64_t len` |
| `arr(int, n)`, `text(n)` by value | the buffer and its length; C now owns it and must `free` it |
| an `extern type` | `void *` |

Results are scalars, `str`, unit or an extern type: C cannot build a
Tygin array or record. C must not write what it borrows (the checker
assumes a borrowed array is unchanged by the call).

Libraries are added with `link` lines at the top of the file, next to
the imports. libm is a good first one, for the functions Tygin does not
have built in (built-in names such as `sqrt` are reserved, so bind
under another name):

```tygin
link "m"

extern fn c_cbrt(x: float) -> float = "cbrt"
extern fn c_hypot(x: float, y: float) -> float = "hypot"

fn main() {
  println(c_cbrt(27.0));
  println(c_hypot(3.0, 4.0));
}
```

```text
3.0000000000000004
5.0
```

`link "name"` passes `-lname`; a path ending in `.c`, `.o`, `.a` or
`.so` (relative to the `.tgn` file) is compiled or linked into the
program. `--ldflags "-L/opt/lib"` adds linker arguments.

## `extern type`: C resources as linear handles

An `extern type` is an opaque C pointer that Tygin treats like a `file`:
**linear**. Each handle must be used up exactly once, by `free(h)`
(which calls the declared drop function), by passing it by value to an
extern fn that takes it over, or by returning it. A `&` parameter
borrows it. Records can hold handles, and freeing the record drops
them.

That is enough to wrap a C API safely. The pattern: bind the raw C
functions, then put the handle in a **record whose indices state what
the C side cannot**, and let only its `impl` touch the raw calls. Here a
C temporary file (`FILE *`) becomes a byte store that knows its size, so
reading past the end is a compile error:

```tygin
// A C FILE * as a linear handle: Tygin makes sure it is closed exactly
// once, and fclose runs when it is freed.
extern type cfile drop "fclose"

extern fn c_tmpfile() -> cfile = "tmpfile"
extern fn c_fputc(c: i32, f: &cfile) -> i32
  requires 0 <= c && c <= 255
  = "fputc"
extern fn c_fseek(f: &cfile, off: int, whence: i32) -> i32 = "fseek"
extern fn c_fgetc(f: &cfile) -> (c: i32) ensures -1 <= c && c <= 255 = "fgetc"

// The safe wrapper: a record that knows how many bytes it holds. Only
// this impl touches the C calls, and its contracts keep them in range.
type scratch(n) requires n >= 0 {
  f: cfile,
  size: int(n),
}

impl scratch {
  fn scratch_new() -> scratch(0) = scratch { f: c_tmpfile(), size: 0 }

  // 'checked': size + k may overflow, so it is tested at run time.
  checked fn scratch_put(s: scratch(n), t: &text(k)) -> scratch(n + k) {
    let scratch { f, size } = s;
    c_fseek(f, 0, 2);  // SEEK_END
    for i in 0..k {
      c_fputc(byte_at(t, i), f);
    }
    scratch { f: f, size: size + k }
  }

  // Byte i, for i proved to be inside what was written.
  fn scratch_at(s: &scratch(n), i: int) -> int requires 0 <= i && i < n {
    c_fseek(s.f, i, 0);  // SEEK_SET
    c_fgetc(s.f)
  }
}

fn main() {
  let a = text_of("hello, ");
  let b = text_of("world");
  let s = scratch_put(scratch_put(scratch_new(), a), b);
  print(f"{s.size} bytes:");
  for i in 0..s.size {
    print(f" {scratch_at(s, i)}");
  }
  println();
  free(s);  // closes the FILE
  free(a);
  free(b);
}
```

```text
12 bytes: 104 101 108 108 111 44 32 119 111 114 108 100
```

What the wrapper buys:

- **No leaks and no double close**: `scratch` is linear, so a program
  that forgets `free(s)` (or frees it twice) does not compile, and
  `fclose` runs exactly once.
- **Proved preconditions**: `scratch_at` `requires i < n`, where `n` is
  the number of bytes written, carried in the type through every
  `scratch_put`.
- **A small trusted surface**: the raw `c_` functions appear only in
  the `impl`. Only functions inside `impl scratch` may construct or take
  apart a `scratch`, so nobody else can get at the `FILE *` by value.

The drop function is declared to C as `void drop(void *)`; binding
`fclose`, which returns an `int` that is ignored, is fine in practice
on the usual platforms. C functions that fail by returning `NULL` need
care: a Tygin handle is always "live", so have the drop function accept
`NULL` and add a check function (`extern fn session_ok(s: &session) ->
bool`) if the library can fail. `tmpfile` failing is rare enough that
this example does not bother.

## Glue files

When a C API does not fit the mapping (structs by value, callbacks,
variadic functions, out-parameters), write a few lines of C that do,
and `link` the file. A glue function for a counter kept behind an opaque
pointer:

```c
#include <stdint.h>
#include <stdlib.h>

struct counter { int64_t value; };

void *tg_counter_new(int64_t start) {
  struct counter *c = malloc(sizeof *c);
  c->value = start;
  return c;
}
void tg_counter_add(void *c, int64_t k) { ((struct counter *)c)->value += k; }
int64_t tg_counter_get(void *c) { return ((struct counter *)c)->value; }
void tg_counter_free(void *c) { free(c); }
```

and the Tygin side, in a file next to `counter_glue.c`:

```
link "counter_glue.c"

extern type counter drop "tg_counter_free"

extern fn counter_new(start: int) -> counter = "tg_counter_new"
extern fn counter_add(c: &counter, k: int) = "tg_counter_add"
extern fn counter_get(c: &counter) -> int = "tg_counter_get"

fn main() {
  let c = counter_new(10);
  counter_add(c, 5);
  println(counter_get(c));  // 15
  free(c);
}
```

`tygin run` compiles the glue with the generated C (`tygin emit-c` prints
only the generated part). The repository's
[examples/ffi.tgn](../../examples/ffi.tgn) and
[examples/ffi_glue.c](../../examples/ffi_glue.c) are a larger, tested
version with arrays, texts, floats and a CRC-32 over an `arr(u8, n)`.

## When it goes wrong

Calling a ctype function on an unchecked input, and forgetting a handle:

```
fn main() {
  let x = read_int();
  if 0 <= x && x < 1000 {
    println(c_toupper(x));
  }
  let f = c_tmpfile();
}
```

```text
error: precondition of 'c_toupper' may not hold
  --> upper.tgn:12:13
   |
12 |     println(c_toupper(x));
   |             ^
  = 'c_toupper' (line 4) requires -1 <= c && c <= 255
  = cannot prove: -1 <= x && x <= 255
  = counterexample: x = 256

error: cfile 'f' is never released
  --> upper.tgn:14:7
   |
14 |   let f = c_tmpfile();
   |       ^
  = 'cfile' is an extern handle and linear: free(f) calls its drop function; or pass it to an extern fn that takes it, or return it
```

The first is C's undefined behaviour caught at compile time; tighten
the test to `x <= 255`. The second is a resource leak; add `free(f);`.

Some mistakes the checker **cannot** catch, because they are about the
C side. The most common is a wrong type in the binding: a C function
that returns `long` declared `-> i32` loses the high bits. (A `bool`
result is safe: it is read as a C `int` and is true when nonzero, so
`isdigit`, which returns 2048 for a digit, works as `-> bool`, though
`i32` with `!= 0` says the same.) Likewise a wrong `ensures`, a C function
that writes a borrowed array, or a drop function that does not free
breaks the guarantees of the whole program. Keep extern declarations
together, check them against the C headers, and test them
([chapter 19](19-testing-and-tooling.md)).

## Exercises

1. Bind C's `int abs(int)` with a `requires` that excludes its undefined
   case and an `ensures` that says what it returns.
2. Bind `strlen` on a `str` and use its result as an array length.
3. Add `scratch_last(s)` to the `scratch` wrapper: the last byte
   written. What must it require?
4. Why can `scratch` not offer a `scratch_put_byte(s: &scratch(n), b:
   int)` that borrows `s` and adds one byte?

<details><summary>Solution</summary>

```tygin
extern fn c_abs(x: i32) -> (r: i32)
  requires x > -2_147_483_648
  ensures r >= 0 && (r == x || r == -x)
  = "abs"
extern fn strlen(s: str) -> (r: int) ensures r >= 0

extern type cfile drop "fclose"

extern fn c_tmpfile() -> cfile = "tmpfile"
extern fn c_fputc(c: i32, f: &cfile) -> i32
  requires 0 <= c && c <= 255
  = "fputc"
extern fn c_fseek(f: &cfile, off: int, whence: i32) -> i32 = "fseek"
extern fn c_fgetc(f: &cfile) -> (c: i32) ensures -1 <= c && c <= 255 = "fgetc"

type scratch(n) requires n >= 0 {
  f: cfile,
  size: int(n),
}

impl scratch {
  fn scratch_new() -> scratch(0) = scratch { f: c_tmpfile(), size: 0 }

  // 'checked': size + k may overflow, so it is tested at run time.
  checked fn scratch_put(s: scratch(n), t: &text(k)) -> scratch(n + k) {
    let scratch { f, size } = s;
    c_fseek(f, 0, 2);
    for i in 0..k {
      c_fputc(byte_at(t, i), f);
    }
    scratch { f: f, size: size + k }
  }

  fn scratch_at(s: &scratch(n), i: int) -> int requires 0 <= i && i < n {
    c_fseek(s.f, i, 0);
    c_fgetc(s.f)
  }

  fn scratch_last(s: &scratch(n)) -> int requires n > 0 =
    scratch_at(s, s.size - 1)
}

fn main() {
  println(c_abs(-12));
  let n = strlen("tygin");
  let counts = arr_new(n, 0);  // n >= 0 from the ensures
  println(len(counts));
  free(counts);
  let t = text_of("abc");
  let s = scratch_put(scratch_new(), t);
  println(scratch_last(s));
  free(s);
  free(t);
}
```

```text
12
5
99
```

Exercise 4: the size is an index of the type. A function that borrows
`s: &scratch(n)` cannot change `n` for its caller, so the new size could
not be known. Taking the record by value and returning `scratch(n + 1)`,
as `scratch_put` does, keeps the size in the type.

</details>

## What's next

[Chapter 19](19-testing-and-tooling.md) covers tests, the formatter,
the language server and the debugger. Reference: [Calling
C](../language/ffi.md).
