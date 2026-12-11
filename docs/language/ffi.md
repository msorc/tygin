# Calling C

Tygin compiles to C, so calling C is cheap: an `extern fn` declares a C
function with a Tygin signature and a contract, an `extern type`
declares an opaque C handle that is linear like a `file`, and a `link`
line adds a C library or a C source file to the build. A complete
example is [examples/ffi.tgn](../../examples/ffi.tgn) with its glue
file [examples/ffi_glue.c](../../examples/ffi_glue.c).

## `extern fn`

```tygin
extern fn labs(x: int) -> (r: int)
  requires x > -9_223_372_036_854_775_807
  ensures r >= 0 && (r == x || r == -x)

extern fn isqrt(x: int) -> (r: int)
  requires x >= 0
  ensures 0 <= r && r <= x
  = "tg_isqrt"

fn main() {
  let d = labs(-50);
  let r = isqrt(d);  // isqrt requires d >= 0: labs's ensures says so
  let squares = arr_new(51, 0);
  println(squares[r]);  // in bounds: r <= d == 50
  free(squares);
}
```

An extern fn has no body. The optional `= "symbol"` at the end names
the C function; without it the C function has the Tygin name. The
signature works as for any function: parameters named `x: int` are
indices, `arr(int, n)` binds `n`, and a named result can be used in
`ensures`.

What is checked and what is trusted:

- **`requires` is proved at every call**, exactly as for a Tygin
  function. A call that may break it is an error with a counterexample.
- **`ensures` is assumed**, like an [axiom](proofs.md)'s: nothing checks
  that the C code keeps it. A wrong `ensures` makes the checker believe
  something false, so keep contracts to what the C code really
  guarantees.
- An extern fn is **trusted to terminate**. It never joins a recursive
  group (it calls no Tygin code), so it needs no `decreases` (and may
  not have one).
- An extern fn is a run-time function: **erased code cannot call it**.
  An `assert`, a lemma, a `requires`/`ensures` or a `spec fn` that names
  it is an error. To reason about what C computes, declare an
  uninterpreted `spec fn` and relate the result to it in the extern fn's
  `ensures`:

```tygin
spec fn hash_of(x: int) -> int

extern fn hash(x: int) -> (h: int) ensures h == hash_of(x) && h >= 0
```

- C must not write what it borrows (`&arr(int, n)`, `&text(n)`): the
  checker assumes a borrowed array is unchanged by the call.
- An extern fn cannot be generic, cannot be inside `impl`, and cannot
  be `main`.

### Types across the boundary

cgen writes the C prototype itself, so no header is needed. Each Tygin
type has one C representation:

| Tygin | C | Notes |
|---|---|---|
| `int`, `nat`, `int(e)` | `int64_t` | |
| `u8`, `u16`, `u32` | `uint8_t`, `uint16_t`, `uint32_t` | a parameter's range is proved at the call; a result's range holds by its C type ([fixed-width integers](overflow.md#fixed-width-integers)) |
| `i8`, `i16`, `i32` | `int8_t`, `int16_t`, `int32_t` | so a C `int` parameter or result is `i32` |
| `u64` | `uint64_t` | the full unsigned range ([u64](overflow.md#u64-unsigned-64-bit-integers)); `&arr(u64, n)` is `const uint64_t *` |
| `bool` | `int` | C's `int`: the result is true when nonzero, so `isdigit`, `isalpha` work as `-> bool`; a C function declared with `bool` or `_Bool` is fine too (0 or 1) |
| `float` | `double` | an `ensures` may state facts about it (`ensures result >= 0.0`), trusted like any other (see [Floats](floats.md)) |
| `f32` | `float` | likewise (`ensures result >= 0.0f32`); a prototype, so never promoted to `double` |
| `str` | `const char *` | NUL-terminated; a returned `str` must stay valid for the whole run and is never freed |
| unit result (or none) | `void` | |
| `&text(n)` | `const char *data, int64_t len` | two C parameters; `data[len]` is `0` |
| `text(n)` | `char *data, int64_t len` | C owns the buffer and must `free(data)` |
| `&arr(int, n)` | `const int64_t *data, int64_t len` | `&arr(bool, n)`: `const bool *`; `&arr(float, n)`: `const double *`; `&arr(f32, n)`: `const float *`; `&arr(u8, n)`: `const uint8_t *` (likewise the other fixed widths) |
| `arr(int, n)` | `int64_t *data, int64_t len` | likewise `bool *`, `double *`; C owns the buffer and must `free(data)` |
| an extern type, owned or `&` | `void *` | |

Results are `int`, `nat`, a fixed-width int, `bool`, `float`, `f32`, `str`, unit or an extern type: C
cannot build a Tygin array, text or record. Anything else in a
signature is an error that lists these types.

Math functions of libm can be called directly with `link "m"`:

```tygin
link "m"

extern fn c_pow(x: float, y: float) -> float = "pow"  // pow is a built-in name
extern fn c_sqrt(x: float) -> float = "sqrt"

fn main() {
  println(c_pow(2.0, 10.0));
  println(c_sqrt(2.0));
}
```

Fixed-width types match C's integer types exactly, so a byte buffer
and a C `int` cross without glue:

```tygin
extern fn c_abs(x: i32) -> i32 requires x > -2_147_483_648 = "abs"  // int abs(int)
extern fn c_toupper(c: i32) -> i32 = "toupper"                      // int toupper(int)

fn main() {
  println(c_abs(-7));
  println(c_toupper(97));  // 65
}
```

A byte buffer is an `arr(u8, n)`; `examples/ffi.tgn` passes one to a
CRC-32 written in C (`examples/ffi_glue.c`):

```tygin
extern fn crc32(a: &arr(u8, n)) -> u32 = "tg_crc32"  // uint32_t tg_crc32(const uint8_t *, int64_t)
```

An extern fn cannot take the name of a built-in (`sqrt`, `free`, ...);
give it another Tygin name and bind the C symbol with `= "sqrt"`.

The C function is declared under a private name bound to the symbol
with an asm label, so a prototype never conflicts with a system header
that declares the same function with other C types (`labs` takes a
`long`, which is `int64_t` on 64-bit Linux and macOS).

## `extern type`

```tygin
extern type counter drop "tg_counter_free"

extern fn counter_new(start: int) -> counter = "tg_counter_new"
extern fn counter_add(c: &counter, k: int) = "tg_counter_add"
extern fn counter_get(c: &counter) -> int = "tg_counter_get"
extern fn counter_finish(c: counter) -> int = "tg_counter_finish"
```

An extern type is an opaque C pointer (`void *` in C) that Tygin treats
as a linear resource, like a [`file`](text-and-files.md):

- every handle must be used up exactly once, or it is an error
  (`counter 'c' is never released`);
- `free(h)` calls the declared **drop function**, a C function
  `void drop(void *)`; the drop is required, so a handle can always be
  released;
- passing a handle **by value** to an extern fn uses it up: C takes it
  over (and must release it);
- a parameter `c: &counter` **borrows** it;
- records and enum payloads can hold handles. `free` of the record (or
  enum) calls the drop function of each handle inside, and a field
  `r.h` can be passed where `&counter` is expected.

```tygin
extern type counter drop "tg_counter_free"

extern fn counter_new(start: int) -> counter = "tg_counter_new"
extern fn counter_add(c: &counter, k: int) = "tg_counter_add"

type tally {
  name: str,
  hits: counter,
}

impl tally {
  fn new_tally(name: str) -> tally = tally { name: name, hits: counter_new(0) }
}

fn main() {
  let t = new_tally("visits");
  counter_add(t.hits, 3);
  free(t);  // calls tg_counter_free on t.hits
}
```

Handles have no indices: state that should be proved (open or closed,
a count) belongs in a record around the handle, whose indices and
invariant the `impl` maintains. Handles cannot be sent over channels,
held in `var`s or be type arguments, and an array holds them only
through a slot enum (`enum slot { Empty, Full(c: counter) }`, see
[Arrays](arrays.md)).

A C function that can fail usually returns `NULL`. A Tygin handle is
always "live", so let the drop function accept `NULL` and add an extern
fn that tells whether the handle is usable, e.g.
`extern fn session_ok(c: &session) -> bool`.

## Linking: `link`

```tygin
link "ffi_glue.c"  // a C file, relative to this .tgn file
link "m"           // a library: -lm
```

`link` lines go at the top of a file, with the imports. A path ending in
`.c`, `.o`, `.a`, `.so` or `.dylib` is a file, relative to the
directory of the `.tgn` file that names it; the loader reports a
missing file at the `link` line. Anything else is a library name passed
to the C compiler as `-lname`. Links of imported files count too, so a
library file of extern declarations can carry its own glue.

`tygin build` and `tygin run` compile the generated C together with the
linked C files (with the same `--cflags`, also under `-g`) and pass the
libraries after them (`-lm` is also added by itself when a program
uses a float math built-in; naming it twice is harmless). `--ldflags "..."` adds more linker arguments, such as
`-L/opt/lib`. `tygin emit-c` prints only the generated C; compile the
glue next to it yourself.

## What is not covered

- No callbacks (C calling Tygin), no variadic C functions and no C
  structs by value (wrap such functions in a small glue function with
  scalar arguments). Facts about float results cannot be stated, since
  floats never reach the solver.
- C code runs on the calling task's worker thread. A blocking C call
  blocks that worker; with [tasks](concurrency.md), other tasks run on
  the other workers. C writes to stdout do not go through Tygin's
  output buffer, so with tasks they may appear out of order with
  Tygin's `print`.
- Nothing checks the C side: a C function that writes a borrowed
  array, frees a borrowed handle or breaks its `ensures` breaks the
  guarantees of the whole program, as an unsound axiom would.
