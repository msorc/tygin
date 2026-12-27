# Calling C

Tygin compiles to C, so calling C is cheap: an `extern fn` declares a C
function with a Tygin signature and a contract, an `extern type`
declares an opaque C handle that is linear like a `file`, an `extern
struct` declares a C struct passed by value, a parameter of function
type is a callback C can call, and a `link` line adds a C library or a
C source file to the build. A complete example is
[examples/ffi.tgn](../../examples/ffi.tgn) with its glue file
[examples/ffi_glue.c](../../examples/ffi_glue.c);
[examples/ffi_callbacks.tgn](../../examples/ffi_callbacks.tgn) (glue:
[examples/ffi_callbacks_glue.c](../../examples/ffi_callbacks_glue.c))
shows structs and callbacks in the shape of a game library's API.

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
  guarantees. A [hardened build](../tooling.md#hardened-builds) stops the
  program where such a contract would make it read or write out of bounds.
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
  checker assumes a borrowed array is unchanged by the call, unless the
  extern fn [says it writes it](#c-that-fills-an-array-writes).
- An extern fn cannot be generic, cannot be inside `impl`, and cannot
  be `main`.

### C that fills an array: `writes`

```tygin
extern fn image_size(w: &arr(i32, 1), h: &arr(i32, 1))
  writes w, h
  ensures 0 < w[0] && w[0] <= 4096 && 0 < h[0] && h[0] <= 4096
  = "tg_image_size"  // void tg_image_size(int32_t *, int64_t, int32_t *, int64_t)

extern fn image_read(px: &arr(u8, n), w: int, h: int)
  requires w > 0 && h > 0 && n == w * h * 4
  writes px
  = "tg_image_read"  // void tg_image_read(uint8_t *, int64_t, int64_t, int64_t)
```

`writes a, b` names the borrowed arrays that the C function may change.
Tygin makes the buffer, so its size is proved at the call, and C fills
it: an image, a mesh, audio samples, pixels read back from the GPU. The
call then behaves like one of a Tygin function that writes the array:

- what was known about the **contents is forgotten**, and only the
  `ensures` says something about the new ones (`old(a)` is the array
  before the call). The **length stays**;
- a record whose array is passed (`image_read(img.px, ..)`) must have
  its invariant again after the call, so state in the `ensures` what it
  needs, or fill a plain array and build the record once it is checked;
- the array cannot also be another argument of the same call; two
  [parts of it](arrays.md#lending-a-part-aij) that are proved apart can.

A part is lent as anywhere, `image_read(px[0..w * h * 4], w, h)`: C gets
the pointer to its first element and its length.

An **out-parameter** is an array of one element, as `w` and `h` above. C
always gets the length too, so a library function that takes a bare
`int *` needs a line of glue.

It is trusted that C stays inside `data[0 .. len - 1]`, writes only
the arrays named, stores valid elements (a `bool` is 0 or 1) and does not
keep the pointer. Data from a file or a network is not to be trusted:
leave it out of the `ensures` and test it in Tygin, as
[`examples/ffi_buffers.tgn`](../../examples/ffi_buffers.tgn) does with the
indices of a model.

Only borrowed arrays can be named: texts do not change in place (fill an
`arr(u8, n)`), and a borrowed extern struct stays `const`.

### C in parallel loops: `parallel`

```tygin
extern fn noise(x: float, y: float) -> (r: float)
  ensures -1.0 <= r && r <= 1.0
  parallel
  = "tg_noise"
```

A [parallel loop](parallel.md) may call C only through an extern fn that
ends with `parallel`. The word is trusted. It says that the C function
**may run on several threads at once**, **depends on its arguments alone**
(no global state, no clock, no random numbers) and **never waits** for
another thread. Functions of libm are like that, and so `std/math` is
declared that way. With `writes`, C still changes only the arrays named, and the loop must
own what it passes. A function that takes or returns an extern type, or
takes a callback, cannot be `parallel`.

### Types across the boundary

cgen writes the C prototype itself, so no header is needed. Each Tygin
type has one C representation:

| Tygin | C | Notes |
|---|---|---|
| `int`, `nat`, `int(e)` | `int64_t` | |
| `u8`, `u16`, `u32` | `uint8_t`, `uint16_t`, `uint32_t` | a parameter's range is proved at the call; a result's range holds by its C type ([fixed-width integers](overflow.md#fixed-width-integers)) |
| `i8`, `i16`, `i32` | `int8_t`, `int16_t`, `int32_t` | so a C `int` parameter or result is `i32` |
| `u64` | `uint64_t` | the full unsigned range ([u64](overflow.md#u64-unsigned-64-bit-integers)); `&arr(u64, n)` is `const uint64_t *` |
| `i128` | `__int128` | [i128](overflow.md#i128-signed-128-bit-integers); `&arr(i128, n)` is `const __int128 *` |
| `bool` | `int` | C's `int`: the result is true when nonzero, so `isdigit`, `isalpha` work as `-> bool`; a C function declared with `bool` or `_Bool` is fine too (0 or 1) |
| `float` | `double` | an `ensures` may state facts about it (`ensures result >= 0.0`), trusted like any other (see [Floats](floats.md)) |
| `f32` | `float` | likewise (`ensures result >= 0.0f32`); a prototype, so never promoted to `double` |
| `str` | `const char *` | NUL-terminated; a returned `str` must stay valid and unchanged for the whole run (it may be lent as a text) and is never freed |
| unit result (or none) | `void` | |
| `&text(n)` | `const char *data, int64_t len` | two C parameters; `data[len]` is `0`; the argument may be a [`str`](text-and-files.md#a-str-where-a-text-is-borrowed) or a [part of a text](arrays.md#lending-a-part-aij), which is copied for the call if no `0` follows it |
| `text(n)` | `char *data, int64_t len` | C owns the buffer and must `free(data)` |
| `&arr(int, n)` | `const int64_t *data, int64_t len` | `&arr(bool, n)`: `const bool *`; `&arr(float, n)`: `const double *`; `&arr(f32, n)`: `const float *`; `&arr(u8, n)`: `const uint8_t *` (likewise the other fixed widths) |
| `&arr(int, n)` named in `writes` | `int64_t *data, int64_t len` | the same types without `const`; C fills it and never frees it |
| `arr(int, n)` | `int64_t *data, int64_t len` | likewise `bool *`, `double *`; C owns the buffer and must `free(data)` |
| an extern type, owned or `&` | `void *` | |
| an extern struct `s` | the struct, by value | [below](#extern-struct) |
| `&s` (an extern struct) | `const struct *` | C must not write it |
| `&arr(s, n)` / `arr(s, n)` | `const struct *data, int64_t len` / `struct *data, int64_t len` | a contiguous array of the structs (a vertex buffer); C frees an owned one |
| `fn(..) -> ..` | a C function pointer | a [callback](#callbacks-c-calling-tygin) |

Results are `int`, `nat`, a fixed-width int, `u64`, `i128`, `bool`, `float`,
`f32`, `str`, unit, an extern type or an extern struct: C cannot build
a Tygin array, text or record. Anything else in a signature is an error
that lists these types.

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

## `extern struct`

```tygin
extern struct vec2 {
  x: f32,
  y: f32,
}

extern struct div_t {
  quot: i32,
  rem: i32,
}

extern fn c_div(n: i32, d: i32) -> (q: div_t)
  requires d > 0 && n >= 0
  ensures q.quot * d + q.rem == n && 0 <= q.rem && q.rem < d
  = "div"

extern fn vlen(v: vec2) -> f32 = "tg_vlen"  // float tg_vlen(vec2)

fn main() {
  let q = c_div(47, 5);
  assert q.rem < 5;  // from the ensures
  println(q);        // div_t { quot: 9, rem: 2 }
  let v = vec2 { x: 3.0f32, y: 4.0f32 };
  println(v.x);
}
```

An extern struct declares a C struct by its members, **in C's order**,
so that a value can be passed to C and returned from C by value. The
fields are:

| Field type | C member |
|---|---|
| `int`, `nat`, `u64`, `i128` | `int64_t`, `int64_t`, `uint64_t`, `__int128` |
| `u8`, `u16`, `u32`, `i8`, `i16`, `i32` | `uint8_t`, ..., `int32_t` (C's `int` is `i32`, `unsigned char` is `u8`) |
| `bool` | `bool` (C's `_Bool`; a C `int` flag is an `i32` field) |
| `float`, `f32` | `double`, `float` |
| `str` | `const char *` (never freed) |
| another extern struct | that struct, nested by value |

cgen writes the struct itself, so no header is needed: its layout is the
C compiler's for those member types in that order, which is the layout
of every C struct declared with the same member types (`typedef struct
{ float x, y; } Vector2;` is `extern struct vec2 { x: f32, y: f32 }`).
Writing the members in another order, or leaving one out, gives a
different layout, and nothing can check that against the C header.

In Tygin an extern struct is a plain value, unlike a record:

- it owns nothing, so it is **copied** freely (`let w = v;` keeps `v`,
  also when `v` is a borrowed `&vec2` parameter: the copy keeps its
  value when `v` changes), needs no `free`, can be held in `var`s, arrays (`arr_new(4, v)`),
  enum payloads and type arguments (`option[vec2]`);
- **any function** builds one (`vec2 { x: 1.0f32, y: 2.0f32 }`, every
  field given), reads its fields (`v.x`), takes it apart (`let vec2 { x,
  y } = v;`) and writes a field of a local one (`var w = v; w.x =
  0.5f32;`);
- each int, bool, float and `f32` field **carries its value**, so a field
  read knows it and contracts name fields directly: `requires r.w > 0`,
  `ensures q.quot * d + q.rem == n`, `fn width(r: &size) -> int(r.w)`,
  `s.a.x` through a nested struct, also inside a payload (`ensures o ==
  Some ==> o.value.w > 0` of an `option[size]`). A fixed-width field's
  range is proved where a value is built or the field written, and known
  for every value. `str` fields carry no facts (each read is some `str`);
- a Tygin function may write any field of a `&s` parameter (`s.w = 3`,
  `s.a = c`). Its caller keeps what it knew of the fields that the
  function, and what it calls, never writes; the others are known from
  its `ensures`;
- `print` and `==` work field by field, like a record's, and here the
  checker knows what `==` says: after `if a == b` every pair of int,
  bool and float fields is equal (floats as IEEE compares them, so a
  struct with a NaN is not equal to itself), also in a struct inside it. A struct with a `str`
  field has no `==`;
- it can have [operators](#operators-on-extern-structs): `a + b`,
  `v * 2.0`, `-v`.

A `&s` parameter of an extern fn passes a `const` pointer to the
caller's struct (or to a copy of a struct built in the call); like a
borrowed array, C must not write it. An array of structs (`&arr(vec2,
n)`) passes the elements as one C array.

### Arrays of extern structs

The elements of an array of extern structs are known to the checker like
the elements of an int array, and contracts name their fields: `p[k].x`,
`old(p)[k].x`, `b[k].pos.x` through a nested struct.

```tygin
extern struct dot {
  x: f32,
  y: f32,
  id: i32,
}

// nudge may change the dot it borrows: its contract says how.
fn nudge(d: &dot)
  ensures same_value(d.x, old(d.x) + 1.0f32) && same_value(d.y, old(d.y))
{
  d.x = d.x + 1.0f32;
}

// Dots keep their y and their id, and x stays in front of the wall.
fn push(p: &arr(dot, n), wall: f32)
  requires !is_nan(wall)
  ensures forall k :: 0 <= k && k < n ==> p[k].x <= wall
  ensures forall k :: 0 <= k && k < n ==> same_value(p[k].y, old(p)[k].y) && p[k].id == old(p)[k].id
{
  for i in 0..n
    invariant forall k :: 0 <= k && k < i ==> p[k].x <= wall
    invariant forall k :: 0 <= k && k < n ==> same_value(p[k].y, old(p)[k].y) && p[k].id == old(p)[k].id
  {
    nudge(p[i]);
    if !(p[i].x <= wall) {
      p[i].x = wall;
    }
  }
}

fn main() {
  let p = arr_new(3, dot { x: 0.5f32, y: 2.0f32, id: 7 });
  p[1].x = 9.0f32;
  push(p, 4.0f32);
  assert p[1].x <= 4.0f32 && p[1].id == 7;
  println(p[1]);  // dot { x: 4.0, y: 2.0, id: 7 }
  free(p);
}
```

- A write of a field (`p[i].x = v`, `b[i].pos.x = v`), of a whole element
  (`p[i] = d`) and a call that may change the element it borrows
  (`nudge(p[i])`) change what is known about element `i`, and about no
  other. A loop that does any of them forgets the array except for its
  invariant.
- `same_value` takes a whole struct wherever one has a name: a variable,
  an element, a field (`same_value(s.a, old(s.b))`), a payload
  (`ensures o == Some ==> same_value(o.value, p)`).
- [`same_value(p[k], old(p)[k])`](floats.md#float-arrays) says that two
  whole structs are the same, every field, NaN included; `p == old(p)[i :=
  d]` says it of all elements. `==` on two structs does not work in
  contracts: name fields.
- Records with such arrays state facts about the elements in their
  invariant (`type mesh(n) requires forall k :: 0 <= k && k < n ==>
  pts[k].x >= 0.0f32 { pts: arr(dot, n) }`), and a write into an element
  proves it again.
- A `spec fn` takes the contents as `p: arr(dot)`.
- Not tracked, so that each read gives some value: arrays of structs with
  a `str` field.
  Elements of arrays of *records* (`type`) are known by the record's
  invariant only.

`examples/particles.tgn` moves particles with nested structs and keeps a
point cloud in a box.

### Generic extern structs

`extern struct name[T: type]` is one declaration for a family of structs:

```tygin
extern struct point[T: type] {
  x: T,
  y: T,
}

extern struct id[T: type] {
  n: u32,
}

// A node may hold ids of nodes: an id holds no node.
extern struct node {
  at: point[float],
  next: id[node],
}

fn flip[T: Copy](p: point[T]) -> (r: point[T])
  ensures same_value(r.x, p.y) && same_value(r.y, p.x)
= point { x: p.y, y: p.x }

fn main() {
  let p = flip(point { x: 1, y: 2 });  // a point[int]
  assert p.x == 2;
  let q = point { x: 0.5f32, y: 1.0f32 };  // a point[f32]: C's struct { float x, y; }
  println(q);
  let n = node { at: point { x: 0.0, y: 0.0 }, next: id { n: 7 } };  // an id[node]
  println(n.next.n);
}
```

- Each instance is an extern struct of its own, with everything said
  above: `point[f32]` goes to C as `struct { float x, y; }`, also from an
  extern fn's signature, in an `&arr(point[f32], n)` and in a callback.
- The type arguments come from the field values, or from the type that is
  expected there (a field, a parameter, a result, an annotation, an
  array's element). Where nothing says them, write them:
  `id[T = node] { n: 7 }`.
- `T` can be whatever a field can be: numbers, bools, `str` and extern
  structs. A parameter that no field uses can be any type, `text` or a
  record too. It tells apart values that look the same: an `id[node]` is
  not an `id[light]`. [`slotmap_handle[T]`](collections.md#slotmap-objects-named-by-handles) is
  such a type.
- In a function with [bounds](generics.md#bounds), `point[T]` needs a
  bound that has `Copy` (`[T: Copy]`, `[T: Eq + Copy]`), because a struct
  is copied as a whole. Such a `T` has no arithmetic; a function that
  computes takes `[T: type]` and is checked at each type it is used with.

`examples/halfedge.tgn` links a mesh with typed handles.

### Operators on extern structs

`operator + = cell_add` makes `a + b` on two `cell`s another way to
write `cell_add(a, b)`:

```tygin
extern struct cell {
  q: i32,
  r: i32,
}

fn cell_add(a: cell, b: cell) -> (c: cell)
  requires -1000 <= a.q && a.q <= 1000 && -1000 <= a.r && a.r <= 1000
  requires -1000 <= b.q && b.q <= 1000 && -1000 <= b.r && b.r <= 1000
  ensures c.q == a.q + b.q && c.r == a.r + b.r
= cell { q: a.q + b.q, r: a.r + b.r }

fn cell_neg(a: cell) -> (c: cell)
  requires a.q > -1000 && a.r > -1000
  ensures c.q == -a.q && c.r == -a.r
= cell { q: -a.q, r: -a.r }

operator + = cell_add
operator - = cell_neg  // one parameter: the unary minus

fn main() {
  let a = cell { q: 2, r: -1 };
  let b = a + a + -cell { q: 1, r: 0 };
  assert b.q == 3 && b.r == -2;
  println(b);
}
```

- **It is a call.** The function's `requires` is proved where the
  operator stands, its `ensures` is known afterwards, and the generated
  C calls it. Precedence is the usual one.
- **Operators** are `+ - * / %` of two operands and the unary `-`. The
  function takes its operands by value: at least one extern struct, and
  ints, `u64`s, floats, `f32`s or bools beside it. Its result is any
  copyable value (`vec3 * vec3` could give a `float`).
- **The parameter types decide.** `v * k` and `k * v` are two lines with
  two functions, and one operator may have a function for each pair of
  types. Nothing is converted: with only `vec3 * float` declared,
  `v * 2` is an error that asks for `v * 2.0`.
- **The line stands in the file of one of its structs**, so what `a + b`
  means never depends on which files a program imports. To use a struct
  of a library with a function of your own, call the function by name.
- **Code only.** `requires`, `ensures`, invariants and `assert` name the
  fields (`r.x == a.x + b.x`), not `r == a + b`.
- **No hidden recursion.** An operator whose function can call the
  function it is written in is an error; write that call by name, where
  its `decreases` is proved.
- **A generic function** works too: with `fn point_add[T: type](a:
  point[T], b: point[T]) -> point[T]`, the line `operator + = point_add`
  serves every `point[T]`. The operands say what `T` is, so each type
  parameter must occur in a parameter. Where two operators fit the same
  operands (this one and one for `point[int]`), using it is an error.

`std/vec2`, `std/vec3`, `std/mat3`, `std/mat4` and `std/quat` declare
[theirs](geometry.md#operators). Records and enums cannot have
operators. A generic function may use them
(`fn doubled[T: type](x: T) -> T = x + x` at a `vec3`).

## Callbacks: C calling Tygin

```tygin
link "glue.c"

extern fn fold(a: &arr(int, n), f: fn(int, int) -> int, acc: int) -> int = "tg_fold"

// int64_t tg_fold(const int64_t *a, int64_t n, int64_t (*f)(int64_t, int64_t), int64_t acc)

fn add_capped(acc: int, x: int) -> int =
  if 0 <= acc && acc <= 1_000_000 && 0 <= x && x <= 1_000 {
    acc + x
  } else {
    acc
  }

fn sum(xs: &arr(int, n)) -> int = fold(xs, add_capped, 0)
```

A parameter of an extern fn with a function type is a C function
pointer. The argument at each call must be **the name of a top-level
Tygin function** (not a closure, a local function value or an extern
fn); cgen gives that function a C-ABI trampoline with exactly the
pointer's C type, so C calls it like any C function, as many times as
it likes, also after the extern fn returns.

The callback's type is a plain `fn` without indices or a contract.
Its parameters cross as in the table above (`bool` is C's `int`,
`float` a `double`, `f32` a `float`, never promoted) and may be:

- `int`, `nat`, `u64`, `i128`, a fixed-width int, `bool`, `float`, `f32`;
- an extern struct, by value;
- a borrowed extern type, `&h`: C's `void *` user data.

Its result is one of those (not `&h`) or unit (`void`). Nothing that
owns memory crosses, so linearity holds however often C calls.

The function passed may not have a `requires`: C may call it with any
values of its parameter types and nothing proves a precondition, so the
function tests its arguments itself (`add_capped` above). Its `ensures`
is proved as usual but tells C nothing.

**User data.** A C library that takes a callback usually takes a `void
*` too and hands it back to every call. Pass an extern type there: the
callback takes it as `&h` and borrows the handle during the call, so it
can keep state across calls through extern fns on the handle (the
[example](../../examples/ffi_callbacks.tgn) counts key presses this
way):

```tygin
extern type score drop "tg_score_free"
extern fn score_add(s: &score, k: int) = "tg_score_add"
extern fn run_events(s: &score, on_key: fn(&score, i32, bool)) = "tg_run_events"
// void tg_run_events(void *user, void (*on_key)(void *user, int32_t key, int down))

fn on_key(s: &score, key: i32, down: bool) {
  if down {
    score_add(s, key);
  }
}
```

**What is trusted** at a callback, on top of the extern fn's own
contract: that C calls it with values of the declared C types, that an
`&h` argument is a live handle of that type (normally the one it was
given), and that C calls it on a thread that may run Tygin code. The
safe case is the common one: C calls back **during** the extern fn, on
the calling thread (a sort comparator, a visitor, an event loop that
dispatches before it returns). The callback then runs on the calling
task's stack, and may do anything a Tygin function does.

A callback that C calls from a thread of its own (an audio thread, a
timer thread) runs outside Tygin's runtime. Pure computation and extern
fn calls work there, but in a program with [tasks](concurrency.md) it
must not do anything that can make a task wait (channels, `spawn`,
sockets, file and console I/O): those need a task, and nothing checks
this. Likewise, if a callback waits during an extern fn's call, the task
may resume on another worker thread with the C function's frames still
on its stack, which breaks C code that keeps per-thread state (an
OpenGL context, `errno`). `main` is safe from that: it never changes
[threads](#threads).

Termination is proved modulo the callback, as for any call through a
function value: a function that calls an extern fn that calls it back
is not a recursive call the checker sees, so `decreases` says nothing
about that loop.

## Threads

In a program with [tasks](concurrency.md), a spawned task may continue on
another thread after it waits. `main` does not: it always runs on the
process's first thread. So make the calls that are tied to a thread from
`main` and the functions it calls: a window, its events, an OpenGL
context. Tasks compute and send their results to `main` over a channel,
as in [`examples/main_thread.tgn`](../../examples/main_thread.tgn).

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
library file of extern declarations can carry its own glue. (The C files of
the standard library, such as `std/c/sqlite.c` for [`std/sqlite`](sqlite.md),
are inside the compiler and follow the generated C in the same file.)

`tygin build` and `tygin run` compile the generated C together with the
linked C files (with the same `--cflags`, also under `-g`) and pass the
libraries after them (`-lm` is also added by itself when a program
uses a float math built-in; naming it twice is harmless). `--ldflags "..."` adds more linker arguments, such as
`-L/opt/lib`. `tygin emit-c` prints only the generated C; compile the
glue next to it yourself.

## What is not covered

- No variadic C functions, no C unions, no pointers to C memory other
  than handles (an out-parameter is an [array of one
  element](#c-that-fills-an-array-writes), which C gets with its length,
  so a bare `int *w` needs a small glue function), and no arrays inside an extern
  struct. A callback cannot be a closure, cannot take or return arrays,
  texts or records. Nothing checks
  an extern struct's members against the C header.
- C code runs on the calling task's worker thread (`main`'s is always the
  process's first [thread](#threads)). A blocking C call
  blocks that worker; with [tasks](concurrency.md), other tasks run on
  the other workers. Where a library can say "not yet" instead of waiting,
  let the glue return that and wait in Tygin with `sleep_ms`, which parks
  the task ([`std/sqlite`](sqlite.md#tasks) does so for locks). C writes to stdout do not go through Tygin's
  output buffer, so with tasks they may appear out of order with
  Tygin's `print`.
- Nothing checks the C side: a C function that writes a borrowed
  array, frees a borrowed handle or breaks its `ensures` breaks the
  guarantees of the whole program, as an unsound axiom would.
