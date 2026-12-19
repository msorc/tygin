# Calling C

```tygin
// labs comes from the C library; a glue file would add 'link "glue.c"'.
extern fn labs(x: int) -> (r: int)
  requires x > -9_223_372_036_854_775_807
  ensures r >= 0 && (r == x || r == -x)

fn main() {
  let d = labs(-7);           // requires proved here; ensures assumed
  let a = arr_new(d + 1, 0);  // d >= 0 from the ensures
  println(a[d]);
  free(a);
}
```

- C sees `int` as `int64_t`, `bool` as `bool`, `float` as `double`, `f32` as `float`,
  `str` as `const char *`, `&text(n)` / `&arr(int|bool|float, n)` as a
  `const` pointer plus an `int64_t` length (owned ones as a pointer C
  must `free`), an extern type as `void *`, `f32` as `float`, an extern
  struct as the struct. Results: int, nat, a fixed width, u64, i128, bool,
  float, f32, str, unit, an extern type or an extern struct. libm: `link "m"` and
  `extern fn c_gamma(x: float) -> float = "tgamma"`; a built-in name (`pow`, `sqrt`) needs
  another Tygin name: `extern fn c_pow(x: float, y: float) -> float = "pow"`.
- The `ensures` is trusted, like an axiom: state only what the C code
  guarantees. Extern fns need no `decreases`, cannot be generic, cannot
  be in `impl`, and cannot be called from asserts, lemmas or specs.
- C changes a borrowed array only if a `writes` clause names it; leaving
  it out is unsound. The pointer then has no `const`. Out-parameters are
  one-element arrays; C also gets the length (1), so a bare `int *` needs
  glue:

```
extern fn image_size(w: &arr(i32, 1), h: &arr(i32, 1)) writes w, h
  ensures w[0] > 0 && h[0] > 0 = "tg_image_size"   // (int32_t *, int64_t, int32_t *, int64_t)
extern fn image_read(px: &arr(u8, n), w: int, h: int)
  requires w > 0 && h > 0 && n == w * h * 4 writes px = "tg_image_read"
```

  Do not promise file contents in the `ensures`: test them in Tygin.
- `extern fn noise(x: float) -> float parallel = "tg_noise"`: trusted to be
  thread-safe, to depend on its arguments alone and never to wait; only
  such extern fns may be called in a `parallel for`.
- Extern handles are linear like files:

```
extern type counter drop "tg_counter_free"
extern fn counter_new(start: int) -> counter = "tg_counter_new"
extern fn counter_add(c: &counter, k: int) = "tg_counter_add"   // &: borrowed
extern fn counter_finish(c: counter) -> int = "tg_counter_finish"   // by value: C takes it over
type tally { name: str, hits: counter }   // records and payloads may hold handles; free(t) drops them
```

  Handles cannot be `var`s, messages or type arguments; arrays hold them
  through a slot enum.

- C structs by value: `extern struct vec2 { x: f32, y: f32 }` lists the
  members in C's order (int, nat, u8..i32, u64, i128, bool, float, `f32` = C
  float, str, other extern structs). Values are copyable, built and
  read anywhere (`vec2 { x: 1.0f32, y: 2.0f32 }`, `v.x`, `let vec2 { x, y } =
  v;`), held in arrays and `var`s; extern fns take them by value, as
  `&s` (const pointer) or `&arr(s, n)`, and return them. Int, bool and
  float/f32 fields carry their values, so contracts name fields
  (`s.a.x` in a nested struct too), and a Tygin fn may write them
  through `&s`. Elements of `arr(s, n)` too:
  `ensures forall k :: 0 <= k && k < n ==> p[k].x <= wall`, `old(p)[k].x`,
  `same_value(p[k], old(p)[k])` (whole elements; no `==` or `<` between
  whole elements in contracts, but between named structs yes: `ensures
  r == a`); `p[i].x = v` and `f(p[i])` change only element `i`. Not for
  structs with a `str`:

```
extern struct div_t { quot: i32, rem: i32 }
extern fn c_div(n: i32, d: i32) -> (q: div_t)
  requires d > 0 && n >= 0
  ensures q.quot * d + q.rem == n
  = "div"
fn area(s: size) -> int requires s.w >= 0 && s.w <= 1000 = s.w * s.w
```

- Generic extern structs: `extern struct point[T: type] { x: T, y: T }`,
  `extern struct id[T: type] { n: u32 }` (a typed handle; `T` may be the
  type that holds it). `T` comes from the fields or the expected type,
  else write `id[T = node] { n: 1 }`; bounded functions need `Copy`
  (`[T: Copy]`), ones that compute take `[T: type]`; contracts say
  `same_value(r.x, v.y)`. Extern fns take instances (`point[f32]`).
- Operators on extern structs: top-level lines in the file that declares
  the struct make `a + b` a call of the named function (its `requires`
  proved, its `ensures` known). `+ - * / %`, and unary `-` from a
  function of one parameter; by-value parameters, at least one extern
  struct; one function per operator and operand types (or a generic one
  for all `point[T]`); no conversions
  (`v * 2.0`, not `v * 2`). Code only: contracts name the fields. `==`
  needs no line, and after `if a == b` the fields are known equal:

```
operator + = vec2_add
operator * = vec2_scale       // vec2 * f32
operator * = vec2_scale_left  // f32 * vec2
operator - = vec2_neg         // -v
```

- Callbacks: an extern fn parameter `f: fn(int, int) -> int` is a C
  function pointer; pass the *name of a top-level fn* (no closures, no
  `requires` on it: test the arguments in its body). Callback params and
  results: ints, bool (C int), float (double), f32 (float), extern structs; a
  borrowed handle `&h` is C's `void *` user data:

```
extern fn run_events(s: &score, on_key: fn(&score, i32, bool)) = "tg_run_events"
fn on_key(s: &score, key: i32, down: bool) { if down { score_add(s, key); } }
// main: run_events(s, on_key);
```

  Trusted: C calls it with the declared types, during the extern call on
  the same thread (a callback from C's own thread must not wait:
  channels, spawn, I/O under tasks).

- Callers keep what they know of the fields of a `&s` struct that the function
  never writes. After an extern fn with `writes a` the contents of `a` are
  forgotten, its length is kept.
