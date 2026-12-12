# Geometry: vectors and matrices

`std/vec3` and `std/mat4` are 3D vectors and 4x4 matrices of `float`s
for games, graphics and CAD-style geometry; `std/vec3f` and `std/mat4f`
are the same modules with [`f32`](floats.md#f32-32-bit-floats) entries,
the width GPU buffers use. They are written in Tygin and verified by
the checker: each function's contract states what it computes, so code
built on them can prove facts about positions, directions and
transforms.

```tygin
import "std/vec3"
import "std/mat4"

// A translation moves a point by exactly its offsets, for every finite
// point and offset: proved from mat4_mul_point's and mat4_translation's
// contracts, rounding included.
fn translate(p: vec3, t: vec3) -> (r: vec3)
  requires is_finite(p.x) && is_finite(p.y) && is_finite(p.z)
  requires is_finite(t.x) && is_finite(t.y) && is_finite(t.z)
  ensures r.x == p.x + t.x && r.y == p.y + t.y && r.z == p.z + t.z
= mat4_mul_point(mat4_translation(t), p)

fn main() {
  let p = translate(vec3_new(1.0, 2.0, 3.0), vec3_new(0.5, 0.0, -1.0));
  assert p.x == 1.5 && p.z == 2.0;
  let spin = mat4_rotation_z(pi() / 2.0);
  let q = mat4_mul_point(mat4_mul(mat4_translation(p), spin), vec3_new(1.0, 0.0, 0.0));
  println(f"({q.x:.3}, {q.y:.3}, {q.z:.3})");  // (1.500, 3.000, 2.000)
  match vec3_try_normalize(vec3_sub(q, p)) {
    Some(d) => println(f"direction ({d.x:.3}, {d.y:.3}, {d.z:.3})"),
    None => println("no direction"),
  }
}
```

## The types

```tygin
extern struct vec3 {
  x: float,
  y: float,
  z: float,
}

extern struct vec4 {
  x: float,
  y: float,
  z: float,
  w: float,
}

extern struct mat4 {
  c0: vec4,
  c1: vec4,
  c2: vec4,
  c3: vec4,
}
```

They are [extern structs](ffi.md#extern-struct): plain values with C's
layout, **copied freely** (no `free`, `let w = v;` keeps `v`), held in
`var`s, arrays (`arr_new(n, vec3_zero())` is a C array of `struct {
double x, y, z; }`), enum payloads and `option[vec3]`, built by any
function with a literal (`vec3 { x: 1.0, y: 2.0, z: 3.0 }`), and
printed and compared with `==` field by field. Their float fields
[carry their values](floats.md#float-fields-and-payloads) to the
checker, which is what lets contracts say `r.x == a.x + b.x`.

A `mat4` follows OpenGL's conventions: **column-major**, column vectors
(a point `p` is transformed as `m * p`), a right-handed world and
clip-space depth in -1..1. Its four columns are `c0`..`c3`, so `m.c3.x`
is column 3, row 0 (GLM's `m[3][0]`): `c3` holds a translation. The
memory of a `mat4` is the `double[16]` that graphics APIs take, column
by column; a `mat4f` is the `float[16]` of `glUniformMatrix4fv`, so an
`extern fn` can hand one to C by value or as `&mat4f`.

`vec3f`, `vec4f` and `mat4f` are the same with `f32` fields; their
functions are named `vec3f_...` and `mat4f_...` and take `f32`s
(`vec3f_scale(v, 2.0f32)`). The f32 files are generated from the float
ones (`std/f32_test.go` checks that they match), so the two never drift
apart. Both may be imported into one program.

## What the contracts say

The arithmetic is IEEE's: every component is the rounded result, and
NaN equals nothing. So a contract says that a component is the rounded
result *unless that result is NaN*:

```tygin
import "std/vec3"

fn vec3_add_contract(a: vec3, b: vec3) -> (r: vec3)
  ensures r.x == a.x + b.x || is_nan(a.x + b.x)
  ensures r.y == a.y + b.y || is_nan(a.y + b.y)
  ensures r.z == a.z + b.z || is_nan(a.z + b.z)
= vec3_add(a, b)
```

Nothing is required of the inputs, so the functions take values the
checker knows nothing about (array elements, results of `sin`), and a
caller that knows its inputs are finite gets the plain equation: a sum
of finite floats is never NaN.

| Function | Contract |
|---|---|
| `vec3_new(x, y, z)`, `vec3_zero()` | the components (`r.x == x`, unless `x` is NaN) |
| `vec3_add`, `vec3_sub`, `vec3_scale(v, k)`, `vec3_neg` | each component is the rounded `a.x + b.x`, `a.x - b.x`, `v.x * k`, `-v.x` (unless NaN) |
| `vec3_dot(a, b)`, `vec3_cross(a, b)` | the rounded `a.x * b.x + a.y * b.y + a.z * b.z`, and the three cross-product components (unless NaN) |
| `vec3_length2(v)` | the rounded `v.x * v.x + v.y * v.y + v.z * v.z`; `>= 0.0` unless a component is NaN (an infinite one gives `inf`) |
| `vec3_length(v)`, `vec3_distance(a, b)` | `>= 0.0` (or NaN) |
| `vec3_normalize(v)` | **requires** the squared length (written out) `> 0.0` and finite; the result has no NaN and keeps the sign of each component |
| `vec3_try_normalize(v)` | `option[vec3]`: `Some` exactly when `vec3_normalize`'s requires holds, and then with no NaN |
| `vec3_lerp(a, b, t)` | `a * (1 - t) + b * t`: exactly `a` at `t == 0.0` and exactly `b` at `t == 1.0` for finite `a` and `b` |
| `vec3_min`, `vec3_max` | each component is one of the two and not above (below) either, when neither is NaN; NaN only when both are |
| `vec3_clamp(v, lo, hi)` | **requires** `lo.x <= hi.x` (each component); the result is in the box whatever `v` is (a NaN component becomes `lo`'s), and equals `v` where `v` is already inside |
| `vec3_near(a, b, eps)` | `fabs(a.x - b.x) <= eps && ...` (false for NaN) |
| `vec4_new`, `vec4_near` | as for `vec3` |
| `mat4_identity()` | all 16 entries |
| `mat4_mul(a, b)` | each entry is the rounded dot product of a row of `a` and a column of `b` (unless NaN) |
| `mat4_mul_vec4(m, v)`, `mat4_mul_point(m, p)`, `mat4_mul_dir(m, d)` | each component is the rounded dot product with `(v.x, v.y, v.z, v.w)`, `(p.x, p.y, p.z, 1)`, `(d.x, d.y, d.z, 0)` |
| `mat4_project(m, p)` | `option[vec3]`: `mat4_mul_point` divided by the `w` row, `Some` exactly when that `w` is non-zero and finite |
| `mat4_transpose(a)` | `r.c0.y == a.c1.x` and so on (NaN entries aside) |
| `mat4_translation(t)`, `mat4_scale(s)` | all 16 entries |
| `mat4_rotation_x`/`_y`/`_z(angle)` | the fixed entries (zeros and the 1), the shape of the rotation block (the two cosine entries are equal, the two sine entries opposite) and, for a finite angle, those four entries in -1..1 |
| `mat4_perspective(fovy, aspect, near, far)` | OpenGL's (gluPerspective): the zeros and the `-1` that makes `w = -z`; the depth entry `c2.z` is not NaN for finite `near != far`, and `c2.z` and `c3.z` are `<= 0.0` for `0.0 < near < far` |
| `mat4_look_at(eye, center, up)` | `option[mat4]` (gluLookAt): `None` when `eye == center`, `up` is parallel to the line of sight or a value is not finite; the bottom row is `(0, 0, 0, 1)` |
| `mat4_determinant`, `mat4_adjugate`, `mat4_inverse` | computed, not specified; `mat4_inverse` is `None` for a singular matrix or a non-finite determinant |
| `mat4_near(a, b, eps)` | `r ==>` every entry within `eps` |

From these, callers prove the familiar laws for finite values:
`translate` above, `mat4_mul_dir(mat4_translation(t), d) == d`, the
identity applied to a column (`mat4_mul_vec4(mat4_identity(), v) ==
v`), transposing twice, a clamped position staying in its box, a
normalized direction never being NaN. `examples/geometry.tgn` has these
with test fns and a camera that projects a point to the screen.

## Normalizing

`vec3_normalize` has a precondition: a zero vector has no direction,
and a component that is NaN or infinite, or a squared length that
overflows, gives NaN. Check first, or let the library check:

```tygin
import "std/vec3"

fn heading(v: vec3, fallback: vec3) -> (r: vec3)
  requires !is_nan(fallback.x) && !is_nan(fallback.y) && !is_nan(fallback.z)
  ensures !is_nan(r.x) && !is_nan(r.y) && !is_nan(r.z)
{
  let l2 = vec3_length2(v);
  if l2 > 0.0 && is_finite(l2) {
    vec3_normalize(v)  // the 'if' proves its requires
  } else {
    fallback
  }
}

fn main() {
  let h = heading(vec3_new(0.0, 3.0, 4.0), vec3_new(1.0, 0.0, 0.0));
  println(f"{h.y} {h.z}");  // 0.6 0.8
  match vec3_try_normalize(vec3_zero()) {
    Some(_) => println("?"),
    None => println("the zero vector has no direction"),
  }
}
```

Calling `vec3_normalize(v)` on a `v` that may be zero is an error:
`precondition of 'vec3_normalize' may not hold`, with a counterexample.

## Meshes: vertex and index buffers

An `arr(vec3f, n)` is a vertex buffer and an `arr(u32, n)` an index
buffer, as a GPU takes them. Put both in a record whose invariant says
that every index names a vertex: then `m.verts[m.idx[k]]` is proved in
bounds, with no check at run time, and each write to `m.idx` proves the
invariant again. [`examples/mesh.tgn`](../../examples/mesh.tgn) does
this, and has `indices_fit`, which checks indices that come from a file.

## What is not proved

The checker knows the result of `x * y` for unknown `x` and `y` only
through rounding facts (its sign, that it is not NaN for finite inputs,
monotonicity), not its value; of `sin` and `cos` it knows only the
[range](floats.md#ranges-of-sin-cos-and-atan2), and of `tan` nothing.
So:

- `vec3_normalize`'s result is not proved to have length 1 (up to
  rounding); `examples/geometry.tgn` tests it at run time.
- Rotations state their shape and bounds, not their trigonometry: that
  a quarter turn maps x to y, or that a rotation keeps lengths, is a
  test, not a proof. A projection's focal length is unknown.
- The determinant, the adjugate and the inverse have no contract on
  their entries; test `mat4_near(mat4_mul(m, inv), mat4_identity(),
  eps)` at run time.
- `identity * m == m` follows from `mat4_mul`'s contract for a matrix
  of known entries and for one column of unknown ones, but for a whole
  matrix of unknown entries the 64 rounded products are more than the
  solver takes on in its time limit.
- `mat4_perspective`'s depth entries have no value in the contract, only
  their sign (and `c2.z <= -1.0`, true of the hardware, is not proved:
  the checker does not know that rounding `-a` gives the negation of
  rounding `a`).

[Limitations](../limitations.md#integers-and-floats) lists these too.

After a `mat4_mul` the caller knows 16 entry equations. A later proof
that has nothing to do with them (an index, a counter, another float) is
first tried without them and stays fast. A proof about the operands or
the result of the product gets all 16 and their rounding facts, which
takes seconds even for a simple claim, so put such claims before the
product, or keep the code around it small.
