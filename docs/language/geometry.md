# Geometry: vectors, matrices and rotations

`std/vec3` and `std/mat4` are 3D vectors and 4x4 matrices of `float`s
for games, graphics and CAD-style geometry; `std/vec3f` and `std/mat4f`
are the same modules with [`f32`](floats.md#f32-32-bit-floats) entries,
the width GPU buffers use. [`std/vec2`](#2d-vectors-and-projections)
is the 2D version, [`std/mat3`](#3x3-matrices) has 3x3 matrices and
[`std/quat`](#rotations-quaternions) holds rotations; [`std/geom`](#shapes-and-intersection-tests) has rays, boxes
and intersection tests, and [`std/bvh` and `std/grid3`](#finding-things-a-box-tree-and-a-grid)
find things among thousands. All have f32 twins. For algorithms that
break on a wrong sign, [`std/predicates`](#exact-predicates) answers
exactly, on integer coordinates, and
[`std/predicates_float`](#exact-predicates-on-floats) on floats. They are written in Tygin and verified by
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
printed and compared with `==` field by field (after `a == b` the
checker knows `a.x == b.x`). Their float fields
[carry their values](floats.md#float-fields-and-payloads) to the
checker, which is what lets contracts say `r.x == a.x + b.x`.

A `mat4` follows OpenGL's conventions: **column-major**, column vectors
(a point `p` is transformed as `m * p`), a right-handed world and
clip-space depth in -1..1 (0..1 in the
[`_zo` projections](#2d-vectors-and-projections)). Its four columns are `c0`..`c3`, so `m.c3.x`
is column 3, row 0 (GLM's `m[3][0]`): `c3` holds a translation. The
memory of a `mat4` is the `double[16]` that graphics APIs take, column
by column; a `mat4f` is the `float[16]` of `glUniformMatrix4fv`, so an
`extern fn` can hand one to C by value or as `&mat4f`.

`vec3f`, `vec4f` and `mat4f` are the same with `f32` fields; their
functions are named `vec3f_...` and `mat4f_...` and take `f32`s
(`vec3f_scale(v, 2.0f32)`). The f32 files are generated from the float
ones (`std/f32_test.go` checks that they match), so the two never drift
apart. Both may be imported into one program.

## Operators

The usual arithmetic is available as
[operators](ffi.md#operators-on-extern-structs), each a call of the
function beside it, with that function's contract:

| Operator | Function |
|---|---|
| `a + b`, `a - b`, `-v` (`vec2`, `vec3`) | `vec3_add`, `vec3_sub`, `vec3_neg` |
| `v * k`, `k * v` (a number `k`) | `vec3_scale`, `vec3_scale_left` |
| `a * b` (`mat4`) | `mat4_mul`: applies `b`, then `a` |
| `m * v` (a `vec4`) | `mat4_mul_vec4` |
| `a * b`, `m * v` (`mat3`, a `vec3`) | `mat3_mul`, `mat3_mul_vec3` |
| `a * b`, `-q` (`quat`) | `quat_mul`: turns by `b`, then by `a`; `quat_neg` |

```tygin
import "std/vec3"

fn step(p: vec3, v: vec3, dt: float) -> (next: vec3)
  ensures next.y == p.y + v.y * dt || is_nan(p.y + v.y * dt)
= p + v * dt

fn main() {
  println(step(vec3_zero(), vec3_new(1.0, 2.0, 0.0), 0.5));
}
```

The `f32` types have the same ones, with `f32` numbers (`v * 2.0f32`).
Products with several meanings have no operator: for two vectors write
`vec3_dot` or `vec3_cross`, for a `mat4` and a `vec3` `mat4_mul_point`
or `mat4_mul_dir`, for a `mat3` and a `vec2` `mat3_mul_point_2d` or
`mat3_mul_dir_2d`, for a quaternion and a vector `quat_rotate`.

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
checker knows nothing about (results of `sin`, a file's contents), and a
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
| `mat4_ortho`, `mat4_ortho_zo(left, right, bottom, top, near, far)`, `mat4_perspective_zo(fovy, aspect, near, far)` | [below](#2d-vectors-and-projections): the fixed entries, and the signs of the scales for sensible finite inputs |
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

## 2D vectors and projections

`import "std/vec2"` (f32: `std/vec2f`, names `vec2f_..`) is std/vec3 in two
dimensions: a copyable `vec2 { x, y }` with `vec2_new`, `_zero`, `_add`,
`_sub`, `_scale`, `_neg`, `_dot`, `_length2`, `_length`, `_distance`,
`_normalize`, `_try_normalize`, `_lerp`, `_min`, `_max`, `_clamp` and `_near`.
The contracts have the same shape: a component is the rounded result "unless
NaN", and finite inputs give exact equations.

Four functions are 2D only:

- `vec2_cross(a, b)` is `a.x * b.y - a.y * b.x`, twice the signed area of the
  triangle 0, a, b. It is positive when `b` is counter-clockwise of `a`.
- `vec2_perp(v)` is `(-y, x)`, a quarter turn counter-clockwise. It is exact.
- `vec2_rotate(v, angle)` turns `v` counter-clockwise by `angle` radians.
- `vec2_angle(v)` is `atan2(y, x)`: in `-pi()..pi()`, NaN exactly when a
  component is.

Besides `mat4_perspective`, `std/mat4` has three projections. `mat4_ortho(left, right, bottom, top, near, far)` is OpenGL's
`glOrtho` (depth -1..1). `mat4_ortho_zo` and `mat4_perspective_zo` map depth
to 0..1, as Vulkan, Direct3D, Metal and WebGPU do. All are right-handed, the
camera looks down -z, and `near` maps to the near end of the range. The y axis
is not flipped: for Vulkan, negate `c1.y` or flip the viewport.

The contracts state the exact zero and one entries. For finite `left < right`
(and likewise `bottom < top`, `near < far`) the scales are not NaN and have
the sign they should, `c0.x >= 0`, `c1.y >= 0`, `c2.z <= 0`.

```tygin
import "std/vec2"
import "std/vec3"
import "std/mat4"

// Twice the area of the triangle a, b, c: positive when counter-clockwise.
fn area2(a: vec2, b: vec2, c: vec2) -> float =
  vec2_cross(vec2_sub(b, a), vec2_sub(c, a))

// The depth of a point on the near plane in a 0..1 projection.
fn near_depth(near: float, far: float) -> float
  requires 0.0 < near && near < far && is_finite(far)
{
  let m = mat4_ortho_zo(-1.0, 1.0, -1.0, 1.0, near, far);
  match mat4_project(m, vec3_new(0.0, 0.0, -near)) {
    Some(p) => p.z,
    None => 0.0,
  }
}

fn main() {
  let a = vec2_new(0.0, 0.0);
  println(area2(a, vec2_new(4.0, 0.0), vec2_new(0.0, 3.0)));  // 12
  println(near_depth(1.0, 5.0));                              // 0
}
```

See [`examples/vec2.tgn`](../../examples/vec2.tgn) for a polygon area, a point-in-triangle test and the
corners of each view volume mapped to the corners of clip space.

## Rotations: quaternions

`std/quat` holds rotations as quaternions (`std/quatf` is the same with
`f32` components). A quaternion takes 4 numbers instead of a matrix's 9,
composes with fewer products, is easy to bring back to a rotation after
rounding errors add up, and can be interpolated.

```tygin
import "std/vec3"
import "std/mat4"
import "std/quat"

// The identity turns no vector: proved for every finite v.
fn unturned(v: vec3) -> (r: vec3)
  requires is_finite(v.x) && is_finite(v.y) && is_finite(v.z)
  ensures r.x == v.x
  ensures r.y == v.y
  ensures r.z == v.z
= quat_rotate(quat_identity(), v)

fn main() {
  let up = vec3_new(0.0, 0.0, 1.0);
  match quat_from_axis_angle(up, pi() / 2.0) {
    Some(q) => {
      let v = quat_rotate(q, vec3_new(1.0, 2.0, 3.0));
      println(f"({v.x:.3}, {v.y:.3}, {v.z:.3})");  // (-2.000, 1.000, 3.000)
      // Halfway there: an eighth of a turn.
      let half = quat_slerp(quat_identity(), q, 0.5);
      println(mat4_near(quat_to_mat4(half), mat4_rotation_z(pi() / 4.0), 1e-12));  // true
    }
    None => println("the axis has no direction"),
  }
}
```

The type is an extern struct, copied freely:

```tygin
extern struct quat {
  x: float,
  y: float,
  z: float,
  w: float,
}
```

The vector part comes first and the scalar part `w` last, the order of
glTF and most engines. Some libraries write `w` first: check before you
copy numbers. The rotation by `t` about the unit axis `n` is `(n * sin(t /
2), cos(t / 2))`, and `q` and `-q` are the same rotation.

Conventions are `std/mat4`'s: right-handed, and `quat_mul(a, b)` rotates
by `b` first, then by `a`, as `mat4_mul(a, b)` does.

| Function | Contract |
|---|---|
| `quat_new(x, y, z, w)`, `quat_identity()` | the components; the identity is `(0, 0, 0, 1)` |
| `quat_neg(q)`, `quat_conjugate(q)` | exact sign changes; the conjugate of a unit `q` is the rotation back |
| `quat_mul(a, b)` | each component is the rounded sum of the Hamilton product (unless NaN); so a finite `q` times the identity is `q`, on either side |
| `quat_dot(a, b)`, `quat_length2(q)`, `quat_length(q)` | the rounded sum of products; the lengths are `>= 0.0` unless a component is NaN |
| `quat_try_normalize(q)`, `quat_try_inverse(q)` | `option[quat]`: `Some` exactly when the squared length is `> 0.0` and finite, and then with no NaN |
| `quat_from_axis_angle(axis, angle)` | `option[quat]`: `Some` exactly when the angle is finite and the axis has a positive finite squared length (it need not be 1); then no NaN, and `w` in -1..1 |
| `quat_rotate(q, v)` | for a unit `q`; each component is stated, so the identity gives back a finite `v` exactly |
| `quat_nlerp(a, b, t)`, `quat_slerp(a, b, t)` | from `a` to `b` along the shorter arc, normalized; if `a` has no NaN, neither has the result, whatever `b` and `t` are |
| `quat_to_mat4(q)` | for a unit `q`; the bottom row and the last column are exactly `(0, 0, 0, 1)`, each other entry is stated, and the diagonal is `<= 1.0` (unless NaN) |
| `quat_from_mat4(m)` | `option[quat]`: no NaN in a `Some` |
| `quat_from_to(a, b)` | `option[quat]`: `None` when `a` or `b` is zero or not finite; no NaN in a `Some` |
| `quat_near(a, b, eps)` | every component within `eps` (false for NaN); tells `q` and `-q` apart |
| `quat_same_rotation(a, b, eps)` | `a` is near `b` or near `-b` |

What to know when using them:

- **Keep them at length 1.** `quat_rotate` and `quat_to_mat4` expect a
  unit quaternion and do not check it. The functions that build a rotation
  return one. Products drift slowly, so after many of them call
  `quat_try_normalize`.
- **`quat_slerp` or `quat_nlerp`.** Slerp turns at constant speed. Nlerp
  follows the same path, costs less, and is slower near the ends. For
  small angles they hardly differ: when the inputs are nearly equal, slerp
  is nlerp. Both return `a` when the result cannot be normalized. With
  unit inputs and `t` in 0..1 that does not happen; it takes a NaN, an
  infinity or a zero quaternion.
- **`quat_from_mat4`** reads the upper-left 3x3 block and ignores a
  translation. It is `None` when the block is not a rotation: it converts
  its answer back and compares, so a scale, a shear or a mirror image that
  moves an entry by more than 0.001 is noticed.
- **`quat_from_to`** takes the direction of `a` to the direction of `b` by
  the shortest way. For opposite directions there are many shortest ways,
  and it picks one half turn. Within 0.001 radians of opposite, it may turn
  up to 0.001 radians further than needed, but still arrives at `b`.

What is not proved: that a result has length 1, that `quat_rotate` keeps
lengths, and that products, matrices and rotated vectors agree with each
other. These need the values of products of unknown floats and of `sin`
and `cos`. [`examples/quat.tgn`](../../examples/quat.tgn) tests them
against `std/mat4` and known values, for both widths.

## 3x3 matrices

`std/mat3` (f32: `std/mat3f`) is for the cases where a `mat4` is too
much: a rotation or a scale without a translation, the matrix that
transforms normals, an inertia tensor, and 2D transforms.

```tygin
import "std/vec2"
import "std/vec3"
import "std/mat4"
import "std/mat3"

// A 2D translation moves a point by exactly its offsets: proved for
// every finite point and offset.
fn move_by(p: vec2, t: vec2) -> (r: vec2)
  requires is_finite(p.x) && is_finite(p.y) && is_finite(t.x) && is_finite(t.y)
  ensures r.x == p.x + t.x && r.y == p.y + t.y
= mat3_mul_point_2d(mat3_translation_2d(t), p)

fn main() {
  println(move_by(vec2_new(1.0, 2.0), vec2_new(0.5, 0.0)));
  // Scale, then turn, then move: read the product from right to left.
  let m = mat3_translation_2d(vec2_new(10.0, 20.0))
    * mat3_rotation_2d(pi() / 2.0) * mat3_scale_2d(vec2_new(2.0, 3.0));
  let p = mat3_mul_point_2d(m, vec2_new(1.0, 1.0));
  println(f"({p.x:.3}, {p.y:.3})");  // (7.000, 22.000)
  // Normals of a model that is stretched along x.
  match mat3_normal_matrix(mat4_scale(vec3_new(4.0, 1.0, 1.0))) {
    Some(n) => println(n * vec3_new(1.0, -1.0, 0.0)),  // (0.25, -1, 0)
    None => println("the model is flat"),
  }
}
```

The type is an extern struct, copied freely:

```tygin
extern struct mat3 {
  c0: vec3,
  c1: vec3,
  c2: vec3,
}
```

Conventions are `std/mat4`'s: column-major, column vectors, `a * b`
applies `b` first. `m.c2.x` is column 2, row 0.

**Memory.** A `mat3` is 9 doubles and a `mat3f` 9 floats with no padding:
the `float[9]` of `glUniformMatrix3fv`. A GPU uniform block (std140) is
different: it pads each column of a 3x3 matrix to 16 bytes. Put a `mat4f`
there (`mat3f_to_mat4` makes one).

| Function | Contract |
|---|---|
| `mat3_identity()`, `mat3_from_columns(c0, c1, c2)`, `mat3_scale(s)` | all 9 entries |
| `mat3_mul(a, b)`, `mat3_mul_vec3(m, v)` | each entry is the rounded dot product of a row and a column (unless NaN) |
| `mat3_transpose(a)` | `r.c0.y == a.c1.x` and so on (NaN entries aside) |
| `mat3_outer(a, b)` | `a * transpose(b)`: `r.c1.x` is the rounded `a.x * b.y`, and so on |
| `mat3_determinant(a)` | the rounded formula `dot(c0, cross(c1, c2))`, written out (unless NaN) |
| `mat3_inverse(a)` | `option[mat3]`: `Some` exactly when that determinant is not 0 and finite; the entries are not stated |
| `mat3_from_mat4(m)`, `mat3_to_mat4(a)` | the upper-left part of `m`; the `mat4` with `a` there and `(0, 0, 0, 1)` as last column and bottom row |
| `mat3_normal_matrix(m)` | `option[mat3]` from a `mat4`: the inverse transpose of its upper-left part, `Some` when `mat3_inverse` of that part is |
| `mat3_from_quat(q)` | for a unit `q`; each entry is stated, and the diagonal is `<= 1.0` (unless NaN) |
| `mat3_to_quat(a)` | `option[quat]`: `None` when `a` is not a rotation, as for `quat_from_mat4`; no NaN in a `Some` |
| `mat3_translation_2d(t)`, `mat3_scale_2d(s)` (a `vec2`) | all 9 entries |
| `mat3_rotation_2d(angle)` | the fixed entries, the shape of the rotation block and, for a finite angle, its entries in -1..1 |
| `mat3_mul_point_2d(m, p)`, `mat3_mul_dir_2d(m, d)` | each component is the rounded dot product with `(p.x, p.y, 1)`, `(d.x, d.y, 0)` |
| `mat3_near(a, b, eps)` | `r ==>` every entry within `eps` |

- **Normals.** When a model is scaled by different amounts along its axes,
  its own matrix tilts the normals. Use `mat3_normal_matrix`, and
  normalize the results: they are not of length 1.
- **Inertia.** The tensor of a point mass `m` at `p` is `m * (dot(p, p) *
  identity - outer(p, p))`; add the columns of the points' tensors.
- **The inverse of a rotation** is its transpose, which is cheaper.

[`examples/mat3.tgn`](../../examples/mat3.tgn) has each of these, with
tests against `std/mat4` and `std/quat`, and C code that reads the
entries.

## Shapes and intersection tests

`std/geom` has the shapes and queries that picking, collision and CAD
code need: rays, planes, axis-aligned boxes, spheres, triangles and
segments over `std/vec3`. `std/geomf` is the same for `f32`
(`ray3f`, `aabb3f_contains`, ...).

```tygin
import "std/vec3"
import "std/geom"

fn main() {
  let eye = vec3_new(0.0, 1.0, 5.0);
  let r = ray3 { origin: eye, dir: vec3_new(0.0, 0.0, -2.0) };
  let b = aabb3_new(vec3_new(-1.0, 0.0, -1.0), vec3_new(1.0, 2.0, 1.0));
  match ray3_hit_aabb(r, b) {
    Some(t) => {
      assert t >= 0.0 && is_finite(t);
      let p = ray3_at(r, t);
      println(f"box at t = {t}, z = {p.z}");  // box at t = 2.0, z = 1.0
    }
    None => println("no box"),
  }
  let a = vec3_new(-1.0, 0.0, 0.0);
  match ray3_hit_triangle(r, a, vec3_new(1.0, 0.0, 0.0), vec3_new(0.0, 2.0, 0.0)) {
    Some(h) => println(f"triangle at t = {h.t}, u = {h.u}, v = {h.v}"),
    None => println("no triangle"),
  }
}
```

The shapes are extern structs, copied freely and built with a literal:

| Type | Meaning |
|---|---|
| `ray3 { origin: vec3, dir: vec3 }` | the points `origin + t * dir` for `t >= 0`; `dir` need not have length 1, and `t` counts in lengths of `dir` |
| `plane3 { normal: vec3, d: float }` | the points `p` with `dot(normal, p) + d == 0` |
| `aabb3 { lo: vec3, hi: vec3 }` | the axis-aligned box `lo <= p <= hi`, faces included; with `lo > hi` or a NaN it contains nothing |
| `sphere3 { center: vec3, radius: float }` | a sphere |
| `ray3_tri_hit { t: float, u: float, v: float }` | a hit of a triangle `(a, b, c)` at `a * (1 - u - v) + b * u + c * v` |

Only `aabb3_from_points` has a precondition (`n > 0`). The other
functions take any floats. Where there may be no answer the result is an
`option`, and a ray hit's `t` is always finite and `>= 0.0`.

| Function | Contract |
|---|---|
| `ray3_at(r, t)` | each component is the rounded `origin.x + dir.x * t` (unless NaN) |
| `plane3_from_point_normal(p, normal)` | keeps `normal` as it is; `d` is the rounded `-dot(normal, p)` |
| `plane3_from_points(a, b, c)` | `option[plane3]`: in a `Some` the normal has no NaN and `d` is finite; `None` for collinear points (tested, not in the contract). `a`, `b`, `c` run counterclockwise seen from the side the normal points to |
| `plane3_distance(p, point)` | the rounded `dot(normal, point) + d`: the signed distance when the normal has length 1 |
| `aabb3_new(a, b)` | the box with opposite corners `a` and `b`, in any order; it contains both (where neither is NaN) |
| `aabb3_from_points(a)` | **requires** `n > 0`; `lo <= hi` in each component, or both are NaN |
| `aabb3_expand(b, p)` | contains `p` where `p` is not NaN, and all that `b` contained |
| `aabb3_union(a, b)` | reaches as far as both boxes |
| `aabb3_contains(b, p)` | exactly `b.lo.x <= p.x && p.x <= b.hi.x && ...` |
| `aabb3_overlaps(a, b)` | exactly `a.lo.x <= b.hi.x && b.lo.x <= a.hi.x && ...`; boxes that touch overlap |
| `aabb3_center(b)` | in the box, for a finite box with `lo <= hi` |
| `aabb3_size(b)` | the rounded `hi - lo`; `>= 0.0` for `lo <= hi` (unless NaN) |
| `aabb3_closest(b, p)` | in the box whatever `p` is, for `lo <= hi`; `p` itself where it is inside |
| `segment3_closest(a, b, p)` | between `a` and `b` in every component |
| `ray3_hit_plane(r, p)` | `option[float]`; `None` when `dot(normal, dir)` is 0 (parallel, also in the plane) |
| `ray3_hit_aabb(r, b)` | `option[float]`: where the ray enters, or exactly `0.0` from inside (for a finite ray). `None` is proved for a ray that starts past the box and points away from it or along it. `t` is not before the entry into any of the three slabs and not after the exit, as the rounded quotients `(lo.x - origin.x) / dir.x` say |
| `ray3_hit_sphere(r, s)` | `option[float]`: the smallest `t >= 0.0` on the surface; from inside, where the ray leaves |
| `ray3_hit_triangle(r, a, b, c)` | `option[ray3_tri_hit]`, from either side: `u >= 0.0`, `v >= 0.0` and the rounded `u + v <= 1.0` |

A box test is built from comparisons, which are exact, so facts about it
hold for every float:

```tygin
import "std/vec3"
import "std/geom"

// A ray that starts above a box and runs level or upward misses it.
fn misses_below(r: ray3, b: aabb3)
  requires r.origin.y > b.hi.y && r.dir.y >= 0.0
{
  let hit = ray3_hit_aabb(r, b);
  assert hit == None;
}

// The point of a box closest to p is in the box, for every p.
fn snap(b: aabb3, p: vec3) -> vec3
  requires b.lo.x <= b.hi.x && b.lo.y <= b.hi.y && b.lo.z <= b.hi.z
{
  let q = aabb3_closest(b, p);
  let inside = aabb3_contains(b, q);
  assert inside;
  q
}
```

The usual slab method multiplies by `1 / dir.x`. For `dir.x == 0.0` and
an origin on a face that is `0 * inf`, a NaN, and the box is missed or
hit by accident. `ray3_hit_aabb` decides a zero component by comparing
and divides only by the others, so a ray along a face or an edge hits. A
NaN in the ray or the box, or an infinite `dir`, gives `None`.

Not proved, only tested: that the point at `t` lies on the plane, the
triangle or the sphere up to rounding, that no hit is missed, and that
`segment3_closest` is the closest point. A ray that grazes an edge may
go either way, so two triangles that share an edge can both miss it. The
tests for a parallel ray and for collinear points are exact comparisons
with 0: nearly parallel or nearly collinear inputs give an inexact
answer, not `None`. Squares of lengths that overflow or vanish give
`None` (`segment3_closest` gives `a`); with `f32` that is above about
`1e19` and below about `1e-23`, and `plane3f_from_points`, which squares
an area, needs edges between about `1e-11` and `1e9`.
[`examples/picking.tgn`](../../examples/picking.tgn) picks the nearest
of a few triangles and boxes, and checks the numbers on 2000 random rays.

## Finding things: a box tree and a grid

A loop over every triangle or every object is fine for a hundred of
them. Two modules find the few that matter among thousands:

| Module | Finds | Use it for |
|---|---|---|
| `std/bvh` | the boxes that a ray meets, a box overlaps or a point is in | picking and ray casts on a mesh, CAD queries: things of any size that stay, or move a little |
| `std/grid3` | the points within a radius of a place | neighbours and the broad phase of collisions: many things of similar size that move every frame |

`std/bvhf` and `std/grid3f` are the same for `f32`. Both hand out item
numbers, one per call, and the caller does the rest, with no callback.
A query is a *cursor*, a plain value: start one, and call `next` while
`c.left > 0`. `c.item` is the item found, or `-1` when there are no more.

```tygin
import "std/vec3"
import "std/geom"
import "std/bvh"

extern struct tri {
  a: vec3,
  b: vec3,
  c: vec3,
}

// The t at which r hits the nearest triangle, or infinity.
fn cast(tree: &bvh(n), mesh: &arr(tri, n), r: ray3) -> float {
  var best = 1.0 / 0.0;
  var c = bvh_start(tree);
  while c.left > 0 decreases c.left {
    c = bvh_ray_next(tree, c, r, best);  // only boxes entered at t <= best
    if c.item >= 0 {
      let s = mesh[c.item];  // proved: 0 <= c.item < n
      match ray3_hit_triangle(r, s.a, s.b, s.c) {
        Some(h) => {
          if h.t < best {
            best = h.t;  // a shorter ray from here on
          }
        }
        None => {}
      }
    }
  }
  best
}

fn main() {
  // A staircase of 1000 triangles, each 1 above the one before.
  let zero = vec3_zero();
  let mesh = arr_new(1000, tri { a: zero, b: zero, c: zero });
  let boxes = arr_new(1000, aabb3 { lo: zero, hi: zero });
  for i in 0..1000 {
    let a = vec3_new(to_float(i), to_float(i), 0.0);
    let b = vec3_add(a, vec3_new(2.0, 0.0, 0.0));
    let c = vec3_add(a, vec3_new(0.0, 0.0, 2.0));
    mesh[i] = tri { a: a, b: b, c: c };
    boxes[i] = aabb3_expand(aabb3_new(a, b), c);
  }
  let tree = bvh_new(boxes);
  let down = ray3 { origin: vec3_new(500.5, 2000.0, 0.5), dir: vec3_new(0.0, -1.0, 0.0) };
  println(cast(tree, mesh, down));  // 1.5e+03
  free(tree);
  free(boxes);
  free(mesh);
}
```

No invariant is needed: that `c.item < n` and that `c.left` falls are in
the contract of each `next`. To use `c.item` after the loop, keep it in a
`var` with an invariant, as `pick_tri` in
[`examples/spatial.tgn`](../../examples/spatial.tgn) does.

| Function of `std/bvh` | Meaning |
|---|---|
| `bvh_new(boxes)` | the tree `bvh(n)` over `boxes: &arr(aabb3, n)`, which it copies. **Requires** `n <= 2^44`; `n == 0` is fine. O(n log n) for every input. Free it when done |
| `bvh_refit(tree, boxes)` | new boxes for the same items, in O(n): right however far they moved, but queries get slower as neighbours drift apart |
| `bvh_start(tree)` | the cursor of a new query |
| `bvh_ray_next(tree, c, r, limit)` | the next item whose box `r` enters at some `t <= limit`, as `ray3_hit_aabb` says; that `t` is `c.t`, proved finite, `>= 0.0` and `<= limit`. The nearer half of the tree comes first, but the items are not sorted by `t` |
| `bvh_box_next(tree, c, q)` | the next item whose box overlaps `q`, as `aabb3_overlaps` says |
| `bvh_point_next(tree, c, p)` | the next item whose box contains `p`, as `aabb3_contains` says |

The grid sorts the points into cells. The caller gives the box in which
the points are expected and the size of a cell, best about the radius of
the queries:

```tygin
import "std/vec3"
import "std/geom"
import "std/grid3"

// The pairs of balls of the given radius that touch, each pair once.
fn touching(centers: &arr(vec3, n), world: aabb3, radius: float) -> int
  requires n <= 100_000 && radius > 0.1 && radius < 100.0
{
  let grid = grid3_new(centers, world, 2.0 * radius);
  var pairs = 0;
  for i in 0..n invariant 0 <= pairs && pairs <= i * 100_000 {
    var c = grid3_near(grid, centers[i], 2.0 * radius);
    var mine = 0;
    while c.left > 0 && mine < 100_000
      invariant 0 <= mine && mine <= 100_000
      decreases c.left
    {
      c = grid3_next(grid, c);
      if c.item > i {  // c.item < n: centers[c.item] is in bounds
        mine = mine + 1;
      }
    }
    pairs = pairs + mine;
  }
  free(grid);
  pairs
}

fn main() {
  let centers = arr_new(50, vec3_zero());
  for i in 0..50 {
    centers[i] = vec3_new(to_float(i) * 1.5, 0.0, 0.0);
  }
  let world = aabb3 { lo: vec3_zero(), hi: vec3_new(20.0, 10.0, 10.0) };
  println(touching(centers, world, 1.0));  // 49, also outside the world
  free(centers);
}
```

| Function of `std/grid3` | Meaning |
|---|---|
| `grid3_new(points, bounds, cell)` | the grid over `points: &arr(vec3, n)`, which it copies, in O(n). **Requires** `cell > 0.0` and `n <= 2^44` |
| `grid3_near(grid, p, radius)` | the cursor of a query for the points within `radius` of `p`, the distance itself included |
| `grid3_next(grid, c)` | the next point; its squared distance from `p` is `c.d2`, proved finite, `>= 0.0` and `<= radius * radius` |

A grid's type is `grid3(n, nx, ny, nz)`, with the number of cells along
each axis; a parameter `grid: &grid3(n, nx, ny, nz)` takes any grid and
names its `n`. The rules for odd input:

- A point outside `bounds` is kept, in the cell at the border nearest to
  it, and found like every other point. Many of them only make queries
  slower.
- A point with a NaN is never found, and a NaN in `p` or a negative or
  NaN `radius` finds nothing. Neither does a pair whose squared distance
  overflows.
- There are at most `4 * n + 64` cells and at most `2^20` along an axis.
  Where `bounds` needs more, the cells are made larger (`grid.cell` is the
  size used). An axis on which `bounds` is empty, infinite or NaN gets one
  cell.
- A box that is empty or has a NaN stays an item of a tree, is found only
  where the query's own test accepts it, and does not disturb the others.

Proved, with no assumption: every item number is in `0..n`; building and
queries stay in bounds and end, for every input; the conversion of
coordinates to cell numbers is safe for every float. A cursor is checked
when it is used, so one kept from another tree or made by hand may miss
items but cannot do harm.

Not proved, but tested against a loop over all items (random and tied
input, flat and broken boxes, rays along faces and at corners, points on
the borders of cells): that a query finds every item its test accepts,
once. Note what that test is for a mesh: the ray must meet the
triangle's *box*. At the very edge of a triangle `ray3_hit_triangle` may
round to a hit where `ray3_hit_aabb` rounds to a miss; make the boxes a
little larger if that matters.

The tree splits at the median of the box centers. That is quick to build
and never deep, but for a mesh of very large and very small triangles a
tree built by surface area would answer faster. On one core of a Ryzen
5950X, `tygin bench examples/spatial.tgn` gives for 10,000 items (time
per call, the making of the input subtracted):

| | Index | Loop over all |
|---|---|---|
| build the tree | 2.8 ms | |
| pick a triangle | 0.9 us | 410 us |
| build the grid | 0.4 ms | |
| neighbours of a point (about 5) | 0.25 us | 6.6 us |

## Exact predicates

Triangulation, clipping, meshing and booleans branch on signs: on which
side of a line is a point, is it inside a circle? With floats the answer
near zero is a guess, and two guesses can contradict each other: the
algorithm then loops for ever or builds a broken mesh. `std/predicates`
takes `int` coordinates, computes in
[`i128`](overflow.md#i128-signed-128-bit-integers) and returns the exact
value, so every sign is right.

```tygin
import "std/predicates"

// Snaps a coordinate to a grid of 1/1000 (micrometres, say): the only
// rounding there is.
fn snap(x: float) -> int = to_int(round(x * 1000.0))

fn side(ax: int, ay: int, bx: int, by: int, px: int, py: int) -> str
  requires coord_in(ax, ORIENT2D_MAX) && coord_in(ay, ORIENT2D_MAX)
  requires coord_in(bx, ORIENT2D_MAX) && coord_in(by, ORIENT2D_MAX)
  requires coord_in(px, ORIENT2D_MAX) && coord_in(py, ORIENT2D_MAX)
{
  let d = orient2d(ax, ay, bx, by, px, py);
  if d > 0 { "left" } else if d < 0 { "right" } else { "on the line" }
}

fn main() {
  let x = snap(0.3);
  let y = snap(0.1 + 0.2);
  if coord_ok(x, ORIENT2D_MAX) && coord_ok(y, ORIENT2D_MAX) {
    println(side(0, 0, 1000, 1000, x, y));  // on the line
  }
}
```

| Function | Value | Coordinates |
|---|---|---|
| `orient2d(ax, ay, bx, by, cx, cy)` | twice the signed area of a b c: `> 0` when they turn counterclockwise (c is left of the line from a to b), `0` when they are on one line | `ORIENT2D_MAX`, ±2^61 |
| `incircle(ax, ay, bx, by, cx, cy, dx, dy)` | `> 0` when d is inside the circle through a, b, c, `0` on it; for a, b, c counterclockwise | `INCIRCLE_MAX`, ±2^29 |
| `orient3d(a, b, c, d)`, as 12 ints | six times the signed volume: `> 0` when d is below the plane through a, b, c, which turn counterclockwise seen from above | `ORIENT3D_MAX`, ±2^40 |
| `insphere(a, b, c, d, e)`, as 15 ints | `> 0` when e is inside the sphere through a, b, c, d, `0` on it; for `orient3d(a, b, c, d) > 0` | `INSPHERE_MAX`, ±2^23 |
| `segments_cross(ax, ay, bx, by, cx, cy, dx, dy)` | do the segments a b and c d share a point (ends and overlaps count)? | `ORIENT2D_MAX` |
| `point_in_triangle(px, py, ax, ay, bx, by, cx, cy)` | is p in the triangle, edges included? Either turning direction | `ORIENT2D_MAX` |
| `coord_ok(x, m)` | is `x` in `-m..m`? For testing input; contracts say `coord_in(x, m)` | any |

`incircle` and `insphere` change sign when their first points turn the
other way, as their determinants do.

- **The limits** keep every value within 128 bits and are proved at each
  call. As lengths: 2^40 nanometres are 1.1 km, 2^29 micrometres 537 m,
  2^23 tenths of a millimetre 838 m.
- **The contracts are the formulas**, over the integers:
  `ensures d == orient2d_det(ax, ay, bx, by, cx, cy)`, where
  `orient2d_det` is `(bx - ax) * (cy - ay) - (by - ay) * (cx - ax)`, and
  likewise `orient3d_det`, `incircle_det` and `insphere_det`.
  `orient3d_det` is [opaque](specs.md#opaque-spec-fns): a proof that needs
  its formula says `reveal orient3d_det;`.
- **Not proved**: what a determinant means (that its sign is the side or
  the inside) is geometry, not arithmetic. It is tested, and the values
  were compared with Python's integers on random and extreme input.
- **Snapping moves points**, by at most half a grid step, so it can turn
  a thin triangle over once. Snap first and only then build anything on
  the points. Where the points must stay as they are, use
  [`std/predicates_float`](#exact-predicates-on-floats).
- **Your own predicate** of degree 4 or more: give the coordinate
  differences to a helper function with stated bounds, as `incircle` does.
  Over the coordinates themselves the solver runs out of time.

[examples/delaunay.tgn](../../examples/delaunay.tgn) triangulates points
of a grid, where many lie on one line or on one circle.

### Exact predicates on floats

`std/predicates_float` answers the same questions for `float` coordinates
as they are, such as an imported file's. It returns the sign (`1`, `0` or
`-1`) of the exact value, with no rounding anywhere:

```tygin
import "std/predicates_float"

fn main() {
  // As floats, (0.3, 0.1 + 0.2) is just above the line y = x.
  println(orient2d_sign(0.0, 0.0, 1.0, 1.0, 0.3, 0.1 + 0.2));  // 1
  println(orient2d_sign(0.0, 0.0, 1.0, 1.0, 0.3, 0.3));        // 0

  // A coordinate from outside is tested first: it may be NaN.
  let x = to_float(read_int()) * 0.1;
  if float_coord_ok(x) {
    println(incircle_sign(1.0, 0.0, 0.0, 1.0, -1.0, 0.0, x, 0.0));
  }
}
```

| Function | Result |
|---|---|
| `orient2d_sign`, `incircle_sign`, `orient3d_sign`, `insphere_sign` | the sign of the value in the table above, for the same points in the same order |
| `segments_cross_float`, `point_in_triangle_float` | as `segments_cross` and `point_in_triangle` |
| `float_coord_ok(x)` | is `x` a coordinate these functions take? Contracts say `float_coord(x)` |

- **Limits**: a coordinate is 0 or of a size from `1e-45` to `1e45`. Every
  finite f32 is (convert it with `to_float`, which is exact). Inside the
  limits nothing overflows or is lost below the smallest float.
- **How it works**: the value is computed with floats, together with a
  bound on its error. If the value is larger than the bound, its sign is
  the answer, which is nearly always. Otherwise it is computed again
  without rounding, as a sum of floats.
- **The contracts** state the sign over [exact reals](floats.md#exact-values-real):
  `ensures is_sign(s, orient2d_exact(ax, ay, bx, by, cx, cy))`.
- **Proved**: that the first step's answer is the sign of the exact value,
  for every input within the limits, from the rules of rounding; and that
  all of it is memory safe.
- **Trusted**: that the second step, which adds without rounding, gives the
  sign (its four functions are [`trusted fn`](gradual.md)s). It was
  compared with Python's exact fractions, on its own and as part of the
  whole, on random, nearly degenerate and extreme input.
- **Speed**: an answer of the first step takes nanoseconds. One of the
  second takes much longer (table below), and allocates. Data with very
  many points exactly on one line or plane is better snapped to a grid for
  `std/predicates`, whose cost is always the same.

| gcc -O2, one desktop core | Points anywhere | On one line, circle or plane | Exact path, coordinates with 53 random bits |
|---|---|---|---|
| `orient2d_sign` | 6 ns | 0.2 µs | 0.2 µs |
| `incircle_sign` | 17 ns | 0.7 µs | 5 µs |
| `orient3d_sign` | 16 ns | 0.4 µs | 2 µs |
| `insphere_sign` | 44 ns | 1.4 µs | 16 µs |

Coordinates of very different sizes make the exact sums longer: an
`insphere_sign` that mixes 1e-44 and 1e40 took 0.16 ms.

[examples/hull.tgn](../../examples/hull.tgn) finds the hull of points
computed to be on a line, where a rounded test gets two signs in three
wrong.

## Meshes: vertex and index buffers

An `arr(vec3f, n)` is a vertex buffer and an `arr(u32, n)` an index
buffer, as a GPU takes them. Put both in a record whose invariant says
that every index names a vertex: then `m.verts[m.idx[k]]` is proved in
bounds, with no check at run time, and each write to `m.idx` proves the
invariant again. [`examples/mesh.tgn`](../../examples/mesh.tgn) does
this, and has `indices_fit`, which checks indices that come from a file.

## A whole program: a mesh written as STL

[`apps/mesh_stl.tgn`](../../apps/mesh_stl.tgn) builds a box and a torus as
indexed triangle meshes (`arr(vec3f, nv)` and `arr(u32, ni)`, with the
invariant that every index names a vertex), moves the torus with a
`mat4f`, computes normals, bounds, area and volume, writes a binary STL
file and reads it back. Proved: every index and every byte offset is in
bounds, the file has `84 + 50 * triangles` bytes and stores that count,
nothing overflows, and a file is accepted only if its size fits its
count. Tested, not proved: the shapes are closed and turned outward, and
area and volume are close to the formulas. Run it with a path to keep
the file: `tygin run apps/mesh_stl.tgn -- ring.stl`.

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
  test, not a proof, for matrices, quaternions and `vec2_rotate` alike. A projection's focal length is unknown.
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
