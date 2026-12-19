# Geometry: vectors and matrices

`std/vec3` and `std/mat4` are copyable
extern structs (no `free`): `vec3 { x, y, z }` and a column-major
OpenGL-style `mat4 { c0, c1, c2, c3 }` of `vec4` columns (`m.c3.x` is
the x translation); `std/vec3f`/`std/mat4f` are the same with `f32`
(`vec3f_add`, `mat4f_mul`, literals `1.0f32`). Each function's
`ensures` states every component as the rounded result unless it is
NaN (`r.x == a.x + b.x || is_nan(a.x + b.x)`), with no `requires` on the
inputs: put `is_finite` on your own function's inputs and you get the
plain equations. `vec3_normalize` requires a positive, finite squared
length (test `vec3_length2(v)` first, or use `vec3_try_normalize` ->
`option[vec3]`). Rotation entries of a finite angle are in -1..1
(`fabs(r.c1.y) <= 1.0`), and `mat4_perspective`'s `c2.z`, `c3.z` are
`<= 0.0` for `0.0 < near < far`; unit length, rotations' trigonometry
and inverses are not proved (test them with `vec3_near`/`mat4_near` in `test fn`s).
In code write operators: `p + v * dt`, `a - b`, `-v`, `2.0 * v` (vec2,
vec3), `m1 * m2`, `m * vec4` (mat4), `m * vec3` (mat3),
`q1 * q2`, `-q` (quat); each is the named function's call. No `v * v` (use `vec3_dot`/`vec3_cross`) and no
`mat4 * vec3` (`mat4_mul_point`/`_dir`); contracts name the fields.
`std/vec2` and `std/quat` (f32: `std/vec2f`, `std/quatf`) follow the same
rules; compare rotations with `quat_same_rotation`, since `q` and `-q`
are the same one. `std/mat3` (f32: `std/mat3f`) has 3x3 matrices of `vec3`
columns: `mat3_normal_matrix(model)` for normals (an `option`; normalize
the results), `mat3_outer` for inertia tensors, and 2D transforms,
`mat3_translation_2d(t) * mat3_rotation_2d(a) * mat3_scale_2d(s)` applied
with `mat3_mul_point_2d`; `mat3_inverse` is `Some` exactly when the
determinant is not 0 and finite. A `mat3f` is
`float[9]` with no padding; in a std140 uniform block use a `mat4f`.
`std/geom` has rays, planes, boxes, spheres and their
intersection tests. With thousands of triangles or points use `std/bvh` (a tree of boxes) or
`std/grid3` (a grid). Where a wrong sign breaks the algorithm use
`std/predicates` on integer coordinates and keep
`forall k :: 0 <= k && k < n ==> coord_in(x[k], INCIRCLE_MAX)` for the
points. For floats that must stay
as they are use `std/predicates_float`: keep the
points in records with `requires float_coord(x) && float_coord(y)`.

```tygin
import "std/vec3"
import "std/mat4"

// Proved for every finite input, rounding included.
fn translate(p: vec3, t: vec3) -> (r: vec3)
  requires is_finite(p.x) && is_finite(p.y) && is_finite(p.z)
  requires is_finite(t.x) && is_finite(t.y) && is_finite(t.z)
  ensures r.x == p.x + t.x && r.y == p.y + t.y && r.z == p.z + t.z
= mat4_mul_point(mat4_translation(t), p)

// The clamp keeps the result in the box whatever the inputs (NaN too).
fn step(pos: vec3, vel: vec3, dt: float) -> (r: vec3)
  ensures -10.0 <= r.x && r.x <= 10.0 && 0.0 <= r.y && r.y <= 5.0
{
  let lo = vec3 { x: -10.0, y: 0.0, z: -10.0 };
  let hi = vec3 { x: 10.0, y: 5.0, z: 10.0 };
  vec3_clamp(vec3_add(pos, vec3_scale(vel, dt)), lo, hi)
}

fn main() {
  let p = translate(vec3_new(1.0, 2.0, 3.0), vec3_new(0.5, 0.5, 0.5));
  assert p.x == 1.5;
  let q = step(p, vec3_new(100.0, 0.0, 0.0), 1.0);
  println(q);  // vec3 { x: 10.0, y: 2.5, z: 3.5 }
  match vec3_try_normalize(vec3_sub(q, p)) {
    Some(d) => println(f"{d.x}"),  // 1.0
    None => println("no direction"),
  }
}
```

A `mat4_mul` gives the caller 16 entry equations. Later proofs about
unrelated values (indices, counters, other floats) skip them and stay
fast; proofs about its operands or result carry all of them and take
seconds. So assert what you need about the operands before the product,
and keep code that reasons about matrix entries in small functions.

## Finding the functions, and idioms

Names are listed with their contracts by `tygin doc std/mat4` and so on:

- `std/vec2`, `vec3`: `_add`, `_sub`, `_scale`, `_dot`, `_cross` (a number in
  2D), `_length`, `_lerp`, `_clamp`, `_near`, `_normalize`, `_try_normalize`;
  2D also `vec2_perp`, `_rotate`, `_angle`.
- `std/mat4`: `mat4_translation`, `_scale`, `_rotation_x/y/z`, `_perspective`,
  `_ortho` (`_zo`: depth 0..1 for Vulkan, D3D, Metal), `_look_at` and
  `_inverse` (options), `_mul_point`, `_mul_dir`. `std/mat3`: `_from_columns`,
  `_transpose`, `_determinant`, `_from_mat4`, `_from_quat`, `_to_quat`.
- `std/quat`, `quat { x, y, z, w }` with `w` last: `quat_from_axis_angle`,
  `quat_from_to`, `quat_from_mat4` (options), `quat_mul(a, b)` (b first),
  `quat_rotate`, `quat_slerp`, `quat_to_mat4`.
- `std/geom`: `ray3 { origin, dir }`, `plane3`, `aabb3 { lo, hi }`, `sphere3`;
  `ray3_hit_plane`/`_aabb`/`_sphere` (`option[float]`, finite, `>= 0.0`),
  `ray3_hit_triangle`, `aabb3_contains`/`_overlaps`/`_expand`/`_closest`.
- Many items: `std/bvh`: `let tree = bvh_new(boxes); var c = bvh_start(tree);
  while c.left > 0 decreases c.left { c = bvh_ray_next(tree, c, r, best); if
  c.item >= 0 { .. } }`, also `bvh_box_next`, `bvh_point_next`, `bvh_refit`.
  `std/grid3`: `grid3_new(points, bounds, cell)`, `grid3_near(grid, p,
  radius)`, `grid3_next(grid, c)`. `c.item < n` is proved, no invariant needed.
- Exact signs (triangulation, clipping): `std/predicates` on `int` coordinates,
  float input snapped once with `to_int(round(x * scale))`: `orient2d(ax, ay,
  bx, by, cx, cy) > 0` (c left of a b), `incircle(.., dx, dy) > 0` (d inside, a
  b c counterclockwise), `orient3d`, `insphere`, `segments_cross`,
  `point_in_triangle`; i128 results; each needs `coord_in(x, ORIENT2D_MAX)`
  (`INCIRCLE_MAX`, ..), tested with `coord_ok(x, m)`.
- Floats that must not move: `std/predicates_float`, `orient2d_sign(ax, ..)`
  (1, 0, -1; also `incircle_sign`, ..), each coordinate `float_coord(x)`,
  tested with `float_coord_ok(x)`; keep them in records with that as their
  invariant, or in float arrays with a `forall` about them.
- A mesh record with `idx: arr(u32, ni)` and `requires (forall k :: 0 <= k && k
  < ni ==> idx[k] < nv)` makes `m.verts[m.idx[k]]` proved.
