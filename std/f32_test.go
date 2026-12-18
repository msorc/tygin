package std

import (
	"os"
	"regexp"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/format"
)

// The f32 geometry modules are generated from the float ones, so that
// the two widths never drift apart: vec3f and mat4f are separate types
// with the same code. A generic vec3[T] could not replace them, since
// float literals have one width (see DESIGN.md, Geometry).
// TestF32Twins checks that each generated file is up to date;
// TYGIN_UPDATE_STD=1 go test ./std rewrites them.

type f32Twin struct {
	src, dst string
	header   string // replaces the source's leading comment block
}

var f32Twins = []f32Twin{
	{"vec3.tgn", "vec3f.tgn", `// 3D vectors of f32s (C floats, the width of GPU vertex buffers) for
// games and geometry: std/vec3 with f32 components. A vec3f is an
// extern struct { x, y, z } of C floats: a plain value, copied freely
// (no free), with C's layout (an arr(vec3f, n) is a C array of 'struct
// { float x, y, z; }'). The functions and their contracts are std/vec3's
// with vec3f_ names and f32 literals; see std/vec3.tgn for what is and
// is not proved. f32 rounding is binary32's, so a sum overflows to inf
// above 3.4e38.
`},
	{"vec2.tgn", "vec2f.tgn", `// 2D vectors of f32s (C floats) for games and geometry: std/vec2 with
// f32 components. A vec2f is an extern struct { x, y } of C floats: a
// plain value, copied freely (no free), with C's layout. The functions
// and their contracts are std/vec2's with vec2f_ names and f32 literals;
// see std/vec2.tgn for what is and is not proved. The bound of
// vec2f_angle is to_f32(pi()), as for atan2.
`},
	{"mat4.tgn", "mat4f.tgn", `// 4x4 matrices of f32s for 3D transforms: std/mat4 with f32 entries,
// in OpenGL's conventions (column-major, column vectors, right-handed,
// clip-space depth in -1..1, except 0..1 in the _zo functions). A mat4f
// is an extern struct of four columns c0..c3, each a vec4f { x, y, z, w }
// of C floats, so its memory is the 'float[16]' that glUniformMatrix4fv
// and Vulkan uniform buffers take. The functions and their contracts are
// std/mat4's with mat4f_ and vec4f_ names and f32 literals; see
// std/mat4.tgn for what is and is not proved.
`},
	{"mat3.tgn", "mat3f.tgn", `// 3x3 matrices of f32s: std/mat3 with f32 entries (column-major, column
// vectors). A mat3f is an extern struct of three columns c0..c2, each a
// vec3f { x, y, z } of C floats, so its memory is the 'float[9]' that
// glUniformMatrix3fv takes. A uniform block (std140) pads each column to
// 16 bytes: put a mat4f there. The functions and their contracts are
// std/mat3's with mat3f_ names, on vec2f, vec3f, mat4f, quatf and f32
// literals; see std/mat3.tgn for what is and is not proved.
`},
	{"geom.tgn", "geomf.tgn", `// Shapes and intersection tests over std/vec3f, for picking, collision
// and CAD queries: std/geom with f32 components (ray3f, plane3f, aabb3f,
// sphere3f, ray3f_tri_hit, and segment3f_closest). The functions and
// their contracts are std/geom's with an f after the type's name and f32
// literals; see std/geom.tgn for what is and is not proved. Squared
// lengths overflow above about 1e19 and vanish below about 1e-23, so
// very large or small shapes have no hits; scale them, or use std/geom.
`},
	{"bvh.tgn", "bvhf.tgn", `// A bounding volume hierarchy over n boxes of f32s, for picking, ray
// casts and overlap queries: std/bvh on std/geomf's aabb3f and ray3f.
// The functions and their contracts are std/bvh's with bvhf_ names; see
// std/bvh.tgn for how to use them and for what is and is not proved.
`},
	{"grid3.tgn", "grid3f.tgn", `// A uniform grid over n points of f32s, for what is within a radius of a
// place: std/grid3 on std/vec3f. The functions and their contracts are
// std/grid3's with grid3f_ names; see std/grid3.tgn for how to use them,
// for the rule for points outside the box and for what is and is not
// proved. Squares of differences below about 1e-23 vanish, so scale
// coordinates that small, or use std/grid3.
`},
	{"math.tgn", "mathf.tgn", `// Math functions of libm beyond the built-ins on f32s: std/math with an f
// after each name (acosf, hypotf, ...), computed by libm's float
// functions. The contracts are std/math's, with one difference: the
// bound pi is to_f32(pi()), the nearest f32, which is slightly above pi
// and is what glibc's acosf(-1.0f32) returns (macOS: the f32 below).
`},
	{"quat.tgn", "quatf.tgn", `// Rotations in 3D as quaternions of f32s: std/quat with f32 components.
// A quatf is an extern struct { x, y, z, w } of C floats, the scalar part
// last: the 'float[4]' of a glTF rotation or a shader's vec4. The
// functions and their contracts are std/quat's with quatf_ names, on
// vec3f, mat4f and f32 literals; see std/quat.tgn for the conventions and
// for what is and is not proved.
`},
}

var (
	f32Word  = regexp.MustCompile(`\bfloat\b`)
	f32Lit   = regexp.MustCompile(`\b[0-9][0-9_]*\.[0-9][0-9_]*([eE][-+]?[0-9]+)?\b`)
	f32Names = regexp.MustCompile(`\b(vec2|vec3|vec4|mat3|mat4|quat|ray3|plane3|aabb3|sphere3|segment3|bvh|grid3)(\b|_)`)
	// std/math's functions, their C symbols, and the double pi().
	f32Math = regexp.MustCompile(`\b(math_c_)?(acos|asin|atan|hypot|cbrt|fmod|trunc)\b`)
	f32Pi   = regexp.MustCompile(`\bpi\(\)`)
)

const f32Generated = "// Code generated from std/%s by TestF32Twins (std/f32_test.go): DO NOT EDIT.\n// Change the source file, then run: TYGIN_UPDATE_STD=1 go test ./std\n//\n"

// f32Of turns a float module into its f32 twin: the leading comment
// block becomes header, 'float' becomes 'f32', float literals get the
// f32 suffix, and the names in f32Names (and their 'name_' functions and
// imports) get an 'f', as do std/math's functions in
// math.tgn and in files that import it. The result is formatted.
func f32Of(t *testing.T, tw f32Twin, src string) string {
	t.Helper()
	body := src
	for strings.HasPrefix(body, "//") {
		i := strings.IndexByte(body, '\n')
		if i < 0 {
			t.Fatalf("%s: only a comment", tw.src)
		}
		body = body[i+1:]
	}
	body = f32Word.ReplaceAllString(body, "f32")
	body = f32Lit.ReplaceAllString(body, "${0}f32")
	body = f32Names.ReplaceAllString(body, "${1}f${2}")
	body = strings.ReplaceAll(body, `import "geom"`, `import "geomf"`)
	if tw.src == "math.tgn" || strings.Contains(src, "\nimport \"math\"\n") {
		body = strings.ReplaceAll(body, `import "math"`, `import "mathf"`)
		body = f32Math.ReplaceAllString(body, "${0}f")
		body = strings.ReplaceAll(body, "math_clamp", "math_clampf")
	}
	body = f32Pi.ReplaceAllString(body, "to_f32(pi())")
	out := strings.Replace(f32Generated, "%s", tw.src, 1) + tw.header + body
	formatted, err := format.Source(tw.dst, out)
	if err != nil {
		t.Fatalf("%s: generated code does not parse: %v", tw.dst, err)
	}
	return formatted
}

func TestF32Twins(t *testing.T) {
	update := os.Getenv("TYGIN_UPDATE_STD") == "1"
	for _, tw := range f32Twins {
		src, err := os.ReadFile(tw.src)
		if err != nil {
			t.Fatal(err)
		}
		want := f32Of(t, tw, string(src))
		if update {
			if err := os.WriteFile(tw.dst, []byte(want), 0o644); err != nil {
				t.Fatal(err)
			}
			continue
		}
		got, err := os.ReadFile(tw.dst)
		if err != nil {
			t.Fatalf("%v (run TYGIN_UPDATE_STD=1 go test ./std)", err)
		}
		if string(got) != want {
			t.Errorf("std/%s is not what std/%s generates: change std/%s, then run TYGIN_UPDATE_STD=1 go test ./std", tw.dst, tw.src, tw.src)
		}
	}
}
