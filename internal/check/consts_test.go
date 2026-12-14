package check

import (
	"math"
	"strings"
	"testing"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/syntax"
)

// constOf expands 'const X = src' and returns the literal a use of X
// becomes, or the first error.
func constOf(t *testing.T, decl string) (syntax.Expr, *diag.Error) {
	t.Helper()
	prog, err := syntax.Parse(decl + "\nfn f() -> int = X\n")
	if err != nil {
		t.Fatalf("%s: %v", decl, err)
	}
	var first *diag.Error
	expandConsts(prog, func(f func()) {
		defer func() {
			if r := recover(); r != nil {
				fl, ok := r.(fail)
				if !ok {
					panic(r)
				}
				if first == nil {
					first = fl.err
				}
			}
		}()
		f()
	})
	return prog.Decls[0].Body, first
}

func TestConstValues(t *testing.T) {
	for _, c := range []struct {
		decl string
		want syntax.Expr
	}{
		{"const X = 7 / -2", &syntax.IntE{Val: -3}},
		{"const X = -7 % 4", &syntax.IntE{Val: -3}},
		{"const X = -7 >> 1", &syntax.IntE{Val: -4}},
		{"const X = ~5 & 0xff | 1 << 9 ^ 3", &syntax.IntE{Val: (^5 & 0xff) | (1<<9 ^ 3)}},
		{"const X = 9223372036854775807 + 1 - 1", &syntax.IntE{Val: math.MaxInt64}},
		{"const X = -9223372036854775807 - 1", &syntax.IntE{Val: math.MinInt64}},
		{"const X: i16 = -32768", &syntax.IntE{Val: -32768, Type: "i16"}},
		{"const X: u64 = ~0", &syntax.IntE{Val: -1, Wide: true, Type: "u64"}},
		{"const X: u64 = ~1 >> 63", &syntax.IntE{Val: 1, Type: "u64"}},
		{"const Y: u64 = 1 << 63\nconst X = to_i128(Y)", &syntax.IntE{Big: "9223372036854775808", Type: "i128"}},
		{"const X = to_i128(to_int(1.75))", &syntax.IntE{Val: 1, Type: "i128"}},
		{"const X = to_i128(3) * -2", &syntax.IntE{Val: -6, Type: "i128"}},
		{"const X: i128 = 1 << 63", &syntax.IntE{Big: "9223372036854775808", Type: "i128"}},
		{"const Y: i128 = -4294967296 * 4294967296 * 4\nconst X = Y - 1", &syntax.IntE{Big: "-73786976294838206465", Type: "i128"}},
		{"const Y: i128 = 4294967296 * 4294967296\nconst X = to_int(Y / 4)", &syntax.IntE{Val: 1 << 62}},
		{"const X = to_u64(3) * 2", &syntax.IntE{Val: 6, Type: "u64"}},
		{"const Y: u64 = 1 << 63\nconst X = to_int(Y / 2)", &syntax.IntE{Val: 1 << 62}},
		{"const X = to_int(-2.9)", &syntax.IntE{Val: -2}},
		{"const X = 0.1 + 0.2", &syntax.FloatE{Val: 0.30000000000000004}},
		{"const X = 0.1f32 + 0.2f32", &syntax.FloatE{Val: float64(float32(0.1) + float32(0.2)), F32: true}},
		{"const X = to_f32(16777217)", &syntax.FloatE{Val: 16777216, F32: true}},
		{"const X = to_float(9007199254740993)", &syntax.FloatE{Val: 9007199254740992}},
		{"const X = 1 < 2 && !(0.5 >= 1.0) || false", &syntax.BoolE{Val: true}},
		{`const X = "a b"`, &syntax.StrE{Val: "a b"}},
		{"const X = Z\nconst Z = 4", &syntax.IntE{Val: 4}},
	} {
		got, err := constOf(t, c.decl)
		if err != nil {
			t.Errorf("%s: %s", c.decl, err.Msg)
			continue
		}
		same := false
		switch w := c.want.(type) {
		case *syntax.IntE:
			g, ok := got.(*syntax.IntE)
			same = ok && g.Val == w.Val && g.Wide == w.Wide && g.Big == w.Big && g.Type == w.Type
		case *syntax.FloatE:
			g, ok := got.(*syntax.FloatE)
			same = ok && g.Val == w.Val && g.F32 == w.F32
		case *syntax.BoolE:
			g, ok := got.(*syntax.BoolE)
			same = ok && g.Val == w.Val
		case *syntax.StrE:
			g, ok := got.(*syntax.StrE)
			same = ok && g.Val == w.Val
		}
		if !same || syntax.ConstOf(got) != "X" {
			t.Errorf("%s: got %#v, want %#v", c.decl, got, c.want)
		}
	}
}

func TestConstErrors(t *testing.T) {
	for decl, want := range map[string]string{
		"const X = 1 << 64":                          "out of range (0..63)",
		"const X: u64 = 0 - 1":                       "not a u64",
		"const X = to_i128(1.75)":                    "to_i128 takes an int or a u64, found float",
		"const X = to_i128(1.75f32)":                 "to_i128 takes an int or a u64, found f32",
		"const Y: i128 = 1\nconst X = to_i128(Y)":    "already an i128",
		"const X = ~to_i128(1)":                      "'~' does not apply to an i128",
		"const X = to_i128(4294967296 * 4294967296)": "too large for an int",
		"const X: nat = -1":                          "not a nat",
		"const X: int(3) = 3":                        "no index",
		"const X = to_int(1.0e300)":                  "too large for an int",
		"const X = to_f32(1.0e300)":                  "not a finite f32",
		"const X = 0.0 / 0.0":                        "nan, not a finite float",
		"const X = !1":                               "'!' does not apply to an int",
		"const X = 1.5 % 1.0":                        "'%' does not apply to a float",
		"const X = true + false":                     "'+' does not apply to a bool",
		"const X = \"a\" == \"b\"":                   "'==' does not apply to a str",
		"const X: u64 = 1\nconst Y: int = X":         "declared an int, but its value is a u64",
		"const X = X":                                "defined by itself",
		"const X = len":                              "unknown constant 'len'",
		"const X = if true { 1 } else { 2 }":         "not known at compile time",
		"const X = 2\nfn g[X: int]() -> int = 1":     "cannot name anything else",
		"const X = 2\ntype t { X: int }":             "cannot name anything else",
		"const X = 2\ntype t(X) { y: int }":          "cannot name anything else",
		"const X = 2\nfn g(h: fn(X: int) -> int) {}": "cannot name anything else",
	} {
		if _, err := constOf(t, decl); err == nil || !strings.Contains(err.Msg, want) {
			t.Errorf("%s: got %v, want %q", decl, err, want)
		}
	}
}
