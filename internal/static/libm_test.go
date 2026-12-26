package static

import (
	"fmt"
	"math"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

// libmProg calls the C library's sin, cos, atan2 (and their float
// versions) on inputs at the edges of the ranges and on pseudo-random
// ones, and prints "width op x y result" lines.
const libmProg = `#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
static uint64_t s = 0x9e3779b97f4a7c15u;
static uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
static void d(double x, double y) {
	volatile double a = x, b = y;
	printf("64 sin %a %a %a\n", x, 0.0, sin(a));
	printf("64 cos %a %a %a\n", x, 0.0, cos(a));
	printf("64 atan2 %a %a %a\n", x, y, atan2(a, b));
}
static void f(float x, float y) {
	volatile float a = x, b = y;
	printf("32 sin %a %a %a\n", x, 0.0, sinf(a));
	printf("32 cos %a %a %a\n", x, 0.0, cosf(a));
	printf("32 atan2 %a %a %a\n", x, y, atan2f(a, b));
}
int main(void) {
	double e[] = {0.0, -0.0, 1.0, -1.0, 0x1p-1074, -0x1p-1074, 0x1p-149, 0x1p-30, -0x1p-30, 1e-300, 1e300, 0x1.fffffffffffffp1023, INFINITY, -INFINITY, NAN,
		3.14159265358979323846, -3.14159265358979323846, 1.57079632679489661923, -1.57079632679489661923, 4.71238898038468985769, 1e22, 5.319372648326541e255};
	int n = sizeof e / sizeof e[0];
	for (int i = 0; i < n; i++)
		for (int j = 0; j < n; j++) {
			d(e[i], e[j]);
			f((float)e[i], (float)e[j]);
		}
	for (int i = 0; i < 40; i++) {
		double x, y;
		uint64_t a = rnd(), b = rnd();
		memcpy(&x, &a, 8);
		memcpy(&y, &b, 8);
		d(x, y);
		float u, v;
		uint32_t c = (uint32_t)a, k = (uint32_t)b;
		memcpy(&u, &c, 4);
		memcpy(&v, &k, 4);
		f(u, v);
		/* angles next to multiples of pi/2, and atan2 next to +-pi */
		double m = (double)(int)(a % 2000000) * 1.57079632679489661923;
		d(m, -1.0);
		f((float)m, -1.0f);
		d(ldexp((double)(int64_t)b, -63 - (int)(a % 80)), -1.0);
		f(ldexpf((float)(int32_t)b, -31 - (int)(a % 80)), -1.0f);
	}
	return 0;
}
`

// TestLibmRangeSound checks LibmRange against this machine's C library:
// for sampled arguments (the edges included), the facts must follow
// from the actual results.
func TestLibmRangeSound(t *testing.T) {
	s, err := NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer s.Close()
	cc := strings.Fields(os.Getenv("CC"))
	if len(cc) == 0 {
		cc = []string{"cc"}
	}
	dir := t.TempDir()
	src, bin := filepath.Join(dir, "m.c"), filepath.Join(dir, "m.exe")
	if err := os.WriteFile(src, []byte(libmProg), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(cc[0], append(cc[1:], "-std=gnu11", "-O2", "-fno-builtin", src, "-o", bin, "-lm")...).CombinedOutput(); err != nil {
		t.Skipf("cc: %v\n%s", err, out)
	}
	out, err := exec.Command(bin).Output()
	if err != nil {
		t.Fatal(err)
	}
	var vars []*Var
	var hyps, goals []Term
	var what []string
	flush := func() {
		r, _, err := s.Check(vars, hyps, And(goals...))
		if err != nil {
			t.Fatal(err)
		}
		if r != Valid {
			for i, g := range goals {
				if r1, _, _ := s.Check(vars, hyps, g); r1 != Valid {
					t.Errorf("LibmRange does not hold of %s (%v)", what[i], r1)
				}
			}
			t.Errorf("a batch of LibmRange facts does not hold")
		}
		vars, hyps, goals, what = nil, nil, nil, nil
	}
	lines := strings.Split(strings.TrimSpace(string(out)), "\n")
	seen := map[string]bool{}
	for i, line := range lines {
		if seen[line] {
			continue
		}
		seen[line] = true
		p := strings.Fields(line)
		num := func(k int) float64 {
			if strings.Contains(p[k], "nan") { // glibc prints the sign of a NaN, Windows -nan(ind)
				return math.NaN()
			}
			v, err := strconv.ParseFloat(p[k], 64)
			if err != nil {
				t.Fatalf("%q: %v", line, err)
			}
			return v
		}
		sort := SFloat
		lit := func(v float64) Term { return Float(v, "") }
		if p[0] == "32" {
			sort = SF32
			lit = func(v float64) Term { return F32(float32(v), "") }
		}
		is := func(a Term, v float64) Term {
			if math.IsNaN(v) {
				return FCall("is_nan", a)
			}
			return Eq(a, lit(v))
		}
		x := &Var{ID: fmt.Sprintf("x%d", i), S: sort}
		y := &Var{ID: fmt.Sprintf("y%d", i), S: sort}
		r := &Var{ID: fmt.Sprintf("r%d", i), S: sort}
		vars = append(vars, x, y, r)
		hyps = append(hyps, is(x, num(2)), is(y, num(3)), is(r, num(4)))
		args := []Term{x}
		if p[1] == "atan2" {
			args = []Term{x, y}
		}
		goals = append(goals, LibmRange(p[1], r, args))
		what = append(what, line)
		if len(goals) == 40 {
			flush()
		}
	}
	if len(goals) > 0 {
		flush()
	}
}

// TestFloatSubSound checks the fact about subtractions (floatSubFact)
// against hardware arithmetic of both widths: the model must allow the
// computed differences of sampled values, subnormals and neighbours
// included.
func TestFloatSubSound(t *testing.T) {
	s, err := NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer s.Close()
	rng := rand.New(rand.NewSource(2))
	for _, w32 := range []bool{false, true} {
		sort, lit := SFloat, func(v float64) Term { return Float(v, "") }
		if w32 {
			sort, lit = SF32, func(v float64) Term { return F32(float32(v), "") }
		}
		sample := func() float64 {
			special := []float64{0, 1, -1, 0x1p-1074, 0x1p-1022, 0x1p-149, 0x1p-126, 1e-300, 1e-40, math.MaxFloat32, math.MaxFloat64}
			v := special[rng.Intn(len(special))]
			switch rng.Intn(3) {
			case 0:
				v = math.Float64frombits(rng.Uint64())
			case 1:
				v = float64(math.Float32frombits(rng.Uint32()))
			}
			if w32 {
				v = float64(float32(v))
			}
			if math.IsNaN(v) || math.IsInf(v, 0) {
				return 1
			}
			return v
		}
		next := func(v float64) float64 { // a neighbour of v
			if w32 {
				return float64(math.Nextafter32(float32(v), float32(math.Inf(1-2*rng.Intn(2)))))
			}
			return math.Nextafter(v, math.Inf(1-2*rng.Intn(2)))
		}
		for batch := 0; batch < 8; batch++ {
			var vars []*Var
			var hyps, goals []Term
			for k := 0; k < 8; k++ {
				a, b := sample(), sample()
				switch rng.Intn(3) {
				case 0:
					b = a
				case 1:
					b = next(a)
				}
				if math.IsInf(b, 0) {
					b = a
				}
				d := a - b
				if w32 {
					d = float64(float32(a) - float32(b))
				}
				x := &Var{ID: fmt.Sprintf("x%d_%d_%v", batch, k, w32), S: sort}
				y := &Var{ID: fmt.Sprintf("y%d_%d_%v", batch, k, w32), S: sort}
				vars = append(vars, x, y)
				hyps = append(hyps, Eq(x, lit(a)), Eq(y, lit(b)))
				goals = append(goals, Eq(FBin("-", x, y, nil), lit(d)))
			}
			r, _, err := s.Check(vars, hyps, Not(And(goals...)))
			if err != nil {
				t.Fatal(err)
			}
			if r == Valid {
				for _, g := range goals {
					if r1, _, _ := s.Check(vars, hyps, Not(g)); r1 == Valid {
						t.Errorf("the model rules out the hardware's %s", g)
					}
				}
				t.Errorf("batch %d (f32 %v): the model rules out real differences", batch, w32)
			}
		}
	}
}

// TestFloatSubSolver checks what follows from the subtraction fact, and
// what must not: it is about differences of values of one width, not
// about rounding in general.
func TestFloatSubSolver(t *testing.T) {
	s, err := NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer s.Close()
	for _, sort := range []Sort{SFloat, SF32} {
		zero, half := Float(0, ""), Float(0.5, "")
		if sort == SF32 {
			zero, half = F32(0, ""), F32(0.5, "")
		}
		x := &Var{ID: "x", Display: "x", S: sort}
		y := &Var{ID: "y", Display: "y", S: sort}
		lt := func(a, b Term) Term { return FBin("<", a, b, nil) }
		eq := func(a, b Term) Term { return FBin("==", a, b, nil) }
		fin := func(a Term) Term { return FCall("is_finite", a) }
		sub := func(a, b Term) Term { return FBin("-", a, b, nil) }
		finite := []Term{fin(x), fin(y)}
		with := func(h ...Term) []Term { return append(append([]Term(nil), finite...), h...) }
		for _, c := range []struct {
			name  string
			hyps  []Term
			goal  Term
			valid bool
		}{
			{"a != b gives a - b != 0", with(Not(eq(x, y))), Not(eq(sub(x, y), zero)), true},
			{"a - b == 0 gives a == b", with(eq(sub(x, y), zero)), eq(x, y), true},
			{"a == b gives a - b == 0", with(eq(x, y)), eq(sub(x, y), zero), true},
			{"a < b gives a - b < 0", with(lt(x, y)), lt(sub(x, y), zero), true},
			{"a > b gives a - b > 0", with(lt(y, x)), lt(zero, sub(x, y)), true},
			{"a < b with infinities", []Term{lt(x, y)}, lt(sub(x, y), zero), true},
			{"inf - inf is not 0", []Term{eq(x, y)}, eq(sub(x, y), zero), false},
			{"a product may underflow", []Term{lt(zero, x), lt(zero, y)}, lt(zero, FBin("*", x, y, nil)), false},
			{"a halved difference may underflow", with(lt(y, x)), lt(zero, FBin("*", sub(x, y), half, nil)), false},
			{"nor do differences of products keep it", with(lt(y, x)), lt(zero, sub(FBin("*", x, half, nil), FBin("*", y, half, nil))), false},
		} {
			r, m, err := s.Check([]*Var{x, y}, c.hyps, c.goal)
			if err != nil {
				t.Fatalf("%s: %v", c.name, err)
			}
			if (r == Valid) != c.valid {
				t.Errorf("sort %d, %s: got %v %v, want valid=%v", sort, c.name, r, m, c.valid)
			}
		}
	}
}
