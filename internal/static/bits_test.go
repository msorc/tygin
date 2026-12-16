package static

import (
	"fmt"
	"math/rand"
	"testing"
)

// bitSolver is a solver without the disk cache, or a skip when z3 is
// missing.
func bitSolver(t *testing.T) *Solver {
	t.Helper()
	t.Setenv("TYGIN_CACHE", "off")
	s, err := NewSolver()
	if err != nil {
		t.Skip(err)
	}
	t.Cleanup(s.Close)
	return s
}

// interesting are values around the edges of bit patterns and int64.
var interesting = []int64{0, 1, -1, 2, -2, 7, 8, 255, 256, -256, 1000, -1000,
	1 << 31, -1 << 31, 1<<62 + 12345, -1 << 62, 1<<63 - 1, -1 << 63}

func samples(r *rand.Rand, n int) []int64 {
	out := append([]int64(nil), interesting...)
	for i := 0; i < n; i++ {
		out = append(out, r.Int63()-r.Int63(), int64(r.Intn(1<<16))-1<<15)
	}
	return out
}

// The SMT meaning of each operator, with a variable operand, agrees with
// Go's int64 operators (C's, on int64_t) for int64 values: exactly for a
// literal mask, shifts, ~, wrap_W; and the facts of x & y hold at the real
// value.
func TestBitsAgreeWithInt64(t *testing.T) {
	s := bitSolver(t)
	r := rand.New(rand.NewSource(1))
	x := &Var{ID: "x", Display: "x", S: SInt}
	y := &Var{ID: "y", Display: "y", S: SInt}
	xs := samples(r, 6)
	check := func(name string, hyps []Term, goal Term) {
		t.Helper()
		res, _, err := s.Check([]*Var{x, y}, hyps, goal)
		if err != nil {
			t.Fatal(err)
		}
		if res != Valid {
			t.Errorf("%s: not proved (%v)", name, res)
		}
	}
	for _, a := range xs {
		is := Eq(x, Int(a))
		for _, m := range xs[:12] {
			check(fmt.Sprintf("%d & %d", a, m), []Term{is}, Eq(BitBin("&", x, Int(m)), Int(a&m)))
			check(fmt.Sprintf("%d | %d", a, m), []Term{is}, Eq(BitBin("|", Int(m), x), Int(a|m)))
			check(fmt.Sprintf("%d ^ %d", a, m), []Term{is}, Eq(BitBin("^", x, Int(m)), Int(a^m)))
		}
		for _, k := range []int64{0, 1, 3, 17, 62} {
			check(fmt.Sprintf("%d >> %d", a, k), []Term{is}, Eq(BitBin(">>", x, Int(k)), Int(a>>uint(k))))
			kv := []Term{is, Eq(y, Int(k))}
			check(fmt.Sprintf("%d >> y=%d", a, k), kv, Eq(BitBin(">>", x, y), Int(a>>uint(k))))
			lsr := int64(uint64(a) >> uint(k)) // C's (int64_t)((uint64_t)x >> k)
			check(fmt.Sprintf("%d >>> %d", a, k), []Term{is}, Eq(BitBin(">>>", x, Int(k)), Int(lsr)))
			check(fmt.Sprintf("%d >>> y=%d", a, k), kv, Eq(BitBin(">>>", x, y), Int(lsr)))
			if p := a << uint(k); p>>uint(k) == a { // no overflow: the mathematical product
				check(fmt.Sprintf("%d << y=%d", a, k), kv, Eq(BitBin("<<", x, y), Int(p)))
			}
		}
		check(fmt.Sprintf("~%d", a), []Term{is}, Eq(BitNot(x), Int(^a)))
		for _, w := range []string{"wrap_u8", "wrap_i8", "wrap_u16", "wrap_i32", "wrap_u32"} {
			want := Wrap(w, Int(a))
			check(fmt.Sprintf("%s(%d)", w, a), []Term{is}, Eq(Wrap(w, x), want))
		}
	}
	// x & y with two unknowns: the facts are consistent with the real
	// value, i.e. r == a & b is not refuted.
	for i, a := range xs {
		b := xs[(i*7+3)%len(xs)]
		hyps := []Term{Eq(x, Int(a)), Eq(y, Int(b))}
		res, _, err := s.Check([]*Var{x, y}, hyps, Bin("distinct", BitBin("&", x, y), Int(a&b)))
		if err != nil {
			t.Fatal(err)
		}
		if res == Valid {
			t.Errorf("the facts of %d & %d rule out its value %d", a, b, a&b)
		}
	}
}

// Literal operands fold as Go computes them, and Eval agrees.
func TestBitsFoldAndEval(t *testing.T) {
	for _, c := range []struct {
		t    Term
		want int64
	}{
		{BitBin("&", Int(12), Int(10)), 8},
		{BitBin("|", Int(12), Int(10)), 14},
		{BitBin("^", Int(12), Int(10)), 6},
		{BitBin(">>", Int(-7), Int(1)), -4},
		{BitBin(">>>", Int(-1), Int(60)), 15},
		{BitBin(">>>", Int(-16), Int(0)), -16},
		{BitBin("<<", Int(3), Int(4)), 48},
		{BitNot(Int(5)), -6},
		{Wrap("wrap_u8", Int(-1)), 255},
		{Wrap("wrap_i8", Int(200)), -56},
	} {
		got, ok := c.t.(IntC)
		if !ok || got.V != c.want {
			t.Errorf("%s folds to %v, want %d", c.t, c.t, c.want)
		}
	}
	x := &Var{ID: "x", Display: "x", S: SInt}
	m := map[string]string{"x": "-7"}
	for _, c := range []struct {
		t    Term
		want int64
	}{
		{BitBin("&", x, Int(6)), -7 & 6},
		{BitBin(">>", x, Int(1)), -4},
		{BitBin(">>>", x, Int(62)), 3},
		{BitNot(x), 6},
		{Wrap("wrap_u8", x), 249},
	} {
		if got, ok := Eval(c.t, m); !ok || got != c.want {
			t.Errorf("Eval(%s) = %d, %v; want %d", c.t, got, ok, c.want)
		}
	}
	// Printing follows the parser's precedence.
	if got := BitBin("&", Bin("+", x, Int(1)), BitBin("|", x, Int(2))).String(); got != "x + 1 & (x | 2)" {
		t.Errorf("printed %q", got)
	}
}
