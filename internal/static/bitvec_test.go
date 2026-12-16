package static

import (
	"math/big"
	"math/rand"
	"strconv"
	"testing"
)

func in64(v Term) Term { return And(Bin(">=", v, Int(-1<<63)), Bin("<=", v, Int(1<<63-1))) }

// Identities between two unknowns are proved (by the bit-vector retry)
// for int64 values, and wrong ones get real counterexamples.
func TestBitRetryIdentities(t *testing.T) {
	s := bitSolver(t)
	x := &Var{ID: "x", Display: "x", S: SInt}
	y := &Var{ID: "y", Display: "y", S: SInt}
	k := &Var{ID: "k", Display: "k", S: SInt}
	vars := []*Var{x, y, k}
	ranges := []Term{in64(x), in64(y), Bin(">=", k, Int(0)), Bin("<", k, Int(62))}
	and := func(a, b Term) Term { return BitBin("&", a, b) }
	or := func(a, b Term) Term { return BitBin("|", a, b) }
	xor := func(a, b Term) Term { return BitBin("^", a, b) }
	bit := BitBin("<<", Int(1), k)
	good := map[string]Term{
		"xor involution": Eq(xor(xor(x, y), y), x),
		"commutes":       Eq(and(x, y), and(y, x)),
		"absorption":     Eq(or(x, and(x, y)), x),
		"de morgan":      Eq(and(x, y), BitNot(or(BitNot(x), BitNot(y)))),
		"sum":            Eq(Bin("+", x, y), Bin("+", xor(x, y), Bin("*", Int(2), and(x, y)))),
		"set bit":        Eq(and(BitBin(">>", or(x, bit), k), Int(1)), Int(1)),
		"clear bit":      Eq(and(and(x, BitNot(bit)), bit), Int(0)),
		"le":             Implies(Bin(">=", x, Int(0)), Bin("<=", and(x, y), x)),
		"forall bits":    &Quant{All: true, Vars: []*Var{{ID: "j", S: SInt}}, Body: Implies(And(Bin(">=", &Var{ID: "j", S: SInt}, Int(0)), Bin("<", &Var{ID: "j", S: SInt}, Int(63))), Eq(and(BitBin(">>", xor(xor(x, y), y), &Var{ID: "j", S: SInt}), Int(1)), and(BitBin(">>", x, &Var{ID: "j", S: SInt}), Int(1))))},
	}
	for name, g := range good {
		r, _, err := s.Check(vars, ranges, g)
		if err != nil {
			t.Fatal(err)
		}
		if r != Valid {
			t.Errorf("%s: %v, want valid", name, r)
		}
	}
	// Without ranges the identity is not proved, and the model says why.
	r, m, err := s.Check(vars, nil, good["xor involution"])
	if err != nil {
		t.Fatal(err)
	}
	if _, ok := m[BitsRange]; r != Invalid || !ok {
		t.Errorf("unbounded: %v %v, want the range model", r, m)
	}
	// Wrong identities: the counterexample is real.
	bad := map[string]struct {
		goal Term
		eval func(a, b int64) bool
	}{
		"or":  {Eq(or(xor(x, y), y), x), func(a, b int64) bool { return (a^b)|b == a }},
		"and": {Bin("<=", and(x, y), x), func(a, b int64) bool { return a&b <= a }},
		"sum": {Eq(Bin("+", x, y), xor(x, y)), func(a, b int64) bool {
			return new(big.Int).Add(big.NewInt(a), big.NewInt(b)).Cmp(big.NewInt(a^b)) == 0 // no int64 wrap
		}},
	}
	for name, c := range bad {
		r, m, err := s.Check(vars, ranges, c.goal)
		if err != nil {
			t.Fatal(err)
		}
		a, e1 := strconv.ParseInt(m["x"], 10, 64)
		b, e2 := strconv.ParseInt(m["y"], 10, 64)
		if r != Invalid || e1 != nil || e2 != nil {
			t.Errorf("%s: %v %v, want a counterexample", name, r, m)
			continue
		}
		if c.eval(a, b) {
			t.Errorf("%s: x = %d, y = %d is no counterexample", name, a, b)
		}
	}
}

// The bit-vector encoding computes what Go's int64 operators do, for
// pinned values of two variables (so the main encoding, which knows x & y
// of two variables only by facts, leaves the answer to the retry).
func TestBitRetryAgreesWithInt64(t *testing.T) {
	if testing.Short() {
		t.Skip("solver-heavy")
	}
	s := bitSolver(t)
	rnd := rand.New(rand.NewSource(7))
	x := &Var{ID: "x", Display: "x", S: SInt}
	y := &Var{ID: "y", Display: "y", S: SInt}
	vals := samples(rnd, 3)
	type op struct {
		term func(a, b Term) Term
		eval func(a, b int64) (int64, bool)
	}
	ops := map[string]op{
		"(x & y) ^ ~x": {func(a, b Term) Term { return BitBin("^", BitBin("&", a, b), BitNot(a)) },
			func(a, b int64) (int64, bool) { return (a & b) ^ ^a, true }},
		"(x | y) >> (y & 63)": {func(a, b Term) Term { return BitBin(">>", BitBin("|", a, b), BitBin("&", b, Int(63))) },
			func(a, b int64) (int64, bool) { return (a | b) >> uint(b&63), true }},
		"(x & y) >>> (y & 63)": {func(a, b Term) Term { return BitBin(">>>", BitBin("&", a, b), BitBin("&", b, Int(63))) },
			func(a, b int64) (int64, bool) { return int64(uint64(a&b) >> uint(b&63)), true }},
		"(x ^ y) % 1000 / 7": {func(a, b Term) Term { return TruncDiv(TruncMod(BitBin("^", a, b), Int(1000)), Int(7)) },
			func(a, b int64) (int64, bool) { return (a ^ b) % 1000 / 7, true }},
		"wrap_i8(x & y)": {func(a, b Term) Term { return Wrap("wrap_i8", BitBin("&", a, b)) },
			func(a, b int64) (int64, bool) { return int64(int8(a & b)), true }},
	}
	for name, o := range ops {
		for i := 0; i < 6; i++ {
			a, b := vals[rnd.Intn(len(vals))], vals[rnd.Intn(len(vals))]
			want, _ := o.eval(a, b)
			hyps := []Term{Eq(x, Int(a)), Eq(y, Int(b))}
			got := o.term(x, y)
			r, _, err := s.Check([]*Var{x, y}, hyps, Eq(got, Int(want)))
			if err != nil {
				t.Fatal(err)
			}
			if r != Valid {
				t.Errorf("%s at x = %d, y = %d: %v, want %d", name, a, b, r, want)
			}
			r, _, _ = s.Check([]*Var{x, y}, hyps, Eq(got, Int(want^1)))
			if r != Invalid {
				t.Errorf("%s at x = %d, y = %d: != %d not refuted (%v)", name, a, b, want^1, r)
			}
		}
	}
}
