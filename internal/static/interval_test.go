package static

import (
	"fmt"
	"math"
	"math/big"
	"math/rand"
	"testing"
)

// sampleExpr is a random float expression over leaves, with a function
// that computes it as the hardware does.
type sampleExpr struct {
	t    Term
	eval func(vals []float64) float64
}

// TestIntervalFactsHold samples the facts of interval.go against the
// hardware: random expressions over bounded inputs, evaluated at random
// inputs within the bounds (their ends, tiny and subnormal values
// included), must be numbers in the interval and within the error bound
// of the exact value, for doubles and f32s.
func TestIntervalFactsHold(t *testing.T) {
	rng := rand.New(rand.NewSource(7))
	for round := 0; round < 3000; round++ {
		w32 := round%3 == 2
		sort := SFloat
		if w32 {
			sort = SF32
		}
		narrow := func(v float64) float64 {
			if w32 {
				return float64(float32(v))
			}
			return v
		}
		lit := func(v float64) Term {
			if w32 {
				return F32(float32(v), "")
			}
			return Float(v, "")
		}
		n := 1 + rng.Intn(4)
		leaves := make([]*Var, n)
		los, his := make([]float64, n), make([]float64, n)
		var hyps []Term
		for i := range leaves {
			leaves[i] = &Var{ID: fmt.Sprintf("x%d", i), S: sort}
			scale := math.Ldexp(1, rng.Intn(80)-40)
			if rng.Intn(8) == 0 {
				scale = math.Ldexp(1, -1060+rng.Intn(20)) // near the subnormals
				if w32 {
					scale = math.Ldexp(1, -140+rng.Intn(10))
				}
			}
			a, b := narrow((rng.Float64()*2-1)*scale), narrow((rng.Float64()*2-1)*scale)
			if rng.Intn(3) == 0 {
				a = math.Abs(a) + scale/4 // away from zero, for divisors
				b = math.Abs(b) + scale/2
				a, b = narrow(a), narrow(b)
			}
			if a > b {
				a, b = b, a
			}
			los[i], his[i] = a, b
			hyps = append(hyps, FBin("<=", lit(a), leaves[i], nil), FBin("<=", leaves[i], lit(b), nil))
		}
		subs := map[string]func([]float64) float64{} // every subexpression, by its SMT
		var gen func(depth int) sampleExpr
		mk := func(x Term, f func([]float64) float64) sampleExpr {
			subs[x.SMT()] = f
			return sampleExpr{x, f}
		}
		gen = func(depth int) sampleExpr {
			if depth == 0 || rng.Intn(4) == 0 {
				if rng.Intn(6) == 0 {
					c := narrow(float64(rng.Intn(9)-4) / 4)
					return mk(lit(c), func([]float64) float64 { return c })
				}
				i := rng.Intn(n)
				return mk(leaves[i], func(v []float64) float64 { return v[i] })
			}
			x := gen(depth - 1)
			switch k := rng.Intn(10); {
			case k == 0:
				return mk(FCall("fneg", x.t), func(v []float64) float64 { return -x.eval(v) })
			case k == 1:
				return mk(FCall("fabs", x.t), func(v []float64) float64 { return math.Abs(x.eval(v)) })
			case k == 2:
				return mk(FCall("sqrt", FCall("fabs", x.t)), func(v []float64) float64 { return narrow(math.Sqrt(math.Abs(x.eval(v)))) })
			case k == 3:
				return mk(FBin("*", x.t, x.t, nil), func(v []float64) float64 { a := x.eval(v); return narrow(a * a) })
			}
			y := gen(depth - 1)
			ops := []string{"+", "-", "*", "/"}
			op := ops[rng.Intn(len(ops))]
			f := map[string]func(a, b float64) float64{
				"+": func(a, b float64) float64 { return a + b },
				"-": func(a, b float64) float64 { return a - b },
				"*": func(a, b float64) float64 { return a * b },
				"/": func(a, b float64) float64 { return a / b },
			}[op]
			if w32 { // binary32 arithmetic, as C's float computes it
				g := f
				f = func(a, b float64) float64 { return float64(float32(g(a, b))) }
				switch op {
				case "+":
					f = func(a, b float64) float64 { return float64(float32(a) + float32(b)) }
				case "-":
					f = func(a, b float64) float64 { return float64(float32(a) - float32(b)) }
				case "*":
					f = func(a, b float64) float64 { return float64(float32(a) * float32(b)) }
				case "/":
					f = func(a, b float64) float64 { return float64(float32(a) / float32(b)) }
				}
			}
			return mk(FBin(op, x.t, y.t, BoolC{true}), func(v []float64) float64 { return f(x.eval(v), y.eval(v)) })
		}
		e := gen(1 + rng.Intn(4))
		a, ok := e.t.(*App)
		if !ok {
			continue
		}
		iv := &intervals{bounds: boundsOf(hyps, BoolC{false}), memo: map[*App]*ival{}, defs: map[string]varDef{}, inDef: map[string]bool{}}
		got := iv.of(a)
		if got == nil {
			continue
		}
		for s := 0; s < 200; s++ {
			vals := make([]float64, n)
			for i := range vals {
				switch rng.Intn(6) {
				case 0:
					vals[i] = los[i]
				case 1:
					vals[i] = his[i]
				default:
					vals[i] = narrow(los[i] + (his[i]-los[i])*rng.Float64())
					vals[i] = math.Max(los[i], math.Min(his[i], vals[i]))
				}
			}
			v := e.eval(vals)
			if math.IsNaN(v) || math.IsInf(v, 0) || v < got.lo || v > got.hi {
				t.Fatalf("%s at %v is %v, not in [%v, %v]", e.t, vals, v, got.lo, got.hi)
			}
			env := map[string]*big.Rat{}
			for k, f := range subs {
				env[k] = ratOf(f(vals))
			}
			d := ratOf(v)
			bound := got.err
			if got.den != nil {
				den := evalReal(t, got.den, env)
				d.Mul(d, den)
				bound = ratMul(bound, got.denMax)
				if ratAbs(den).Cmp(got.denMax) > 0 {
					t.Fatalf("%s at %v: |%s| = %v is above %v", e.t, vals, got.den, den.FloatString(5), got.denMax.FloatString(5))
				}
			}
			d.Sub(d, evalReal(t, got.num, env))
			if ratAbs(d).Cmp(bound) > 0 {
				t.Fatalf("%s at %v is %v, off by %s, above the bound %s", e.t, vals, v, d.FloatString(30), bound.FloatString(30))
			}
		}
	}
}

// evalReal computes a term over reals (interval.go's exact values).
func evalReal(t *testing.T, x Term, env map[string]*big.Rat) *big.Rat {
	switch x := x.(type) {
	case RealC:
		return x.rat()
	case *App:
		arg := func(i int) *big.Rat { return evalReal(t, x.Args[i], env) }
		switch x.Op {
		case "real":
			v, ok := env[x.Args[0].SMT()]
			if !ok {
				t.Fatalf("real of %s", x.Args[0])
			}
			return v
		case "+":
			return ratAdd(arg(0), arg(1))
		case "-":
			return new(big.Rat).Sub(arg(0), arg(1))
		case "*":
			return ratMul(arg(0), arg(1))
		case "neg":
			return new(big.Rat).Neg(arg(0))
		case "ite":
			c, ok := x.Args[0].(*App)
			if !ok || c.Op != "<" {
				t.Fatalf("condition %s", x.Args[0])
			}
			if evalReal(t, c.Args[0], env).Cmp(evalReal(t, c.Args[1], env)) < 0 {
				return arg(1)
			}
			return arg(2)
		}
	}
	t.Fatalf("cannot evaluate %s", x)
	return nil
}
