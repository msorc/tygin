package static

import (
	"fmt"
	"math"
	"math/big"
	"strings"
)

// Interval facts about float expressions.
//
// The facts of float.go speak of one rounding each. Put together over a
// few operations they are a nonlinear problem that Z3 does not finish:
// the error of a * b * c, or of a sum of eight, ran out of time, and that
// a * b * c is finite for factors up to 100 was not proved at all. Yet
// with constant bounds on the inputs both follow by plain arithmetic,
// done here. For each float expression whose inputs a query bounds by
// constants, the query gets
//
//	bounds of the inputs ==> e is a number and lo <= e <= hi
//	bounds of the inputs ==> |e - E| <= c     (queries with reals, real.go)
//
// where E is the expression over the exact values of the inputs, and lo,
// hi and c are numbers computed here in exact arithmetic. An E with a
// division is a fraction N / D, and the fact says |e * D - N| <= c, which
// is how a contract has to put it (reals have no '/').
//
// The bounds are premises of the fact, so where they were found does not
// matter for soundness: boundsOf may look anywhere and guess. What has to
// be right is the arithmetic of analyze (TestIntervalFactsHold samples it
// against the hardware).

// intervalNodes bounds the expressions per query that get facts, and
// intervalOps the operations of one that gets an error bound (whose text
// repeats the expression).
const (
	intervalNodes = 64
	intervalOps   = 48
)

// ival is what is known of the value v of a float expression when the
// guards hold: it is a number, lo <= v <= hi, and |v - num/den| <= err.
type ival struct {
	lo, hi float64
	err    *big.Rat
	num    Term     // the exact value over the inputs, of sort SReal
	den    Term     // nil for 1
	denMax *big.Rat // |den| is at most this (nil with den)
	guards []string // in SMT, in the order the expression mentions them
	ops    int
}

func ratOf(v float64) *big.Rat { return new(big.Rat).SetFloat64(v) }

func ratAbs(r *big.Rat) *big.Rat { return new(big.Rat).Abs(r) }

func ratMax(a, b *big.Rat) *big.Rat {
	if a.Cmp(b) >= 0 {
		return a
	}
	return b
}

func ratPow2(e int) *big.Rat {
	n := new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), uint(max(e, -e))))
	if e < 0 {
		n.Inv(n)
	}
	return n
}

func ratAdd(a, b *big.Rat) *big.Rat { return new(big.Rat).Add(a, b) }
func ratMul(a, b *big.Rat) *big.Rat { return new(big.Rat).Mul(a, b) }

// mag is the largest |v|.
func (a *ival) mag() *big.Rat { return ratOf(math.Max(math.Abs(a.lo), math.Abs(a.hi))) }

// opaque forgets how the value was computed: t stands for itself.
func (a *ival) opaque(t Term) *ival {
	return &ival{lo: a.lo, hi: a.hi, err: new(big.Rat), num: Real(t), guards: a.guards, ops: a.ops}
}

// roundUp is a short number that is at least r >= 0: it keeps the texts
// of queries small.
func roundUp(r *big.Rat) *big.Rat {
	if r.Sign() == 0 {
		return r
	}
	const bits = 20
	e := r.Num().BitLen() - r.Denom().BitLen() - bits
	if e < -1000 {
		e = -1000
	}
	unit := ratPow2(e)
	q := new(big.Rat).Quo(r, unit)
	n := new(big.Int).Div(q.Num(), q.Denom())
	n.Add(n, big.NewInt(1))
	return new(big.Rat).Mul(new(big.Rat).SetInt(n), unit)
}

// floatBounds are constant bounds on a term.
type floatBounds struct {
	lo, hi       *big.Rat
	hasLo, hasHi bool
}

// boundsOf collects constant bounds of float and int terms, by their SMT
// text, from facts and from the negation of the goal. It may be wrong
// about a term (a comparison with NaN is false either way): see above.
func boundsOf(hyps []Term, goal Term) map[string]*floatBounds {
	out := map[string]*floatBounds{}
	var add func(x Term, c *big.Rat, upper bool)
	add = func(x Term, c *big.Rat, upper bool) {
		neg := func() *big.Rat { return new(big.Rat).Neg(c) }
		if a, ok := x.(*App); ok {
			switch a.Op {
			case "real":
				add(a.Args[0], c, upper)
				return
			case "neg", "fneg":
				add(a.Args[0], neg(), !upper)
				return
			case "fabs":
				if upper {
					add(a.Args[0], c, true)
					add(a.Args[0], neg(), false)
				}
				return
			case "ite":
				// if x < 0.0 { -x } else { x }, the usual spec fn
				if n, ok := a.Args[1].(*App); ok && upper && (n.Op == "neg" || n.Op == "fneg") && n.Args[0].SMT() == a.Args[2].SMT() {
					add(a.Args[2], c, true)
					add(a.Args[2], neg(), false)
				}
				return
			}
		}
		if !IsFloatSort(x.Sort()) && x.Sort() != SInt {
			return
		}
		k := x.SMT()
		b := out[k]
		if b == nil {
			b = &floatBounds{}
			out[k] = b
		}
		if upper && (!b.hasHi || c.Cmp(b.hi) < 0) {
			b.hi, b.hasHi = c, true
		}
		if !upper && (!b.hasLo || c.Cmp(b.lo) > 0) {
			b.lo, b.hasLo = c, true
		}
	}
	compare := func(op string, l, r Term) {
		if c, ok := constRat(r); ok {
			if op != ">=" {
				add(l, c, true)
			}
			if op != "<=" {
				add(l, c, false)
			}
		}
		if c, ok := constRat(l); ok {
			if op != ">=" {
				add(r, c, false)
			}
			if op != "<=" {
				add(r, c, true)
			}
		}
	}
	var fact func(t Term, pos bool)
	fact = func(t Term, pos bool) {
		a, ok := t.(*App)
		if !ok {
			return
		}
		switch a.Op {
		case "not":
			fact(a.Args[0], !pos)
		case "and", "or":
			if (a.Op == "and") == pos {
				for _, x := range a.Args {
					fact(x, pos)
				}
			}
		case "=>":
			if !pos {
				fact(a.Args[0], true)
				fact(a.Args[1], false)
			}
		case "f<", "f<=", "<", "<=":
			if pos {
				compare("<=", a.Args[0], a.Args[1])
			} else {
				compare(">=", a.Args[0], a.Args[1])
			}
		case "f>", "f>=", ">", ">=":
			if pos {
				compare(">=", a.Args[0], a.Args[1])
			} else {
				compare("<=", a.Args[0], a.Args[1])
			}
		case "f==", "=":
			if pos {
				compare("=", a.Args[0], a.Args[1])
			}
		}
	}
	for _, h := range hyps {
		fact(h, true)
	}
	fact(goal, false)
	return out
}

// constRat is the number a constant stands for.
func constRat(t Term) (*big.Rat, bool) {
	switch c := t.(type) {
	case FloatC:
		if math.IsNaN(c.V) || math.IsInf(c.V, 0) {
			return nil, false
		}
		return ratOf(c.V), true
	case RealC:
		return c.rat(), true
	}
	if v, ok := ConstBig(t); ok && t.Sort() == SInt {
		return new(big.Rat).SetInt(v), true
	}
	return nil, false
}

// outward is the interval of doubles around a bounded term's values. ok
// is false unless both bounds are there, in order and of float size.
func (b *floatBounds) outward() (lo, hi float64, ok bool) {
	if b == nil || !b.hasLo || !b.hasHi || b.lo.Cmp(b.hi) > 0 {
		return 0, 0, false
	}
	lo, _ = b.lo.Float64()
	hi, _ = b.hi.Float64()
	if math.IsInf(lo, 0) || math.IsInf(hi, 0) {
		return 0, 0, false
	}
	if ratOf(lo).Cmp(b.lo) > 0 {
		lo = math.Nextafter(lo, math.Inf(-1))
	}
	if ratOf(hi).Cmp(b.hi) < 0 {
		hi = math.Nextafter(hi, math.Inf(1))
	}
	return lo, hi, !math.IsInf(lo, 0) && !math.IsInf(hi, 0)
}

// intervals analyzes the float expressions of one query.
type intervals struct {
	bounds map[string]*floatBounds
	memo   map[*App]*ival
	// defs are the float variables that facts define, 'let p = a * b':
	// the fact (in SMT) and the term.
	defs  map[string]varDef
	inDef map[string]bool // the definitions being followed
}

type varDef struct {
	fact string
	t    Term
}

// definitions finds the facts v == t (as a whole, or conjuncts of one) of
// float variables v.
func definitions(hyps []Term) map[string]varDef {
	out := map[string]varDef{}
	var visit func(t Term)
	visit = func(t Term) {
		a, ok := t.(*App)
		if !ok {
			return
		}
		switch a.Op {
		case "and":
			for _, x := range a.Args {
				visit(x)
			}
		case "=":
			if v, ok := a.Args[0].(*Var); ok && IsFloatSort(v.S) {
				if _, seen := out[v.ID]; !seen {
					out[v.ID] = varDef{a.SMT(), a.Args[1]}
				}
			}
		}
	}
	for _, h := range hyps {
		visit(h)
	}
	return out
}

// of is what is known of the float term t, nil when nothing is.
func (iv *intervals) of(t Term) *ival {
	if c, ok := t.(FloatC); ok {
		if math.IsNaN(c.V) || math.IsInf(c.V, 0) {
			return nil
		}
		return &ival{lo: c.V, hi: c.V, err: new(big.Rat), num: Real(c)}
	}
	a, isApp := t.(*App)
	if isApp {
		if v, ok := iv.memo[a]; ok {
			return v
		}
	}
	var v *ival
	if isApp && IsFloatOp(a.Op) || isApp && a.Op == "ite" {
		v = iv.analyze(a)
	}
	if x, ok := t.(*Var); ok && !iv.inDef[x.ID] {
		if d, ok := iv.defs[x.ID]; ok {
			iv.inDef[x.ID] = true
			if w := iv.of(d.t); w != nil {
				u := *w
				u.guards = addGuards(w.guards, d.fact)
				v = &u
			}
			delete(iv.inDef, x.ID)
		}
	}
	// A bound the query states of t itself, where it says more.
	b := iv.bounds[t.SMT()]
	if lo, hi, ok := b.outward(); ok && (v == nil || lo > v.lo || hi < v.hi) {
		x := "(tgf_val " + t.SMT() + ")"
		guard := fmt.Sprintf("(and ((_ is tgf_num) %s) (<= %s %s) (<= %s %s))", t.SMT(), realSMT(b.lo), x, x, realSMT(b.hi))
		if v == nil {
			v = (&ival{lo: lo, hi: hi, guards: []string{guard}}).opaque(t)
		} else if lo, hi := math.Max(lo, v.lo), math.Min(hi, v.hi); lo <= hi {
			w := *v
			w.lo, w.hi, w.guards = lo, hi, addGuards(v.guards, guard)
			v = &w
		}
	}
	if isApp {
		iv.memo[a] = v
	}
	return v
}

// addGuards is the union of a and b, in order.
func addGuards(a []string, b ...string) []string {
	out := append([]string(nil), a...)
	for _, g := range b {
		seen := false
		for _, h := range out {
			seen = seen || g == h
		}
		if !seen {
			out = append(out, g)
		}
	}
	return out
}

// precOf is the width's relative rounding error (a power of two) and the
// absolute one, for results below the normal range.
func precOf(w *fwidth) (rel, abs int) {
	if w == width32 {
		return -24, -149
	}
	return -53, -1074
}

// rounded is the interval of a real in [lo, hi] after rounding to w
// (which is monotone), and the largest error. tiny adds the absolute
// error, which sums do not have (real.go). ok is false when the result
// may be infinite.
func rounded(w *fwidth, lo, hi *big.Rat, tiny bool) (l, h float64, err *big.Rat, ok bool) {
	if w == width32 {
		a, _ := lo.Float32()
		b, _ := hi.Float32()
		l, h = float64(a), float64(b)
	} else {
		l, _ = lo.Float64()
		h, _ = hi.Float64()
	}
	if math.IsInf(l, 0) || math.IsInf(h, 0) {
		return 0, 0, nil, false
	}
	rel, abs := precOf(w)
	err = ratMul(ratMax(ratAbs(lo), ratAbs(hi)), ratPow2(rel))
	if tiny {
		err = ratAdd(err, ratPow2(abs))
	}
	return l, h, err, true
}

// analyze is what follows for the operation a from its operands.
func (iv *intervals) analyze(a *App) *ival {
	switch a.Op {
	case "to_float", "to_f32":
		if a.Args[0].Sort() != SInt {
			break
		}
		b := iv.bounds[a.Args[0].SMT()]
		if _, _, ok := b.outward(); !ok {
			return nil
		}
		w := roundWidth(a)
		l, h, err, ok := rounded(w, b.lo, b.hi, false)
		if !ok {
			return nil
		}
		rel, _ := precOf(w)
		if ratMax(ratAbs(b.lo), ratAbs(b.hi)).Cmp(ratPow2(-rel)) <= 0 {
			err = new(big.Rat) // an int this small is exact
		}
		x := "(to_real " + a.Args[0].SMT() + ")"
		guard := fmt.Sprintf("(and (<= %s %s) (<= %s %s))", realSMT(b.lo), x, x, realSMT(b.hi))
		return &ival{lo: l, hi: h, err: roundUp(err), num: Real(a.Args[0]), guards: []string{guard}, ops: 1}
	case "ite":
		if !IsFloatSort(a.Sort()) {
			return nil
		}
		x, y := iv.of(a.Args[1]), iv.of(a.Args[2])
		if x == nil || y == nil {
			return nil
		}
		v := &ival{lo: math.Min(x.lo, y.lo), hi: math.Max(x.hi, y.hi), guards: addGuards(x.guards, y.guards...), ops: x.ops + y.ops}
		if x.den != nil || y.den != nil {
			return v.opaque(a)
		}
		v.err, v.num = ratMax(x.err, y.err), Ite(a.Args[0], x.num, y.num)
		return v
	}
	if !IsFloatSort(a.Sort()) {
		return nil
	}
	x := iv.of(a.Args[0])
	if x == nil {
		return nil
	}
	zero := RealC{R: "0"}
	un := *x
	un.ops++
	switch a.Op {
	case "to_float": // of an f32: the same value
		return x
	case "to_f32":
		l, h, e, ok := rounded(width32, ratOf(x.lo), ratOf(x.hi), true)
		if !ok {
			return nil
		}
		un.lo, un.hi, un.err = l, h, roundUp(ratAdd(x.err, e))
		return &un
	case "fneg":
		un.lo, un.hi, un.num = -x.hi, -x.lo, Neg(x.num)
		return &un
	case "fabs":
		switch {
		case x.lo >= 0:
		case x.hi <= 0:
			un.lo, un.hi = -x.hi, -x.lo
		default:
			un.lo, un.hi = 0, math.Max(-x.lo, x.hi)
		}
		if x.den != nil {
			return un.opaque(a)
		}
		un.num = Ite(Bin("<", x.num, zero), Neg(x.num), x.num)
		return &un
	case "floor", "ceil", "round", "sqrt": // monotone
		f := map[string]func(float64) float64{"floor": math.Floor, "ceil": math.Ceil, "round": math.Round, "sqrt": math.Sqrt}[a.Op]
		if a.Op == "sqrt" && x.lo < 0 {
			return nil
		}
		un.lo, un.hi = f(x.lo), f(x.hi)
		if a.Op == "sqrt" && a.Sort() == SF32 {
			un.lo, un.hi = float64(float32(un.lo)), float64(float32(un.hi))
		}
		return un.opaque(a)
	case "f+", "f-", "f*", "f/":
	default:
		return nil
	}
	y := iv.of(a.Args[1])
	if y == nil {
		return nil
	}
	xl, xh, yl, yh := ratOf(x.lo), ratOf(x.hi), ratOf(y.lo), ratOf(y.hi)
	v := &ival{guards: addGuards(x.guards, y.guards...), ops: x.ops + y.ops + 1}
	var lo, hi, carried *big.Rat
	corners := func(f func(p, q *big.Rat) *big.Rat) {
		for _, p := range []*big.Rat{xl, xh} {
			for _, q := range []*big.Rat{yl, yh} {
				c := f(p, q)
				if lo == nil || c.Cmp(lo) < 0 {
					lo = c
				}
				if hi == nil || c.Cmp(hi) > 0 {
					hi = c
				}
			}
		}
	}
	switch a.Op {
	case "f+", "f-":
		op := a.Op[1:]
		if op == "-" {
			yl, yh = new(big.Rat).Neg(yh), new(big.Rat).Neg(yl)
		}
		lo, hi = ratAdd(xl, yl), ratAdd(xh, yh)
		carried = ratAdd(x.err, y.err)
		if x.den == nil && y.den == nil || x.den != nil && y.den != nil && x.den.SMT() == y.den.SMT() {
			v.num, v.den, v.denMax = Bin(op, x.num, y.num), x.den, x.denMax
		} else {
			v.num = Bin(op, timesDen(x.num, y.den), timesDen(y.num, x.den))
			v.mulDens(x, y)
		}
	case "f*":
		corners(ratMul)
		if a.Args[0].SMT() == a.Args[1].SMT() { // a square
			lo = new(big.Rat)
			if x.lo > 0 || x.hi < 0 {
				m := ratOf(math.Min(math.Abs(x.lo), math.Abs(x.hi)))
				lo = ratMul(m, m)
			}
		}
		carried = ratAdd(ratAdd(ratMul(x.mag(), y.err), ratMul(y.mag(), x.err)), ratMul(x.err, y.err))
		v.num = Bin("*", x.num, y.num)
		v.mulDens(x, y)
	case "f/":
		if y.lo <= 0 && y.hi >= 0 {
			return nil
		}
		corners(func(p, q *big.Rat) *big.Rat { return new(big.Rat).Quo(p, q) })
		// |X/Y - x/y| <= |X - x| / |Y| + |x| |Y - y| / (|Y| |y|)
		least := ratOf(math.Min(math.Abs(y.lo), math.Abs(y.hi)))
		exact := new(big.Rat).Sub(least, y.err)
		if exact.Sign() <= 0 {
			return v.quotient(a, lo, hi)
		}
		carried = new(big.Rat).Quo(ratAdd(x.err, new(big.Rat).Quo(ratMul(x.mag(), y.err), least)), exact)
		v.num = timesDen(x.num, y.den)
		v.den = timesDen(y.num, x.den)
		v.denMax = ratAdd(y.mag(), y.err)
		for _, o := range []*ival{x, y} {
			if o.den != nil {
				v.denMax = ratMul(v.denMax, o.denMax)
			}
		}
		v.denMax = roundUp(v.denMax)
	}
	l, h, e, ok := rounded(roundWidth(a), lo, hi, a.Op == "f*" || a.Op == "f/")
	if !ok {
		return nil
	}
	v.lo, v.hi, v.err = l, h, roundUp(ratAdd(carried, e))
	return v
}

// quotient is a's interval alone, for a divisor whose exact value may be
// zero.
func (v *ival) quotient(a *App, lo, hi *big.Rat) *ival {
	l, h, _, ok := rounded(roundWidth(a), lo, hi, true)
	if !ok {
		return nil
	}
	v.lo, v.hi = l, h
	return v.opaque(a)
}

// timesDen is n * d, d nil for 1.
func timesDen(n, d Term) Term {
	if d == nil {
		return n
	}
	return Bin("*", n, d)
}

// mulDens makes v's denominator the product of x's and y's.
func (v *ival) mulDens(x, y *ival) {
	switch {
	case x.den == nil:
		v.den, v.denMax = y.den, y.denMax
	case y.den == nil:
		v.den, v.denMax = x.den, x.denMax
	default:
		v.den, v.denMax = Bin("*", x.den, y.den), roundUp(ratMul(x.denMax, y.denMax))
	}
}

// facts are the facts about the value of t in SMT.
func (v *ival) facts(t Term, reals bool) []string {
	x := t.SMT()
	premise := strings.Join(v.guards, " ")
	say := func(concl string) string {
		if len(v.guards) == 0 {
			return concl
		}
		return "(=> (and " + premise + ") " + concl + ")"
	}
	out := []string{say(fmt.Sprintf("(and ((_ is tgf_num) %s) (<= %s (tgf_val %s)) (<= (tgf_val %s) %s))", x, realSMT(ratOf(v.lo)), x, x, realSMT(ratOf(v.hi))))}
	if reals && v.ops <= intervalOps {
		d, err := "(tgf_val "+x+")", v.err
		if v.den != nil {
			d, err = "(* "+d+" "+v.den.SMT()+")", roundUp(ratMul(err, v.denMax))
		}
		d = "(- " + d + " " + v.num.SMT() + ")"
		c := realSMT(err)
		out = append(out, say(fmt.Sprintf("(and (<= (- %s) %s) (<= %s %s))", c, d, d, c)))
	}
	return out
}

// intervalFacts are the interval facts of a query that proves goal from
// hyps. Terms that mention a bound variable, or one of anys (floatSupport),
// get none.
func intervalFacts(hyps []Term, goal Term, reals bool, anys map[string]bool) []string {
	iv := &intervals{bounds: boundsOf(hyps, goal), memo: map[*App]*ival{}, defs: definitions(hyps), inDef: map[string]bool{}}
	if len(iv.bounds) == 0 {
		return nil
	}
	var facts []string
	seen := map[string]bool{}
	n := 0
	var visit func(t Term, bound map[string]bool)
	visit = func(t Term, bound map[string]bool) {
		switch t := t.(type) {
		case *App:
			for _, a := range t.Args {
				visit(a, bound)
			}
			switch t.Op {
			case "f+", "f-", "f*", "f/", "to_float", "to_f32", "sqrt":
				if n >= intervalNodes || mentions(t, bound) || mentions(t, anys) {
					return
				}
				v := iv.of(t)
				if v == nil || seen[t.SMT()] {
					return
				}
				seen[t.SMT()] = true
				n++
				facts = append(facts, v.facts(t, reals)...)
			}
		case *UF:
			for _, a := range t.Args {
				visit(a, bound)
			}
		case *Quant:
			inner := map[string]bool{}
			for k := range bound {
				inner[k] = true
			}
			for _, v := range t.Vars {
				inner[v.ID] = true
			}
			visit(t.Body, inner)
		}
	}
	for _, t := range append(append([]Term(nil), hyps...), goal) {
		visit(t, map[string]bool{})
	}
	return facts
}
