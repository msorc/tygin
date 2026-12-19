package static

import (
	"fmt"
	"math/big"
	"math/bits"
	"sort"
	"strings"
)

// The bit-vector retry (bits.go has the main encoding).
//
// The main encoding knows x & y of two unknowns only through the facts
// of bandFacts, so an identity like (x ^ y) ^ y == x is out of reach and
// a counterexample to a query with tg_band may be spurious. Asking every
// query over bit-vectors is not an option (int2bv in the main query timed
// out), but a query that mentions tg_band or tg_pow2 and was not proved
// is asked once more, over bit-vectors of one width W:
//
//   - the facts that share variables with the goal (transitively), and
//     the goal, are translated when they use only ints, bools, + - *,
//     Euclidean div/mod, the bitwise operators, wrap_W, ite, comparisons
//     and connectives (no arrays, quantifiers, spec fns or floats; such a
//     fact is left out);
//   - every int variable is taken to be in -2^63 .. 2^64 - 1 (the int64
//     and u64 ranges), every shift amount that is not a literal in
//     0..63, and every divisor that is not a literal nonzero. Under these
//     conditions C, W is chosen from the terms (bwidth) so that no
//     subterm can leave the W-bit signed range: the bit-vector operators
//     then compute exactly the integer ones (two's complement & | ^ ~ of
//     in-range values are what the infinite-precision operators give);
//   - unsat means: no counterexample satisfies C. The query is then
//     valid if the facts imply C, which is asked as an ordinary integer
//     query (cheap: ranges are facts of every runtime int in overflow
//     mode, see check/bits.go);
//   - sat gives values that satisfy C, so they are a counterexample to
//     the integer query itself, the facts left out aside: it replaces the
//     main encoding's model when no fact in the goal's cone was left out.
//
// Queries without tg_band and tg_pow2 never get here.

// BitsRange is a key in a counterexample model (no other keys) of a
// goal that holds for every int64 and u64 value of its variables, while
// the facts do not show they are in that range.
const BitsRange = "#bits-range"

// maxBVWidth bounds the bit-vector width of the retry: past it (deep
// products) the query is not retried.
const maxBVWidth = 512

// needsBits reports whether the query uses tg_band or tg_pow2, the
// operators the main encoding does not know exactly.
func needsBits(hyps []Term, goal Term) bool {
	decls, _ := bitSupport(append(append([]Term(nil), hyps...), goal))
	return len(decls) > 0
}

// bvEnc translates terms to bit-vectors of width w.
type bvEnc struct {
	w     int
	vars  map[string]*Var
	conds []Term // the integer conditions C (side conditions)
	seen  map[string]bool
}

// bvOK reports whether t is in the translated fragment.
func bvOK(t Term) bool {
	switch t := t.(type) {
	case *Var:
		return t.S == SInt || t.S == SBool
	case IntC, EnumC, BigC, BoolC:
		return true
	case *App:
		switch t.Op {
		case "+", "-", "*", "neg", "div", "mod", "/", "%", "&", "|", "^", "~", "<<", ">>", ">>>",
			"ite", "and", "or", "not", "=>", "<", "<=", ">", ">=":
		case "=", "distinct":
			if s := t.Args[0].Sort(); s != SInt && s != SBool {
				return false
			}
		default:
			if !IsWrapOp(t.Op) {
				return false
			}
		}
		for _, a := range t.Args {
			if !bvOK(a) {
				return false
			}
		}
		return true
	}
	return false
}

// constWidth is the signed width of the constant v.
func constWidth(v int64) int {
	if v < 0 {
		return bits.Len64(uint64(^v)) + 1
	}
	return bits.Len64(uint64(v)) + 1
}

// bwidth is a signed width that holds every value of the int term t
// when the conditions C hold (0 for a bool term), the widest of its
// subterms included.
func bwidth(t Term) int {
	switch t := t.(type) {
	case *Var:
		if t.S == SInt {
			return 65
		}
		return 0
	case IntC:
		return constWidth(t.V)
	case EnumC:
		return constWidth(t.V)
	case BigC:
		v := t.val()
		if v.Sign() < 0 {
			v.Not(v)
		}
		return v.BitLen() + 1
	case BoolC:
		return 0
	case *App:
		if t.Op == "/" || t.Op == "%" {
			return bwidth(t.expand())
		}
		ws := make([]int, len(t.Args))
		m := 0
		for i, a := range t.Args {
			ws[i] = bwidth(a)
			m = max(m, ws[i])
		}
		switch t.Op {
		case "+", "-":
			return m + 1
		case "neg":
			return ws[0] + 1
		case "*":
			return max(m, ws[0]+ws[1])
		case "div", "mod":
			return m + 2 // |x - x mod y| and |y| on the way
		case "<<":
			if k, ok := t.Args[1].(IntC); ok && k.V >= 0 && k.V < 64 {
				return max(m, ws[0]+int(k.V))
			}
			return max(m, ws[0]+64)
		}
		if t.Op == ">>>" {
			return max(m, 66) // works on the low 64 bits
		}
		if t.Op == "wrap_i128" {
			return max(m, 130)
		}
		if IsWrapOp(t.Op) {
			return max(m, 66)
		}
		return max(m, 8) // & | ^ ~ >> ite and the bool operators; 8 holds 64
	}
	return 0
}

// cond adds a side condition (once).
func (e *bvEnc) cond(c Term) {
	k := c.SMT()
	if !e.seen[k] {
		e.seen[k] = true
		e.conds = append(e.conds, c)
	}
}

// lit is the W-bit literal of the integer v.
func (e *bvEnc) lit(v *big.Int) string {
	m := new(big.Int).Lsh(big.NewInt(1), uint(e.w))
	r := new(big.Int).Mod(v, m)
	return fmt.Sprintf("(_ bv%s %d)", r.String(), e.w)
}

// enc translates t (in the fragment, width at most e.w).
func (e *bvEnc) enc(t Term) string {
	switch t := t.(type) {
	case *Var:
		if _, ok := e.vars[t.ID]; !ok {
			e.vars[t.ID] = t
			if t.S == SInt {
				e.cond(And(Bin(">=", t, Int(-1<<63)), Bin("<=", t, U64Max)))
			}
		}
		return t.ID
	case IntC:
		return e.lit(big.NewInt(t.V))
	case EnumC:
		return e.lit(big.NewInt(t.V))
	case BigC:
		return e.lit(t.val())
	case BoolC:
		return t.SMT()
	}
	a := t.(*App)
	if a.Op == "/" || a.Op == "%" {
		return e.enc(a.expand())
	}
	args := func() []string {
		out := make([]string, len(a.Args))
		for i, x := range a.Args {
			out[i] = e.enc(x)
		}
		return out
	}
	bin := func(op string) string {
		s := args()
		return fmt.Sprintf("(%s %s %s)", op, s[0], s[1])
	}
	switch a.Op {
	case "+":
		return bin("bvadd")
	case "-":
		return bin("bvsub")
	case "*":
		return bin("bvmul")
	case "neg":
		return "(bvneg " + e.enc(a.Args[0]) + ")"
	case "&":
		return bin("bvand")
	case "|":
		return bin("bvor")
	case "^":
		return bin("bvxor")
	case "~":
		return "(bvnot " + e.enc(a.Args[0]) + ")"
	case "<":
		return bin("bvslt")
	case "<=":
		return bin("bvsle")
	case ">":
		return bin("bvsgt")
	case ">=":
		return bin("bvsge")
	case "<<", ">>":
		k := a.Args[1]
		if c, ok := k.(IntC); !ok || c.V < 0 || c.V >= 64 {
			e.cond(And(Bin(">=", k, Int(0)), Bin("<", k, Int(64))))
		}
		if a.Op == "<<" {
			return bin("bvshl")
		}
		return bin("bvashr") // floor(x / 2^k)
	case ">>>":
		k := a.Args[1]
		if c, ok := k.(IntC); !ok || c.V < 0 || c.V >= 64 {
			e.cond(And(Bin(">=", k, Int(0)), Bin("<", k, Int(64))))
		}
		s := args()
		lo := func(t string) string { return fmt.Sprintf("((_ extract 63 0) %s)", t) }
		// the low 64 bits shifted as unsigned; k == 0 keeps x whole
		sh := fmt.Sprintf("((_ zero_extend %d) (bvlshr %s %s))", e.w-64, lo(s[0]), lo(s[1]))
		return fmt.Sprintf("(ite (= %s %s) %s %s)", s[1], e.lit(big.NewInt(0)), s[0], sh)
	case "div", "mod":
		y := a.Args[1]
		if c, ok := constInt(y); !ok || c == 0 {
			e.cond(Bin("distinct", y, Int(0)))
		}
		s := args()
		abs := s[1]
		if c, ok := constInt(y); !ok || c < 0 {
			abs = fmt.Sprintf("(ite (bvslt %s %s) (bvneg %s) %s)", s[1], e.lit(big.NewInt(0)), s[1], s[1])
		}
		r := fmt.Sprintf("(bvsmod %s %s)", s[0], abs) // Euclidean: 0 <= r < |y|
		if a.Op == "mod" {
			return r
		}
		return fmt.Sprintf("(bvsdiv (bvsub %s %s) %s)", s[0], r, s[1]) // exact
	}
	if IsWrapOp(a.Op) {
		b, signed := 64, false
		switch a.Op {
		case "wrap_u8", "wrap_i8":
			b = 8
		case "wrap_u16", "wrap_i16":
			b = 16
		case "wrap_u32", "wrap_i32":
			b = 32
		case "wrap_i128":
			b = 128
		}
		signed = strings.HasPrefix(a.Op, "wrap_i")
		ext := "zero_extend"
		if signed {
			ext = "sign_extend"
		}
		return fmt.Sprintf("((_ %s %d) ((_ extract %d 0) %s))", ext, e.w-b, b-1, e.enc(a.Args[0]))
	}
	s := args() // ite = distinct and or not =>
	return "(" + a.Op + " " + strings.Join(s, " ") + ")"
}

// bitRetry asks a query with tg_band or tg_pow2 again over bit-vectors
// (see the comment at the top). r and m are the main encoding's answer,
// returned when the retry decides nothing.
func (s *Solver) bitRetry(vars []*Var, hyps []Term, goal Term, r Result, m map[string]string) (Result, map[string]string, error) {
	goal = skolem(goal, new(int))
	if !bvOK(goal) {
		return r, m, nil
	}
	// The goal's cone: facts sharing variables with it, transitively.
	cone := map[string]bool{}
	gv := map[string]*Var{}
	FreeVars(goal, gv)
	for id := range gv {
		cone[id] = true
	}
	fvs := make([]map[string]*Var, len(hyps))
	for i, h := range hyps {
		fvs[i] = map[string]*Var{}
		FreeVars(h, fvs[i])
	}
	in := make([]bool, len(hyps))
	for changed := true; changed; {
		changed = false
		for i := range hyps {
			if in[i] {
				continue
			}
			for id := range fvs[i] {
				if cone[id] {
					in[i] = true
					break
				}
			}
			if !in[i] {
				continue
			}
			changed = true
			for id := range fvs[i] {
				cone[id] = true
			}
		}
	}
	var kept []Term
	complete := true
	w := bwidth(goal)
	for i, h := range hyps {
		if !in[i] {
			continue
		}
		if c, ok := h.(BoolC); ok && c.V {
			continue
		}
		if !bvOK(h) {
			complete = false
			continue
		}
		kept = append(kept, h)
		w = max(w, bwidth(h))
	}
	w++
	if w > maxBVWidth {
		return r, m, nil
	}
	e := &bvEnc{w: w, vars: map[string]*Var{}, seen: map[string]bool{}}
	var body strings.Builder
	for _, h := range kept {
		fmt.Fprintf(&body, "(assert %s)\n", e.enc(h))
	}
	fmt.Fprintf(&body, "(assert (not %s))\n", e.enc(goal))
	// The conditions, translated (enc may add more while translating:
	// only variables' ranges, which need no further conditions).
	for i := 0; i < len(e.conds); i++ {
		fmt.Fprintf(&body, "(assert %s)\n", e.enc(e.conds[i]))
	}
	canon, order := canonicalize(body.String(), e.vars)
	var b strings.Builder
	for k, id := range order {
		sort := "Bool"
		if e.vars[id].S == SInt {
			sort = fmt.Sprintf("(_ BitVec %d)", w)
		}
		fmt.Fprintf(&b, "(declare-const v%d %s)\n", k, sort)
	}
	b.WriteString(canon)
	r2, m2, err := s.answer(b.String(), order, limit{})
	if err != nil {
		return r, m, nil
	}
	switch r2 {
	case Invalid:
		if !complete {
			return r, m, nil
		}
		out := map[string]string{}
		for id, v := range m2 {
			out[id] = bvValue(v, w)
		}
		return Invalid, out, nil
	case Valid:
		// Valid if the facts imply the conditions.
		conds := append([]Term(nil), e.conds...)
		sort.Slice(conds, func(i, j int) bool { return IDLess(conds[i].SMT(), conds[j].SMT()) })
		c := And(conds...)
		r3, _, err := s.check(vars, hyps, c, limit{})
		if err == nil && r3 != Valid {
			// The conditions may fail where the goal holds anyway (a
			// quantified variable outside its guard's range).
			r3, _, err = s.check(vars, hyps, Or(goal, c), limit{})
		}
		if err == nil && r3 == Valid {
			return Valid, nil, nil
		}
		return Invalid, map[string]string{BitsRange: "true"}, nil
	}
	return r, m, nil
}

// bvValue reads a W-bit model value (#x.., #b..) as a signed decimal.
func bvValue(v string, w int) string {
	var n *big.Int
	var ok bool
	switch {
	case strings.HasPrefix(v, "#x"):
		n, ok = new(big.Int).SetString(v[2:], 16)
	case strings.HasPrefix(v, "#b"):
		n, ok = new(big.Int).SetString(v[2:], 2)
	case strings.HasPrefix(v, "(_ bv"):
		f := strings.Fields(strings.Trim(v, "()"))
		if len(f) >= 2 {
			n, ok = new(big.Int).SetString(strings.TrimPrefix(f[1], "bv"), 10)
		}
	}
	if !ok {
		return v
	}
	if n.Bit(w-1) == 1 {
		n.Sub(n, new(big.Int).Lsh(big.NewInt(1), uint(w)))
	}
	return n.String()
}

// skolem replaces each 'forall' in a positive position of a goal (under
// and, or, and the right of =>) by its body, with fresh variables for
// the bound ones: the goal fails exactly when it fails for some values
// of them. Each quantifier gets its own variables (n counts them), since
// two of them in an 'or' may fail at different values.
func skolem(t Term, n *int) Term {
	switch t := t.(type) {
	case *Quant:
		if !t.All {
			return t
		}
		*n++
		m := map[string]Term{}
		for _, v := range t.Vars {
			m[v.ID] = &Var{ID: fmt.Sprintf("%s.sk%d", v.ID, *n), Display: v.Display, S: v.S, Any: true}
		}
		return skolem(Subst(t.Body, m), n)
	case *App:
		switch t.Op {
		case "and", "or":
			args := make([]Term, len(t.Args))
			for i, a := range t.Args {
				args[i] = skolem(a, n)
			}
			return &App{Op: t.Op, Args: args}
		case "=>":
			return &App{Op: "=>", Args: []Term{t.Args[0], skolem(t.Args[1], n)}}
		}
	}
	return t
}
