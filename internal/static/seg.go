package static

// Sequence slices a[i..j] in specifications.
//
// A slice is a contents term like any other, so it may stand wherever
// contents do (spec fn and lemma arguments, ==, ghosts) and it works in
// signatures, where no fact can be added on the side. The solver sees a
// macro over a lambda:
//
//	(define-fun tg_seg_i ((a (Array Int Int)) (lo Int) (hi Int)) (Array Int Int)
//	  (lambda ((k Int)) (ite (and (<= 0 k) (< k (- hi lo))) (select a (+ lo k)) 0)))
//
// It is total (0, or false, outside the range), so two slices with the
// same elements are equal arrays, and a write into the array is a write
// into the slice by the theory of arrays alone, with no quantifier to
// instantiate. Reads of slices never reach the solver as such: lowerSeg
// turns them into reads of the array, which is what lets quantified
// spec fns (sorted) over a slice be instantiated from the goal's terms.
//
// Measured (z3 4.x, 5 s timeout) on proofs that hold and on proofs that
// fail:
//
//   - this encoding: holding proofs in ~10 ms; failing ones get a
//     counterexample in ~10 ms, except when the facts hold an
//     uninterpreted spec fn of a slice (mset(a[lo..hi], n), so perm):
//     then Z3 gives up at once ('incomplete (theory array)': no model of
//     a function of a lambda), a quick "gave up", never a timeout;
//   - an uninterpreted seg with a guarded "element k is a[lo + k]"
//     axiom plus a "slice of a store" axiom: failing proofs 'unknown',
//     some only at the 10 s timeout;
//   - the same with a total (ite) element axiom: 'unknown' in up to
//     0.8 s;
//   - a constant per slice defined by two guarded quantifiers (the
//     'slice' built-in's form; a spec term has no place for the side
//     facts, so per query): failing perm proofs ran to the timeout;
//   - without lowerSeg, a quantified spec fn over a slice in the facts
//     (sorted(a[lo..hi], ..)) made even holding proofs time out.

// lowerSeg rewrites the reads of slices in t into reads of the arrays
// they come from, before t goes to the solver. A spec fn applied to a
// slice reads it under a quantifier ('forall i :: .. a[lo..hi][i]'),
// and the solver can instantiate such a quantifier only from terms it
// sees: the goals read 'a[k]', never 'a[lo..hi][k - lo]'. So a bound
// variable v read as a[lo..hi][v] is shifted (v = v' - lo, a bijection)
// and the read becomes 'if lo <= v' < hi { a[v'] } else { 0 }', whose
// trigger is a[v']; any other read a[lo..hi][t] becomes 'if 0 <= t <
// hi - lo { a[lo + t] } else { 0 }'. Both are exact (the slice is 0
// outside its range), so this changes how the solver searches, not
// what holds. Slices that are not read (arguments of an uninterpreted
// mset, sides of ==) stay macros (segSupport).
func lowerSeg(t Term) Term {
	if !hasSeg(t) {
		return t
	}
	switch t := t.(type) {
	case *App:
		args := make([]Term, len(t.Args))
		for i, a := range t.Args {
			args[i] = lowerSeg(a)
		}
		if t.Op == "select" {
			if s, ok := args[0].(*App); ok && s.Op == "seg" {
				arr, lo, hi := s.Args[0], s.Args[1], s.Args[2]
				in := And(Bin("<=", Int(0), args[1]), Bin("<", args[1], Bin("-", hi, lo)))
				return Ite(in, Select(arr, Bin("+", lo, args[1])), segZero(arr.Sort()))
			}
			return Select(args[0], args[1])
		}
		return rebuild(t.Op, args)
	case *UF:
		args := make([]Term, len(t.Args))
		for i, a := range t.Args {
			args[i] = lowerSeg(a)
		}
		n := *t
		n.Args = args
		return &n
	case *Quant:
		body := t.Body
		vars := append([]*Var(nil), t.Vars...)
		bound := map[string]bool{}
		for _, v := range t.Vars {
			bound[v.ID] = true
		}
		for k, v := range vars {
			lo := shiftOf(body, v, bound)
			if lo == nil {
				continue
			}
			nv := &Var{ID: v.ID + "s", Display: v.Display, S: v.S, Names: v.Names}
			body = shiftVar(body, v, nv, lo)
			vars[k] = nv
		}
		return &Quant{All: t.All, Vars: vars, Body: lowerSeg(body)}
	}
	return t
}

func hasSegAny(ts []Term) bool {
	for _, t := range ts {
		if hasSeg(t) {
			return true
		}
	}
	return false
}

// MentionsSlice reports whether t mentions a slice a[i..j].
func MentionsSlice(t Term) bool { return hasSeg(t) }

// hasSeg reports whether t mentions a slice.
func hasSeg(t Term) bool {
	found := false
	walk(t, func(x Term) {
		if a, ok := x.(*App); ok && a.Op == "seg" {
			found = true
		}
	})
	return found
}

// shiftOf finds the start lo of a slice read at the bound variable v
// (a[lo..hi][v]), when lo does not depend on the quantifier's own
// variables; nil if there is none.
func shiftOf(t Term, v *Var, bound map[string]bool) Term {
	var lo Term
	walk(t, func(x Term) {
		if lo != nil {
			return
		}
		if a, ok := x.(*App); ok && a.Op == "select" {
			if s, ok := a.Args[0].(*App); ok && s.Op == "seg" {
				if iv, ok := a.Args[1].(*Var); ok && iv.ID == v.ID {
					fv := map[string]*Var{}
					FreeVars(s.Args[1], fv)
					for id := range fv {
						if bound[id] {
							return
						}
					}
					lo = s.Args[1]
				}
			}
		}
	})
	return lo
}

// shiftVar replaces the bound variable v by nv - lo in t, turning each
// read a[lo..hi][v] (with this lo) into a read of a at nv.
func shiftVar(t Term, v, nv *Var, lo Term) Term {
	switch t := t.(type) {
	case *Var:
		if t.ID == v.ID {
			return Bin("-", nv, lo)
		}
		return t
	case *App:
		if t.Op == "select" {
			if s, ok := t.Args[0].(*App); ok && s.Op == "seg" {
				if iv, ok := t.Args[1].(*Var); ok && iv.ID == v.ID && s.Args[1].SMT() == lo.SMT() {
					arr := shiftVar(s.Args[0], v, nv, lo)
					hi := shiftVar(s.Args[2], v, nv, lo)
					in := And(Bin("<=", lo, nv), Bin("<", nv, hi))
					return Ite(in, Select(arr, nv), segZero(arr.Sort()))
				}
			}
		}
		args := make([]Term, len(t.Args))
		for i, a := range t.Args {
			args[i] = shiftVar(a, v, nv, lo)
		}
		if t.Op == "select" || t.Op == "store" || t.Op == "seg" {
			return &App{Op: t.Op, Args: args}
		}
		return rebuild(t.Op, args)
	case *UF:
		args := make([]Term, len(t.Args))
		for i, a := range t.Args {
			args[i] = shiftVar(a, v, nv, lo)
		}
		n := *t
		n.Args = args
		return &n
	case *Quant:
		for _, b := range t.Vars {
			if b.ID == v.ID {
				return t // shadowed
			}
		}
		return &Quant{All: t.All, Vars: t.Vars, Body: shiftVar(t.Body, v, nv, lo)}
	}
	return t
}

// segZero is a slice's value outside its range.
func segZero(s Sort) Term {
	if s == SArrBool {
		return Bool(false)
	}
	return Int(0)
}

// segFun is the solver's name of the slice macro for a contents sort.
func segFun(s Sort) string {
	if s == SArrBool {
		return "tg_seg_b"
	}
	return "tg_seg_i"
}

// segSupport declares the slice macros the terms use.
func segSupport(ts []Term) []string {
	used := map[Sort]bool{}
	for _, t := range ts {
		walk(t, func(x Term) {
			if a, ok := x.(*App); ok && a.Op == "seg" {
				used[a.Args[0].Sort()] = true
			}
		})
	}
	var out []string
	for _, s := range []Sort{SArrInt, SArrBool} {
		if !used[s] {
			continue
		}
		zero := "0"
		if s == SArrBool {
			zero = "false"
		}
		out = append(out, "(define-fun "+segFun(s)+" ((tg_sa "+s.smt()+") (tg_slo Int) (tg_shi Int)) "+s.smt()+
			" (lambda ((tg_sk Int)) (ite (and (<= 0 tg_sk) (< tg_sk (- tg_shi tg_slo))) (select tg_sa (+ tg_slo tg_sk)) "+zero+")))")
	}
	return out
}
