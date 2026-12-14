package check

import (
	"fmt"
	"strings"

	"github.com/misha/tygin/internal/format"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Explanations for failed proofs, in user terms (see failure in check.go).

// whyNoProgress explains a failed measure step of a loop: the measure's
// value at the start and the end of the iteration in the counterexample,
// the paths through the body on which it does not shrink, the vars of
// the measure those paths leave unchanged, and the fix.
func (fs *fstate) whyNoProgress(l *loopCtx, decs []syntax.Expr, src, at string, before, after []static.Term, headTy []Ty, model map[string]string) []string {
	var notes []string
	end, span := "at its end", "by the iteration"
	if at != "" {
		end, span = "at "+at, "before "+at
	}
	if model != nil {
		bv, ok1 := evalAll(before, model)
		av, ok2 := evalAll(after, model)
		d := 0 // first component that changes
		if ok1 && ok2 {
			for d < len(bv)-1 && av[d] == bv[d] {
				d++
			}
		}
		bs, as := tupleVals(bv), tupleVals(av)
		switch {
		case ok1 && len(bv) == 1 && bv[0] < 0:
			return []string{
				fmt.Sprintf("the measure %s is %d at the start of the iteration, but it must stay >= 0 while the loop runs", src, bv[0]),
				fmt.Sprintf("add an invariant that keeps %s >= 0 (such as a bound on the loop variable)", src),
			}
		case ok1 && ok2 && av[d] == bv[d] && d == len(bv)-1:
			notes = append(notes, fmt.Sprintf("the measure %s is %s at the start of the iteration and still %s %s", src, bs, as, end))
		case ok1 && ok2 && av[d] > bv[d]:
			notes = append(notes, fmt.Sprintf("the measure %s is %s at the start of the iteration and grows to %s %s", src, bs, as, end),
				"a measure counts down to 0: for a loop that counts up to a bound, use the distance left (like 'n - i')")
			return notes
		case ok1 && ok2 && len(bv) > 1 && bv[d] < 0:
			return []string{
				fmt.Sprintf("the measure %s is %s at the start of the iteration and %s %s, but the component that shrinks is negative before", src, bs, as, end),
				"add an invariant that keeps the component that shrinks >= 0",
			}
		case ok1 && ok2:
			notes = append(notes, fmt.Sprintf("the measure %s is %s at the start of the iteration and %s %s", src, bs, as, end))
		}
	}
	shrink := lexDecreases(before, after, false)
	// The vars the measure mentions, as they were at the head and are now.
	inMeasure := map[string]bool{}
	for _, dec := range decs {
		walkExpr(dec, func(e syntax.Expr) {
			switch e := e.(type) {
			case *syntax.VarE:
				inMeasure[e.Name] = true
			case *syntax.FieldE:
				if v := rootVar(e); v != nil {
					inMeasure[v.Name] = true
				}
			}
		})
	}
	valid := func(extra, goal static.Term) bool {
		hyps := append(fs.hyps[:len(fs.hyps):len(fs.hyps)], extra)
		r, _, err := fs.c.solver.Check(fs.vars, hyps, goal)
		return err == nil && r == static.Valid
	}
	// unchanged lists, as phrases, the parts of the measure's vars that
	// the iteration leaves as they were (under the extra condition), and
	// the names of those vars.
	unchanged := func(extra static.Term) (phrases, names []string) {
		for k, b := range l.muts {
			if !inMeasure[b.name] || fs.lookupBinding(b.name) != b {
				continue
			}
			same, what := sameIndex(headTy[k], b.ty, b.name)
			if same != nil && valid(extra, same) {
				phrases = append(phrases, what)
				names = append(names, b.name)
			}
		}
		return phrases, names
	}
	var fixed []string
	shown := 0
	for _, g := range l.paths {
		var failing []loopPath
		for _, p := range g {
			if !valid(p.cond, shrink) {
				failing = append(failing, p)
			}
		}
		if len(failing) == 0 || len(failing) == len(g) {
			continue // this branch does not make the difference
		}
		for _, p := range failing {
			if shown == 3 || p.desc == "" {
				continue
			}
			shown++
			if u, names := unchanged(p.cond); len(u) > 0 {
				notes = append(notes, fmt.Sprintf("on the path %s, %s %s not changed", p.desc, joinAnd(u), isAre(len(u))))
				fixed = append(fixed, names...)
			} else {
				notes = append(notes, fmt.Sprintf("it does not shrink on the path %s", p.desc))
			}
		}
	}
	if shown == 0 {
		if u, names := unchanged(static.Bool(true)); len(u) > 0 {
			notes = append(notes, fmt.Sprintf("%s %s not changed %s", joinAnd(u), isAre(len(u)), span))
			fixed = append(fixed, names...)
		}
	}
	if len(fixed) > 0 {
		notes = append(notes, fmt.Sprintf("change %s on every path that goes on to the next iteration, or leave the loop on that path with 'break'", quoteJoin(dedup(fixed))))
	} else {
		notes = append(notes, fmt.Sprintf("every path that goes on to the next iteration must make %s smaller; a path that should end the loop can 'break'", src))
	}
	return notes
}

// whyNoDescent explains a failed measure step at a recursive call: the
// caller's measure on entry and the callee's at this call.
func whyNoDescent(cur, next []static.Term, curSrc, nextSrc string, model map[string]string) []string {
	if model == nil {
		return nil
	}
	cv, ok1 := evalAll(cur, model)
	nv, ok2 := evalAll(next, model)
	if !ok1 {
		return nil
	}
	if len(cv) == 1 && cv[0] < 0 {
		return []string{fmt.Sprintf("the measure %s is %d on entry, but it must be >= 0 where the function recurses", curSrc, cv[0])}
	}
	if !ok2 {
		return nil
	}
	d := 0 // first component that changes
	for d < len(cv)-1 && nv[d] == cv[d] {
		d++
	}
	if len(cv) > 1 && nv[d] < cv[d] && cv[d] < 0 {
		return []string{fmt.Sprintf("the measure %s is %s on entry and %s for this call, but the component that shrinks is negative on entry", curSrc, tupleVals(cv), tupleVals(nv)),
			"keep that component >= 0 with a 'requires'"}
	}
	call := ""
	if nextSrc != curSrc {
		call = " (" + nextSrc + ")"
	}
	still := ""
	if nv[d] == cv[d] && d == len(cv)-1 {
		still = "still "
	}
	return []string{fmt.Sprintf("the measure %s is %s on entry and %s%s for this call%s", curSrc, tupleVals(cv), still, tupleVals(nv), call),
		"each recursive call must pass arguments that make the measure smaller, or the call must be on a path that stops recursing"}
}

// evalAll evaluates every term in the model.
func evalAll(ts []static.Term, model map[string]string) ([]int64, bool) {
	out := make([]int64, len(ts))
	for i, t := range ts {
		v, ok := static.Eval(t, model)
		if !ok {
			return nil, false
		}
		out[i] = v
	}
	return out, true
}

// tupleVals prints measure values: one as is, several as a tuple.
func tupleVals(vs []int64) string {
	parts := make([]string, len(vs))
	for i, v := range vs {
		parts[i] = fmt.Sprint(v)
	}
	return tupleText(parts)
}

// sameIndex says that the var name, of type h before and t now, has the
// same indices in both (nil if they carry none to compare), and names
// that part of it for a message: "'i'", "the length of 'a'".
func sameIndex(h, t Ty, name string) (static.Term, string) {
	q := "'" + name + "'"
	switch h := h.(type) {
	case TyInt:
		if t, ok := t.(TyInt); ok {
			return static.Eq(h.Idx, t.Idx), q
		}
	case TyU64:
		if t, ok := t.(TyU64); ok {
			return static.Eq(h.Idx, t.Idx), q
		}
	case TyI128:
		if t, ok := t.(TyI128); ok {
			return static.Eq(h.Idx, t.Idx), q
		}
	case TyBool:
		if t, ok := t.(TyBool); ok {
			return static.Eq(h.Idx, t.Idx), q
		}
	case TyFloat:
		if t, ok := t.(TyFloat); ok && h.Idx != nil && t.Idx != nil && h.W32 == t.W32 {
			return static.Eq(h.Idx, t.Idx), q
		}
	case TyArr:
		if t, ok := t.(TyArr); ok {
			return static.Eq(h.Len, t.Len), "the length of " + q
		}
	case TyEnum:
		if t, ok := t.(TyEnum); ok && len(t.Idx) == len(h.Idx) && len(h.Idx) > 0 {
			eqs := make([]static.Term, len(h.Idx))
			for i := range h.Idx {
				eqs[i] = static.Eq(h.Idx[i], t.Idx[i])
			}
			what := "the index of " + q
			if len(h.Idx) > 1 {
				what = "the indices of " + q
			}
			return static.And(eqs...), what
		}
	}
	return nil, ""
}

func quoteJoin(names []string) string {
	q := make([]string, len(names))
	for i, n := range names {
		q[i] = "'" + n + "'"
	}
	return joinAnd(q)
}

func joinAnd(q []string) string {
	if len(q) == 1 {
		return q[0]
	}
	return strings.Join(q[:len(q)-1], ", ") + " and " + q[len(q)-1]
}

func isAre(n int) string {
	if n == 1 {
		return "is"
	}
	return "are"
}

func dedup(xs []string) []string {
	seen := map[string]bool{}
	var out []string
	for _, x := range xs {
		if !seen[x] {
			seen[x] = true
			out = append(out, x)
		}
	}
	return out
}

// srcText is the source form of an expression, on one line.
func srcText(e syntax.Expr) string {
	s := format.ExprString(e)
	if i := strings.IndexByte(s, '\n'); i >= 0 {
		s = s[:i] + " ..."
	}
	return s
}
