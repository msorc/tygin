package check

import (
	"fmt"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
)

// What a loop body, a closure body or a function writes is found from
// its syntax before its types are known (assignedIn, writtenCaptures,
// computeWrites), so that only that is forgotten: at the loop head, when
// a closure is called again, after a call. The rest is *kept*: the code
// around goes on knowing it. That is an invariant like any other, and it
// is checked as one: where an iteration, a call of the closure or the
// function ends, a kept index that is not the term it was at the start
// must be proved equal to it. The terms are the same unless the syntactic
// pass missed a write, so this normally costs nothing; a miss is an
// error here instead of a false fact there. The same goes for the fields of
// the elements of an array (fieldsKept) and for the elements that are not written
// (elemsKept): there it is a fact about them all.

// stateTerms are the static terms of a value that a write may change,
// in an order that depends only on its shape.
func stateTerms(t Ty) []static.Term {
	switch t := t.(type) {
	case TyArr:
		if t.Data != nil {
			return []static.Term{t.Len, t.Data}
		}
	case TyData:
		return []static.Term{t.Idx}
	case TyTup:
		var out []static.Term
		for _, e := range t.Elems {
			out = append(out, stateTerms(e)...)
		}
		return out
	}
	return indexTerms(t)
}

// stillKept proves that now has every index of start that was kept from
// before: those that start took over unchanged.
func (fs *fstate) stillKept(b *binding, before, start, now Ty, pos diag.Pos, msg, note string) {
	if hasErr(before) || hasErr(start) || hasErr(now) {
		return
	}
	bt, st, nt := stateTerms(before), stateTerms(start), stateTerms(now)
	if len(bt) != len(st) || len(st) != len(nt) {
		return // a type error, reported elsewhere
	}
	var changed []static.Term
	for i, t := range st {
		if t != nil && nt[i] != nil && bt[i] != nil && nt[i].SMT() != t.SMT() && bt[i].SMT() == t.SMT() {
			changed = append(changed, static.Eq(nt[i], t))
		}
	}
	if len(changed) > 0 {
		fs.prove(static.And(changed...), pos, fmt.Sprintf(msg, b.name), note)
	}
}

// paramsKept proves, where the function returns, that what a borrowed
// parameter has no post-state for is as the caller lent it.
func (fs *fstate) paramsKept() {
	if fs.dead != alive || fs.params == nil {
		return
	}
	for i, p := range fs.sig.Params {
		b := fs.params[i]
		if !p.Borrow {
			continue
		}
		start, now := p.Ty, b.ty
		if fs.sig.Decl != nil {
			fs.fieldsKept(b, start, start, now, fs.c.paramPaths(fs.sig.Decl, i), fs.sig.Decl.Pos, "the function changes '%s', which its callers do not see",
				"write it directly in the function, not through another name")
			fs.elemsKept(b, start, now, fs.c.callHits(fs.sig, i, nil), fs.sig.Decl.Pos, "the function changes '%s', which its callers do not see",
				"write it directly in the function, not through another name")
		}
		// A part with a post-state tells the caller its new value itself.
		switch t := now.(type) {
		case TyArr:
			if p.Post != nil {
				continue
			}
		case TyRec:
			idx := append([]static.Term(nil), t.Idx...)
			s, ok := start.(TyRec)
			for j, v := range p.PostIdx {
				if ok && v != nil {
					idx[j] = s.Idx[j]
				}
			}
			now = TyRec{t.Name, idx, t.Copy}
		case TyTup:
			s, ok := start.(TyTup)
			if ok && p.PostIdx != nil {
				old := map[int]static.Term{}
				for j, l := range fs.c.tupLeaves(s, "") {
					if p.PostIdx[j] != nil {
						old[j] = l.term
					}
				}
				now = fs.c.setLeaves(t, old)
			}
		}
		fs.stillKept(b, start, start, now, fs.sig.Decl.Pos, "the function changes '%s', which its callers do not see",
			"write it directly in the function, not through another name")
	}
}
