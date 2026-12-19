package check

import (
	"slices"
	"strconv"
	"strings"

	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// The bytes of texts, also of those in records, are in 0..255.
//
// A byte read by the program carries that fact (textByte). One that only a
// contract or an invariant names does not: saying it of every text would
// cost a quantified fact per text in every query, and almost no goal needs
// it. So it is said when a goal fails, about the texts at hand that the
// goal is connected to, and the goal is asked once more. That also keeps
// bytes that no text holds out of counterexamples.

// withBytes asks again for a goal that failed with the answer r and model,
// knowing that the bytes of the texts in reach are bytes.
func (fs *fstate) withBytes(goal static.Term, r static.Result, model map[string]string) (static.Result, map[string]string, error) {
	if r != static.Invalid && r != static.Unknown {
		return r, model, nil
	}
	texts := fs.textsInReach(goal)
	if len(texts) == 0 {
		return r, model, nil
	}
	ask := func(facts []static.Term) (static.Result, map[string]string, error) {
		return fs.c.solver.Check(fs.vars, append(fs.hyps[:len(fs.hyps):len(fs.hyps)], facts...), goal)
	}
	facts := make([]static.Term, len(texts))
	for i, t := range texts {
		facts[i] = allBytes(t.Data, t.Len)
	}
	again, m, err := ask(facts)
	if err != nil || again == static.Valid || again == static.Canceled {
		return again, nil, err
	}
	if r == static.Invalid && bytesOnly(texts, model) {
		return r, model, nil
	}
	// A counterexample to the goal and quantified facts often has contents
	// that cannot be shown. Say it only of the bytes that are read.
	facts = facts[:0]
	all := append(fs.hyps[:len(fs.hyps):len(fs.hyps)], goal)
	for _, t := range texts {
		for _, i := range static.GroundReads(all, t.Data) {
			facts = append(facts, byteFact(t.Data, t.Len, i))
		}
	}
	if len(facts) > 0 {
		if r3, m3, err := ask(facts); err != nil || r3 == static.Invalid {
			return r3, m3, err
		}
	}
	if again == static.Invalid {
		return again, m, nil
	}
	return r, model, nil // the first answer says more
}

// textsInReach lists the texts in scope (and in the function's result) that
// the path facts connect to goal. What is said of their bytes holds only
// below the length: contents past it are arbitrary.
func (fs *fstate) textsInReach(goal static.Term) []TyArr {
	var texts []TyArr
	seen := map[string]bool{}
	var walk func(t Ty, holes map[string]bool)
	walk = func(t Ty, holes map[string]bool) {
		switch t := t.(type) {
		case TyArr:
			if t.Elem.Kind != syntax.RByte || mentions(t.Data, holes) || mentions(t.Len, holes) {
				return
			}
			if key := t.Data.SMT() + " " + t.Len.SMT(); !seen[key] {
				seen[key] = true
				texts = append(texts, t)
			}
		case TyTup:
			for _, e := range t.Elems {
				walk(e, holes)
			}
		case TyRec:
			def, ok := fs.c.recs.get(t.Name)
			if !ok || def == nil || len(def.Texts) == 0 || len(t.Idx) != len(def.Params) {
				return
			}
			m := def.inst(t.Idx)
			for _, f := range def.Fields {
				walk(substTy(f.Ty, m), withHoles(holes, f.Holes))
			}
		}
	}
	for s := fs.scope; s != nil; s = s.up {
		walk(s.b.ty, nil)
	}
	if fs.returned != nil {
		walk(fs.returned, nil)
	}
	if len(texts) == 0 {
		return nil
	}
	reach := fs.reachable(goal)
	return slices.DeleteFunc(texts, func(t TyArr) bool {
		vs := map[string]*static.Var{}
		static.FreeVars(t.Data, vs)
		for id := range vs {
			if reach[id] != nil {
				return false
			}
		}
		return true
	})
}

// bytesOnly reports whether the contents that model gives to the texts are
// shown and hold only bytes.
func bytesOnly(texts []TyArr, model map[string]string) bool {
	for _, t := range texts {
		vs := map[string]*static.Var{}
		static.FreeVars(t.Data, vs)
		for id, v := range vs {
			if !v.S.IsArray() {
				continue
			}
			// "[0: 65, others: 4]"
			for _, e := range strings.Split(strings.Trim(model[id], "[]"), ", ") {
				_, b, _ := strings.Cut(e, ": ")
				if n, err := strconv.Atoi(b); err != nil || n < 0 || n > 255 {
					return false
				}
			}
		}
	}
	return true
}
