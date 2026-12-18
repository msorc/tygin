package check

import (
	"fmt"
	"maps"
	"slices"
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Contracts that can never hold. 'requires x > 0 && x < 0' makes every
// proof in the body succeed and no call possible; a record whose
// 'requires' no value satisfies does the same to all that takes one.
// Neither is wrong as such, so both are warnings, given only when the
// solver proves the contradiction: no answer in time means silence.

// reqPart is one conjunct of a 'requires', as written and as a term.
type reqPart struct {
	src  syntax.Expr
	term static.Term
}

// reqParts splits the clause e, elaborated to t, at its '&&'s.
func reqParts(e syntax.Expr, t static.Term) []reqPart {
	b, ok := e.(*syntax.BinE)
	a, isAnd := t.(*static.App)
	if ok && b.Op == "&&" && isAnd && a.Op == "and" && len(a.Args) == 2 {
		return append(reqParts(b.L, a.Args[0]), reqParts(b.R, a.Args[1])...)
	}
	return []reqPart{{e, t}}
}

// saysFalse reports whether a conjunct of the clauses is the literal
// 'false': the author states that the case is impossible.
func saysFalse(clauses []syntax.Expr) bool {
	for _, e := range clauses {
		for _, c := range conjuncts(e) {
			if b, ok := c.(*syntax.BoolE); ok && !b.Val {
				return true
			}
		}
	}
	return false
}

// contract is a function's 'requires' or a record's invariant, together
// with what its types say anyway.
type contract struct {
	types []static.Term
	parts []reqPart
	of    string // what types are, for messages
}

// impossible reports whether the solver proves that the types and the
// parts contradict each other. It is one cheap query.
func (c *checker) impossible(types []static.Term, parts []reqPart) bool {
	hyps := types[:len(types):len(types)]
	for _, p := range parts {
		hyps = append(hyps, p.term)
	}
	return c.solver.Contradictory(hyps)
}

// conflict finds, in a contradictory contract, the first part that
// contradicts what is before it (nil: the types alone are impossible)
// and says what it contradicts.
func (c *checker) conflict(k contract) (at *reqPart, why string) {
	if c.impossible(k.types, nil) {
		return nil, ""
	}
	n := 1
	for n < len(k.parts) && !c.impossible(k.types, k.parts[:n]) {
		n++
	}
	at = &k.parts[n-1]
	with := slices.Clone(k.parts[:n-1])
	for i := 0; i < len(with); {
		rest := slices.Delete(slices.Clone(with), i, i+1)
		if c.impossible(k.types, append(slices.Clone(rest), *at)) {
			with = rest
		} else {
			i++
		}
	}
	var others []string
	for _, p := range with {
		others = append(others, "'"+srcText(p.src)+"'")
	}
	if len(others) == 0 || !c.impossible(nil, append(with, *at)) {
		others = append(others, k.of)
	}
	if len(others) == 1 && len(with) == 0 && c.impossible(nil, []reqPart{*at}) {
		return at, fmt.Sprintf("'%s' is false for every value", srcText(at.src))
	}
	return at, fmt.Sprintf("'%s' cannot hold together with %s", srcText(at.src), strings.Join(others, " and "))
}

// vacuousContracts warns about the functions and records whose
// 'requires' can never hold. The instances of a generic (and the copies
// of a trait's default method) are one function: it is reported only if
// its contract is impossible in every one of them, since a contract may
// well rule out one type. Usually the first instance settles it.
func (c *checker) vacuousContracts() []*diag.Error {
	recs := map[diag.Pos][]*RecDef{}
	for _, k := range c.recs.keys() {
		if def := c.recs.at(k); len(def.Req) > 0 && !saysFalse(def.Decl.Requires) {
			recs[def.Decl.Pos] = append(recs[def.Decl.Pos], def)
		}
	}
	recAt := sortedPos(recs)
	bad := make([]bool, len(recAt))
	warns := parallel(len(recAt), func(i int) []*diag.Error {
		defs := recs[recAt[i]]
		for _, def := range defs {
			if k := c.recContract(def); !c.impossible(k.types, k.parts) {
				return nil
			}
		}
		bad[i] = true
		return c.recVacuous(defs[0])
	})
	badRec := map[string]bool{}
	for i, p := range recAt {
		for _, def := range recs[p] {
			badRec[def.Decl.Name] = bad[i]
		}
	}

	sigs := map[diag.Pos][]*Sig{}
	for _, m := range []map[string]*Sig{c.sigs, c.implSpec} {
		for _, k := range slices.Sorted(maps.Keys(m)) {
			s := m[k]
			if d := s.Decl; len(s.Req) > 0 && !saysFalse(d.Requires) && !saysFalse(d.Ensures) {
				sigs[d.Pos] = append(sigs[d.Pos], s)
			}
		}
	}
	sigAt := sortedPos(sigs)
	warns = append(warns, parallel(len(sigAt), func(i int) []*diag.Error {
		group := sigs[sigAt[i]]
		for _, s := range group {
			if k := sigContract(s); !c.impossible(k.types, k.parts) {
				return nil
			}
		}
		for _, p := range group[0].Params {
			if r, ok := p.Ty.(TyRec); ok && badRec[r.Name] {
				return nil // the record's own warning says it
			}
		}
		return c.sigVacuous(group[0])
	})...)
	// An impl's method repeats its trait's clause: one warning at each.
	var out []*diag.Error
	seen := map[diag.Pos]bool{}
	for _, es := range warns {
		for _, e := range es {
			if !seen[e.Pos] {
				seen[e.Pos] = true
				out = append(out, e)
			}
		}
	}
	return out
}

func sortedPos[T any](m map[diag.Pos]T) []diag.Pos {
	var ps []diag.Pos
	for p := range m {
		ps = append(ps, p)
	}
	sort.Slice(ps, func(i, j int) bool {
		if ps[i].File != ps[j].File {
			return ps[i].File < ps[j].File
		}
		return ps[i].Before(ps[j])
	})
	return ps
}

// sigContract is what a call must satisfy. The ints of a function are
// runtime values, in int64's range; those of a lemma are any integers.
func sigContract(s *Sig) contract {
	k := contract{types: s.Hyps[:s.reqAt:s.reqAt], parts: s.Req, of: "the parameter types"}
	if s.Decl.Kind == syntax.KFn {
		for _, p := range s.Params {
			k.types = appendRanges(k.types, p.Ty)
		}
	}
	return k
}

func appendRanges(to []static.Term, t Ty) []static.Term {
	switch t := t.(type) {
	case TyInt:
		return append(to, inInt64(t.Idx))
	case TyArr:
		return append(to, inInt64(t.Len))
	}
	return to
}

// recContract is what a value of the record satisfies: its invariant
// and the ranges of its fields.
func (c *checker) recContract(def *RecDef) contract {
	k := contract{types: slices.Clone(def.Inv[:def.reqAt]), parts: def.Req, of: "the field types"}
	for _, f := range def.Fields {
		k.types = append(k.types, f.Hyps...)
		k.types = append(k.types, c.tyInvariants(f.Ty)...)
		if a, ok := f.Ty.(TyArr); ok {
			k.types = append(k.types, static.Bin(">=", a.Len, static.Int(0)))
		}
		k.types = appendRanges(k.types, f.Ty)
	}
	return k
}

func (c *checker) recVacuous(def *RecDef) []*diag.Error {
	name := def.Decl.Name
	if def.Generic != "" {
		name = def.Generic
	}
	at, why := c.conflict(c.recContract(def))
	if at == nil {
		return nil // its field types alone: not about the 'requires'
	}
	e := diag.Errorf(at.src.Info().Pos, "no value of type '%s' can exist: its 'requires' can never hold", name)
	e.Warning = true
	e.Note("%s", why)
	e.Note("everything proved about such a value holds only because there is none; if that is the point, write 'requires false'")
	return []*diag.Error{e}
}

func (c *checker) sigVacuous(s *Sig) []*diag.Error {
	d := s.Decl
	name := archDisplay(d.Name)
	if isInstance(d) && (s.Arch || c.impossible(nil, s.Req)) {
		name, _, _ = strings.Cut(name, "[") // at every type, not only this one
	}
	at, why := c.conflict(sigContract(s))
	pos := d.Pos
	if at != nil {
		pos = at.src.Info().Pos
	} else {
		why = "the types of its parameters contradict each other"
	}
	e := diag.Errorf(pos, "'%s' can never be called: its 'requires' can never hold", name)
	e.Warning = true
	e.Note("%s", why)
	if d.Body != nil {
		e.Note("every proof in its body succeeds only because of this, whatever the body does")
	}
	e.Note("correct the clause; if the case is meant to be impossible, say so: 'ensures false' (or 'requires false')")
	return []*diag.Error{e}
}
