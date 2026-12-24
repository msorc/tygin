package static

import "strings"

// Quantifier triggers (patterns). 'forall i {a[i]} :: P(i)' tells the
// solver to instantiate the quantifier with the i of every term a[i]
// it meets, and with no other: the user decides which terms start an
// instantiation, instead of the solver's own choice, which may change
// between solver versions or loop (matching loops). Triggers never
// change what is true, only what the solver tries, so dropping one is
// always sound.

// TriggerOK says why a multi-pattern over the bound vars is not one
// the solver takes ("" if it is): each term is an array read or an
// application of an uninterpreted function, built only from reads,
// writes, uninterpreted functions, + - * and variables and constants
// (Z3 warns about other symbols, 'if' for one, and rejects a bare
// variable), and the group names every bound variable.
func TriggerOK(vars []*Var, group []Term) string {
	if len(group) == 0 {
		return "a trigger needs at least one term"
	}
	bound := map[string]bool{}
	for _, v := range vars {
		bound[v.ID] = true
	}
	seen := map[string]bool{}
	var bad string
	var ok func(t Term) bool
	ok = func(t Term) bool {
		switch t := t.(type) {
		case *Var:
			if bound[t.ID] {
				seen[t.ID] = true
			}
			return true
		case IntC, BoolC, EnumC, BigC:
			return true
		case *UF:
			for _, a := range t.Args {
				if !ok(a) {
					return false
				}
			}
			return true
		case *App:
			if isStructOp(t.Op) || isRowOp(t.Op) { // a struct value or a field of one, a row
				for _, a := range t.Args {
					if !ok(a) {
						return false
					}
				}
				return true
			}
			switch t.Op {
			case "select", "store", "+", "-", "*", "neg":
				for _, a := range t.Args {
					if !ok(a) {
						return false
					}
				}
				return true
			}
			bad = "'" + t.String() + "'"
		case *Quant:
			bad = "a quantifier"
		default:
			bad = "'" + t.String() + "'"
		}
		return false
	}
	for _, t := range group {
		switch a := t.(type) {
		case *UF:
		case *App:
			if a.Op != "select" {
				return "a trigger term is an array read a[i] or a call of an uninterpreted or opaque spec fn, not '" + t.String() + "'"
			}
		default:
			return "a trigger term is an array read a[i] or a call of an uninterpreted or opaque spec fn, not '" + t.String() + "'"
		}
		before := len(seen)
		if !ok(t) {
			return "a trigger term may contain only array reads, spec fn calls, + - * and variables, not " + bad
		}
		fv := map[string]*Var{}
		FreeVars(t, fv)
		named := false
		for id := range fv {
			named = named || bound[id]
		}
		if !named && len(seen) == before {
			return "the trigger term '" + t.String() + "' names no bound variable"
		}
	}
	for _, v := range vars {
		if !seen[v.ID] {
			return "the trigger does not mention the bound variable '" + v.String() + "'"
		}
	}
	return ""
}

// patterned adds the valid triggers to the SMT text of a body.
func (q *Quant) patterned(body string) string {
	var pats []string
	for _, g := range q.Triggers {
		if TriggerOK(q.Vars, g) != "" {
			continue
		}
		ts := make([]string, len(g))
		for i, t := range g {
			ts[i] = t.SMT()
		}
		pats = append(pats, ":pattern ("+strings.Join(ts, " ")+")")
	}
	if len(pats) == 0 {
		return body
	}
	return "(! " + body + " " + strings.Join(pats, " ") + ")"
}

// triggerText prints the triggers as written, with the bound vars as
// renamed for printing (vars, from renamed).
func (q *Quant) triggerText(vars []*Var) string {
	if len(q.Triggers) == 0 {
		return ""
	}
	ren := map[string]Term{}
	for i, v := range vars {
		if v != q.Vars[i] {
			ren[q.Vars[i].ID] = v
		}
	}
	var b strings.Builder
	for _, g := range q.Triggers {
		ts := make([]string, len(g))
		for i, t := range g {
			ts[i] = Subst(t, ren).String()
		}
		b.WriteString(" {" + strings.Join(ts, ", ") + "}")
	}
	return b.String()
}

// mapTriggers applies f to every trigger term.
func mapTriggers(gs [][]Term, f func(Term) Term) [][]Term {
	if gs == nil {
		return nil
	}
	out := make([][]Term, len(gs))
	for i, g := range gs {
		out[i] = make([]Term, len(g))
		for j, t := range g {
			out[i][j] = f(t)
		}
	}
	return out
}
