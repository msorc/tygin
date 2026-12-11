package static

// Bools read as ints (op "b2i").
//
// A spec fn written over int contents (the hash map's hashmap_dom(keys:
// arr(int), n), map_in_keys) means something for bool contents too, once
// each bool is read as 0 or 1. In an instance of a generic, where a
// clause like 'hashmap_dom(m.keys, n)[k]' meets bool keys, the checker
// converts the bool parts with B2I (check/boolint.go): a bool b is the
// int 'if b { 1 } else { 0 }', bool contents a are the int contents
// whose element k is that of a[k]. The encoding is injective, so
// equalities between converted values hold exactly when they hold
// between the bools, and a clause converted so means at bool what it
// means at int.
//
// The solver sees a scalar as (tg_b2i b) and contents as
// ((_ map tg_b2i) a), Z3's array map, which is part of its array theory
// and keeps models (a lambda over a would make Z3 give up on failing
// proofs that apply an uninterpreted function to it, like a slice:
// seg.go). Reads of converted contents are lowered to converted reads
// (lowerB2I), so quantifiers over the bool array are instantiated from
// the goal's terms.

// B2I reads a bool (or bool contents) as an int (int contents).
func B2I(t Term) Term {
	switch t := t.(type) {
	case BoolC:
		if t.V {
			return IntC{1}
		}
		return IntC{0}
	case *App:
		if t.Op == "const" && t.Args[0].Sort() == SBool {
			return Const(B2I(t.Args[0]))
		}
	}
	return &App{Op: "b2i", Args: []Term{t}}
}

// hasB2I reports whether t converts bools.
func hasB2I(t Term) bool {
	found := false
	walk(t, func(x Term) {
		if a, ok := x.(*App); ok && a.Op == "b2i" {
			found = true
		}
	})
	return found
}

// lowerB2I turns reads of converted contents into converted reads:
// b2i(a)[i] is b2i(a[i]).
func lowerB2I(t Term) Term {
	if !hasB2I(t) {
		return t
	}
	switch t := t.(type) {
	case *App:
		args := make([]Term, len(t.Args))
		for i, a := range t.Args {
			args[i] = lowerB2I(a)
		}
		if t.Op == "select" {
			if s, ok := args[0].(*App); ok && s.Op == "b2i" {
				return B2I(Select(s.Args[0], args[1]))
			}
		}
		if t.Op == "select" || t.Op == "store" || t.Op == "b2i" {
			return &App{Op: t.Op, Args: args}
		}
		return rebuild(t.Op, args)
	case *UF:
		args := make([]Term, len(t.Args))
		for i, a := range t.Args {
			args[i] = lowerB2I(a)
		}
		n := *t
		n.Args = args
		return &n
	case *Quant:
		return &Quant{All: t.All, Vars: t.Vars, Body: lowerB2I(t.Body), Triggers: mapTriggers(t.Triggers, lowerB2I)}
	}
	return t
}

// b2iSupport declares tg_b2i when the terms use it.
func b2iSupport(ts []Term) []string {
	for _, t := range ts {
		if hasB2I(t) {
			return []string{"(define-fun tg_b2i ((tg_bb Bool)) Int (ite tg_bb 1 0))"}
		}
	}
	return nil
}

// b2iSMT is the solver's form of a conversion.
func (a *App) b2iSMT() string {
	if a.Args[0].Sort() == SBool {
		return "(tg_b2i " + a.Args[0].SMT() + ")"
	}
	return "((_ map tg_b2i) " + a.Args[0].SMT() + ")"
}

func hasB2IAny(ts []Term) bool {
	for _, t := range ts {
		if hasB2I(t) {
			return true
		}
	}
	return false
}

func mapTerms(ts []Term, f func(Term) Term) []Term {
	out := make([]Term, len(ts))
	for i, t := range ts {
		out[i] = f(t)
	}
	return out
}
