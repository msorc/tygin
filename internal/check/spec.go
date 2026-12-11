package check

import (
	"fmt"
	"sync/atomic"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// SpecDef is a 'spec fn': a static function usable in requires,
// ensures, asserts, invariants and lemmas. With a body it is a
// definition, expanded at each use (a spec body may only call earlier
// specs, so expansion terminates). Without one it is uninterpreted:
// the solver knows only what axioms and ensures say about it.
type SpecDef struct {
	Decl   *syntax.FnDecl
	Params []*static.Var
	Ret    static.Sort
	Body   static.Term // nil: uninterpreted
}

// apply builds the term for a use of the spec on args.
func (s *SpecDef) apply(args []static.Term) static.Term {
	if s.Body != nil {
		m := map[string]static.Term{}
		for i, p := range s.Params {
			m[p.ID] = args[i]
		}
		return static.Subst(s.Body, m)
	}
	sorts := make([]static.Sort, len(s.Params))
	for i, p := range s.Params {
		sorts[i] = p.S
	}
	return &static.UF{Name: "spec_" + s.Decl.Name, Display: s.Decl.Name, ArgSorts: sorts, Ret: s.Ret, Args: args}
}

// specSort is the sort of a spec fn's (or lemma's) parameter or result
// type: int, bool, a simple enum (its tag, an int), or the contents of
// an array of these (arr(Color) is an int array of tags).
func (c *checker) specSort(t syntax.TypeExpr, what string) static.Sort {
	switch t := t.(type) {
	case *syntax.TInt:
		if t.Idx == nil {
			return static.SInt
		}
	case *syntax.TBool:
		if t.Idx == nil {
			return static.SBool
		}
	case *syntax.TNamed:
		if _, ok := c.tagElemType(t); ok {
			return static.SInt
		}
	case *syntax.TArr:
		if t.Len == nil {
			switch e := t.Elem.(type) {
			case *syntax.TInt:
				if e.Idx == nil {
					return static.SArrInt
				}
			case *syntax.TBool:
				if e.Idx == nil {
					return static.SArrBool
				}
			case *syntax.TNamed:
				if _, ok := c.tagElemType(e); ok {
					return static.SArrInt
				}
			}
		}
	}
	errf(t.TPos(), "%s must be plain 'int', 'bool', a simple enum, or 'arr(T)' of one of these (array contents, without a length)", what)
	return 0
}

func (c *checker) elabSpec(d *syntax.FnDecl) *SpecDef {
	if len(d.TypeParams) > 0 || len(d.StaticParams) > 0 {
		errf(d.Pos, "a 'spec fn' cannot have type or index parameters")
	}
	if len(d.Requires) > 0 || len(d.Ensures) > 0 || len(d.Decreases) > 0 {
		errf(d.Pos, "a 'spec fn' has no requires/ensures/decreases; state facts about it with an axiom or lemma")
	}
	if d.Ret == nil || len(d.Ret.Tys) != 1 {
		errf(d.Pos, "a 'spec fn' must return one 'int', 'bool', 'arr(int)' or 'arr(bool)'")
	}
	s := &SpecDef{Decl: d, Ret: c.specSort(d.Ret.Tys[0], "the result of a 'spec fn'")}
	names := map[string]sym{}
	for _, p := range d.Params {
		if _, dup := names[p.Name]; dup {
			errf(p.Pos, "parameter '%s' is declared twice", p.Name)
		}
		v := c.freshVar(p.Name, c.specSort(p.Ty, "a parameter of a 'spec fn'"))
		s.Params = append(s.Params, v)
		names[p.Name] = sym{term: v}
	}
	if d.Body != nil {
		walkExpr(d.Body, func(x syntax.Expr) {
			if call, ok := x.(*syntax.CallE); ok && call.Name == d.Name {
				throw(diag.Errorf(call.Pos, "a 'spec fn' body cannot call itself").
					Note("declare '%s' without a body and state its equations as axioms", d.Name))
			}
		})
		// Registered only afterwards, so the body cannot call itself.
		t := conv(d.Body, c.scoped(names), nil)
		wantSort(d.Body, t, s.Ret)
		s.Body = t
	}
	return s
}

// specCall converts a call to a spec fn inside a static expression.
func specCall(e *syntax.CallE, s *SpecDef, look lookupFn, implicit implicitFn) static.Term {
	if len(e.Args) != len(s.Params) {
		errf(e.Pos, "'%s' takes %d argument(s), found %d", e.Name, len(s.Params), len(e.Args))
	}
	args := make([]static.Term, len(e.Args))
	for i, a := range e.Args {
		want := s.Params[i].S
		if want.IsArray() {
			// Contents of another sort (bool contents for an arr(int)
			// parameter): in an instance of a generic, where the sort comes
			// from a type argument, the clause is dropped (opaque.go).
			t := conv(a, look, implicit)
			if t.Sort().IsArray() && t.Sort() != want {
				throwIf(true, diag.Errorf(a.Info().Pos, "'%s' takes the contents of an %s here, found %s", e.Name, want, t.Sort()))
			}
			wantSort(a, t, want)
			args[i] = t
			continue
		}
		args[i] = convAt(a, look, implicit, want)
	}
	return s.apply(args)
}

var boundCounter atomic.Int64

// boundID names a variable bound by a quantifier. Free variables are
// named "<name>_N" from each check's own counter (freshVar), so a bound
// one must use a character they never contain: "q_N" from this
// process-wide counter once met a program variable named 'q' when
// several programs were checked in one process, and the canonical
// renaming then took a free variable for a bound one.
func boundID() string { return fmt.Sprintf("q!%d", boundCounter.Add(1)) }

// quant converts forall/exists. Bound names shadow outer ones.
func quant(e *syntax.QuantE, look lookupFn, implicit implicitFn) static.Term {
	vars := make([]*static.Var, len(e.Vars))
	inner := map[string]sym{}
	for i, n := range e.Vars {
		s := static.SInt
		if e.Sorts[i] == "bool" {
			s = static.SBool
		}
		vars[i] = &static.Var{ID: boundID(), Display: n, S: s}
		inner[n] = sym{term: vars[i]}
	}
	body := conv(e.Body, func(n string) (sym, bool) {
		if s, ok := inner[n]; ok {
			return s, true
		}
		return look(n)
	}, implicit)
	wantSort(e.Body, body, static.SBool)
	return &static.Quant{All: e.All, Vars: vars, Body: body}
}

// staticOnly converts a static-only expression (a quantifier or a spec
// call) met while inferring, which is allowed only in erased code.
func (fs *fstate) staticOnly(e syntax.Expr, what string) Ty {
	if !fs.ghost && fs.erased == 0 {
		if v := fs.ghostIn(e); v != nil {
			throw(ghostAtRuntime(v.Pos, v.Name))
		}
		throw(diag.Errorf(e.Info().Pos, "%s can only be used in erased code", what).
			Note("use it in requires, ensures, assert, a loop invariant or a lemma"))
	}
	t := conv(e, fs.look, nil)
	fs.recordUses(e)
	switch {
	case t.Sort() == static.SBool:
		return TyBool{t}
	case t.Sort().IsArray():
		return TyData{t}
	}
	return TyInt{Idx: t}
}
