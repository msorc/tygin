package check

import "github.com/msorc/tygin/internal/syntax"

// Branches that take their type from each other. In 'let x = if c { Some(1) }
// else { None };' nothing outside the 'if' says which option the None is, but
// the other branch does. So branches (enum.go) checks those that only a type
// from outside can settle after the others, and expects of them the type that
// the others have. Every path starts from the same state, so the order in
// which they are checked changes nothing else.

// branchOrder is the order to check the paths bs in: those that need the type
// of another one last. If the context gives a type, or all or none of them
// need one, it is the order they are written in.
func (fs *fstate) branchOrder(bs []branch, want expect) (order []int, late int) {
	var needy []int
	for i, b := range bs {
		if want.name == "" && want.ty == nil && want.arg == nil && b.body != nil && fs.needsType(b.body) {
			needy = append(needy, i)
		} else {
			order = append(order, i)
		}
	}
	late = len(order)
	return append(order, needy...), late
}

// siblingWant is what a path is expected to give, by the types of those that
// were checked before it.
func siblingWant(tys []Ty) (expect, bool) {
	for _, t := range tys {
		if e, ok := t.(TyEnum); ok {
			return expect{name: wantOf(e)}, true
		}
	}
	return expect{}, false
}

// needsType tells whether e ends in a variant of a generic enum that leaves
// some type parameter open, whatever its payload is: None, Ok(x), Err(e).
func (fs *fstate) needsType(e syntax.Expr) bool {
	var name string
	switch e := e.(type) {
	case *syntax.VarE:
		name = e.Name
	case *syntax.CallE:
		if len(e.StaticArgs) > 0 || e.Field != nil {
			return false
		}
		name = e.Name
	case *syntax.BlockE:
		return e.Result != nil && fs.needsType(e.Result)
	case *syntax.IfE: // one branch that says it is enough
		return e.Else != nil && fs.needsType(e.Then) && fs.needsType(e.Else)
	case *syntax.MatchE:
		for _, a := range e.Arms {
			if !fs.needsType(a.Body) {
				return false
			}
		}
		return len(e.Arms) > 0
	}
	g := fs.c.genVariants[name]
	if g == nil || fs.lookupBinding(name) != nil {
		return false
	}
	for _, v := range g.Variants {
		if v.Name != name {
			continue
		}
		for _, tp := range g.TypeParams {
			used := false
			for _, f := range v.Fields {
				used = used || mentionsName(f.Ty, tp.Name)
			}
			if !used {
				return true
			}
		}
	}
	return false
}
