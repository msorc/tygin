package check

import (
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
)

// Temporaries: linear values that are made where they are only borrowed.
//
//	expect(roll_of(2, 3, 0) == None);      text_eq(int_to_text(4), "4")
//	let n = len(get(k)?);                  box.make().n
//
// Such a value has no name, so nothing can use it later, and a call cannot
// give back what it borrowed. The call, comparison or read that borrows it
// frees it when it is done (Node.Temp, cgen/temp.go).
//
// Only a value made of memory: freeing that has no result and cannot fail.
// A file, a connection or a task ends by a call that says how it went, and a
// function value, a trait object or an extern handle may run code of its
// own when it goes, so these need a name and a visible end. So does every
// value that has a name already: '{ a }' and 'if c { a } else { b }' are
// not made on the spot.
//
// The value of a '?' is one too. try.go gave it a name that no program can
// write, so it is a variable here.

// tempRoot is what the place e is a part of: e itself for a value.
func tempRoot(e syntax.Expr) syntax.Expr {
	for {
		switch x := e.(type) {
		case *syntax.FieldE:
			e = x.X
		case *syntax.IndexE:
			e = x.Arr
		case *syntax.SliceE:
			e = x.Arr
		default:
			return e
		}
	}
}

// allowTemp lets the place e be a part of a temporary, or one itself, until
// the function that it returns is called: what looks at e is done with it
// when the temporary goes.
func (fs *fstate) allowTemp(e syntax.Expr) func() {
	prev := fs.tempOK
	if fs.tempOK = nil; !fs.ghost && fs.erased == 0 {
		fs.tempOK = tempRoot(e)
	}
	return func() { fs.tempOK = prev }
}

// readPlace is read(), which reads the place e, perhaps a part of a
// temporary: 'make().n', 'make()[0]'.
func (fs *fstate) readPlace(e syntax.Expr, read func() Ty) Ty {
	if v, ok := tempRoot(e).(*syntax.VarE); ok && !strings.Contains(v.Name, "?") {
		return read() // most reads
	}
	defer fs.allowTemp(e)()
	return read()
}

// isTemp marks e, a linear value of type t, as a temporary if it may be one.
func (fs *fstate) isTemp(e syntax.Expr, t Ty) bool {
	if fs.tempOK != e || !madeHere(e) || fs.c.notMemory(t, map[string]bool{}) != "" {
		return false
	}
	e.Info().Temp = true
	return true
}

// tempVar uses up v, the variable b of a '?', if it is a temporary.
func (fs *fstate) tempVar(v *syntax.VarE, b *binding) bool {
	if fs.tempOK != syntax.Expr(v) || !b.unnamed() || !b.linear() || fs.c.notMemory(b.ty, map[string]bool{}) != "" {
		return false
	}
	v.Temp = true
	v.RT = rtOf(b.ty)
	fs.consumed[b] = v.Pos
	return true
}

// ofTemp reports whether the place e is a part of a temporary.
func ofTemp(e syntax.Expr) bool { return tempRoot(e).Info().Temp }

// madeHere reports whether no result of e is a value that has a name.
func madeHere(e syntax.Expr) bool {
	switch e := e.(type) {
	case *syntax.VarE:
		return e.Ctor != nil || strings.Contains(e.Name, "?")
	case *syntax.BlockE:
		return e.Result != nil && madeHere(e.Result)
	case *syntax.IfE:
		return e.Else != nil && madeHere(e.Then) && madeHere(e.Else)
	case *syntax.MatchE:
		for _, a := range e.Arms {
			if !madeHere(a.Body) {
				return false
			}
		}
	}
	return true
}

// tempLeak is the error for a linear value made where it is only borrowed
// that is no temporary.
func (fs *fstate) tempLeak(e syntax.Expr, t Ty) *diag.Error {
	err := diag.Errorf(e.Info().Pos, "this temporary %s would be leaked; bind it with 'let' first", shape(t))
	if why := fs.c.notMemory(t, map[string]bool{}); why != "" && fs.tempOK == e {
		err.Note("it is only borrowed here, and a value without a name is freed after the call only if it is made of memory: this is %s", why)
	} else if fs.tempOK == e && !madeHere(e) {
		err.Note("it is a value that has a name, which is only borrowed here, so nothing would free it")
	} else {
		err.Note("it is only borrowed here, so nothing would free it")
	}
	return fs.c.archLinear(err.Note("%s", fs.bindFirst(fs.written(e), t)), t)
}

// notMemory says what a value of type t is or holds, at any depth, that is
// not memory; "" if there is nothing.
func (c *checker) notMemory(t Ty, seen map[string]bool) string {
	switch t := t.(type) {
	case TyFile, TyHandle, TyChan:
		return "a " + shape(t)
	case TyFn:
		if t.lin() {
			return "a function value that owns what it captured"
		}
	case TyArr:
		return c.elemNotMemory(t.Elem, seen)
	case TyTup:
		for _, e := range t.Elems {
			if why := c.notMemory(e, seen); why != "" {
				return holding(why)
			}
		}
	case TyRec:
		return c.namedNotMemory(t.Name, seen)
	case TyEnum:
		return c.namedNotMemory(t.Name, seen)
	}
	return ""
}

// holding is notMemory of a value for something that holds it.
func holding(why string) string {
	if why == "" || strings.HasPrefix(why, "one that holds ") {
		return why
	}
	return "one that holds " + why
}

func (c *checker) elemNotMemory(e Elem, seen map[string]bool) string {
	switch e.Kind {
	case syntax.RInt, syntax.RBool, syntax.RByte, syntax.RStr, syntax.RFloat, syntax.RF32, syntax.RU64, syntax.RI128, syntax.RUnit:
		return ""
	case syntax.RFn:
		if syntax.FnKeyKind(e.Name) == "" {
			return ""
		}
	case syntax.REnum, syntax.RRec:
		return holding(c.namedNotMemory(e.Name, seen))
	case syntax.RTup:
		for _, p := range tupParts(e) {
			if why := c.elemNotMemory(p, seen); why != "" {
				return why
			}
		}
		return ""
	case syntax.RArr:
		if e == textItem {
			return ""
		}
		return c.elemNotMemory(innerOf(e), seen)
	}
	return "one that holds a function value that owns what it captured"
}

func (c *checker) namedNotMemory(name string, seen map[string]bool) string {
	if tr, ok := syntax.DynTrait(name); ok {
		return "a trait object (dyn " + tr + ")"
	}
	if seen[name] {
		return ""
	}
	seen[name] = true
	if r, ok := c.recs.get(name); ok {
		for _, f := range r.Fields {
			if why := c.notMemory(f.Ty, seen); why != "" {
				return holding(why)
			}
		}
	}
	if def, ok := c.enums.get(name); ok {
		if def.Arch != nil && !def.Arch.caps.has("Copy") {
			return "a value of type parameter '" + def.Arch.param + "', which may be anything"
		}
		for _, v := range def.Variants {
			for _, f := range v.Fields {
				if why := c.notMemory(f.Ty, seen); why != "" {
					return holding(why)
				}
			}
		}
	}
	return ""
}
