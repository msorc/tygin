package check

import (
	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// The built-ins that end the program: abort(msg) and todo(why) with
// status 4, exit(code) with the status given. What follows one never
// runs, so the checker assumes false, which proves anything after it, and
// owned values alive there need no cleanup: the process ends.
//
// Such a call fits where a value of any type is expected. It takes the
// type from the context (expect.ty); where that is not known it has the
// type TyNever, which the other branches of an 'if', 'match' or 'select'
// replace by theirs.

var stopBuiltins = map[string]bool{"abort": true, "todo": true, "exit": true}

// deadKind says whether the rest of a path runs. The order matters: when
// every branch is dead, the code after them counts as stopped if one is
// (branches), because its types must still be right.
type deadKind uint8

const (
	alive   deadKind = iota
	stopped          // after an abort, todo or exit: code may follow, and is checked
	jumped           // after a break, continue or early return
)

// TyNever is the type of a call of the built-in by, which does not
// return, where the context gives no type.
type TyNever struct{ by string }

// stop checks abort, todo and exit.
func (fs *fstate) stop(e *syntax.CallE) Ty {
	fs.arity(e, 1)
	if e.Name == "exit" {
		code := fs.intArg(e.Args[0])
		fs.builtinCheck(e, static.And(static.Bin(">=", code, static.Int(0)), static.Bin("<=", code, static.Int(255))), e.Args[0].Info().Pos,
			"exit needs a status in 0..255", ctRange(ctInt(0), ctArg(0, "val"), ctInt(255), false), "exit needs a status in 0..255",
			"the status is "+code.String()+"; 0 says success, and the system keeps only 8 bits of it")
	} else {
		fs.strOrText(e.Args[0], e.Name)
	}
	fs.assume(static.BoolC{V: false})
	if fs.dead == alive {
		fs.dead = stopped
	}
	if fs.wantTy == nil {
		return TyNever{e.Name}
	}
	return likeTy(fs.wantTy(), func(s static.Sort) *static.Var { return fs.fresh("", s) })
}

// wantVal expects a value of type t (its name and, for a 'todo', all of it).
func wantVal(t Ty) expect { return expect{name: wantOf(t), ty: func() Ty { return t }} }

// inferTy infers e where a value of type t is expected.
func (fs *fstate) inferTy(e syntax.Expr, t Ty) Ty { return fs.inferExpect(e, wantVal(t)) }

// wantElem expects an element of an array.
func (fs *fstate) wantElem(el Elem) expect {
	x := expect{name: elemWant(el), ty: func() Ty { return fs.elemValue(el, "") }}
	if el.Kind == syntax.RTup {
		for _, p := range tupParts(el) { // arr_push(a, (None, 1))
			x.parts = append(x.parts, fs.wantElem(p))
		}
	}
	return x
}

// annotTy is the type an annotation names, for a 'todo' bound with it.
func (fs *fstate) annotTy(t syntax.TypeExpr) Ty {
	switch t := t.(type) {
	case *syntax.TUnit:
		return TyUnit{}
	case *syntax.TNamed:
		return fs.c.namedType(t, fs.look, nil, func(display string, s static.Sort) *static.Var { return fs.fresh(display, s) })
	}
	return fs.c.elabField(syntax.FieldDecl{Pos: t.TPos(), Ty: t}, fs.look, nil, "the value").Ty
}

// joinArms is the type of an 'if', 'match' or 'select' whose branches
// have the types tys under the conditions conds. A dead branch gives no
// value: its type must agree, but its indices are not part of the result.
// Where branches disagree, t is nil and bad is the first that differs
// from the next one.
func joinArms(conds []static.Term, tys []Ty, dead []deadKind, bodies []syntax.Expr) (t Ty, bad int) {
	var known Ty
	for _, t := range tys {
		if _, never := t.(TyNever); !never {
			known = t
		}
	}
	if known == nil {
		return tys[0], 0
	}
	for i := range tys {
		if _, never := tys[i].(TyNever); never {
			tys[i] = known
			setStopRT(bodies[i], rtOf(known))
		}
	}
	last := len(tys) - 1
	t = tys[last]
	gone := dead[last] != alive // t is from dead branches only
	for j := last - 1; j >= 0; j-- {
		c := conds[j]
		if dead[j] != alive {
			c = static.Bool(false)
		} else if gone {
			c, gone = static.Bool(true), false
		}
		if t = joinTy(c, tys[j], t); t == nil {
			return nil, j
		}
	}
	return t, 0
}

// setStopRT gives the calls that e, an expression of type TyNever, ends
// in the runtime type of the value expected there.
func setStopRT(e syntax.Expr, rt *syntax.RType) {
	if e == nil {
		return
	}
	e.Info().RT = rt
	switch e := e.(type) {
	case *syntax.BlockE:
		setStopRT(e.Result, rt)
	case *syntax.IfE:
		setStopRT(e.Then, rt)
		setStopRT(e.Else, rt)
	case *syntax.MatchE:
		for _, a := range e.Arms {
			setStopRT(a.Body, rt)
		}
	case *syntax.SelectE:
		for _, a := range e.Arms {
			setStopRT(a.Body, rt)
		}
	}
}

// Todos lists the places of the calls of todo in prog's functions, in
// the order of the program.
func Todos(prog *syntax.Program) []diag.Pos {
	var out []diag.Pos
	seen := map[diag.Pos]bool{}
	for _, d := range prog.Decls {
		walkExpr(d.Body, func(x syntax.Expr) {
			if c, ok := todoCall(x); ok && !seen[c.Pos] {
				seen[c.Pos] = true
				out = append(out, c.Pos)
			}
		})
	}
	return out
}

func todoCall(x syntax.Expr) (*syntax.CallE, bool) {
	c, ok := x.(*syntax.CallE)
	return c, ok && c.Name == "todo" && c.Indirect == nil && c.Field == nil && len(c.Args) == 1
}
