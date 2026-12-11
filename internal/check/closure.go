package check

import (
	"fmt"
	"sort"
	"strings"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/format"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Closures: |x: int| x + k.
//
// A closure is a function value (TyFn) written in place. Its type is
// the expected function type when there is one (an argument, a 'let'
// annotation, a field, a result), else the type its annotations spell:
// 'fn(int) -> int' for |x: int| x + k, with the result type inferred
// when it is not written. Callers know only that type.
//
// The body is checked as a function of that type, in a fstate of its
// own (checkClosure): the type's 'requires' (and parameter invariants)
// are assumed, its 'ensures' and result index proved. It starts from
// the path facts where the closure is written, so a captured k keeps
// what is known about it there (0 <= k < n). A local of the enclosing
// function that the body uses is captured (closureCtx.capture): a copy
// of its value at that point, which the body cannot assign. Only
// copyable values that fit in one machine word are captured (ints,
// bools, floats, strs, enums without payloads); a closure holds at most
// maxCaptures of them inline (cgen: tl_fn is {code, env[4]}), so a
// closure is copied like any function value and owns nothing. Linear
// values and other function values cannot be captured.
//
// Termination: calls in the body are calls of the enclosing function
// (they are edges of its call graph, and the body is checked with its
// 'decreases' measure), so a recursive call inside a closure must
// shrink the measure like any other.

// maxCaptures is how many values a closure's environment holds.
const maxCaptures = 4

// closureName is how messages name the function a closure stands for.
const closureName = "closure"

// closureCtx links the fstate of a closure body to the function around
// it, and records what the body captures.
type closureCtx struct {
	outer *fstate
	e     *syntax.ClosureE
	ty    TyFn
	caps  map[string]*binding
	list  []*binding // captured, in order of first use
}

// capture is lookupBinding's fallback in a closure body: a local of
// the enclosing function, captured on first use (nil if there is none).
func (cc *closureCtx) capture(fs *fstate, name string) *binding {
	if b, ok := cc.caps[name]; ok {
		return b
	}
	ob := cc.outer.lookupBinding(name)
	if ob == nil {
		return nil
	}
	b := &binding{name: name, ty: ob.ty, pos: ob.pos, captured: true, ghost: ob.ghost}
	cc.caps[name] = b
	if ob.ghost {
		return b // erased: nothing to copy (a runtime use is an error)
	}
	if err := cc.captureErr(fs, name, ob.ty); err != nil {
		b.ty = TyErr{} // reported; its uses are not errors of their own
		fs.report(err)
		return b
	}
	cc.list = append(cc.list, b)
	return b
}

// captureErr explains why a value of type t cannot be captured (nil if
// it can).
func (cc *closureCtx) captureErr(fs *fstate, name string, t Ty) *diag.Error {
	pos := firstMention(cc.e.Body, name, cc.e.Pos)
	switch t := t.(type) {
	case TyInt, TyBool, TyFloat, TyStr, TyUnit, TyErr:
		return nil
	case TyEnum:
		if !t.Lin {
			def := fs.c.enums.at(t.Name)
			payload := false
			for _, v := range def.Variants {
				if len(v.Fields) > 0 {
					payload = true
				}
			}
			if !payload {
				return nil
			}
			return diag.Errorf(pos, "the closure cannot capture '%s': %s has payloads", name, archDisplay(t.Name)).
				Note("a closure captures ints, bools, floats, strs and enums without payloads; take '%s' apart with 'match' before the closure and use the parts", name)
		}
	case TyFn:
		return diag.Errorf(pos, "the closure cannot capture the function value '%s'", name).
			Note("a closure keeps its captured values inside its own value, and a function value does not fit there").
			Note("call a named function instead, or make '%s' a parameter of the closure's type and pass it at the call", name)
	}
	return diag.Errorf(pos, "the closure cannot capture '%s': it is %s, which is linear", name, shape(t)).
		Note("a closure keeps a copy of each value it uses, and a linear value cannot be copied").
		Note("compute what the closure needs before it (like 'let n = len(%s);'), or make '%s' a parameter of the closure (a '&' parameter borrows it)", name, name)
}

// firstMention is where body first names name (else def).
func firstMention(body syntax.Expr, name string, def diag.Pos) diag.Pos {
	var found *diag.Pos
	at := func(p diag.Pos) {
		if found == nil || p.Line < found.Line || p.Line == found.Line && p.Col < found.Col {
			found = &p
		}
	}
	walkExpr(body, func(x syntax.Expr) {
		switch x := x.(type) {
		case *syntax.VarE:
			if x.Name == name {
				at(x.Pos)
			}
		case *syntax.CallE:
			if x.Name == name && x.Field == nil {
				at(x.Pos)
			}
		case *syntax.BlockE:
			for _, s := range x.Stmts {
				if a, ok := s.(*syntax.AssignS); ok && a.Name == name {
					at(a.Pos)
				}
			}
		}
	})
	if found == nil {
		return def
	}
	return *found
}

// lookupOwn is lookupBinding without capturing: for a name about to be
// bound (shadowing is not a use).
func (fs *fstate) lookupOwn(name string) *binding {
	for s := fs.scope; s != nil; s = s.up {
		if s.name == name {
			return s.b
		}
	}
	if fs.clo != nil {
		return fs.clo.caps[name]
	}
	return nil
}

// visible reports whether name is a local here, in a closure's body
// also one of the functions around it, without capturing it.
func (fs *fstate) visible(name string) bool {
	if fs.lookupOwn(name) != nil {
		return true
	}
	return fs.clo != nil && fs.clo.outer.visible(name)
}

// fnName names the declared function the code being checked belongs to
// (the enclosing one, for a closure body).
func (fs *fstate) fnName() string {
	if fs.clo != nil {
		return fs.clo.outer.fnName()
	}
	return fs.sig.Decl.Name
}

// closure checks a closure expression and returns its type.
func (fs *fstate) closure(e *syntax.ClosureE) Ty {
	if fs.ghost || fs.erased > 0 {
		throw(diag.Errorf(e.Pos, "a closure cannot be used here: closures are function values, which exist only at run time").
			Note("lemmas, asserts and other erased code cannot hold or call function values"))
	}
	want, hasWant := fs.c.wantFn(fs.want)
	clauses := len(e.Requires)+len(e.Ensures) > 0
	inferRet := false
	var t TyFn
	if hasWant && !clauses {
		t = want
		fs.closureFits(e, want)
	} else {
		ft := &syntax.TFn{Pos: e.Pos, Requires: e.Requires, Ensures: e.Ensures}
		for _, p := range e.Params {
			if p.Ty == nil {
				err := diag.Errorf(p.Pos, "the type of the closure's parameter '%s' is not known here", p.Name).
					Note("write it: |%s: int| ...; it can be left out only where a function type is expected (an argument, or 'let f: fn(int) -> int = ...')", p.Name)
				if hasWant {
					err = diag.Errorf(p.Pos, "the type of the closure's parameter '%s' must be written, since the closure has its own 'requires'/'ensures'", p.Name).
						Note("or leave the clauses out: the closure then gets the contract of the expected type %s", want.text)
				}
				throw(err)
			}
			ft.Params = append(ft.Params, syntax.Param{Name: p.Name, Ty: p.Ty, Pos: p.Pos})
		}
		ft.Ret = e.Ret
		inferRet = e.Ret == nil && !clauses
		fs.closedClauses(e)
		t = fs.c.fnType(ft)
	}
	cs := fs.closureSig(e, t)
	body := fs.checkClosure(e, t, cs, inferRet)
	if inferRet {
		if hasErr(body) {
			fs.taint++
			return TyErr{} // reported in the body
		}
		ret, ok := fs.c.surfaceOf(body)
		if !ok {
			throw(diag.Errorf(resultPos(e.Body), "cannot infer the closure's result type from %s", shape(body)).
				Note("write it: |...| -> T { ... }"))
		}
		ft := syntax.CloneType(t.syn).(*syntax.TFn)
		ft.Ret = ret
		t = fs.c.fnType(ft)
	}
	return t
}

// closedClauses rejects a closure 'requires'/'ensures' that names a
// local or index of the enclosing function: the clauses are part of the
// closure's type, which is closed.
func (fs *fstate) closedClauses(e *syntax.ClosureE) {
	own := map[string]bool{"result": true}
	for _, p := range e.Params {
		own[p.Name] = true
	}
	if e.Ret != nil {
		for _, n := range e.Ret.Names {
			own[n] = true
		}
	}
	for _, c := range append(append([]syntax.Expr(nil), e.Requires...), e.Ensures...) {
		walkExpr(c, func(x syntax.Expr) {
			v, ok := x.(*syntax.VarE)
			if !ok || own[v.Name] {
				return
			}
			_, static := fs.sig.Names[v.Name]
			if fs.visible(v.Name) || static {
				throw(diag.Errorf(v.Pos, "the closure's contract cannot mention '%s', a value of the function around it", v.Name).
					Note("'requires' and 'ensures' are part of the closure's type, which names only its own parameters and result").
					Note("what is known about '%s' where the closure is written is known in its body: check it there, or pass '%s' as a parameter", v.Name, v.Name))
			}
		})
	}
}

// closureFits checks the closure's own annotations, if any, against
// the expected function type it gets.
func (fs *fstate) closureFits(e *syntax.ClosureE, want TyFn) {
	if len(e.Params) != len(want.syn.Params) {
		throw(diag.Errorf(e.Pos, "this closure takes %d parameter(s), but the expected type %s takes %d", len(e.Params), want.text, len(want.syn.Params)))
	}
	plain := func(t syntax.TypeExpr) string {
		return format.TypeString(stripIdx(fs.c.resolveType(syntax.CloneType(t))))
	}
	for i, p := range e.Params {
		if p.Ty == nil {
			continue
		}
		have, need := plain(p.Ty), plain(want.syn.Params[i].Ty)
		if have != need {
			throw(diag.Errorf(p.Pos, "the closure's parameter '%s' is %s, but the expected type %s passes %s", p.Name, have, want.text, need).
				Note("leave the type out to take it from the expected type: |%s| ...", p.Name))
		}
	}
	if e.Ret != nil {
		have := fs.c.fnType(&syntax.TFn{Ret: e.Ret}).syn.Ret
		need := want.syn.Ret
		hs, ns := "unit", "unit"
		if have != nil {
			hs = format.TypeString(&syntax.TTuple{Elems: mapTypes(have.Tys, stripIdx)})
		}
		if need != nil {
			ns = format.TypeString(&syntax.TTuple{Elems: mapTypes(need.Tys, stripIdx)})
		}
		if hs != ns {
			throw(diag.Errorf(e.Pos, "the closure returns %s, but the expected type %s returns %s", strings.Trim(hs, "()"), want.text, strings.Trim(ns, "()")))
		}
	}
}

func mapTypes(ts []syntax.TypeExpr, f func(syntax.TypeExpr) syntax.TypeExpr) []syntax.TypeExpr {
	out := make([]syntax.TypeExpr, len(ts))
	for i, t := range ts {
		out[i] = f(t)
	}
	return out
}

// closureSig is the signature the closure's body is checked against:
// the contract of its type t, over fresh variables (a closure inside a
// closure of the same type must not share its parameters' indices),
// with the closure's parameter names.
func (fs *fstate) closureSig(e *syntax.ClosureE, t TyFn) *Sig {
	ts := fs.c.fnSig(t)
	mt := map[string]static.Term{}
	var statics []*static.Var
	for _, v := range ts.Statics {
		nv := fs.fresh(v.Display, v.S)
		nv.Names = v.Names
		mt[v.ID] = nv
		statics = append(statics, nv)
	}
	cd := &syntax.FnDecl{Pos: e.Pos, Kind: syntax.KFn, Name: closureName, Body: e.Body,
		Owner: fs.sig.Decl.Owner, Checked: fs.sig.Decl.Checked, Trusted: fs.sig.Decl.Trusted}
	cs := &Sig{Decl: cd, Index: fs.sig.Index, Statics: statics, Names: map[string]*static.Var{},
		RetVars: ts.RetVars, Dec: fs.sig.Dec}
	for k, v := range fs.sig.Names {
		cs.Names[k] = v
	}
	for i, p := range ts.Params {
		name := e.Params[i].Name
		cd.Params = append(cd.Params, syntax.Param{Name: name, Ty: e.Params[i].Ty, Pos: e.Params[i].Pos})
		np := ParamSig{Name: name, Borrow: p.Borrow}
		if p.Post != nil {
			np.Post = fs.fresh(name, p.Post.S)
			mt[p.Post.ID] = np.Post
		}
		for _, v := range p.PostIdx {
			var nv *static.Var
			if v != nil {
				nv = fs.fresh(v.Display, v.S)
				mt[v.ID] = nv
			}
			np.PostIdx = append(np.PostIdx, nv)
		}
		np.Ty = substTy(p.Ty, mt)
		// The type's names for its parameters ('_1', 'x') read better as
		// the closure's.
		switch pt := np.Ty.(type) {
		case TyInt:
			if v, ok := pt.Idx.(*static.Var); ok {
				v.Display = name
				cs.Names[name] = v
			}
		case TyBool:
			if v, ok := pt.Idx.(*static.Var); ok {
				v.Display = name
				cs.Names[name] = v
			}
		}
		cs.Params = append(cs.Params, np)
	}
	cs.Hyps = substAll(ts.Hyps, mt)
	cs.Ens = substAll(ts.Ens, mt)
	cs.EnsPos = ts.EnsPos
	cs.RetTy = substTy(ts.RetTy, mt)
	return cs
}

// checkClosure checks the body of a closure of type t against its
// signature cs, starting from the facts where it is written, and
// returns the body's type. Its errors become the enclosing function's.
func (fs *fstate) checkClosure(e *syntax.ClosureE, t TyFn, cs *Sig, inferRet bool) (body Ty) {
	cc := &closureCtx{outer: fs, e: e, ty: t, caps: map[string]*binding{}}
	in := &fstate{c: fs.c, sig: cs, consumed: map[*binding]diag.Pos{}, clo: cc,
		checked: fs.checked, trusted: fs.trusted,
		vars: append([]*static.Var(nil), fs.vars...), hyps: append([]static.Term(nil), fs.hyps...)}
	if len(fs.poison) > 0 {
		in.poison = map[string]bool{}
		for k, v := range fs.poison {
			in.poison[k] = v
		}
	}
	if len(fs.explains) > 0 {
		in.explains = map[string]string{}
		for k, v := range fs.explains {
			in.explains[k] = v
		}
	}
	body = TyErr{}
	func() {
		defer func() {
			if r := recover(); r != nil {
				if fl, ok := r.(fail); ok {
					in.errs = append(in.errs, fl.err)
				} else if _, ok := r.(tooMany); !ok {
					panic(r)
				}
			}
		}()
		for _, h := range cs.Hyps {
			in.assume(h)
		}
		var params []*binding
		for i, p := range cs.Params {
			b := in.bind(p.Name, p.Ty, p.Borrow, e.Params[i].Pos)
			b.lent = p.Borrow
			in.recordParam(b)
			params = append(params, b)
		}
		checkJumps(e.Body, false, false)
		want := ""
		if !inferRet {
			want = wantOf(cs.RetTy)
		}
		in.recovering(e.Body, nil, func() { body = in.inferWant(e.Body, want) })
		for i, p := range cs.Params {
			if a, ok := params[i].ty.(TyArr); ok && p.Post != nil {
				in.assume(static.Eq(p.Post, a.Data))
			}
			if r, ok := params[i].ty.(TyRec); ok && p.PostIdx != nil {
				for j, v := range p.PostIdx {
					if v != nil {
						in.assume(static.Eq(v, r.Idx[j]))
					}
				}
			}
		}
		if !inferRet && !hasErr(body) {
			in.recovering(nil, nil, func() { in.checkReturn(body, e.Body) })
		}
		for _, b := range params {
			if in.mustUse(b) {
				in.report(leakErr(b).Note("or take it as '&%s' to borrow it instead", shape(b.ty)))
			}
		}
	}()
	if len(cc.list) > maxCaptures {
		var names []string
		for _, b := range cc.list {
			names = append(names, "'"+b.name+"'")
		}
		in.errs = append(in.errs, diag.Errorf(e.Pos, "this closure captures %d values (%s), but a closure holds at most %d", len(cc.list), strings.Join(names, ", "), maxCaptures).
			Note("compute fewer values before it (like 'let base = a * k + b;' to capture 'base' alone), or pass some as parameters"))
	}
	e.Captures = nil
	for _, b := range cc.list {
		e.Captures = append(e.Captures, syntax.Capture{Name: b.name, RT: rtOf(b.ty)})
	}
	sort.SliceStable(in.errs, func(i, j int) bool {
		a, b := in.errs[i].Pos, in.errs[j].Pos
		return a.Line < b.Line || (a.Line == b.Line && a.Col < b.Col)
	})
	for _, err := range in.errs {
		fs.report(err)
	}
	return body
}

// surfaceOf spells a closure's inferred result type, without indices
// (ok is false for types that are not inferred).
func (c *checker) surfaceOf(t Ty) (*syntax.Ret, bool) {
	one := func(t syntax.TypeExpr) (*syntax.Ret, bool) {
		return &syntax.Ret{Tys: []syntax.TypeExpr{t}, Names: []string{""}}, true
	}
	switch t := t.(type) {
	case TyUnit:
		return nil, true
	case TyInt:
		return one(&syntax.TInt{})
	case TyBool:
		return one(&syntax.TBool{})
	case TyFloat:
		return one(&syntax.TFloat{})
	case TyStr:
		return one(&syntax.TStr{})
	case TyFn:
		return one(syntax.CloneType(t.syn))
	case TyEnum:
		if isArch(t.Name) {
			return nil, false
		}
		return one(&syntax.TNamed{Name: t.Name})
	case TyRec:
		return one(&syntax.TNamed{Name: t.Name})
	case TyArr:
		if t.Elem.Kind == syntax.RByte {
			return one(&syntax.TNamed{Name: "text"})
		}
		var el syntax.TypeExpr
		switch t.Elem.Kind {
		case syntax.RInt:
			el = &syntax.TInt{}
		case syntax.RBool:
			el = &syntax.TBool{}
		case syntax.RStr:
			el = &syntax.TStr{}
		case syntax.RFloat:
			el = &syntax.TFloat{}
		case syntax.REnum:
			el = &syntax.TNamed{Name: t.Elem.Name}
		default:
			return nil, false
		}
		return one(&syntax.TArr{Elem: el})
	}
	return nil, false
}

// fieldFnCall checks the callee of x.f(args), a function value in a
// record field, and returns its type.
func (fs *fstate) fieldFnCall(e *syntax.CallE) TyFn {
	what := describe(e.Field)
	if fs.ghost {
		errf(e.Pos, "lemmas cannot call the function value '%s': function values exist only at run time", what)
	}
	if fs.spawning {
		throw(diag.Errorf(e.Pos, "'spawn' needs a named function, but '%s' is a function value", what).
			Note("spawn a function that takes the value as a parameter and calls it"))
	}
	t := fs.fieldPlace(e.Field)
	ft, ok := t.(TyFn)
	if !ok {
		throw(diag.Errorf(e.Pos, "'%s' is %s, not a function, so it cannot be called", what, shape(t)).
			Note("only a field that holds a function value (of a type like fn(int) -> int) can be called as %s(...)", what))
	}
	e.Indirect = ft.rt
	return ft
}

// closureNote is the note of a failed 'ensures' in a closure body.
func (fs *fstate) closureNote() string {
	return fmt.Sprintf("the closure's type %s promises it for every call", fs.clo.ty.text)
}
