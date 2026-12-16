package check

import (
	"fmt"
	"strings"
	"sync"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/format"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// TyFn is a function value: a top-level function or a closure. A
// copyable one ('fn(int) -> int') holds at most a few word-sized copies
// in its own value; a linear one ('own fn', 'once fn', closure.go) owns
// a heap environment, possibly holding linear values, and is used up
// like an array: by 'free', or for 'once' by its call. Its type is closed: the
// names inside 'fn(x: int) -> int requires x >= 0' are its own. The
// contract (the parameter types and any requires/ensures) is elaborated
// lazily into a Sig, as if the type were a function declaration, and an
// indirect call is checked against that Sig like a direct call.
type TyFn struct{ *fnInfo }

func (TyFn) isTy() {}

// kind is "", "own" or "once" (syntax.TFn.Kind).
func (t TyFn) kind() string { return t.syn.Kind }

// lin reports whether values of the type are linear.
func (t TyFn) lin() bool { return t.syn.Kind != "" }

type fnInfo struct {
	syn   *syntax.TFn
	key   string        // canonical spelling: two types are equal iff their keys are
	text  string        // as written, for messages
	shape string        // without indices, names or clauses
	rt    *syntax.RType // RFn: parameters and result at run time
	once  sync.Once
	sig   *Sig
	err   *diag.Error
}

// fnDeclName names the declaration a function type is elaborated as; it
// is not an identifier, so it never clashes with a user's function.
const fnDeclName = "#fn"

// fnType elaborates a function type as written (its contract is
// elaborated on first use, see fnSig).
func (c *checker) fnType(t *syntax.TFn) TyFn {
	resolved := c.resolveType(syntax.CloneType(t)).(*syntax.TFn)
	// A type argument's spelling (fnTypeArg) is not part of the value's
	// type: keys and kinds are computed from the clauses themselves.
	resolved.ArgKey = ""
	plain := *t
	plain.ArgKey = ""
	f := &fnInfo{syn: resolved, text: format.TypeString(t), shape: syntax.TypeString(&plain)}
	f.key = fnKey(resolved)
	f.rt = c.fnRT(resolved)
	ft := TyFn{f}
	c.fnWants.LoadOrStore(f.key, ft)
	return ft
}

// fnKey spells a function type canonically: its own parameter and result
// names become positional, so 'fn(x: int) -> int requires x > 0' and
// 'fn(y: int) -> int requires y > 0' are the same type.
func fnKey(t *syntax.TFn) string {
	k := syntax.PlainType(t).(*syntax.TFn) // by value: MAX and 64 are one contract
	ren := map[string]string{}
	for i := range k.Params {
		if k.Params[i].Name != "" {
			ren[k.Params[i].Name] = fmt.Sprintf("p%d", i+1)
			k.Params[i].Name = ren[k.Params[i].Name]
		}
	}
	if k.Ret != nil {
		for i, n := range k.Ret.Names {
			if n != "" {
				ren[n] = fmt.Sprintf("r%d", i+1)
				k.Ret.Names[i] = ren[n]
			}
		}
		if len(k.Ret.Tys) == 1 && k.Ret.Names[0] == "" {
			ren["result"] = "r1"
		}
	}
	rename := func(e syntax.Expr) {
		walkExpr(e, func(x syntax.Expr) {
			if v, ok := x.(*syntax.VarE); ok && ren[v.Name] != "" {
				v.Name = ren[v.Name]
			}
		})
	}
	var types func(t syntax.TypeExpr)
	types = func(t syntax.TypeExpr) {
		switch t := t.(type) {
		case *syntax.TInt:
			rename(t.Idx)
		case *syntax.TBool:
			rename(t.Idx)
		case *syntax.TArr:
			rename(t.Len)
		case *syntax.TRef:
			types(t.Inner)
		case *syntax.TNamed:
			for _, a := range t.Args {
				rename(a)
			}
		}
	}
	for _, p := range k.Params {
		types(p.Ty)
	}
	if k.Ret != nil {
		for _, r := range k.Ret.Tys {
			types(r)
		}
	}
	for _, e := range k.Requires {
		rename(e)
	}
	for _, e := range k.Ensures {
		rename(e)
	}
	return format.TypeString(k)
}

// fnTypeArg is the function type t (resolved) as a type argument
// (option[fn() -> int], vec_push[T = own fn(int) -> int]). A plain one
// is spelled by its kind, parameter and result types, without names. One
// with indices or a contract keeps them, and its ArgKey is its canonical
// spelling (fnKey: the parameter and result names made positional), so
// instances are named by the whole type: option[fn(x: int) -> (r: int)
// ensures r > x] is not option[fn(int) -> int], and two spellings of one
// contract share an instance.
func fnTypeArg(t *syntax.TFn) *syntax.TFn {
	k := syntax.CloneType(t).(*syntax.TFn)
	k.ArgKey = ""
	if len(k.Requires) == 0 && len(k.Ensures) == 0 {
		p := syntax.CloneType(k).(*syntax.TFn)
		for i := range p.Params {
			p.Params[i].Name = ""
		}
		if p.Ret != nil {
			for i := range p.Ret.Names {
				p.Ret.Names[i] = ""
			}
		}
		if format.TypeString(p) == syntax.TypeString(p) {
			return p // no indices anywhere
		}
	}
	k.ArgKey = fnKey(k)
	return k
}

// fnRT is the runtime type of a function value of type t.
func (c *checker) fnRT(t *syntax.TFn) *syntax.RType {
	rt := &syntax.RType{Kind: syntax.RFn, Name: t.Kind}
	for _, p := range t.Params {
		rt.Elems = append(rt.Elems, c.surfRT(p.Ty))
	}
	switch {
	case t.Ret == nil:
		rt.Elem = &syntax.RType{Kind: syntax.RUnit}
	case len(t.Ret.Tys) == 1:
		rt.Elem = c.surfRT(t.Ret.Tys[0])
	default:
		rt.Elem = c.surfRT(&syntax.TTuple{Elems: t.Ret.Tys})
	}
	return rt
}

// surfRT is the runtime representation of a (resolved) surface type.
func (c *checker) surfRT(t syntax.TypeExpr) *syntax.RType {
	switch t := t.(type) {
	case *syntax.TInt:
		return &syntax.RType{Kind: syntax.RInt}
	case *syntax.TNat: // Name: the fixed width, for arrays and fields ("" for nat)
		return &syntax.RType{Kind: syntax.RInt, Name: t.Fixed}
	case *syntax.TBool:
		return &syntax.RType{Kind: syntax.RBool}
	case *syntax.TStr:
		return &syntax.RType{Kind: syntax.RStr}
	case *syntax.TFloat:
		return floatRT(t.W32)
	case *syntax.TU64:
		return &syntax.RType{Kind: syntax.RU64}
	case *syntax.TI128:
		return &syntax.RType{Kind: syntax.RI128}
	case *syntax.TRef:
		return syntax.RefRT(c.surfRT(t.Inner))
	case *syntax.TArr:
		return &syntax.RType{Kind: syntax.RArr, Elem: c.surfRT(t.Elem)}
	case *syntax.TFn:
		return c.fnRT(t)
	case *syntax.TTuple:
		r := &syntax.RType{Kind: syntax.RTup}
		for _, e := range t.Elems {
			r.Elems = append(r.Elems, c.surfRT(e))
		}
		return r
	case *syntax.TNamed:
		switch {
		case t.Name == "text":
			return &syntax.RType{Kind: syntax.RArr, Elem: &syntax.RType{Kind: syntax.RByte}}
		case isHandleName(t.Name):
			return &syntax.RType{Kind: syntax.RFile, Name: handleNames[t.Name]}
		case c.externs[t.Name] != nil:
			return &syntax.RType{Kind: syntax.RHandle, Name: t.Name}
		case (t.Name == "sender" || t.Name == "receiver" || t.Name == "task") && len(t.TypeArgs) == 1:
			return &syntax.RType{Kind: syntax.RChan, Name: t.Name[:4], Elem: c.surfRT(t.TypeArgs[0])}
		case c.declared[t.Name] == "enum":
			return &syntax.RType{Kind: syntax.REnum, Name: t.Name}
		}
		if _, ok := c.enums.get(t.Name); ok {
			return &syntax.RType{Kind: syntax.REnum, Name: t.Name}
		}
		return &syntax.RType{Kind: syntax.RRec, Name: t.Name}
	}
	return &syntax.RType{Kind: syntax.RUnit}
}

// fnSig is the contract of a function type, elaborated once.
func (c *checker) fnSig(t TyFn) *Sig {
	f := t.fnInfo
	f.once.Do(func() {
		defer func() {
			if r := recover(); r != nil {
				fl, ok := r.(fail)
				if !ok {
					panic(r)
				}
				f.err = fl.err
			}
		}()
		f.sig = c.elabSig(fnDecl(f.syn), -1)
	})
	if f.err != nil {
		throw(f.err)
	}
	return f.sig
}

// fnDecl is the declaration a function type stands for: unnamed
// parameters are named by position, and arrays written without a
// length get a length of their own.
func fnDecl(t *syntax.TFn) *syntax.FnDecl {
	d := &syntax.FnDecl{Pos: t.Pos, Kind: syntax.KFn, Name: fnDeclName, Requires: t.Requires, Ensures: t.Ensures}
	var fill func(t syntax.TypeExpr, n string) syntax.TypeExpr
	fill = func(t syntax.TypeExpr, n string) syntax.TypeExpr {
		switch x := t.(type) {
		case *syntax.TArr:
			if x.Len == nil {
				return &syntax.TArr{Pos: x.Pos, Elem: x.Elem, Len: &syntax.VarE{Node: syntax.Node{Pos: x.Pos}, Name: n}}
			}
		case *syntax.TRef:
			return &syntax.TRef{Pos: x.Pos, Inner: fill(x.Inner, n)}
		}
		return t
	}
	for i, p := range t.Params {
		name := p.Name
		if name == "" {
			name = fmt.Sprintf("_%d", i+1)
		}
		d.Params = append(d.Params, syntax.Param{Name: name, Ty: fill(p.Ty, fmt.Sprintf("len_%d", i+1)), Pos: p.Pos})
	}
	if t.Ret != nil {
		r := &syntax.Ret{Names: append([]string(nil), t.Ret.Names...)}
		for j, rt := range t.Ret.Tys {
			r.Tys = append(r.Tys, fill(rt, fmt.Sprintf("len_r%d", j+1)))
		}
		d.Ret = r
	}
	return d
}

// wantFn is the function type a want key names, if any.
func (c *checker) wantFn(want string) (TyFn, bool) {
	if !strings.HasPrefix(want, "fn(") && syntax.FnKeyKind(want) == "" {
		return TyFn{}, false
	}
	v, ok := c.fnWants.Load(want)
	if !ok {
		return TyFn{}, false
	}
	return v.(TyFn), true
}

// plainFnType is the type of a function used as a value where no
// function type is expected: its parameter and result types without
// indices or contract.
func plainFnType(d *syntax.FnDecl) *syntax.TFn {
	strip := stripIdx
	ft := &syntax.TFn{Pos: d.Pos}
	for _, p := range d.Params {
		ft.Params = append(ft.Params, syntax.Param{Ty: strip(p.Ty), Pos: p.Pos})
	}
	if d.Ret != nil {
		r := &syntax.Ret{Names: make([]string, len(d.Ret.Tys))}
		for _, t := range d.Ret.Tys {
			r.Tys = append(r.Tys, strip(t))
		}
		ft.Ret = r
	}
	return ft
}

// stripIdx is a parameter or result type without its indices.
func stripIdx(t syntax.TypeExpr) syntax.TypeExpr {
	switch t := t.(type) {
	case *syntax.TInt:
		return &syntax.TInt{Pos: t.Pos}
	case *syntax.TBool:
		return &syntax.TBool{Pos: t.Pos}
	case *syntax.TU64:
		return &syntax.TU64{Pos: t.Pos}
	case *syntax.TI128:
		return &syntax.TI128{Pos: t.Pos}
	case *syntax.TArr:
		return &syntax.TArr{Pos: t.Pos, Elem: t.Elem}
	case *syntax.TRef:
		return &syntax.TRef{Pos: t.Pos, Inner: stripIdx(t.Inner)}
	case *syntax.TNamed:
		n := *t
		n.Args = nil
		return &n
	}
	return t
}

// fnRef checks a top-level function g used as a value (name, at pos):
// of the expected function type if there is one, else of g's plain type.
// Either way g must fit the type (refines).
func (fs *fstate) fnRef(name string, pos diag.Pos, g *Sig) TyFn {
	if fs.ghost || fs.erased > 0 {
		throw(diag.Errorf(pos, "'%s' cannot be used as a value here: function values exist only at run time", name).
			Note("lemmas, asserts and other erased code cannot hold or call function values"))
	}
	if g.Decl.Test {
		fs.testNotCallable(pos, name)
	}
	if g.Decl.Kind != syntax.KFn {
		throw(lemmaAsValue(pos, g.Decl))
	}
	t, ok := fs.c.wantFn(fs.want)
	if !ok {
		t = fs.c.fnType(plainFnType(g.Decl))
	}
	fs.refines(g, name, t, pos)
	return t
}

// refines checks that the function g can be called wherever its value
// of type t is: for any arguments t admits (its parameter types and
// 'requires'), g's parameters match and g's 'requires' hold; and g's
// result, with g's 'ensures', has t's result type and satisfies t's
// 'ensures'. The facts used stay local to the check.
func (fs *fstate) refines(g *Sig, name string, t TyFn, pos diag.Pos) {
	fs.refinesSig(g, name, fs.c.fnSig(t), t.text, "", pos)
}

// refinesSig is refines against the contract ts (spelled tt). With a
// trait name tr, ts is the trait's method at the impl's type and g the
// impl's method (traits.go): the same check, worded for an impl.
func (fs *fstate) refinesSig(g *Sig, name string, ts *Sig, tt, tr string, pos diag.Pos) {
	if len(g.Params) != len(ts.Params) {
		if tr != "" {
			errf(pos, "'%s' takes %d argument(s), but trait '%s' declares it with %d", name, len(g.Params), tr, len(ts.Params))
		}
		errf(pos, "'%s' takes %d argument(s), but the function type %s takes %d", name, len(g.Params), tt, len(ts.Params))
	}
	if g.Partial != nil {
		return // a clause of g had an error (reported with g): nothing sound to compare
	}
	mark := len(fs.hyps)
	defer func() { fs.hyps = fs.hyps[:mark] }()
	mt := map[string]static.Term{}
	for _, v := range ts.Statics {
		nv := fs.fresh(v.Display, v.S)
		nv.Names = v.Names
		mt[v.ID] = nv
	}
	for _, h := range ts.Hyps {
		fs.assume(static.Subst(h, mt))
	}
	args := make([]Ty, len(ts.Params))
	for i, p := range ts.Params {
		args[i] = substTy(p.Ty, mt)
		for _, h := range fs.c.tyInvariants(args[i]) {
			fs.assume(h) // (record invariants may be elaborated after the type)
		}
	}
	universal := map[string]bool{}
	for _, v := range g.Statics {
		universal[v.ID] = true
	}
	mg := map[string]static.Term{}
	type pending struct {
		want, have static.Term
		param      string
	}
	var eqs []pending
	for i, p := range g.Params {
		tp := ts.Params[i]
		if p.Borrow != tp.Borrow {
			how := func(b bool) string {
				if b {
					return "borrows it ('&')"
				}
				return "takes it by value"
			}
			if tr != "" {
				errf(pos, "parameter '%s' of '%s' does not fit trait '%s': the impl %s, the trait %s", p.Name, name, tr, how(p.Borrow), how(tp.Borrow))
			}
			errf(pos, "parameter '%s' of '%s' does not fit the function type %s: '%s' %s, the type %s", p.Name, name, tt, name, how(p.Borrow), how(tp.Borrow))
		}
		if shape(p.Ty) != shape(args[i]) {
			if tr != "" {
				errf(pos, "parameter '%s' of '%s' is %s, but trait '%s' declares %s", p.Name, name, shape(p.Ty), tr, shape(args[i]))
			}
			errf(pos, "parameter '%s' of '%s' is %s, but the function type %s passes %s", p.Name, name, shape(p.Ty), tt, shape(args[i]))
		}
		matchTy(p.Ty, args[i], pos, func(w, h static.Term) {
			if v, ok := w.(*static.Var); ok && universal[v.ID] {
				if _, done := mg[v.ID]; !done {
					mg[v.ID] = h
					return
				}
			}
			eqs = append(eqs, pending{w, h, p.Name})
		})
	}
	var missing []string
	for _, v := range g.Statics {
		if _, ok := mg[v.ID]; !ok {
			missing = append(missing, v.Display)
		}
	}
	if len(missing) > 0 {
		if tr != "" {
			errf(pos, "'%s' cannot implement trait '%s': its static parameter(s) %s are not determined by its arguments", name, tr, strings.Join(missing, ", "))
		}
		throw(diag.Errorf(pos, "'%s' cannot be a value of type %s: its static parameter(s) %s are not determined by its arguments", name, tt, strings.Join(missing, ", ")).
			Note("wrap it in a function whose parameters determine them"))
	}
	// The type's unnamed parameters ('_2', 'len_1') read better under
	// the names g gives them.
	ours := map[*static.Var]bool{}
	for _, x := range mt {
		if v, ok := x.(*static.Var); ok {
			ours[v] = true
		}
	}
	for _, v := range g.Statics {
		if h, ok := mg[v.ID].(*static.Var); ok && ours[h] && (strings.HasPrefix(h.Display, "_") || strings.HasPrefix(h.Display, "len_")) {
			h.Display = v.Display
		}
	}
	for _, q := range eqs {
		msg := fmt.Sprintf("'%s' does not fit the function type %s: parameter '%s' needs an index the type does not promise", name, tt, q.param)
		if tr != "" {
			msg = fmt.Sprintf("'%s' does not fit trait '%s': parameter '%s' needs an index the trait does not promise", name, tr, q.param)
		}
		fs.prove(static.Eq(static.Subst(q.want, mg), q.have), pos, msg,
			fmt.Sprintf("expected index %s, the type gives %s", static.Subst(q.want, mg), q.have))
	}
	for _, h := range g.Hyps {
		if tr != "" {
			fs.prove(static.Subst(h, mg), pos,
				fmt.Sprintf("the impl of '%s' may require more than trait '%s' allows", name, tr),
				fmt.Sprintf("'%s' requires %s, which the trait's 'requires' does not imply", name, h),
				fmt.Sprintf("a generic function bounded by '%s' calls '%s' knowing only the trait's contract; weaken this 'requires', or add it to the trait", tr, name))
			continue
		}
		fs.prove(static.Subst(h, mg), pos,
			fmt.Sprintf("'%s' cannot be used as a value of type %s: its precondition may not hold", name, tt),
			fmt.Sprintf("'%s' (%s) requires %s", name, lineRef(pos, g.Decl.Pos), h),
			"a function value may be called with any arguments its type allows; put the precondition in the type, like fn(x: int) -> int requires x >= 0")
	}
	// After the call: what g leaves in borrowed arrays and records is what
	// the type's caller sees.
	for i, p := range g.Params {
		if p.Post != nil {
			mg[p.Post.ID] = fs.fresh(p.Name, p.Post.S)
		}
		for _, v := range p.PostIdx {
			if v != nil {
				mg[v.ID] = fs.fresh(v.Display, v.S)
			}
		}
		tp := ts.Params[i]
		if tp.Post != nil {
			if p.Post != nil {
				mt[tp.Post.ID] = mg[p.Post.ID]
			} else if a, ok := args[i].(TyArr); ok {
				mt[tp.Post.ID] = a.Data
			}
		}
		for j, v := range tp.PostIdx {
			if v == nil {
				continue
			}
			if j < len(p.PostIdx) && p.PostIdx[j] != nil {
				mt[v.ID] = mg[p.PostIdx[j].ID]
			} else if r, ok := args[i].(TyRec); ok {
				mt[v.ID] = r.Idx[j]
			}
		}
	}
	for _, v := range g.RetVars {
		nv := fs.fresh(v.Display, v.S)
		nv.Names = v.Names
		mg[v.ID] = nv
	}
	for _, en := range g.Ens {
		fs.assume(static.Subst(en, mg))
	}
	got := substTy(g.RetTy, mg)
	if shape(got) != shape(ts.RetTy) {
		if tr != "" {
			errf(pos, "'%s' returns %s, but trait '%s' declares %s", name, shape(got), tr, shape(ts.RetTy))
		}
		errf(pos, "'%s' returns %s, but the function type %s returns %s", name, shape(got), tt, shape(ts.RetTy))
	}
	exist := map[string]bool{}
	for _, v := range ts.RetVars {
		exist[v.ID] = true
	}
	var reqs [][2]static.Term
	matchTy(ts.RetTy, got, pos, func(w, h static.Term) {
		if v, ok := w.(*static.Var); ok && exist[v.ID] {
			if _, done := mt[v.ID]; !done {
				mt[v.ID] = h
				return
			}
		}
		reqs = append(reqs, [2]static.Term{w, h})
	})
	for _, v := range ts.RetVars {
		if _, ok := mt[v.ID]; !ok {
			mt[v.ID] = fs.fresh(v.Display, v.S)
		}
	}
	for _, q := range reqs {
		msg := fmt.Sprintf("'%s' does not fit the function type %s: its result may not have the type's index", name, tt)
		if tr != "" {
			msg = fmt.Sprintf("'%s' does not fit trait '%s': its result may not have the trait's index", name, tr)
		}
		fs.prove(static.Eq(static.Subst(q[0], mt), q[1]), pos, msg)
	}
	for _, en := range ts.Ens {
		if tr != "" {
			fs.prove(static.Subst(en, mt), pos,
				fmt.Sprintf("the impl of '%s' may not promise what trait '%s' does: the trait's 'ensures' may not hold", name, tr),
				fmt.Sprintf("the trait promises %s; '%s' must promise it too (in its own 'ensures' or result type)", en, name))
			continue
		}
		fs.prove(static.Subst(en, mt), pos,
			fmt.Sprintf("'%s' cannot be used as a value of type %s: the type's 'ensures' may not hold", name, tt),
			fmt.Sprintf("the type promises %s; '%s' must promise it too (in its own 'ensures' or result type)", en, name))
	}
}

// fnValueCall prepares a call through the function value bound to
// e.Name and returns its contract; call() then checks it like any call.
func (fs *fstate) fnValueCall(e *syntax.CallE, b *binding, ft TyFn) *Sig {
	if fs.ghost {
		errf(e.Pos, "lemmas cannot call the function value '%s': function values exist only at run time", e.Name)
	}
	if fs.spawning {
		throw(diag.Errorf(e.Pos, "'spawn' needs a named function, but '%s' is a function value", e.Name).
			Note("spawn a function that takes the value as a parameter and calls it: spawn run(%s, ...)", e.Name))
	}
	if len(e.StaticArgs) > 0 || e.Bare {
		errf(e.Pos, "'%s' is a function value; it takes no static arguments", e.Name)
	}
	fs.use(&syntax.VarE{Node: syntax.Node{Pos: e.Pos}, Name: e.Name})
	if ft.kind() == "once" {
		// The call uses the value up: the closure's body gets what it
		// captured (and frees the environment).
		if b.borrowed {
			err := diag.Errorf(e.Pos, "'%s' is a 'once fn', which its call uses up, but '%s' is borrowed", e.Name, e.Name).
				Note("take it by value (%s: %s) to call it, or make it an 'own fn', which is called through a borrow", e.Name, ft.text)
			fs.borrowNote(err, b)
			throw(err)
		}
		if _, gone := fs.consumed[b]; !gone {
			fs.consumed[b] = e.Pos
		}
	}
	e.Indirect = ft.rt
	return fs.c.fnSig(ft)
}

// fnInstanceValue is 'f[T = int]' without arguments: an instance of a
// generic function as a value.
func (fs *fstate) fnInstanceValue(e *syntax.CallE, g *generic) Ty {
	if fs.ghost || fs.erased > 0 {
		throw(diag.Errorf(e.Pos, "'%s' cannot be used as a value here: function values exist only at run time", e.Name).
			Note("lemmas, asserts and other erased code cannot hold or call function values"))
	}
	if g.decl.Kind != syntax.KFn {
		throw(lemmaAsValue(e.Pos, g.decl))
	}
	isTP := map[string]bool{}
	for _, tp := range g.decl.TypeParams {
		isTP[tp.Name] = true
	}
	targs := map[string]syntax.TypeExpr{}
	for _, sa := range e.StaticArgs {
		if !isTP[sa.Name] {
			errf(sa.Pos, "'%s' used as a value takes only its type arguments, not '%s'", e.Name, sa.Name)
		}
		targs[sa.Name] = fs.c.explicitTypeArg(sa)
	}
	var list []syntax.TypeExpr
	var missing []string
	for _, tp := range g.decl.TypeParams {
		t, ok := targs[tp.Name]
		if !ok {
			missing = append(missing, tp.Name+" = ...")
			continue
		}
		list = append(list, t)
	}
	if len(missing) > 0 {
		throw(diag.Errorf(e.Pos, "'%s' is generic: name the instance to use as a value", e.Name).
			Note("give its type arguments: %s[%s]", e.Name, strings.Join(missing, ", ")))
	}
	fs.c.checkBounds(g.decl, list, e.Pos)
	if g.decl.Trait != "" {
		if s := fs.c.traitImpl(g.decl, list[0], e.Pos, fs.sig); s != nil { // traits.go
			e.CName = s.Decl.CName
			e.FnValue = true
			return fs.fnRef(s.Decl.Name, e.Pos, s)
		}
	}
	if tr, ok := dynTrait(list[0]); ok && g.decl.Trait != "" {
		throw(diag.Errorf(e.Pos, "'%s' on 'dyn %s' cannot be a function value", e.Name, tr).
			Note("call it directly: '%s(x)' with x a 'dyn %s' (or '&dyn %s')", e.Name, tr, tr))
	}
	sig := fs.c.instantiate(g, list, e.Pos, fs.sig)
	e.CName = sig.Decl.CName
	e.FnValue = true
	return fs.fnRef(sig.Decl.Name, e.Pos, sig)
}

// fnWantIn is the key of a generic function's parameter type t with the
// type arguments found so far, or "" if t mentions a type parameter
// that is not known yet.
func (c *checker) fnWantIn(t *syntax.TFn, targs map[string]syntax.TypeExpr, isTP map[string]bool) string {
	known := true
	syntax.MapTypes(t, func(x syntax.TypeExpr) syntax.TypeExpr {
		if n, ok := x.(*syntax.TNamed); ok && isTP[n.Name] && targs[n.Name] == nil {
			known = false
		}
		return x
	})
	if !known {
		return ""
	}
	sub := map[string]syntax.TypeExpr{}
	for k, v := range targs {
		sub[k] = v
	}
	inst := syntax.Instantiate(&syntax.FnDecl{Params: []syntax.Param{{Ty: t}}}, sub).Params[0].Ty.(*syntax.TFn)
	return c.fnType(inst).key
}

// lemmaAsValue is the error for the name of the lemma or axiom d where a
// function value is expected.
func lemmaAsValue(pos diag.Pos, d *syntax.FnDecl) *diag.Error {
	return diag.Errorf(pos, "'%s' is a %s; only functions ('fn') can be used as values", d.Name, d.Kind).
		Note("a %s is erased: there is nothing to call at run time", d.Kind)
}
