package check

import (
	"fmt"
	"strings"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// infer checks e and returns its type. Owned arrays mentioned by name
// are moved (consumed).
func (fs *fstate) infer(e syntax.Expr) (ty Ty) {
	defer func() {
		if ty != nil {
			e.Info().RT = rtOf(ty)
		}
	}()
	switch e := e.(type) {
	case *syntax.IntE:
		return TyInt{static.Int(e.Val)}
	case *syntax.BoolE:
		return TyBool{static.Bool(e.Val)}
	case *syntax.StrE:
		return TyStr{}
	case *syntax.UnitE:
		return TyUnit{}
	case *syntax.VarE:
		if fs.lookupBinding(e.Name) == nil {
			if t := fs.recoverStatic(e); t != nil {
				return t
			}
		}
		b := fs.use(e)
		if b.linear() {
			fs.consumed[b] = e.Pos
		} else if b.borrowed {
			throw(diag.Errorf(e.Pos, "cannot move borrowed %s '%s'", kindWord(b.ty), b.name).
				Note("'%s' is a '&' parameter: you may read it, but the caller still owns it", b.name))
		}
		return b.ty
	case *syntax.UnE:
		t := fs.infer(e.X)
		if e.Op == "-" {
			i := fs.wantInt(e.X, t)
			return TyInt{static.Neg(i)}
		}
		return TyBool{static.Not(fs.wantBool(e.X, t))}
	case *syntax.BinE:
		return fs.binary(e)
	case *syntax.IndexE:
		a := fs.borrow(e.Arr)
		i := fs.wantInt(e.Idx, fs.infer(e.Idx))
		fs.boundsCheck(e.Idx.Info().Pos, e.Arr, i, a)
		if a.Elem == syntax.RBool {
			return TyBool{fs.fresh("", static.SBool)}
		}
		return TyInt{fs.fresh(fmt.Sprintf("%s[...]", exprName(e.Arr)), static.SInt)}
	case *syntax.IfE:
		return fs.ifExpr(e)
	case *syntax.BlockE:
		return fs.block(e)
	case *syntax.CallE:
		return fs.call(e)
	case *syntax.TupleE:
		if fs.ghost {
			errf(e.Pos, "lemmas cannot build tuples")
		}
		var es []Ty
		for _, x := range e.Elems {
			t := fs.infer(x)
			if _, nested := t.(TyTup); nested {
				errf(x.Info().Pos, "nested tuples are not supported")
			}
			es = append(es, t)
		}
		return TyTup{es}
	case *syntax.FieldE:
		t := fs.borrowAny(e.X)
		r, ok := t.(TyRec)
		if !ok {
			errf(e.Pos, "%s has no fields", shape(t))
		}
		fd, ok := fs.c.recs[r.Name].field(e.Field)
		if !ok {
			errf(e.Pos, "%s has no field '%s'", r.Name, e.Field)
		}
		return fs.fieldTy(r, fd, exprName(e.X)+"."+e.Field)
	case *syntax.RecE:
		return fs.record(e)
	}
	errf(e.Info().Pos, "unsupported expression")
	return nil
}

// recoverStatic lets code use a static array length at runtime when
// some live array carries it: 'n' compiles to 'len(a)'.
func (fs *fstate) recoverStatic(e *syntax.VarE) Ty {
	v, ok := fs.sig.Names[e.Name]
	if !ok || fs.ghost {
		return nil
	}
	for s := fs.scope; s != nil; s = s.up {
		if a, isArr := s.b.ty.(TyArr); isArr && fs.lookupBinding(s.name) == s.b {
			if _, gone := fs.consumed[s.b]; gone {
				continue
			}
			if lv, ok := a.Len.(*static.Var); ok && lv.ID == v.ID {
				e.LenOf = s.name
				return TyInt{v}
			}
		}
	}
	return nil
}

// record checks a constructor. Only the type's impl block may build
// values, and the type's invariant is proved for every value built.
func (fs *fstate) record(e *syntax.RecE) Ty {
	def, ok := fs.c.recs[e.Type]
	if !ok {
		errf(e.Pos, "unknown type '%s'", e.Type)
	}
	if fs.ghost {
		errf(e.Pos, "lemmas cannot build records")
	}
	if fs.sig.Decl.Owner != e.Type {
		throw(diag.Errorf(e.Pos, "only functions inside 'impl %s' can create %s %s", e.Type, article(e.Type), e.Type).
			Note("this is what makes %s's index trustworthy: every %s is made by its own functions", e.Type, e.Type))
	}
	m := map[string]static.Term{}
	params := map[string]*static.Var{}
	for _, v := range def.Params {
		params[v.Display] = v
	}
	for _, sa := range e.StaticArgs {
		v, ok := params[sa.Name]
		if !ok {
			errf(sa.Pos, "type '%s' has no index named '%s'", e.Type, sa.Name)
		}
		t := conv(sa.Val, fs.look, nil)
		if t.Sort() != v.S {
			errf(sa.Pos, "index '%s' should be %s", sa.Name, v.S)
		}
		m[v.ID] = t
	}
	given := map[string]bool{}
	type pend struct {
		want, have static.Term
		pos        diag.Pos
		field      string
	}
	var eqs []pend
	for _, fi := range e.Fields {
		fd, ok := def.field(fi.Name)
		if !ok {
			errf(fi.Pos, "%s has no field '%s'", e.Type, fi.Name)
		}
		if given[fi.Name] {
			errf(fi.Pos, "field '%s' is given twice", fi.Name)
		}
		given[fi.Name] = true
		t := fs.infer(fi.Val)
		if rtOf(t).Kind != fd.Kind {
			errf(fi.Val.Info().Pos, "field '%s' should be %s, found %s", fi.Name, [...]string{"", "int", "bool", "unit", "str"}[fd.Kind], shape(t))
		}
		var have static.Term
		switch tt := t.(type) {
		case TyInt:
			have = tt.Idx
		case TyBool:
			have = tt.Idx
		}
		if fd.Nat {
			fs.prove(static.Bin(">=", have, static.Int(0)), fi.Val.Info().Pos, fmt.Sprintf("field '%s' is nat but may be negative", fi.Name))
		}
		if fd.Idx != nil {
			if v, isVar := fd.Idx.(*static.Var); isVar {
				if _, done := m[v.ID]; !done {
					m[v.ID] = have
					continue
				}
			}
			eqs = append(eqs, pend{fd.Idx, have, fi.Val.Info().Pos, fi.Name})
		}
	}
	for _, fd := range def.Fields {
		if !given[fd.Name] {
			errf(e.Pos, "missing field '%s' in %s", fd.Name, e.Type)
		}
	}
	var missing []string
	idx := make([]static.Term, len(def.Params))
	for i, v := range def.Params {
		t, ok := m[v.ID]
		if !ok {
			missing = append(missing, v.Display+" = ...")
			continue
		}
		idx[i] = t
	}
	if len(missing) > 0 {
		throw(diag.Errorf(e.Pos, "cannot infer the index of this %s", e.Type).
			Note("give it explicitly: %s[%s] { ... }", e.Type, strings.Join(missing, ", ")))
	}
	for _, q := range eqs {
		fs.prove(static.Eq(static.Subst(q.want, m), q.have), q.pos,
			fmt.Sprintf("field '%s' does not match the %s's index", q.field, e.Type))
	}
	rt := TyRec{e.Type, idx}
	for i, inv := range fs.c.invariants(rt) {
		fs.prove(inv, e.Pos, fmt.Sprintf("this %s breaks the type's invariant", e.Type),
			fmt.Sprintf("'type %s' requires %s", e.Type, def.Inv[i]))
	}
	return rt
}

func exprName(e syntax.Expr) string {
	if v, ok := e.(*syntax.VarE); ok {
		return v.Name
	}
	return "array"
}

// use resolves a variable and checks it is still alive.
func (fs *fstate) use(e *syntax.VarE) *binding {
	b := fs.lookupBinding(e.Name)
	if b == nil {
		if _, ok := fs.sig.Names[e.Name]; ok {
			throw(diag.Errorf(e.Pos, "'%s' is a static index, not a runtime value", e.Name).
				Note("static indices are erased at compile time; take it as a parameter like '%s: int' to use it at runtime", e.Name))
		}
		errf(e.Pos, "unknown variable '%s'", e.Name)
	}
	if at, gone := fs.consumed[b]; gone {
		throw(diag.Errorf(e.Pos, "'%s' was already used up at line %d:%d", e.Name, at.Line, at.Col).
			Note("arrays and records are linear: once freed, returned or passed by value, they are gone"))
	}
	return b
}

// borrow checks e is an array variable and returns its type without
// consuming it.
func (fs *fstate) borrow(e syntax.Expr) TyArr {
	t := fs.borrowAny(e)
	a, ok := t.(TyArr)
	if !ok {
		errf(e.Info().Pos, "expected an array, found %s", shape(t))
	}
	return a
}

// borrowAny checks e names a live array or record without consuming it.
func (fs *fstate) borrowAny(e syntax.Expr) Ty {
	v, ok := e.(*syntax.VarE)
	if !ok {
		t := fs.infer(e)
		if isLinear(t) {
			errf(e.Info().Pos, "this temporary %s would be leaked; bind it with 'let' first", shape(t))
		}
		errf(e.Info().Pos, "expected an array or record, found %s", shape(t))
	}
	b := fs.use(v)
	switch b.ty.(type) {
	case TyArr, TyRec:
	default:
		errf(v.Pos, "'%s' is %s, which cannot be borrowed", v.Name, shape(b.ty))
	}
	if fs.ghost {
		errf(v.Pos, "lemmas cannot touch arrays or records")
	}
	v.RT = rtOf(b.ty)
	return b.ty
}

func article(w string) string {
	if w != "" && strings.ContainsRune("aeiou", rune(w[0])) {
		return "an"
	}
	return "a"
}

func kindWord(t Ty) string {
	if r, ok := t.(TyRec); ok {
		return r.Name
	}
	return "array"
}

func (fs *fstate) boundsCheck(pos diag.Pos, arr syntax.Expr, i static.Term, a TyArr) {
	goal := static.And(static.Bin("<=", static.Int(0), i), static.Bin("<", i, a.Len))
	fs.prove(goal, pos, "array index may be out of bounds",
		fmt.Sprintf("'%s' has length %s", exprName(arr), a.Len))
}

func (fs *fstate) wantInt(e syntax.Expr, t Ty) static.Term {
	i, ok := t.(TyInt)
	if !ok {
		errf(e.Info().Pos, "expected int, found %s", shape(t))
	}
	return i.Idx
}

func (fs *fstate) wantBool(e syntax.Expr, t Ty) static.Term {
	b, ok := t.(TyBool)
	if !ok {
		errf(e.Info().Pos, "expected bool, found %s", shape(t))
	}
	return b.Idx
}

func (fs *fstate) binary(e *syntax.BinE) Ty {
	if e.Op == "&&" || e.Op == "||" {
		l := fs.wantBool(e.L, fs.infer(e.L))
		mark := len(fs.hyps)
		before := len(fs.consumed)
		cond := l
		if e.Op == "||" {
			cond = static.Not(l)
		}
		fs.assume(cond)
		inner := len(fs.hyps)
		r := fs.wantBool(e.R, fs.infer(e.R))
		learned := static.And(fs.hyps[inner:]...)
		fs.hyps = fs.hyps[:mark]
		fs.assume(static.Implies(cond, learned))
		if len(fs.consumed) != before {
			errf(e.R.Info().Pos, "the right side of '%s' may not run, so it cannot consume an array", e.Op)
		}
		if e.Op == "&&" {
			return TyBool{static.And(l, r)}
		}
		return TyBool{static.Bin("or", l, r)}
	}
	lt := fs.infer(e.L)
	rt := fs.infer(e.R)
	switch e.Op {
	case "==", "!=":
		var l, r static.Term
		switch lt.(type) {
		case TyInt:
			l, r = fs.wantInt(e.L, lt), fs.wantInt(e.R, rt)
		case TyBool:
			l, r = fs.wantBool(e.L, lt), fs.wantBool(e.R, rt)
		default:
			errf(e.Pos, "'%s' compares ints or bools, not %s", e.Op, shape(lt))
		}
		if e.Op == "==" {
			return TyBool{static.Eq(l, r)}
		}
		return TyBool{static.Bin("distinct", l, r)}
	}
	l, r := fs.wantInt(e.L, lt), fs.wantInt(e.R, rt)
	switch e.Op {
	case "+", "-", "*":
		return TyInt{static.Bin(e.Op, l, r)}
	case "/", "%":
		fs.prove(static.Bin("distinct", r, static.Int(0)), e.R.Info().Pos, "possible division by zero")
		if e.Op == "/" {
			return TyInt{TruncDiv(l, r)}
		}
		return TyInt{TruncMod(l, r)}
	case "<", "<=", ">", ">=":
		return TyBool{static.Bin(e.Op, l, r)}
	}
	errf(e.Pos, "unknown operator %s", e.Op)
	return nil
}

func (fs *fstate) ifExpr(e *syntax.IfE) Ty {
	c := fs.wantBool(e.Cond, fs.infer(e.Cond))
	mark := len(fs.hyps)
	start := copyConsumed(fs.consumed)

	fs.assume(c)
	inner := len(fs.hyps)
	tt := fs.infer(e.Then)
	thenFacts := static.And(fs.hyps[inner:]...)
	thenConsumed := fs.consumed

	fs.hyps = fs.hyps[:mark]
	fs.consumed = copyConsumed(start)
	fs.assume(static.Not(c))
	inner = len(fs.hyps)
	var et Ty = TyUnit{}
	if e.Else != nil {
		et = fs.infer(e.Else)
	}
	elseFacts := static.And(fs.hyps[inner:]...)
	elseConsumed := fs.consumed

	fs.hyps = fs.hyps[:mark]
	fs.assume(static.Implies(c, thenFacts))
	fs.assume(static.Implies(static.Not(c), elseFacts))

	// Linear resources must be used the same way on both paths.
	for b := range start {
		delete(thenConsumed, b)
		delete(elseConsumed, b)
	}
	for b, at := range thenConsumed {
		if _, ok := elseConsumed[b]; !ok && fs.inScope(b) {
			throw(diag.Errorf(at, "'%s' is used up in the 'then' branch but not in the 'else' branch", b.name).
				Note("both branches must use up the same linear values (use it in the other branch too)"))
		}
	}
	for b, at := range elseConsumed {
		if _, ok := thenConsumed[b]; !ok && fs.inScope(b) {
			throw(diag.Errorf(at, "'%s' is used up in the 'else' branch but not in the 'then' branch", b.name).
				Note("both branches must use up the same linear values"))
		}
	}
	for b, at := range thenConsumed {
		start[b] = at
	}
	fs.consumed = start

	pos := e.Pos
	if e.Else == nil {
		if _, ok := tt.(TyUnit); !ok {
			throw(diag.Errorf(pos, "'if' without 'else' must produce unit, but this branch produces %s", shape(tt)).
				Note("add an 'else' branch"))
		}
		return TyUnit{}
	}
	if t := joinTy(c, tt, et); t != nil {
		return t
	}
	errf(pos, "'if' branches have different types: %s and %s", shape(tt), shape(et))
	return nil
}

// joinTy merges branch types, turning differing indices into ite terms.
func joinTy(c static.Term, x, y Ty) Ty {
	switch a := x.(type) {
	case TyInt:
		if b, ok := y.(TyInt); ok {
			return TyInt{static.Ite(c, a.Idx, b.Idx)}
		}
	case TyBool:
		if b, ok := y.(TyBool); ok {
			return TyBool{static.Ite(c, a.Idx, b.Idx)}
		}
	case TyArr:
		if b, ok := y.(TyArr); ok && a.Elem == b.Elem {
			return TyArr{a.Elem, static.Ite(c, a.Len, b.Len)}
		}
	case TyRec:
		if b, ok := y.(TyRec); ok && a.Name == b.Name {
			idx := make([]static.Term, len(a.Idx))
			for i := range a.Idx {
				idx[i] = static.Ite(c, a.Idx[i], b.Idx[i])
			}
			return TyRec{a.Name, idx}
		}
	case TyTup:
		if b, ok := y.(TyTup); ok && len(a.Elems) == len(b.Elems) {
			es := make([]Ty, len(a.Elems))
			for i := range a.Elems {
				if es[i] = joinTy(c, a.Elems[i], b.Elems[i]); es[i] == nil {
					return nil
				}
			}
			return TyTup{es}
		}
	case TyUnit:
		if _, ok := y.(TyUnit); ok {
			return a
		}
	case TyStr:
		if _, ok := y.(TyStr); ok {
			return a
		}
	}
	return nil
}

func (fs *fstate) inScope(b *binding) bool {
	for s := fs.scope; s != nil; s = s.up {
		if s.b == b {
			return true
		}
	}
	return false
}

func (fs *fstate) block(e *syntax.BlockE) Ty {
	saved := fs.scope
	for _, s := range e.Stmts {
		fs.stmt(s)
	}
	var t Ty = TyUnit{}
	if e.Result != nil {
		t = fs.infer(e.Result)
	}
	for s := fs.scope; s != saved; s = s.up {
		b := s.b
		if b.linear() {
			if _, ok := fs.consumed[b]; !ok {
				throw(leakErr(b))
			}
		}
	}
	fs.scope = saved
	return t
}

func (fs *fstate) stmt(s syntax.Stmt) {
	switch s := s.(type) {
	case *syntax.LetS:
		mark := len(fs.vars)
		t := fs.infer(s.Val)
		if _, isTup := t.(TyTup); isTup {
			errf(s.Pos, "'%s' would hold a tuple; take it apart with 'let (a, b) = ...'", s.Name)
		}
		if s.Ty != nil {
			fs.checkAnnot(s, t)
		}
		fs.letBind(s.Name, t, s.Pos, mark)
	case *syntax.LetTupS:
		mark := len(fs.vars)
		t := fs.infer(s.Val)
		tup, ok := t.(TyTup)
		if !ok || len(tup.Elems) != len(s.Names) {
			errf(s.Pos, "cannot unpack %s into %d names", shape(t), len(s.Names))
		}
		for i, n := range s.Names {
			fs.letBind(n, tup.Elems[i], s.NamePos[i], mark)
		}
	case *syntax.LetRecS:
		if fs.ghost {
			errf(s.Pos, "lemmas cannot take records apart")
		}
		if fs.sig.Decl.Owner != s.Type {
			throw(diag.Errorf(s.Pos, "only functions inside 'impl %s' can take %s %s apart", s.Type, article(s.Type), s.Type).
				Note("outside the impl block, use its functions; this keeps every %s change going through them", s.Type))
		}
		mark := len(fs.vars)
		t := fs.infer(s.Val)
		r, ok := t.(TyRec)
		if !ok || r.Name != s.Type {
			errf(s.Val.Info().Pos, "expected a %s, found %s", s.Type, shape(t))
		}
		def := fs.c.recs[r.Name]
		for _, fp := range s.Fields {
			fd, ok := def.field(fp.Field)
			if !ok {
				errf(fp.Pos, "%s has no field '%s'", r.Name, fp.Field)
			}
			fs.letBind(fp.Name, fs.fieldTy(r, fd, fp.Name), fp.Pos, mark)
		}
	case *syntax.AssertS:
		fs.pure(s.Cond)
		c := fs.wantBool(s.Cond, fs.infer(s.Cond))
		fs.prove(c, s.Cond.Info().Pos, "assertion may not hold",
			"'assert' is checked at compile time and erased from the program")
		fs.assume(c)
	case *syntax.AssignIdxS:
		if fs.ghost {
			errf(s.Pos, "lemmas cannot modify arrays")
		}
		a := fs.borrow(s.Arr)
		i := fs.wantInt(s.Idx, fs.infer(s.Idx))
		fs.boundsCheck(s.Idx.Info().Pos, s.Arr, i, a)
		vt := fs.infer(s.Val)
		if rtOf(vt).Kind != a.Elem {
			errf(s.Val.Info().Pos, "cannot store %s in an array of %s", shape(vt), elemName(a.Elem))
		}
	case *syntax.ExprS:
		t := fs.infer(s.X)
		if isLinear(t) {
			throw(diag.Errorf(s.Pos, "this %s result is dropped and would leak", shape(t)).
				Note("bind it with 'let' and use it up"))
		}
	}
}

// isNew reports whether v was created while checking the current let.
func (fs *fstate) isNew(v *static.Var, mark int) bool {
	for _, w := range fs.vars[mark:] {
		if w == v {
			return true
		}
	}
	return false
}

// letBind binds a name, naming its index so counterexamples speak the
// user's language, and rejects shadowing a live linear value.
func (fs *fstate) letBind(name string, t Ty, pos diag.Pos, mark int) {
	if prev := fs.lookupBinding(name); prev != nil && prev.linear() {
		if _, gone := fs.consumed[prev]; !gone {
			throw(diag.Errorf(pos, "this 'let' shadows '%s' while it is still live", name).
				Note("the previous '%s' (%s) would leak; use it up first or pick another name", name, shape(prev.ty)))
		}
	}
	switch tt := t.(type) {
	case TyInt:
		if v, isVar := tt.Idx.(*static.Var); !isVar {
			nv := fs.fresh(name, static.SInt)
			fs.assume(static.Eq(nv, tt.Idx))
			t = TyInt{nv}
		} else if fs.isNew(v, mark) {
			v.Display = name
		}
	case TyBool:
		if _, isVar := tt.Idx.(*static.Var); !isVar {
			nv := fs.fresh(name, static.SBool)
			fs.assume(static.Eq(nv, tt.Idx))
			t = TyBool{nv}
		}
	}
	fs.bind(name, t, false, pos)
}

// fieldTy is the type of reading field fd from a value of type r.
func (fs *fstate) fieldTy(r TyRec, fd FieldDef, display string) Ty {
	m := fs.c.recs[r.Name].inst(r.Idx)
	switch fd.Kind {
	case syntax.RBool:
		if fd.Idx != nil {
			return TyBool{static.Subst(fd.Idx, m)}
		}
		return TyBool{fs.fresh(display, static.SBool)}
	case syntax.RStr:
		return TyStr{}
	}
	if fd.Idx != nil {
		return TyInt{static.Subst(fd.Idx, m)}
	}
	v := fs.fresh(display, static.SInt)
	if fd.Nat {
		fs.assume(static.Bin(">=", v, static.Int(0)))
	}
	return TyInt{v}
}

func (fs *fstate) checkAnnot(s *syntax.LetS, t Ty) {
	look := fs.look
	switch a := s.Ty.(type) {
	case *syntax.TInt:
		i := fs.wantInt(s.Val, t)
		if a.Idx != nil {
			want := conv(a.Idx, look, nil)
			fs.prove(static.Eq(want, i), s.Pos, fmt.Sprintf("'%s' does not match its annotation int(%s)", s.Name, want))
		}
	case *syntax.TNat:
		i := fs.wantInt(s.Val, t)
		fs.prove(static.Bin(">=", i, static.Int(0)), s.Pos, fmt.Sprintf("'%s' is annotated 'nat' but may be negative", s.Name))
	case *syntax.TBool:
		b := fs.wantBool(s.Val, t)
		if a.Idx != nil {
			want := conv(a.Idx, look, nil)
			fs.prove(static.Eq(want, b), s.Pos, fmt.Sprintf("'%s' does not match its annotation", s.Name))
		}
	case *syntax.TArr:
		at, ok := t.(TyArr)
		if !ok || at.Elem != elemKind(a.Elem) {
			errf(s.Pos, "'%s' is annotated as an array but the value is %s", s.Name, shape(t))
		}
		want := conv(a.Len, look, nil)
		fs.prove(static.Eq(want, at.Len), s.Pos, fmt.Sprintf("length of '%s' does not match its annotation", s.Name))
	case *syntax.TUnit:
		if _, ok := t.(TyUnit); !ok {
			errf(s.Pos, "expected unit, found %s", shape(t))
		}
	case *syntax.TStr:
		if _, ok := t.(TyStr); !ok {
			errf(s.Pos, "expected str, found %s", shape(t))
		}
	case *syntax.TRef:
		errf(s.Pos, "local variables cannot be borrowed references")
	}
}

// pure rejects runtime effects in erased positions (asserts, lemma args).
func (fs *fstate) pure(e syntax.Expr) {
	walkExpr(e, func(x syntax.Expr) {
		if c, ok := x.(*syntax.CallE); ok && c.Name != "len" {
			if sig, ok := fs.c.sigs[c.Name]; !ok || sig.Decl.Kind == syntax.KFn {
				errf(c.Pos, "calls to '%s' are not allowed here: this expression is erased at compile time", c.Name)
			}
		}
	})
}
