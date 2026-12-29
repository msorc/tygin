package check

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

func (fs *fstate) arity(e *syntax.CallE, n int) {
	if len(e.Args) != n {
		argCount(e, n)
	}
	if len(e.StaticArgs) > 0 {
		errf(e.Pos, "built-in '%s' takes no static arguments", e.Name)
	}
}

func (fs *fstate) noGhost(e *syntax.CallE) {
	if fs.ghost {
		errf(e.Pos, "lemmas cannot call runtime function '%s'", e.Name)
	}
}

func (fs *fstate) builtin(e *syntax.CallE) Ty {
	switch e.Name {
	case "channel", "send", "recv", "clone", "close", "sleep_ms":
		return fs.chanBuiltin(e)
	case "join", "yield_now":
		return fs.taskBuiltin(e) // task.go
	}
	if textBuiltins[e.Name] {
		return fs.textBuiltin(e) // text.go
	}
	if convertBuiltins[e.Name] {
		return fs.convertBuiltin(e) // bytesconv.go
	}
	if stdBuiltins[e.Name] {
		return fs.stdBuiltin(e) // stdlib.go
	}
	if netBuiltins[e.Name] {
		return fs.netBuiltin(e) // net.go
	}
	if procBuiltins[e.Name] {
		return fs.procBuiltin(e) // process.go
	}
	if binBuiltins[e.Name] {
		return fs.binBuiltin(e) // binio.go
	}
	if e.Name == "same_value" {
		return fs.staticOnly(e, "'same_value'") // samevalue.go
	}
	if e.Name == "real" {
		return fs.realBuiltin(e) // real.go
	}
	if floatBuiltins[e.Name] {
		return fs.floatBuiltin(e) // float.go
	}
	if testBuiltins[e.Name] {
		return fs.testBuiltin(e) // testing.go
	}
	if gradualBuiltins[e.Name] {
		return fs.gradualBuiltin(e) // gradual.go
	}
	if fixedBuiltins[e.Name] {
		return fs.fixedBuiltin(e) // fixed.go
	}
	if e.Name == "to_i128" {
		return fs.i128Builtin(e) // i128.go
	}
	if u64Builtins[e.Name] {
		return fs.u64Builtin(e) // u64.go
	}
	if growBuiltins[e.Name] {
		return fs.growBuiltin(e) // grow.go
	}
	switch e.Name {
	case "len":
		fs.arity(e, 1)
		if t, ok := fs.chanLen(e.Args[0]); ok {
			return t
		}
		if fs.payloadPath(e.Args[0]) {
			return fs.staticOnly(e, "the length of a payload array") // len(c.xs) in an assert
		}
		if v, ok := e.Args[0].(*syntax.VarE); ok && fs.erased > 0 {
			// len(s) of a seq parameter in a lemma call's argument.
			if b := fs.lookupBinding(v.Name); b != nil {
				if d, ok := b.ty.(TyData); ok && d.Len != nil {
					return TyInt{Idx: d.Len}
				}
			}
		}
		fs.parPlace(e.Args[0]) // no iteration changes a length
		a := fs.borrowArr(e.Args[0], lendStr|lendView|lendTemp)
		if _, named := e.Args[0].(*syntax.VarE); (!named || e.Args[0].Info().AsText) && !fs.ghost && fs.erased == 0 {
			// A run-time int, like a named array's length, which
			// assumeRuntimeInts knows: 'if k < len(v.data[i]) { k + 1 }'.
			fs.assume(static.Bin("<=", a.Len, static.Int(maxInt64)))
		}
		return TyInt{Idx: a.Len}
	case "arr_new":
		fs.noGhost(e)
		w := fs.arrNewWidth(e) // fixed.go: arr_new[T = u8](n, 0)
		fs.arity(&syntax.CallE{Node: e.Node, Name: e.Name, Args: e.Args}, 2)
		n := fs.wantInt(e.Args[0], fs.infer(e.Args[0]))
		fs.builtinCheck(e, static.Bin(">=", n, static.Int(0)), e.Args[0].Info().Pos, "array length may be negative",
			ctBin("<=", ctInt(0), ctArg(0, "val")), "the array length is negative") // callcheck.go
		vt := fs.inferWant(e.Args[1], w)
		k, ok := elemOfTy(vt)
		if isLinear(vt) {
			return fs.arrNewLinear(e, n, vt) // linarr.go
		}
		if !ok {
			errf(e.Args[1].Info().Pos, "array elements must be int, bool, float, str or an enum, found %s", shape(vt))
		}
		if w == "u64" { // u64.go
			k = u64Elem
			if !fs.fitsElem(vt, k, e.Args[1], e.Args[1].Info().Pos, "the initial value") {
				throw(u64Mismatch(e.Args[1], vt))
			}
			vt = TyU64{elemIdx(vt)}
		} else if w == "i128" { // i128.go
			k = i128Elem
			if !fs.fitsElem(vt, k, e.Args[1], e.Args[1].Info().Pos, "the initial value") {
				throw(i128Mismatch(e.Args[1], vt))
			}
			vt = TyI128{elemIdx(vt)}
		} else if w != "" { // an array of u8, i32, ... (fixed.go)
			k = Elem{Kind: syntax.RInt, Name: w}
			if !fs.fitsElem(vt, k, e.Args[1], e.Args[1].Info().Pos, "the initial value") {
				errf(e.Args[1].Info().Pos, "an array of %s starts from an int, not %s", w, shape(vt))
			}
		}
		var data static.Term
		if so, ok := fs.c.dataSort(k); ok {
			if r, ok := vt.(TyRec); ok && so.IsStructArray() {
				data = static.Const(static.Struct(static.ElemOf(so), r.Idx)) // structarr.go
			} else if t, ok := vt.(TyTup); ok && so.IsStructArray() {
				data = static.Const(fs.tupStructOf(static.ElemOf(so), t)) // tuparr.go
			} else if x := elemIdx(vt); x != nil {
				data = static.Const(x)
			} else if so.IsFloatArray() {
				data = fs.fresh("", so) // some float (float.go), in every slot
			}
		}
		return TyArr{k, n, data}
	case "replace":
		return fs.replace(e) // linarr.go
	case "free":
		fs.noGhost(e)
		fs.arity(e, 1)
		if v, ok := e.Args[0].(*syntax.VarE); ok {
			if b := fs.lookupBinding(v.Name); b != nil && b.borrowed {
				err := diag.Errorf(v.Pos, "cannot free borrowed %s '%s'", kindWord(b.ty), b.name)
				fs.borrowNote(err, b)
				throw(err)
			}
		}
		t := fs.infer(e.Args[0])
		if fs.c.archOf(t) != nil || !isLinear(t) {
			// A value of a type parameter is dropped as its type needs
			// (the instance decides); a copyable value has nothing to
			// free, so free(x) drops any value: generic code over
			// copyable and linear types alike.
			return TyUnit{}
		}
		if tup, ok := t.(TyTup); ok {
			for i, p := range tup.Elems {
				if !fs.freeable(p) {
					names := make([]string, len(tup.Elems))
					for j := range names {
						names[j] = fmt.Sprintf("p%d", j)
					}
					throw(diag.Errorf(e.Args[0].Info().Pos, "free cannot release part %d of this tuple, %s", i, shape(p)).
						Note("take the tuple apart and use up each part as its type needs: let (%s) = %s;", strings.Join(names, ", "), exprName(e.Args[0])))
				}
			}
			return TyUnit{}
		}
		if !fs.freeable(t) {
			errf(e.Args[0].Info().Pos, "free expects an array, a record, a linear enum, a linear function value, an extern handle or a copyable value, found %s", shape(t))
		}
		return TyUnit{}
	case "print", "println":
		fs.noGhost(e)
		if e.Name == "println" && len(e.Args) == 0 {
			return TyUnit{}
		}
		fs.arity(e, 1)
		t := fs.placeArg(e.Args[0])
		switch t := t.(type) {
		case TyInt, TyBool, TyStr, TyFloat, TyU64, TyI128:
		case TyArr:
			if t.Elem.Kind != syntax.RByte {
				errf(e.Args[0].Info().Pos, "%s prints int, bool, float, str or text, not %s", e.Name, shape(t))
			}
		case TyEnum:
			if arch := fs.c.archOf(t); arch != nil {
				fs.needCap(arch, "Show", e.Args[0].Info().Pos, "'"+e.Name+"'")
			} else if !fs.c.enums.at(t.Name).Simple {
				fs.needStruct(t, "Show", e.Args[0].Info().Pos, e.Name)
			}
		case TyRec, TyTup:
			fs.needStruct(t, "Show", e.Args[0].Info().Pos, e.Name)
		default:
			errf(e.Args[0].Info().Pos, "%s prints ints, bools, floats, strs, texts, records, enums and tuples, not %s", e.Name, shape(t))
		}
		return TyUnit{}
	case "read_int":
		fs.noGhost(e)
		fs.arity(e, 0)
		return TyInt{Idx: fs.fresh("input", static.SInt)}
	case "read_byte":
		// The next byte of stdin, or -1 at the end of the input.
		fs.noGhost(e)
		fs.arity(e, 0)
		b := fs.fresh("byte", static.SInt)
		fs.assume(static.Bin(">=", b, static.Int(-1)))
		fs.assume(static.Bin("<=", b, static.Int(255)))
		return TyInt{Idx: b}
	}
	errf(e.Pos, "unknown built-in %s", e.Name)
	return nil
}

// contentsArg converts the argument of a lemma's 'arr(int)' parameter:
// an array passes its current contents (lemmas are erased, so nothing
// is moved or borrowed), and old(a), a[i := v] and spec fns work too.
func (fs *fstate) contentsArg(arg syntax.Expr, sort static.Sort, seq bool, callee, param string) Ty {
	if v, ok := arg.(*syntax.VarE); ok && fs.lookupBinding(v.Name) != nil {
		fs.use(v) // still alive
	}
	fs.sliceBounds(arg)
	if seq {
		data, n, ok := seqOf(arg, fs.look, nil)
		if !ok {
			throw(seqArgErr(arg, callee, param))
		}
		if data.Sort() != sort {
			throw(diag.Errorf(arg.Info().Pos, "expected the contents of an %s here, found %s", sort, data.Sort()))
		}
		return TyData{Idx: data, Len: n}
	}
	if sort == static.SReal { // not contents, but a ghost value too (real.go)
		fs.recordUses(arg)
		return TyData{Idx: convAt(arg, fs.look, nil, sort)}
	}
	t := coerceTo(conv(arg, fs.look, nil), sort, fs.look) // boolint.go
	if t.Sort() != sort {
		// Contents of another array sort: opaque, so that an instance of a
		// generic skips the lemma call (opaque.go).
		throwIf(t.Sort().IsArray() && sort.IsArray(), diag.Errorf(arg.Info().Pos, "expected the contents of an %s here, found %s", sort, t.Sort()).
			Note("pass an array variable, old(a), an update a[i := v] or a spec fn of that sort"))
	}
	return TyData{Idx: t}
}

// singleNamedResult reports whether d has one result, named name.
func singleNamedResult(d *syntax.FnDecl, name string) bool {
	return d != nil && d.Ret != nil && len(d.Ret.Tys) == 1 && d.Ret.Names[0] != "" && d.Ret.Names[0] == name
}

// callOf checks the call e (see call, names.go).
func (fs *fstate) callOf(e *syntax.CallE) Ty {
	if len(e.Overloads) > 0 && e.Field == nil {
		fs.pickOverload(e) // overload.go: a method several owners share
	}
	// A local function value shadows functions and built-ins (fnval.go).
	var indirect *Sig
	var indirectTy TyFn
	if e.Field != nil {
		// x.f(args): through the function value in a field. Messages
		// name the call 'x.f'.
		fs.methodCheck(e) // method.go: f must not also be a function
		indirectTy = fs.fieldFnCall(e)
		indirect = fs.c.fnSig(indirectTy)
		e.Name = describe(e.Field)
		defer func() { e.Name = "" }()
	} else if b := fs.lookupBinding(e.Name); b != nil && e != fs.opCall { // not for an operator's call (operators.go)
		if ft, ok := b.ty.(TyFn); ok {
			indirectTy = ft
			indirect = fs.fnValueCall(e, b, ft)
		} else if _, poisoned := b.ty.(TyErr); poisoned && !builtins[e.Name] && fs.c.generics[e.Name] == nil {
			if _, fn := fs.c.sig(e.Name); !fn {
				// Its 'let' failed (reported): perhaps a function value.
				fs.lenientIn(e)
				fs.taint++
				return TyErr{}
			}
		}
	}
	if indirect == nil {
		if v := fs.c.variants[e.Name]; v != nil {
			e.Ctor = ctorRef(v)
			return fs.construct(v, e.Pos, e.Args, e.StaticArgs)
		}
		if g := fs.c.genVariants[e.Name]; g != nil {
			t, v := fs.genericVariant(g, e.Name, e.Pos, e.Args, e.StaticArgs)
			e.Ctor = ctorRef(v)
			return t
		}
		if e.Bare {
			if g := fs.c.generics[e.Name]; g != nil {
				return fs.fnInstanceValue(e, g) // max[T = int] as a value (fnval.go)
			}
			errf(e.Pos, "expected '(' after the static arguments of '%s'", e.Name)
		}
		if tr, ok := syntax.DynTrait(e.Name); ok {
			return fs.dynPack(e, tr) // dyn.go
		}
		if builtins[e.Name] {
			return fs.builtin(e)
		}
		if fs.c.specs[e.Name] != nil {
			return fs.staticOnly(e, fmt.Sprintf("the 'spec fn' %s", e.Name))
		}
		if fs.c.isHashSpec(e.Name) && (fs.erased > 0 || fs.ghost) && fs.lookupBinding(e.Name) == nil {
			return fs.staticOnly(e, "the static hash") // hashspec.go
		}
	}
	borrowed := map[*binding]bool{}
	before := copyConsumed(fs.consumed)
	var places []argPlace // the borrowed arguments
	argTy := func(i int, borrow bool, how lending, want expect) Ty {
		arg := e.Args[i]
		if !borrow || how&lendCopy != 0 && signedLiteral(arg) { // a literal has no place
			return fs.inferExpect(arg, want)
		}
		t := fs.borrowIn(arg, how|lendTemp)
		if v, parts := placePath(arg); v != nil && !arg.Info().AsText && !ofTemp(arg) {
			b := fs.lookupBinding(v.Name)
			borrowed[b] = true
			places = append(places, argPlace{b: b, parts: parts, arg: arg, i: i, at: len(fs.wrote)})
		}
		return t
	}
	var tys []Ty // argument types, when a generic call computed them already
	callee, ok := fs.c.sig(e.Name)
	if indirect != nil {
		callee, ok = indirect, true
	}
	if !ok {
		g := fs.c.generics[e.Name]
		if g == nil {
			// The arguments are not checked: they may be moved or borrowed.
			fs.lenientIn(e)
			if e.Method != "" {
				return fs.unknownMethodCall(e)
			}
			return fs.unknownName(e.Pos, "function", e.Name, fs.askCall(e, false))
		}
		if g.decl.Kind != syntax.KFn {
			callee = fs.lemmaInstance(e, g) // genspec.go
		} else {
			callee, tys = fs.genericCall(e, g, argTy)
		}
	}
	cd := callee.Decl
	if cd.Test {
		fs.testNotCallable(e.Pos, cd.Name)
	}
	spawned := fs.spawning // a spawned task is not waited for: no termination check
	if fs.spawning {
		fs.spawning = false
		fs.checkSpawned(e, callee)
	}
	erased := cd.Kind != syntax.KFn
	e.Erased = erased
	if erased {
		fs.erased++
		defer func() { fs.erased-- }()
	}
	if fs.ghost {
		if !erased {
			errf(e.Pos, "lemmas cannot call runtime function '%s'", e.Name)
		}
		if cd.Kind == syntax.KLemma && callee.Index > fs.sig.Index && !fs.c.sameGroup(fs.sig, callee) {
			throw(diag.Errorf(e.Pos, "lemma '%s' is declared later; lemmas may only use earlier lemmas (or themselves, or lemmas they are mutually recursive with)", e.Name).
				Note("this rules out circular proofs"))
		}
	}
	if erased {
		for _, a := range e.Args {
			fs.pure(a)
		}
	}
	if len(e.Args) != len(callee.Params) {
		argCount(e, len(callee.Params))
	}

	m := map[string]static.Term{}
	universal := map[string]*static.Var{}
	for _, v := range callee.Statics {
		universal[v.ID] = v
	}
	for _, sa := range e.StaticArgs {
		if g := fs.c.generics[e.Name]; indirect == nil && g != nil && hasTypeParam(g.decl, sa.Name) {
			continue // of a lemma (genspec.go); genericCall took a function's out
		}
		v, ok := callee.Names[sa.Name]
		if !ok {
			errf(sa.Pos, "'%s' has no static parameter named '%s'", e.Name, sa.Name)
		}
		if sa.Val == nil {
			errf(sa.Pos, "'%s' is a static index of '%s', not a type", sa.Name, e.Name)
		}
		t := conv(sa.Val, fs.look, nil)
		if t.Sort() != v.S {
			errf(sa.Pos, "static argument '%s' should be %s", sa.Name, v.S)
		}
		m[v.ID] = t
	}
	type pending struct {
		want, have static.Term
		pos        diag.Pos
		param      string
	}
	var eqs []pending
	unify := func(want, have static.Term, pos diag.Pos, param string) {
		if v, ok := want.(*static.Var); ok && universal[v.ID] != nil {
			if _, done := m[v.ID]; !done {
				m[v.ID] = have
				return
			}
		}
		eqs = append(eqs, pending{want, have, pos, param})
	}
	if cd.Extern {
		fs.callbackArgs(e, callee) // callback.go
	}
	if tys == nil {
		tys = make([]Ty, len(e.Args))
		for i, p := range callee.Params {
			if d, ok := p.Ty.(TyData); ok {
				tys[i] = fs.contentsArg(e.Args[i], d.Idx.Sort(), d.Len != nil, e.Name, p.Name)
				continue
			}
			borrow := p.Borrow
			if _, bad := p.Ty.(TyErr); bad && borrow {
				// A parameter whose type had an error (sig.go): any
				// argument goes; a linear variable is borrowed as written.
				borrow = false
				if v, ok := e.Args[i].(*syntax.VarE); ok {
					if b := fs.lookupBinding(v.Name); b != nil && isLinear(b.ty) {
						borrow = true
					}
				}
			}
			tys[i] = argTy(i, borrow, lendingFor(p.Ty), expect{name: wantOf(p.Ty), arg: argOf(p.Ty), ty: func() Ty { return p.Ty }})
		}
	}
	for _, pl := range places {
		for _, w := range fs.wrote[pl.at:] {
			if w == pl.b {
				throw(diag.Errorf(e.Pos, "an argument of '%s' writes into '%s' after another argument borrowed it", e.Name, pl.b.name).
					Note("the borrowed argument would hold stale contents; compute the value with 'let' before the call"))
			}
		}
	}
	for k, pl := range places {
		p := callee.Params[pl.i]
		switch p.Ty.(type) {
		case TyArr, TyRec, TyTup:
			if fs.c.writes(cd, pl.i) {
				places[k].write = true
				fs.writableArg(pl.arg, p, e.Name)
			}
		}
	}
	fs.noOverlap(e, places)
	// argMatch matches an argument's type against its parameter's,
	// solving the callee's statics; tuples part by part.
	var argMatch func(pname string, want, got Ty, pos diag.Pos)
	argMatch = func(pname string, want, got Ty, pos diag.Pos) {
		switch want := want.(type) {
		case TyInt:
			if erased { // a lemma's ints are any integers: a u64 or an i128 is one
				got = wideAsInt(got)
				if en, ok := got.(TyEnum); ok && cd.CName != "" && fs.c.tagElem(en.Name) {
					got = TyInt{Idx: en.Idx[0]} // a generic lemma's T at an enum is its tag (genspec.go)
				}
			}
			g, ok := got.(TyInt)
			if !ok {
				err := diag.Errorf(pos, "argument '%s' of '%s' should be int, found %s", pname, e.Name, shape(got))
				if isU64(got) {
					err.Note("ints and u64 values do not mix implicitly: convert with to_int(x) (proved <= 2^63 - 1)")
				}
				if isI128(got) {
					err.Note(i128Mix + "convert with to_int(x) (proved to fit)")
				}
				throw(err)
			}
			unify(want.Idx, g.Idx, pos, pname)
		case TyU64:
			g, ok := asU64(got) // a u64, or a constant int >= 0 (u64.go)
			if !ok {
				err := diag.Errorf(pos, "argument '%s' of '%s' should be u64, found %s", pname, e.Name, shape(got))
				if _, isInt := got.(TyInt); isInt {
					err.Note("ints and u64 values do not mix implicitly: convert with to_u64(x) (proved >= 0) or wrap_u64(x) (its bits)")
				}
				throw(err)
			}
			unify(want.Idx, g, pos, pname)
		case TyI128:
			g, ok := asI128(got) // an i128, or a constant int >= 0 (i128.go)
			if !ok {
				err := diag.Errorf(pos, "argument '%s' of '%s' should be i128, found %s", pname, e.Name, shape(got))
				switch got.(type) {
				case TyInt, TyU64:
					err.Note(i128Mix + "convert with to_i128(x)")
				}
				throw(err)
			}
			unify(want.Idx, g, pos, pname)
		case TyBool:
			g, ok := got.(TyBool)
			if !ok {
				errf(pos, "argument '%s' of '%s' should be bool, found %s", pname, e.Name, shape(got))
			}
			unify(want.Idx, g.Idx, pos, pname)
		case TyArr:
			g, ok := got.(TyArr)
			if !ok || g.Elem != want.Elem {
				err := diag.Errorf(pos, "argument '%s' of '%s' should be %s, found %s", pname, e.Name, shape(want), shape(got))
				if w := fixedElem(want.Elem); ok && w != "" {
					err.Note("an array of %s is stored in that width, so it is a different array: build it with arr_new[T = %s](n, v)", w, w)
				} else if w := fixedElem(g.Elem); ok && w != "" {
					err.Note("an array of %s is stored in that width, so it is a different array; copy the elements into an arr(%s)", w, elemName(want.Elem))
				}
				throw(err)
			}
			unify(want.Len, g.Len, pos, pname)
			if want.Data != nil && g.Data != nil {
				unify(want.Data, g.Data, pos, pname)
			}
		case TyRec:
			g, ok := got.(TyRec)
			if !ok || g.Name != want.Name {
				errf(pos, "argument '%s' of '%s' should be %s, found %s", pname, e.Name, want.Name, shape(got))
			}
			for k := range want.Idx {
				unify(want.Idx[k], g.Idx[k], pos, pname)
			}
		case TyEnum:
			g, ok := got.(TyEnum)
			if !ok || g.Name != want.Name {
				errf(pos, "argument '%s' of '%s' should be %s, found %s", pname, e.Name, want.Name, shape(got))
			}
			for k := range want.Idx {
				unify(want.Idx[k], g.Idx[k], pos, pname)
			}
		case TyChan:
			g, ok := got.(TyChan)
			if !ok || !sameChan(want, g) {
				errf(pos, "argument '%s' of '%s' should be %s, found %s", pname, e.Name, shape(want), shape(got))
			}
			if want.Count != nil {
				unify(want.Count, g.Count, pos, pname)
			}
		case TyData:
			g, ok := got.(TyData)
			if !ok || g.Idx.Sort() != want.Idx.Sort() {
				errf(pos, "argument '%s' of '%s' should be %s (array contents), found %s", pname, e.Name, shape(want), shape(got))
			}
			unify(want.Idx, g.Idx, pos, pname)
			if want.Len != nil {
				unify(want.Len, g.Len, pos, pname)
			}
		case TyUnit:
			if _, ok := got.(TyUnit); !ok {
				errf(pos, "argument '%s' should be unit, found %s", pname, shape(got))
			}
		case TyStr:
			if _, ok := got.(TyStr); !ok {
				err := diag.Errorf(pos, "argument '%s' should be str, found %s", pname, shape(got))
				if isText(got) {
					err.Note("a 'str' is always a literal of the source. If the function is yours, give it a parameter '%s: &text': that takes a text and a literal", pname)
				}
				throw(err)
			}
		case TyFloat:
			g, ok := got.(TyFloat)
			if !ok {
				errf(pos, "argument '%s' should be %s, found %s", pname, floatName(want.W32), shape(got))
			}
			if g.W32 != want.W32 {
				conv := "to_float(x) (exact)"
				if want.W32 {
					conv = "to_f32(x) (rounds to the nearest f32)"
				}
				throw(diag.Errorf(pos, "argument '%s' should be %s, found %s", pname, floatName(want.W32), floatName(g.W32)).
					Note("f32 and float do not mix implicitly: convert with %s", conv))
			}
			if want.Idx != nil {
				unify(want.Idx, fs.fval(g, pname), pos, pname)
			}
		case TyFile:
			if !sameHandle(want, got) {
				errf(pos, "argument '%s' should be %s, found %s", pname, want.Name(), shape(got))
			}
		case TyHandle:
			if g, ok := got.(TyHandle); !ok || g.Name != want.Name {
				errf(pos, "argument '%s' of '%s' should be %s, found %s", pname, e.Name, want.Name, shape(got))
			}
		case TyFn:
			if g, ok := got.(TyFn); !ok || g.key != want.key {
				err := diag.Errorf(pos, "argument '%s' of '%s' should be %s, found %s", pname, e.Name, fs.c.typeText(want), fs.c.typeText(got))
				if ok && g.kind() != want.kind() {
					err.Note("%s", fnKindNote(g, want))
				} else if ok {
					err.Note("function types match only exactly; a named function converts to any type it fits, so pass the function itself; a closure bound with 'let' keeps the type of its annotations, so write it inline as the argument (the expected type then fits it) or give it exactly this type")
				}
				throw(err)
			}
		case TyTup:
			g, ok := got.(TyTup)
			if !ok || len(g.Elems) != len(want.Elems) {
				errf(pos, "argument '%s' of '%s' should be %s, found %s", pname, e.Name, shape(want), shape(got))
			}
			for k := range want.Elems {
				argMatch(pname, want.Elems[k], g.Elems[k], pos)
			}
		}
	}
	for i, p := range callee.Params {
		pos := e.Args[i].Info().Pos
		got := tys[i]
		if hasErr(got) {
			got = fs.poisonLike(p.Ty) // reported already; go on with unknown indices
		}
		if _, isStr := got.(TyStr); isStr && isText(p.Ty) { // by value: a borrowed one is lent (lend.go)
			throw(diag.Errorf(pos, "argument '%s' of '%s' should be an owned text, found a str", p.Name, e.Name).Note("%s", ownedStr(e.Args[i])))
		}
		argMatch(p.Name, p.Ty, got, pos)
	}
	for b, at := range fs.consumed {
		if _, old := before[b]; !old && borrowed[b] {
			fs.report(diag.Errorf(at, "'%s' is both moved and borrowed in this call", b.name).
				Note("the callee could free it while still reading the borrowed copy"))
			fs.setLenient(b)
		}
	}
	var missing []string
	for _, v := range callee.Statics {
		if _, ok := m[v.ID]; !ok {
			missing = append(missing, v.Display)
		}
	}
	if len(missing) > 0 {
		hint := make([]string, len(missing))
		for i, n := range missing {
			hint[i] = n + " = ..."
		}
		throw(diag.Errorf(e.Pos, "cannot infer static parameter(s) %s of '%s'", strings.Join(missing, ", "), e.Name).
			Note("pass them explicitly: %s[%s](...)", e.Name, strings.Join(hint, ", ")))
	}
	for _, q := range eqs {
		fs.prove(static.Eq(static.Subst(q.want, m), q.have), q.pos,
			fmt.Sprintf("argument '%s' of '%s' has the wrong index", q.param, e.Name),
			fmt.Sprintf("expected index %s, got %s", static.Subst(q.want, m), q.have))
	}
	testable := reqTestable(e, callee, spawned) // callcheck.go
	for i, h := range callee.Hyps {
		note := fmt.Sprintf("'%s' (%s) requires %s", e.Name, lineRef(e.Pos, cd.Pos), h)
		msg := fmt.Sprintf("precondition of '%s' may not hold", e.Name)
		why, ok := callee.HypWhy[i]
		if ok {
			msg = fmt.Sprintf("argument of '%s' may be outside the range of its type", e.Name)
			note = fmt.Sprintf("'%s' (%s): %s", e.Name, lineRef(e.Pos, cd.Pos), why)
		}
		sub := static.Subst(h, m)
		if b, ok := sub.(static.BoolC); ok && !b.V {
			// Nothing to take a counterexample from: show the values.
			fv := map[string]*static.Var{}
			static.FreeVars(h, fv)
			var vals []string
			for _, v := range callee.Statics {
				if _, used := fv[v.ID]; used && m[v.ID] != nil {
					vals = append(vals, fmt.Sprintf("%s = %s", v.Display, m[v.ID]))
				}
			}
			if len(vals) > 0 {
				note += fmt.Sprintf("; in this call %s, so it is false", strings.Join(vals, ", "))
			} else {
				note += "; it is false for this call"
			}
		}
		fs.proveReq(e, callee, h, sub, m, msg, note, why, testable)
	}
	// Termination of direct and mutual recursion (scc.go).
	if !spawned {
		fs.terminates(e, callee, m)
	}
	// What this call makes fresh (results, written contents), when the
	// callee's 'ensures' had an error and was dropped, is poison.
	mark := len(fs.vars)
	for _, v := range callee.RetVars {
		disp := v.Display
		if disp == "result" || singleNamedResult(callee.Decl, disp) {
			// The callee's result name ('r' in '-> (r: int)') means
			// nothing at the caller: show the call.
			disp = e.Name + "(...)"
		}
		nv := fs.fresh(disp, v.S)
		nv.Names = v.Names
		m[v.ID] = nv
		if indirect != nil && len(callee.Ens) == 0 && (v.S == static.SInt || v.S == static.SBool) {
			fs.explain(nv, fmt.Sprintf("'%s' (called on line %d) is a function value of type %s, which promises nothing about its result; "+
				"give the type an 'ensures' (like 'fn(x: int) -> (r: int) ensures r >= x') to know more", e.Name, e.Pos.Line, tyString(indirectTy)))
		} else if len(callee.Ens) == 0 && len(callee.Dropped) > 0 && (v.S == static.SInt || v.S == static.SBool) {
			fs.explain(nv, fmt.Sprintf("the 'ensures' of '%s' (called on line %d) speak about array contents that are not tracked at this instance "+
				"(only int, bool, float and simple-enum arrays have contents), so they were dropped and the caller knows nothing of its result", callee.Decl.Name, e.Pos.Line))
		} else if len(callee.Ens) == 0 && (v.S == static.SInt || v.S == static.SBool) {
			// A caller sees only the contract: say so when a goal fails
			// on a result the callee promises nothing about.
			fs.explain(nv, fmt.Sprintf("'%s' (called on line %d) has no 'ensures' about its result, so the caller knows nothing of it; "+
				"add 'ensures' to '%s' (like '-> (r: int) ensures r == ...') or give the result an index ('-> int(x + 1)')",
				e.Name, e.Pos.Line, e.Name))
		}
	}
	// A borrowed array (or record) the callee may write holds new
	// contents; the records holding it must still satisfy their
	// invariants.
	reprove := fs.writtenArgs(e, callee, m)
	for _, en := range callee.Ens {
		fs.assume(static.Subst(en, m))
	}
	if callee.Partial != nil && callee.Partial.ens {
		for _, v := range fs.vars[mark:] {
			fs.markPoison(v)
		}
	}
	reprove()
	fs.hashFact(callee, m, substTy(callee.RetTy, m)) // hashspec.go
	for _, pl := range places {
		if pl.write {
			// Logged even when no contents are tracked (an array of a
			// linear enum may get new elements): a borrowed 'match' on one
			// of its elements must not see it written (matchElemWrites).
			fs.wrote = append(fs.wrote, pl.b)
		}
	}
	ret := substTy(callee.RetTy, m)
	if indirect != nil {
		// A function type's own 'ensures' may lack the invariants of
		// types elaborated after it; every value satisfies them anyway.
		for _, h := range fs.c.tyInvariants(ret) {
			fs.assume(h)
		}
	}
	fs.assumeLens(ret)
	return ret
}

// freeable tells whether free(x) releases a value of type t: one that
// owns nothing, or that goes with everything it holds. Files, channel
// endpoints and tasks end by calls of their own.
func (fs *fstate) freeable(t Ty) bool {
	if fs.c.archOf(t) != nil || !isLinear(t) {
		return true
	}
	switch t := t.(type) {
	case TyArr, TyRec, TyHandle, TyEnum, TyFn:
		return true
	case TyTup:
		for _, p := range t.Elems {
			if !fs.freeable(p) {
				return false
			}
		}
		return true
	}
	return false
}
