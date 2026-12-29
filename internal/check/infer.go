package check

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// infer checks e and returns its type. Owned arrays mentioned by name
// are moved (consumed).
func (fs *fstate) infer(e syntax.Expr) Ty { return fs.inferWant(e, "") }

// inferWant infers e where a value of the enum instance want is
// expected. Only result positions (blocks, branches, arms) pass it on.
func (fs *fstate) inferWant(e syntax.Expr, want string) Ty {
	return fs.inferExpect(e, expect{name: want})
}

// expect is what a result position expects: the enum instance (or
// function type key) and, when the context gives them, its indices
// (a result type, an annotation), so a constructor whose indices its
// fields do not fix can take them from there. For a tuple, parts are
// what its parts are expected to be. arg is the expected type as a type
// argument (index-free: int, a record, option[int], ...; nil when not
// known), from which a call of a generic whose result is a bare type
// parameter takes it: 'let z: int = default();' (widthsFromResult).
type expect struct {
	name  string
	idx   []static.Term
	parts []expect
	arg   syntax.TypeExpr
	// ty gives the whole type, when known, for an expression that has no
	// type of its own ('todo', stop.go). Its indices mean nothing.
	ty func() Ty
}

// expected is the current expectation, for passing on to sub-results.
func (fs *fstate) expected() expect {
	return expect{fs.want, fs.wantIdx, fs.wantParts, fs.wantArg, fs.wantTy}
}

// inferExpect infers e where x is expected.
func (fs *fstate) inferExpect(e syntax.Expr, x expect) Ty {
	if t, ok := fs.known[e]; ok {
		delete(fs.known, e)
		return t // an operand of a declared operator (operators.go)
	}
	saved := fs.expected()
	fs.want, fs.wantIdx, fs.wantParts, fs.wantArg, fs.wantTy = x.name, x.idx, x.parts, x.arg, x.ty
	defer func() {
		fs.want, fs.wantIdx, fs.wantParts, fs.wantArg, fs.wantTy = saved.name, saved.idx, saved.parts, saved.arg, saved.ty
	}()
	t := fs.infer0(e)
	if f, ok := t.(TyFn); ok && x.name != "" && x.name != f.key {
		if w, ok := fs.c.wantFn(x.name); ok && fnConverts(f, w) {
			e.Info().FnConv = w.kind() // closure.go
			return w
		}
	}
	return t
}

// expectTy expects a value of type t. Indices mentioning a var in skip
// (a result's existentials) are not passed on.
func expectTy(t Ty, skip []*static.Var) expect {
	x := wantVal(t)
	x.arg = argOf(t)
	if tup, ok := t.(TyTup); ok {
		for _, e := range tup.Elems {
			x.parts = append(x.parts, expectTy(e, skip))
		}
		return x
	}
	en, ok := t.(TyEnum)
	if !ok {
		return x
	}
	bad := map[string]bool{}
	for _, v := range skip {
		bad[v.ID] = true
	}
	x.idx = make([]static.Term, len(en.Idx))
	for i, t := range en.Idx {
		fv := map[string]*static.Var{}
		static.FreeVars(t, fv)
		for id := range fv {
			if bad[id] {
				t = nil
				break
			}
		}
		x.idx[i] = t
	}
	return x
}

// annotWant resolves an annotation in place and returns the enum
// instance it names, as a hint for the value.
func (fs *fstate) annotWant(t *syntax.TypeExpr) string {
	if *t == nil {
		return ""
	}
	*t = fs.c.resolveType(*t)
	if _, ok := (*t).(*syntax.TU64); ok {
		return "u64"
	}
	if _, ok := (*t).(*syntax.TI128); ok {
		return "i128"
	}
	if a, ok := (*t).(*syntax.TArr); ok {
		if n, ok := a.Elem.(*syntax.TNat); ok && n.Fixed != "" {
			return "arr(" + n.Fixed + ")" // for arr_new (fixed.go)
		}
		if _, ok := a.Elem.(*syntax.TU64); ok {
			return "arr(u64)"
		}
		if _, ok := a.Elem.(*syntax.TI128); ok {
			return "arr(i128)"
		}
	}
	if n, ok := (*t).(*syntax.TNamed); ok {
		if _, isEnum := fs.c.enums.get(n.Name); isEnum {
			return n.Name
		}
		if _, isRec := fs.c.recs.get(n.Name); isRec {
			return n.Name
		}
	}
	if f, ok := (*t).(*syntax.TFn); ok {
		return fs.c.fnType(f).key
	}
	return ""
}

// annotExpect is annotWant with the annotation's indices, when it
// writes them all as static expressions over names in scope.
func (fs *fstate) annotExpect(t *syntax.TypeExpr) (x expect) {
	x.name = fs.annotWant(t)
	if *t != nil {
		x.arg = fs.c.annotArg(*t)
		x.ty = func() Ty { return fs.annotTy(*t) } // stop.go
	}
	if x.name == "" {
		return x
	}
	n, ok := (*t).(*syntax.TNamed)
	def, isEnum := fs.c.enums.get(x.name)
	if !ok || !isEnum || def.Tagged || len(n.Args) == 0 || len(n.Args) != len(def.Params)-def.Extra {
		return x
	}
	defer func() {
		if r := recover(); r != nil {
			if _, isFail := r.(fail); !isFail {
				panic(r)
			}
			x.idx = nil // not a plain expression: the annotation check reports it
		}
	}()
	idx := make([]static.Term, len(def.Params))
	for i, a := range n.Args {
		idx[i] = convAt(a, fs.look, nil, def.Params[i].S)
	}
	x.idx = idx
	return x
}

func wantOf(t Ty) string {
	switch t := t.(type) {
	case TyEnum:
		return t.Name
	case TyRec:
		return t.Name // 'handle { .. }' is the instance expected (genericRecord)
	case TyFn:
		return t.key // a function used as a value gets this type (fnval.go)
	case TyArr:
		return arrWant(t.Elem) // arr_new of u8, i32, ... (fixed.go)
	case TyU64:
		return "u64" // a literal is a u64 there (u64.go)
	case TyI128:
		return "i128" // a literal is an i128 there (i128.go)
	}
	return ""
}

func (fs *fstate) infer0(e syntax.Expr) (ty Ty) {
	defer func() {
		if ty != nil {
			e.Info().RT = rtOf(ty)
		}
		if _, poisoned := ty.(TyErr); poisoned {
			fs.taint++ // what uses this value may fail because of it
		}
	}()
	switch e := e.(type) {
	case *syntax.IntE:
		if v := intLit(e); e.Type == "i128" || fs.want == "i128" && e.Type != "u64" {
			return TyI128{v} // i128.go
		} else if e.Wide { // 2^63 .. 2^64 - 1: only a u64 (u64.go)
			return TyU64{v}
		}
		if e.Type == "u64" || fs.want == "u64" && e.Val >= 0 {
			return TyU64{static.Int(e.Val)}
		}
		return TyInt{Idx: static.Int(e.Val), Fixed: e.Type}
	case *syntax.BoolE:
		return TyBool{static.Bool(e.Val)}
	case *syntax.StrE:
		return TyStr{}
	case *syntax.FloatE:
		if e.F32 {
			return TyFloat{static.F32(float32(e.Val), e.Text), true}
		}
		return TyFloat{Idx: static.Float(e.Val, e.Text)}
	case *syntax.UnitE:
		return TyUnit{}
	case *syntax.VarE:
		if fs.lookupBinding(e.Name) == nil {
			if v := fs.c.variants[e.Name]; v != nil {
				e.Ctor = ctorRef(v)
				return fs.construct(v, e.Pos, nil, nil)
			}
			if g := fs.c.genVariants[e.Name]; g != nil {
				t, v := fs.genericVariant(g, e.Name, e.Pos, nil, nil)
				e.Ctor = ctorRef(v)
				return t
			}
			if t := fs.recoverStatic(e); t != nil {
				return t
			}
			if _, isStatic := fs.sig.Names[e.Name]; !isStatic {
				if g, ok := fs.c.sig(e.Name); ok {
					t := fs.fnRef(e.Name, e.Pos, g) // a function as a value (fnval.go)
					e.Fn = e.Name
					return t
				}
				if g := fs.c.generics[e.Name]; g != nil {
					if g.decl.Kind != syntax.KFn {
						throw(lemmaAsValue(e.Pos, g.decl))
					}
					throw(diag.Errorf(e.Pos, "'%s' is generic: name the instance to use it as a value", e.Name).
						Note("give its type arguments, like %s[T = int]", e.Name))
				}
				return fs.unknownName(e.Pos, "variable", e.Name, &diag.Ask{Name: e.Name, Kind: "variable", Args: -1, Locals: fs.localNames()})
			}
		}
		b := fs.use(e)
		if b.ghost && !fs.ghost && fs.erased == 0 {
			throw(ghostAtRuntime(e.Pos, e.Name))
		}
		if b.linear() {
			fs.notBorrowed(b, e.Pos, "used up") // localborrow.go
			fs.consumed[b] = e.Pos
		} else if b.borrowed && isLinear(b.ty) { // an extern struct behind '&' is copied
			e := diag.Errorf(e.Pos, "cannot move borrowed %s '%s'", kindWord(b.ty), b.name)
			fs.borrowNote(e, b)
			throw(e)
		}
		if ti, ok := b.ty.(TyInt); ok && b.nat != nil && b.nat.Fixed != "" {
			ti.Fixed = b.nat.Fixed // a u8 'var' reads as a u8 whatever it was last set to
			return ti
		}
		return b.ty
	case *syntax.UnE:
		var t Ty
		if e.Op == "~" && fs.want == "u64" {
			t = fs.inferWant(e.X, "u64") // ~0 where a u64 is expected (u64.go)
		} else if e.Op == "-" && fs.want == "i128" && signedLiteral(e) {
			t = fs.inferWant(e.X, "i128")
		} else {
			t = fs.infer(e.X)
		}
		if fs.hasCStruct(t) {
			e.Call, t = fs.operator(e.Op, e.Pos, []syntax.Expr{e.X}, []Ty{t})
			return t
		}
		if f, ok := t.(TyFloat); ok && e.Op == "-" {
			return TyFloat{static.FCall("fneg", fs.fval(t, srcText(e.X))), f.W32}
		}
		if isReal(t) && e.Op == "-" {
			return TyData{Idx: static.Neg(t.(TyData).Idx)} // real.go
		}
		if u, ok := t.(TyU64); ok {
			switch {
			case e.Op == "~":
				return fs.u64Not(e, u) // u64.go
			case e.Op == "-" && (fs.ghost || fs.erased > 0):
				return TyInt{Idx: static.Neg(u.Idx)}
			case e.Op == "-":
				throw(diag.Errorf(e.Pos, "a u64 cannot be negated: it has no negative values").
					Note("for the two's complement write wrap_u64(0 - %s); for a signed result convert first with to_int(%s)", srcText(e.X), srcText(e.X)))
			}
		}
		if w, ok := t.(TyI128); ok && e.Op == "-" {
			if fs.ghost || fs.erased > 0 {
				return TyInt{Idx: static.Neg(w.Idx)}
			}
			return TyI128{fs.i128Result(e.Pos, "-", &e.RTOverflow, static.Neg(w.Idx), w.Idx)}
		}
		if e.Op == "-" {
			i := fs.wantInt(e.X, t)
			fs.noOverflow(e.Pos, "-", &e.RTOverflow, static.Neg(i), i)
			return TyInt{Idx: static.Neg(i)}
		}
		if e.Op == "~" {
			if isI128(t) && !fs.ghost && fs.erased == 0 {
				throw(diag.Errorf(e.Pos, "'~' does not take i128 values: an i128 has no bit operators").
					Note("-1 - x is the same number"))
			}
			return fs.bitNot(e, wideAsInt(t)) // bits.go
		}
		return TyBool{static.Not(fs.wantBool(e.X, t))}
	case *syntax.BinE:
		_, vl := fs.viewPlace(e.L) // 't[i..j] == u' of two texts compares them in place
		_, vr := fs.viewPlace(e.R)
		if !(vl || vr) && !e.Iff && (e.Op == "==" || e.Op == "!=") && (fs.contents(e.L, true) || fs.contents(e.R, true)) {
			return fs.staticOnly(e, "comparing array contents")
		}
		return fs.binary(e)
	case *syntax.UpdE:
		return fs.staticOnly(e, "an array update [i := v]")
	case *syntax.SliceE:
		if !fs.ghost && fs.erased == 0 && fs.ghostIn(e) == nil {
			throw(misplacedView(e)) // view.go
		}
		return fs.staticOnly(e, "a slice [i..j]")
	case *syntax.IndexE:
		t := fs.readPlace(e, func() Ty { return fs.index(e) })
		if isLinear(t) && fs.placeOK != syntax.Expr(e) {
			throw(fs.c.archElem(diag.Errorf(e.Pos, "cannot move an element out of the array '%s': reading '%s' only borrows it", describe(e.Arr), describe(e)).
				Note("use it in place: match on %s, test it with '%s == V' or pass it to a '&' parameter", describe(e), describe(e)).
				Note("to own it, swap it out: 'let x = replace(%s, i, v);' puts v in its place and gives you the old element", describe(e.Arr)), t))
		}
		return t
	case *syntax.IfE:
		return fs.ifExpr(e)
	case *syntax.QuantE:
		return fs.staticOnly(e, "a quantifier")
	case *syntax.MatchE:
		return fs.match(e)
	case *syntax.TryE:
		if e.Bad != nil {
			throw(e.Bad)
		}
		throw(misplacedTry(e.Pos)) // try.go
	case *syntax.SelectE:
		return fs.selectE(e)
	case *syntax.BlockE:
		return fs.block(e)
	case *syntax.CallE:
		if e.Spawn && fs.spawnCall != e {
			return fs.spawnExpr(e) // task.go
		}
		fs.held(e.Args...)
		return fs.call(e)
	case *syntax.TupleE:
		if fs.ghost {
			errf(e.Pos, "lemmas cannot build tuples")
		}
		parts := fs.wantParts
		if len(parts) != len(e.Elems) {
			parts = make([]expect, len(e.Elems))
		}
		var es []Ty
		for i, x := range e.Elems {
			es = append(es, fs.inferExpect(x, parts[i]))
		}
		return TyTup{es}
	case *syntax.FieldE:
		if t, ok := fs.tupleRead(e); ok {
			return t // t.0: a part of a tuple (tuples.go)
		}
		if fs.payloadPath(e) {
			if ie := elemRoot(e); ie != nil {
				fs.index(ie) // its bounds
			}
			return fs.staticOnly(e, "a payload array") // c.xs in an assert (slots.go)
		}
		if v, ok := e.X.(*syntax.VarE); ok {
			if b := fs.lookupBinding(v.Name); b != nil {
				if _, isEnum := b.ty.(TyEnum); isEnum {
					if s := fs.c.enumSym(b.ty.(TyEnum)); s.idx[e.Field] != nil {
						if fs.ghost || fs.erased > 0 {
							return fs.staticOnly(e, "an enum index")
						}
						throw(diag.Errorf(e.Pos, "'%s.%s' is an index of '%s': it exists only in proofs", v.Name, e.Field, v.Name).
							Note("use it in an invariant, 'decreases', 'assert' or lemma argument; at runtime, compute the value or 'match' on '%s'", v.Name))
					}
				}
				if r, isRec := b.ty.(TyRec); isRec && (fs.ghost || fs.erased > 0) {
					_, isField := fs.c.recs.at(r.Name).field(e.Field)
					if s := fs.c.recSym(r); !isField && s.idx[e.Field] != nil {
						return fs.staticOnly(e, "a record index")
					}
				}
			}
		}
		t := fs.readPlace(e, func() Ty { return fs.fieldPlace(e) })
		if isLinear(t) && fs.placeOK != syntax.Expr(e) {
			rec := e.X.Info().RT.Name
			throw(diag.Errorf(e.Pos, "cannot move the field '%s' out of '%s': reading a field only borrows it", describe(e), describe(e.X)).
				Note("use it in place: pass %s to a '&' parameter, index it or match on it", describe(e)).
				Note("to own the field, take the record apart inside 'impl %s': let %s { %s } = %s;", rec, rec, e.Field, describe(e.X)))
		}
		return t
	case *syntax.RecE:
		return fs.record(e)
	case *syntax.ClosureE:
		return fs.closure(e) // closure.go
	}
	errf(e.Info().Pos, "unsupported expression")
	return nil
}

// index checks a[i] and returns the element's type. An element of an
// array of a linear enum is a place: it is borrowed, never moved (infer
// rejects that), so callers that look into it in place ('match', '&'
// arguments, tag tests) use index directly (linarr.go).
func (fs *fstate) index(e *syntax.IndexE) Ty {
	if fs.contents(e.Arr, false) {
		return fs.staticOnly(e, "reading array contents")
	}
	fs.held(e.Arr, e.Idx)
	fs.heldElem(e.Arr, e.Idx)
	own := fs.parPlace(e.Arr) // parallel.go
	a := fs.borrow(e.Arr)
	i := fs.wantIndex(e.Idx, fs.infer(e.Idx))
	fs.boundsCheck(e.Idx.Info().Pos, e.Arr, i, a, &e.RTCheck, &e.RTProved)
	fs.inRegion(own, i, e.Idx.Info().Pos)
	var t Ty
	if a.Elem.Kind == syntax.RByte {
		t = fs.textByte(a, i) // text.go
	} else if isRow(a.Elem) {
		t = fs.readElem(a, i, describe(e)) // len(g[i]) in messages
	} else {
		t = fs.readElem(a, i, fmt.Sprintf("%s[...]", exprName(e.Arr)))
	}
	if a.Data != nil && writtenInside(a.Data.Sort()) {
		if fs.rowIdx == nil {
			fs.rowIdx = map[*syntax.IndexE]static.Term{}
		}
		fs.rowIdx[e] = i // a write into the element stores it back (rows.go)
		if r, ok := t.(TyRec); ok {
			fs.readAt(e, r)
		}
	}
	e.RT = rtOf(t)
	return t
}

// readElem is the value at index i of an array: from its contents when
// they are tracked (int, bool, float and simple-enum arrays; a fixed width or
// an enum's tag range is assumed), else a fresh value (elemValue).
func (fs *fstate) readElem(a TyArr, i static.Term, display string) Ty {
	if a.Data == nil {
		return fs.elemValue(a.Elem, display)
	}
	v := static.Select(a.Data, i)
	switch a.Elem.Kind {
	case syntax.RArr: // a row: its tracked length, and contents when tracked (rows.go)
		n := fs.fresh("len("+display+")", static.SInt) // named for messages
		if a.Data.Sort().Is2D() {
			fs.assume(static.Eq(n, static.RowLen(v)))
			fs.assume(static.Bin(">=", n, static.Int(0)))
			return TyArr{innerOf(a.Elem), n, static.RowCells(v)}
		}
		fs.assume(static.Eq(n, v))
		fs.assume(static.Bin(">=", n, static.Int(0)))
		return fs.rowValue(a.Elem, n, display)
	case syntax.RBool:
		return TyBool{v}
	case syntax.RFloat, syntax.RF32:
		return TyFloat{v, a.Elem.Kind == syntax.RF32}
	case syntax.RRec:
		return fs.structElem(v) // structarr.go
	case syntax.RTup:
		return fs.tupFromStruct(a.Elem, v) // tuparr.go
	case syntax.RU64:
		fs.assume(u64Range(v)) // stored as a uint64_t
		return TyU64{v}
	case syntax.RI128:
		fs.assume(i128Range(v))
		return TyI128{v}
	case syntax.REnum:
		t := TyEnum{a.Elem.Name, []static.Term{v}, false}
		for _, h := range fs.c.tyInvariants(t) {
			fs.assume(h) // the tag range
		}
		return t
	}
	if w := fixedElem(a.Elem); w != "" {
		fs.assume(fixedRange(w, v)) // stored in that width
	}
	return TyInt{Idx: v, Fixed: fixedElem(a.Elem)}
}

// tagsAsInts lets erased code compare a simple enum with an int: static
// contents (a ghost, old(a), a lemma's arr(Color), a spec fn) give
// their elements as ints, the tags, so 's[i] == Red' compares tags.
func (fs *fstate) tagsAsInts(lt, rt Ty) (Ty, Ty) {
	tag := func(t Ty) Ty {
		if e, ok := t.(TyEnum); ok && len(e.Idx) == 1 && fs.c.tagElem(e.Name) {
			return TyInt{Idx: e.Idx[0]}
		}
		return t
	}
	_, li := lt.(TyInt)
	_, ri := rt.(TyInt)
	switch {
	case li && !ri:
		rt = tag(rt)
	case ri && !li:
		lt = tag(lt)
	}
	return lt, rt
}

// elemIdx is the static value stored for v in tracked contents: an
// int's or bool's index, or a simple enum's tag (nil otherwise).
func elemIdx(v Ty) static.Term {
	switch v := v.(type) {
	case TyInt:
		return v.Idx
	case TyU64:
		return v.Idx
	case TyI128:
		return v.Idx
	case TyBool:
		return v.Idx
	case TyEnum:
		if len(v.Idx) == 1 && !v.Lin {
			return v.Idx[0]
		}
	case TyFloat:
		if v.Idx != nil {
			return v.Idx
		}
	case TyArr: // a row: its contents with its length, or its length (rows.go)
		return rowEntry(v)
	}
	return nil
}

// contents reports whether e denotes static array contents: a lemma's
// 'arr(int)' parameter, old(a), an update a[i := v] or a spec fn
// result. With runtime set, an int/bool array variable counts too, but
// only in erased code, where 'a' alone means its contents.
func (fs *fstate) contents(e syntax.Expr, runtime bool) bool {
	switch e := e.(type) {
	case *syntax.VarE:
		b := fs.lookupBinding(e.Name)
		if b == nil {
			return false
		}
		switch t := b.ty.(type) {
		case TyData:
			return true
		case TyArr:
			return runtime && t.Data != nil && (fs.ghost || fs.erased > 0)
		}
	case *syntax.FieldE:
		if fs.payloadPath(e) {
			if elemRoot(e) == nil {
				return true
			}
			// A number in an element ('a[i].st.code') is read as one, so that
			// i is proved in bounds.
			var t static.Term
			return fs.c.tryFail(func() { t = conv(e, fs.look, nil) }) != nil || !scalarSort(t.Sort())
		}
		return runtime && fs.fieldContents(e)
	case *syntax.UpdE, *syntax.SliceE:
		return true
	case *syntax.IndexE:
		// A row of the static contents of an array of rows (s[i] of a
		// ghost snapshot, old(g)[i]) is contents too (rows.go).
		if fs.contents(e.Arr, runtime) {
			var t static.Term
			if fs.c.tryFail(func() { t = conv(e.Arr, fs.look, nil) }) == nil {
				return t.Sort().Is2D()
			}
		}
	case *syntax.CallE:
		if e.Name == "old" {
			return true
		}
		if s := fs.c.specs[e.Name]; s != nil {
			return s.Ret.IsArray()
		}
	}
	return false
}

// elemValue is the type of a value read from an array: elements carry
// no indices, so each read gets fresh ones (and the enum's or record's
// invariant; a text gets a length >= 0).
func (fs *fstate) elemValue(el Elem, display string) Ty {
	switch el.Kind {
	case syntax.RBool:
		return TyBool{fs.fresh("", static.SBool)}
	case syntax.RStr:
		return TyStr{}
	case syntax.RFloat, syntax.RF32:
		return fs.someFloat(display, el.Kind == syntax.RF32)
	case syntax.RU64:
		v := fs.fresh(display, static.SInt)
		fs.assume(u64Range(v))
		return TyU64{v}
	case syntax.RI128:
		v := fs.fresh(display, static.SInt)
		fs.assume(i128Range(v))
		return TyI128{v}
	case syntax.RFn: // a function value carries no indices
		if f, ok := fs.c.fnWants.Load(el.Name); ok {
			return f.(TyFn)
		}
		panic("check: unknown function element type " + el.Name)
	case syntax.RTup: // fresh parts (tuparr.go)
		return fs.tupElemValue(el, display)
	case syntax.RRec: // fresh indices (slots too) and the invariant
		def := fs.c.recs.at(el.Name)
		idx := make([]static.Term, len(def.Params))
		for i, p := range def.Params {
			v := fs.fresh(subDisplay(display, p.Display), p.S)
			if def.ParamEnums[i] != nil {
				markTag(v, def.ParamEnums[i])
			} else {
				v.Names = p.Names
			}
			idx[i] = v
		}
		r := TyRec{el.Name, idx, def.Decl.CStruct}
		for _, h := range fs.c.tyInvariants(r) {
			fs.assume(h)
		}
		return r
	case syntax.RArr: // a text or an array: some length >= 0, unknown contents
		n := fs.fresh("len("+display+")", static.SInt)
		fs.assume(static.Bin(">=", n, static.Int(0)))
		return fs.rowValue(el, n, display)
	case syntax.REnum:
		def := fs.c.enums.at(el.Name)
		idx := make([]static.Term, len(def.Params))
		for i, p := range def.Params {
			v := fs.fresh(display, p.S)
			v.Names = p.Names
			idx[i] = v
		}
		t := TyEnum{el.Name, idx, def.Linear}
		fs.c.namePayloads(t, display, nil)
		for _, h := range fs.c.tyInvariants(t) {
			fs.assume(h)
		}
		return t
	}
	v := fs.fresh(display, static.SInt)
	if w := fixedElem(el); w != "" {
		fs.assume(fixedRange(w, v))
	}
	return TyInt{Idx: v, Fixed: fixedElem(el)}
}

// recoverStatic lets code use a static array length at runtime when
// some live array carries it: 'n' compiles to 'len(a)'.
func (fs *fstate) recoverStatic(e *syntax.VarE) Ty {
	v, ok := fs.sig.Names[e.Name]
	if !ok || fs.ghost {
		return nil
	}
	for s := fs.scope; s != nil; s = s.up {
		if fs.lookupBinding(s.name) != s.b {
			continue
		}
		if _, gone := fs.consumed[s.b]; gone {
			continue
		}
		if path := fs.c.lenPath(s.b.ty, v, 0); path != "" {
			fs.parCapture(s.b)
			e.LenRec = recName(s.b.ty)
			if strings.HasPrefix(path, "=") { // an int field or variable of index v: its value is v
				e.LenOf = "=" + s.name + strings.TrimSuffix(strings.TrimPrefix(path, "="), ".")
			} else {
				e.LenOf = s.name + strings.TrimSuffix(path, ".") // "a", or "p.items" for an array field
			}
			return TyInt{Idx: v}
		}
	}
	if fs.erased > 0 {
		// Erased code (an assert) never runs: a static index is fine there,
		// as in a closure's assert about the enclosing function's indices.
		switch v.S {
		case static.SInt:
			return TyInt{Idx: v}
		case static.SBool:
			return TyBool{v}
		}
	}
	return nil
}

// lenPath finds an array of length v in a value of type t, or an int
// whose index is v (the path starts with "="): "." for t
// itself, or ".f.g." for the field path to it ("" if there is none).
func (c *checker) lenPath(t Ty, v *static.Var, depth int) string {
	switch t := t.(type) {
	case TyInt:
		if iv, ok := t.Idx.(*static.Var); ok && iv.ID == v.ID && v.S == static.SInt {
			return "=."
		}
	case TyArr:
		if lv, ok := t.Len.(*static.Var); ok && lv.ID == v.ID {
			return "."
		}
	case TyRec:
		if depth > 4 {
			return ""
		}
		def := c.recs.at(t.Name)
		m := def.inst(t.Idx)
		for _, f := range def.Fields {
			if p := c.lenPath(substTy(f.Ty, m), v, depth+1); p != "" {
				if strings.HasPrefix(p, "=") {
					return "=." + f.Name + strings.TrimPrefix(p, "=")
				}
				return "." + f.Name + p
			}
		}
	}
	return ""
}

// record checks a constructor. Only the type's impl block may build
// values, and the type's invariant is proved for every value built.
func (fs *fstate) record(e *syntax.RecE) Ty {
	owner := e.Type
	var pre map[string]Ty
	if td := fs.c.genRecs[e.Type]; td != nil {
		pre = fs.genericRecord(td, e)
	}
	def, ok := fs.c.recs.get(e.Type)
	if !ok {
		if fs.c.enums.at(e.Type) != nil {
			errf(e.Pos, "'%s' is an enum; build it with one of its variants: %s", e.Type, strings.Join(fs.c.enums.at(e.Type).names(), ", "))
		}
		errf(e.Pos, "unknown type '%s'", e.Type)
	}
	if fs.ghost {
		errf(e.Pos, "lemmas cannot build records")
	}
	if fs.sig.Decl.Owner != owner && !def.Decl.CStruct {
		throw(diag.Errorf(e.Pos, "only functions inside 'impl %s' can create %s %s", owner, article(owner), owner).
			Note("this is what makes %s's index trustworthy: every %s is made by its own functions", owner, owner))
	}
	m := map[string]static.Term{}
	fs.staticArgs(e.Type, def.Params, e.StaticArgs, m)
	given := map[string]bool{}
	var vals []fieldVal
	for _, fi := range e.Fields {
		fd, ok := def.field(fi.Name)
		if !ok {
			throw(fs.c.noField(fi.Pos, e.Type, fi.Name, def, false))
		}
		if given[fi.Name] {
			errf(fi.Pos, "field '%s' is given twice", fi.Name)
		}
		given[fi.Name] = true
		vals = append(vals, fieldVal{fd: fd, val: fi.Val, pre: pre[fi.Name]})
	}
	for _, fd := range def.Fields {
		if !given[fd.Name] {
			errf(e.Pos, "missing field '%s' in %s", fd.Name, e.Type)
		}
	}
	eqs := fs.fillFields(e.Type, def.Params, m, vals)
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
			Note("no field given here fixes it, so give it explicitly, with its value for the '...': %s[%s] { ... }", e.Type, strings.Join(missing, ", ")).
			Note("or let a field carry it: with a field 'f: int(i)' in 'type %s', the value given for f is the index i", e.Type))
	}
	fs.proveFields(e.Type, m, vals, eqs)
	rt := TyRec{e.Type, idx, def.Decl.CStruct}
	for i, inv := range fs.c.tyInvariants(rt) {
		fs.prove(inv, e.Pos, fmt.Sprintf("this %s breaks the type's invariant", e.Type),
			fmt.Sprintf("'type %s' requires %s", e.Type, def.Inv[i]))
	}
	return rt
}

func exprName(e syntax.Expr) string {
	switch x := e.(type) {
	case *syntax.VarE:
		return x.Name
	case *syntax.IndexE: // a row of an array of arrays: g[i]
		return describe(x)
	case *syntax.StrE:
		return srcText(x)
	}
	if root, _ := fieldPath(e); root != nil {
		return describe(e) // b.items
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
	if at, gone := fs.consumed[b]; gone && !fs.lenient[b] {
		// Report it and go on as if the use were fine.
		err := usedUpErr(e.Pos, e.Name, at)
		if d := fs.deferring; d != nil {
			err = diag.Errorf(e.Pos, "'%s' was already used up at line %d:%d, before the '%s' on line %d runs", e.Name, at.Line, at.Col, d.Keyword(), d.Pos.Line).
				Note("a '%s' runs when its block is left, so '%s' must stay owned until then: borrow it ('&') or copy what you need, but do not use it up", d.Keyword(), e.Name)
		}
		if et, ok := b.ty.(TyEnum); ok && isArch(et.Name) {
			p := archDisplay(et.Name)
			err.Notes = []string{fmt.Sprintf("without a bound, '%s' may be linear, so a value is used once; to copy it, declare [%s: Copy]", p, p)}
		}
		fs.report(fs.c.archLinear(err, b.ty))
		fs.setLenient(b)
	}
	if fs.deferring != nil {
		if fs.deferUses == nil {
			fs.deferUses = map[diag.Pos]*syntax.DeferS{}
		}
		fs.deferUses[e.Pos] = fs.deferring
	}
	fs.recordUse(e, b)
	fs.parUse(e, b) // parallel.go
	return b
}

// borrow checks e is an array variable and returns its type without
// consuming it.
func (fs *fstate) borrow(e syntax.Expr) TyArr { return fs.borrowArr(e, 0) }

// borrowArr is borrow for an argument that may also be lent as how says.
func (fs *fstate) borrowArr(e syntax.Expr, how lending) TyArr {
	t := fs.borrowIn(e, how)
	a, ok := t.(TyArr)
	if !ok {
		errf(e.Info().Pos, "expected an array, found %s", shape(t))
	}
	return a
}

// fieldPlace checks a field read x.f, where x is a variable or another
// field read, and returns the field's type. Nothing is moved: a linear
// field is borrowed, like the record that holds it.
func (fs *fstate) fieldPlace(e *syntax.FieldE) Ty {
	fs.parField(e) // parallel.go
	var t Ty
	if inner, ok := e.X.(*syntax.FieldE); ok {
		t = fs.fieldPlace(inner)
	} else {
		tupVar := false
		if v, ok := e.X.(*syntax.VarE); ok {
			if b := fs.lookupBinding(v.Name); b != nil {
				if et, isEnum := b.ty.(TyEnum); isEnum && !isLinear(et) {
					fs.payloadRead(e, et) // before the borrow: it is a copyable value
				}
				if _, isTup := b.ty.(TyTup); isTup {
					t, tupVar = fs.tupleVar(v), true // tuples.go
				}
			}
		}
		if !tupVar {
			t = fs.borrowAny(e.X)
		}
	}
	if tt, ok := t.(TyTup); ok {
		return fs.tuplePartOf(e, tt) // tuples.go
	}
	r, ok := t.(TyRec)
	if !ok {
		if et, isEnum := t.(TyEnum); isEnum {
			fs.payloadRead(e, et)
		}
		err := diag.Errorf(e.Pos, "%s has no fields", shape(t))
		err.Ask = askField(e.Field, shape(t))
		throw(err)
	}
	def := fs.c.recs.at(r.Name)
	fd, ok := def.field(e.Field)
	if !ok {
		if v, isVar := e.X.(*syntax.VarE); isVar && fs.c.recSym(r).idx[e.Field] != nil {
			err := diag.Errorf(e.Pos, "'%s.%s' is an index of '%s': it exists only in proofs", v.Name, e.Field, v.Name)
			if code := fs.recIndexAtRun(v.Name, def, e.Field, e.Pos); code != "" {
				throw(err.Note("at run time write %s, which equals %s.%s; the index itself is for invariants, 'decreases', 'assert' and lemma arguments", code, v.Name, e.Field))
			}
			throw(err.Note("use it in an invariant, 'decreases', 'assert' or lemma argument; at runtime, read a field or call a function that gives it").
				Note("to read it at run time, store it: give '%s' a field '%s: int(%s)'", r.Name, e.Field, e.Field))
		}
		throw(fs.c.noField(e.Pos, r.Name, e.Field, def, true))
	}
	fs.fieldVisible(r.Name, e.Field, e.Pos) // fieldvis.go
	if ie, ok := e.X.(*syntax.IndexE); ok {
		fs.readAt(ie, r)
	}
	ft := fs.fieldTy(def.Params, r.Idx, fd, describe(e))
	e.RT = rtOf(ft)
	return ft
}

// readAt keeps what the element ie was when it was last read.
func (fs *fstate) readAt(ie *syntax.IndexE, r TyRec) {
	if fs.elemReads == nil {
		fs.elemReads = map[*syntax.IndexE]TyRec{}
	}
	fs.elemReads[ie] = r
}

// payloadRead rejects the run-time read e of a payload of an enum value
// of type et by its path, which exists only in proofs.
func (fs *fstate) payloadRead(e *syntax.FieldE, et TyEnum) {
	f, found := fs.c.enumSym(et).fields[e.Field]
	if !found {
		return
	}
	root, _ := fieldPath(e)
	name := describe(e.X)
	if root != nil {
		name = root.Name
	}
	what, reach := "an array in a payload", "the array"
	if f.arrData == nil && f.arrLen == nil {
		what, reach = "a payload", "it"
	}
	throw(diag.Errorf(e.Pos, "'%s' names %s of '%s': it exists only in proofs", describe(e), what, name).
		Note("use it in requires, ensures, assert or an invariant; at run time, 'match' on '%s' to reach %s", name, reach))
}

// rootVar is the variable a place x.f.g (or a[i], r.f[i]) starts from,
// if any.
func rootVar(e syntax.Expr) *syntax.VarE {
	for {
		switch x := e.(type) {
		case *syntax.VarE:
			return x
		case *syntax.FieldE:
			e = x.X
		case *syntax.IndexE:
			e = x.Arr
		case *syntax.SliceE: // a view
			e = x.Arr
		default:
			return nil
		}
	}
}

// readOnly reports whether the variable e may be read but not
// written: a payload bound by a borrowed 'match' (another borrow may
// see the same value). Fields are checked by fieldTarget.
func (fs *fstate) readOnly(e *syntax.VarE) bool {
	b := fs.lookupBinding(e.Name)
	return b != nil && b.view
}

// readOnlyErr explains why the array e cannot be written.
func (fs *fstate) readOnlyErr(e syntax.Expr, pos diag.Pos, what string) *diag.Error {
	if fe, ok := e.(*syntax.FieldE); ok {
		rec := fe.X.Info().RT.Name
		return diag.Errorf(pos, "%s: '%s' is a field, which is read-only", what, describe(e)).
			Note("to change it, take the record apart inside 'impl %s' (let %s { %s } = %s;), change the array and build a new %s",
				rec, rec, fe.Field, describe(fe.X), rec)
	}
	if v := rootVar(e); v != nil {
		if b := fs.lookupBinding(v.Name); b != nil && b.of != nil {
			return diag.Errorf(pos, "%s: '%s' is a borrowed local, which only reads '%s'", what, b.name, b.ofText).
				Note("write through '%s' itself, after the block of '%s' or in place of it", b.ofText, b.name)
		}
		if b := fs.lookupBinding(v.Name); b != nil && b.captured && b.view {
			return diag.Errorf(pos, "%s: '%s' is captured by an 'own fn' closure, which only reads it", what, describe(e)).
				Note("the closure keeps '%s' for every call; a closure that writes '%s' itself (or replaces it) keeps it as its state, and a 'once fn' owns what it captures", v.Name, v.Name)
		}
	}
	return diag.Errorf(pos, "%s: '%s' is part of a borrowed value, which is read-only", what, describe(e)).
		Note("match on an owned value to get an array you can change")
}

// borrowAny checks e names a live array or record without consuming it.
func (fs *fstate) borrowAny(e syntax.Expr) Ty { return fs.borrowIn(e, 0) }

// borrowIn is borrowAny for an argument that may also be lent as how
// says (lend.go).
func (fs *fstate) borrowIn(e syntax.Expr, how lending) Ty {
	copyOK := how&lendCopy != 0
	if how&lendTemp != 0 {
		defer fs.allowTemp(e)()
	}
	if how&lendView != 0 {
		if se, ok := fs.viewPlace(e); ok {
			return fs.view(se)
		}
	}
	if fe, ok := e.(*syntax.FieldE); ok {
		t := fs.fieldPlace(fe)
		if copyOK && !isLinear(t) {
			return t
		}
		if _, isStr := t.(TyStr); isStr && how&lendStr != 0 {
			return fs.strAsText(e)
		}
		switch t := t.(type) {
		case TyArr, TyRec, TyFile, TyHandle, TyTup:
		case TyEnum:
			if !t.Lin {
				errf(fe.Pos, "'%s' is %s, which is copied rather than borrowed", describe(fe), shape(t))
			}
		case TyFn:
			if !t.lin() {
				errf(fe.Pos, "'%s' is %s, which is copied rather than borrowed", describe(fe), shape(t))
			}
		default:
			errf(fe.Pos, "'%s' is %s, which cannot be borrowed", describe(fe), shape(t))
		}
		return t
	}
	if ie, ok := e.(*syntax.IndexE); ok {
		// An element of an array of a linear enum, borrowed in place.
		t := fs.index(ie)
		if !isLinear(t) {
			if _, isStr := t.(TyStr); isStr && how&lendStr != 0 {
				return fs.strAsText(e)
			}
			if r, isRec := t.(TyRec); copyOK || isRec && r.Copy { // an extern struct: a copy to read
				return t
			}
			if _, isTup := t.(TyTup); isTup { // a copyable tuple: its parts are read (tuparr.go)
				return t
			}
			errf(ie.Pos, "'%s' is %s, which is copied rather than borrowed", describe(ie), shape(t))
		}
		return t
	}
	v, ok := e.(*syntax.VarE)
	if ok && fs.lookupBinding(v.Name) == nil {
		if copyOK { // a variant, a static or a function: copied
			if t := fs.infer(e); !isLinear(t) {
				return t
			}
		}
		if _, isFn := fs.c.sig(v.Name); isFn {
			throw(diag.Errorf(v.Pos, "'%s' is a function, but a '&' parameter borrows a value held in a variable", v.Name).
				Note("take the function value without '&' (an 'own fn' or 'fn' parameter), or bind it first: let f: <type> = %s;", v.Name))
		}
		if _, isStatic := fs.sig.Names[v.Name]; !isStatic {
			return fs.unknownName(v.Pos, "variable", v.Name, &diag.Ask{Name: v.Name, Kind: "variable", Args: -1, Locals: fs.localNames()})
		}
	}
	if !ok {
		t := fs.infer(e)
		_, isTup := t.(TyTup)
		if r, isRec := t.(TyRec); copyOK && !isLinear(t) && !isTup || isRec && r.Copy {
			return t
		}
		if isLinear(t) {
			if !fs.isTemp(e, t) {
				throw(fs.tempLeak(e, t)) // temp.go
			}
			return t
		}
		if isTup { // a tuple is passed by address, also as a copied T
			throw(diag.Errorf(e.Info().Pos, "a '&' parameter borrows a tuple held in a variable, and this one is built on the spot").
				Note("bind it first: let t = %s;", srcText(e)))
		}
		if _, isStr := t.(TyStr); isStr {
			if how&lendStr != 0 {
				return fs.strAsText(e)
			}
			throw(strNotLent(e))
		}
		errf(e.Info().Pos, "expected an array or record, found %s", shape(t))
	}
	b := fs.use(v)
	if fs.tempVar(v, b) { // the value of a '?' (temp.go)
		return b.ty
	}
	if _, poison := b.ty.(TyErr); !poison && copyOK && !isLinear(b.ty) {
		v.RT = rtOf(b.ty)
		return b.ty
	}
	switch t := b.ty.(type) {
	case TyErr:
		fs.taint++
		return t
	case TyArr, TyRec, TyChan, TyFile, TyHandle, TyTup:
	case TyEnum:
		if !t.Lin {
			errf(v.Pos, "'%s' is %s, which is copied rather than borrowed", v.Name, shape(b.ty))
		}
	case TyFn:
		if !t.lin() {
			errf(v.Pos, "'%s' is %s, which is copied rather than borrowed", v.Name, shape(b.ty))
		}
	case TyStr:
		if how&lendStr != 0 {
			v.RT = rtOf(t)
			return fs.strAsText(e)
		}
		throw(strNotLent(e))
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
	switch t := t.(type) {
	case TyRec:
		return t.Name
	case TyEnum:
		return t.Name
	case TyFile:
		return t.Name()
	case TyHandle:
		return t.Name
	case TyChan:
		if t.Task {
			return "task"
		}
		return "channel endpoint"
	case TyFn:
		return "function value"
	case TyTup:
		return "tuple"
	case TyArr:
		if t.Elem.Kind == syntax.RByte {
			return "text"
		}
	}
	return "array"
}

// boundsCheck proves 0 <= i < len; in a checked or trusted fn a failed
// proof sets *rt instead, for a runtime test, and --hardened sets *proved
// for one (gradual.go).
func (fs *fstate) boundsCheck(pos diag.Pos, arr syntax.Expr, i static.Term, a TyArr, rt, proved *bool) {
	goal := static.And(static.Bin("<=", static.Int(0), i), static.Bin("<", i, a.Len))
	fs.proveGuard(goal, pos, "array index may be out of bounds", rt, proved,
		fmt.Sprintf("'%s' has length %s", exprName(arr), fs.shownIn(goal, a.Len)))
}

func (fs *fstate) wantInt(e syntax.Expr, t Ty) static.Term {
	if _, poisoned := t.(TyErr); poisoned {
		return fs.poisonVar(static.SInt)
	}
	if _, never := t.(TyNever); never {
		setStopRT(e, rtOf(TyInt{}))
		return fs.fresh("", static.SInt)
	}
	i, ok := t.(TyInt)
	if !ok {
		if isU64(t) {
			throw(intOfU64(e)) // u64.go
		}
		if isI128(t) {
			throw(intOfI128(e)) // i128.go
		}
		if f, isFloat := t.(TyFloat); isFloat {
			throw(diag.Errorf(e.Info().Pos, "expected int, found %s", floatName(f.W32)).
				Note("floats are never indices, lengths or counts; convert with to_int(%s) (truncates toward zero)", srcText(e)))
		}
		if a := fs.c.archOf(t); a != nil {
			throw(diag.Errorf(e.Info().Pos, "expected int, found %s", shape(t)).
				Note("'%s' is a type parameter: it may stand for any type with its bounds (==, <, print, copying), so it has no arithmetic and no static value", a.param))
		}
		errf(e.Info().Pos, "expected int, found %s", shape(t))
	}
	return i.Idx
}

func (fs *fstate) wantBool(e syntax.Expr, t Ty) static.Term {
	if _, poisoned := t.(TyErr); poisoned {
		return fs.poisonVar(static.SBool)
	}
	if _, never := t.(TyNever); never {
		setStopRT(e, rtOf(TyBool{}))
		return fs.fresh("", static.SBool)
	}
	b, ok := t.(TyBool)
	if !ok {
		errf(e.Info().Pos, "expected bool, found %s", shape(t))
	}
	return b.Idx
}

// tagTest checks 'x == V' or 'x != V', where x is a variable holding an
// enum with payloads or indices (a list, say) and V the name of one of
// its variants, whatever that one's fields hold. It looks at x's tag
// without moving it, which is what a loop over a list needs: 'while cur !=
// Nil { ... }'. It returns nil for comparisons it does not handle.
func (fs *fstate) tagTest(e *syntax.BinE) Ty {
	defer fs.allowTemp(e.L)()
	if ie, ok := e.L.(*syntax.IndexE); ok {
		return fs.elemTagTest(e, ie) // linarr.go
	}
	x, okx := e.L.(*syntax.VarE)
	c, okc := e.R.(*syntax.VarE)
	if !okx || !okc {
		return nil
	}
	if fs.lookupBinding(c.Name) != nil || fs.lookupBinding(x.Name) == nil {
		return nil
	}
	b := fs.lookupBinding(x.Name)
	et, ok := b.ty.(TyEnum)
	if !ok || fs.c.enums.at(et.Name).Simple {
		return nil // an ordinary comparison
	}
	return fs.tagTestOf(e, x.Name, et, func() {
		fs.use(x) // read, not moved: only the tag is looked at
		x.RT = rtOf(b.ty)
		fs.tempVar(x, b) // temp.go
	})
}

// tagTestOf is tagTest once the left side is known to be a value of
// type et, named name in messages; look borrows it.
func (fs *fstate) tagTestOf(e *syntax.BinE, name string, et TyEnum, look func()) Ty {
	c := e.R.(*syntax.VarE)
	def := fs.c.enums.at(et.Name)
	v := def.variant(c.Name)
	if v == nil {
		if fs.c.variants[c.Name] == nil && fs.c.genVariants[c.Name] == nil {
			return nil
		}
		throw(noVariant(c.Pos, c.Name, def))
	}
	look()
	c.Ctor = ctorRef(v)
	c.RT = rtOf(et)
	var is static.Term
	if def.Tagged {
		is = static.Eq(et.Idx[0], v.tagConst())
	} else {
		// The variant is not part of the type. 'is' says it is v: then
		// v's 'where' holds, and otherwise some other variant's does, each
		// with fresh names for that variant's own indices.
		iv := fs.fresh(name+" == "+v.Name, static.SBool)
		is = iv
		facts := func(w *VariantDef) static.Term {
			m := def.inst(et.Idx)
			for _, l := range w.Locals {
				m[l.ID] = fs.localVar(w, l, name, fmt.Sprintf("'%s' tested on line %d", name, e.L.Info().Pos.Line))
			}
			return fs.variantFacts(w, m)
		}
		fs.assume(static.Implies(iv, facts(v)))
		var others []static.Term
		for _, w := range def.Variants {
			if w == v {
				continue
			}
			others = append(others, facts(w))
		}
		if len(others) > 0 {
			or := others[0]
			for _, o := range others[1:] {
				or = static.Bin("or", or, o)
			}
			fs.assume(static.Implies(static.Not(iv), or))
		}
	}
	if e.Op == "!=" {
		is = static.Not(is)
	}
	return TyBool{is}
}

// variantName reports whether e names a variant, other than one of an enum
// like 'enum Color { Red, Green }', whose variants are ordinary values.
func (fs *fstate) variantName(e syntax.Expr) bool {
	c, ok := e.(*syntax.VarE)
	if !ok || fs.lookupBinding(c.Name) != nil {
		return false
	}
	if v := fs.c.variants[c.Name]; v != nil {
		return !v.Enum.Simple
	}
	return fs.c.genVariants[c.Name] != nil
}

// variantFacts is what holds of a value of variant v, under m (the
// enum's indices and v's own): its 'where' and the invariants of its
// payload types, such as 'm >= 0' for a 'tail: list(m)'.
func (fs *fstate) variantFacts(v *VariantDef, m map[string]static.Term) static.Term {
	mark := len(fs.hyps)
	for _, f := range v.Fields {
		fs.fieldTyIn(m, f, f.Name)
	}
	facts := append([]static.Term{static.Subst(v.Where, m)}, fs.hyps[mark:]...)
	fs.hyps = fs.hyps[:mark]
	return static.And(facts...)
}

// bareVariant reports whether e is a variant of a generic enum without
// a payload (None), whose type only the context gives.
func (fs *fstate) bareVariant(e syntax.Expr) bool {
	v, ok := e.(*syntax.VarE)
	return ok && fs.c.genVariants[v.Name] != nil && fs.lookupBinding(v.Name) == nil
}

// noCond is the error for x, a side of '<==>' that is no bool.
func noCond(x syntax.Expr, what string) *diag.Error {
	return diag.Errorf(x.Info().Pos, "'<==>' stands between two conditions, and %s", what).
		Note("compare values with '=='; 'x == V' tests which variant of its enum x is")
}

func (fs *fstate) binary(e *syntax.BinE) Ty {
	if e.Op == "&&" || e.Op == "||" || e.Op == "==>" {
		l := fs.wantBool(e.L, fs.infer(e.L))
		mark := len(fs.hyps)
		before := len(fs.consumed)
		assigns := fs.assigns
		muts := fs.mutables()
		start := make([]Ty, len(muts))
		for k, m := range muts {
			start[k] = m.ty
		}
		cond := l
		if e.Op == "||" {
			cond = static.Not(l)
		}
		fs.assume(cond)
		inner := len(fs.hyps)
		dead := fs.dead
		r := fs.wantBool(e.R, fs.infer(e.R))
		fs.dead = dead // an abort on the right may not run
		learned := static.And(fs.hyps[inner:]...)
		fs.hyps = fs.hyps[:mark]
		fs.assume(static.Implies(cond, learned))
		if len(fs.consumed) != before {
			errf(e.R.Info().Pos, "the right side of '%s' may not run, so it cannot consume an array", e.Op)
		}
		if fs.assigns != assigns {
			errf(e.R.Info().Pos, "the right side of '%s' may not run, so it cannot assign to a 'var'", e.Op)
		}
		// What a call on the right side writes is written only where the
		// right side runs; elsewhere the values are the ones from before.
		for k, m := range muts {
			m.ty = fs.named(m.name, joinTy(cond, m.ty, start[k]), len(fs.vars))
		}
		switch e.Op {
		case "&&":
			return TyBool{static.And(l, r)}
		case "==>":
			return TyBool{static.Implies(l, r)}
		}
		return TyBool{static.Bin("or", l, r)}
	}
	if e.Iff {
		side := func(x syntax.Expr) static.Term {
			t := fs.placeArg(x)
			switch t.(type) {
			case TyBool, TyErr, TyNever:
			default:
				throw(noCond(x, "this is "+shape(t)))
			}
			return fs.wantBool(x, t)
		}
		l := side(e.L)
		return TyBool{static.Eq(l, side(e.R))}
	}
	if e.Op == "==" || e.Op == "!=" {
		if fs.variantName(e.L) && !fs.variantName(e.R) {
			e.L, e.R = e.R, e.L // Ok == r: a name has no effects to order
		}
		if t := fs.tagTest(e); t != nil {
			return t
		}
		if fs.variantName(e.R) && !fs.variantName(e.L) {
			// a field, an element or a call that gives a copied value
			lt := fs.placeArg(e.L)
			if hasErr(lt) {
				return TyBool{fs.fresh("", static.SBool)}
			}
			et, ok := lt.(TyEnum)
			if !ok || fs.c.archOf(et) != nil {
				throw(diag.Errorf(e.R.Info().Pos, "'%s' is a variant, but '%s' is %s", e.R.(*syntax.VarE).Name, srcText(e.L), shape(lt)).
					Note("'x == V' tests which variant of its enum x is"))
			}
			return fs.tagTestOf(e, describe(e.L), et, func() {})
		}
	}
	var lt, rt Ty
	if lit := signedLiteral(e.L) || fs.bareVariant(e.L); lit && !signedLiteral(e.R) && !fs.bareVariant(e.R) {
		// A literal takes its type from the other side: 1 + x is a u64
		// sum when x is (u64.go), and so is 0xcbf2.. ^ x; the None of
		// None == f(x) its option's.
		rt = fs.placeArg(e.R)
		lt = fs.placeWant(e.L, wantOf(rt))
	} else {
		lt = fs.placeArg(e.L)
		rec, isRec := lt.(TyRec)
		rc, isCall := e.R.(*syntax.CallE)
		built := isCall && fs.c.genVariants[rc.Name] != nil // f(x) == Ok(3)
		if signedLiteral(e.R) || fs.bareVariant(e.R) || built || isRec && fs.c.isCStruct(rec.Name) && fs.c.recs.at(rec.Name).Generic != "" && (e.Op == "==" || e.Op == "!=") {
			rt = fs.placeWant(e.R, wantOf(lt)) // also 'h == slotmap_none()'
		} else {
			rt = fs.placeArg(e.R)
		}
	}
	fs.heldLeft(e, lt) // held.go
	if fs.hasCStruct(lt, rt) && (syntax.Operators[e.Op] || static.BitOps[e.Op]) {
		var t Ty
		e.Call, t = fs.operator(e.Op, e.Pos, []syntax.Expr{e.L, e.R}, []Ty{lt, rt})
		return t
	}
	if isReal(lt) || isReal(rt) {
		return fs.realBinary(e, lt, rt) // real.go
	}
	_, lf := lt.(TyFloat)
	_, rf := rt.(TyFloat)
	if lf || rf {
		return fs.floatBinary(e, lt, rt) // float.go
	}
	if fs.ghost || fs.erased > 0 {
		lt, rt = wideAsInt(lt), wideAsInt(rt) // math in specifications
	}
	if isI128(lt) || isI128(rt) {
		return fs.i128Binary(e, lt, rt) // i128.go
	}
	if isU64(lt) || isU64(rt) {
		if e.Op == "<<" || e.Op == ">>" || e.Op == ">>>" {
			if isU64(lt) || u64Literal(e.L) {
				return fs.u64Binary(e, lt, rt) // u64.go
			}
		} else {
			return fs.u64Binary(e, lt, rt) // u64.go
		}
	}
	if fs.ghost || fs.erased > 0 {
		lt, rt = fs.tagsAsInts(lt, rt)
	}
	switch e.Op {
	case "==", "!=":
		var l, r static.Term
		switch lt.(type) {
		case TyInt:
			l, r = fs.wantInt(e.L, lt), fs.wantInt(e.R, rt)
		case TyBool:
			l, r = fs.wantBool(e.L, lt), fs.wantBool(e.R, rt)
		case TyEnum:
			a := lt.(TyEnum)
			b, ok := rt.(TyEnum)
			if !ok || b.Name != a.Name {
				errf(e.R.Info().Pos, "cannot compare %s with %s", shape(lt), shape(rt))
			}
			if arch := fs.c.archOf(a); arch != nil {
				fs.needCap(arch, "Eq", e.Pos, "'"+e.Op+"'")
				return TyBool{fs.fresh("("+srcText(e)+")", static.SBool)}
			}
			if !fs.c.enums.at(a.Name).Simple {
				return fs.structEq(e, lt, rt) // structural.go
			}
			l, r = a.Idx[0], b.Idx[0]
		case TyRec, TyTup:
			return fs.structEq(e, lt, rt)
		default:
			if isText(lt) {
				return fs.textCompare(e, lt, rt) // structural.go
			}
			err := diag.Errorf(e.Pos, "'%s' compares ints, bools, enums, texts or records, not %s", e.Op, shape(lt))
			if _, ok := lt.(TyStr); ok {
				err = err.Note("compare their bytes as texts: %s", strEq(e))
			}
			throw(err)
		}
		if e.Op == "==" {
			return TyBool{static.Eq(l, r)}
		}
		return TyBool{static.Bin("distinct", l, r)}
	}
	switch e.Op {
	case "<", "<=", ">", ">=":
		if a, ok := lt.(TyEnum); ok {
			return fs.enumOrder(e, a, rt)
		}
		if isText(lt) {
			return fs.textCompare(e, lt, rt) // structural.go
		}
		switch lt.(type) {
		case TyRec, TyTup:
			return fs.structOrder(e, lt, rt) // structural.go
		}
	}
	if static.BitOps[e.Op] {
		bitBoolNote(e, lt, rt) // bits.go
	}
	l, r := fs.wantInt(e.L, lt), fs.wantInt(e.R, rt)
	switch e.Op {
	case "+", "-", "*":
		t := static.Bin(e.Op, l, r)
		fs.noOverflow(e.Pos, e.Op, &e.RTOverflow, t, l, r)
		return TyInt{Idx: t}
	case "/", "%":
		fs.proveGuard(static.Bin("distinct", r, static.Int(0)), e.R.Info().Pos, "possible division by zero", &e.RTCheck, &e.RTProved)
		t := TruncMod(l, r)
		if e.Op == "/" {
			t = TruncDiv(l, r)
		}
		fs.divNoOverflow(e.Pos, e.Op, &e.RTOverflow, l, r)
		return TyInt{Idx: t}
	case "<", "<=", ">", ">=":
		return TyBool{static.Bin(e.Op, l, r)}
	case "&", "|", "^", "<<", ">>", ">>>":
		return fs.bitBinary(e, l, r) // bits.go
	}
	errf(e.Pos, "unknown operator %s", e.Op)
	return nil
}

func (fs *fstate) ifExpr(e *syntax.IfE) Ty {
	want := fs.expected()
	if e.Else == nil {
		want = wantVal(TyUnit{})
	}
	c := fs.wantBool(e.Cond, fs.infer(e.Cond))
	src := srcText(e.Cond)
	then, els, note := "the 'then' branch", "the 'else' branch", "both branches must use up the same linear values (use it in the other branch too)"
	if e.Op != "" { // an '&&' or '||' with a '?' on its right side (try.go)
		then, els = fmt.Sprintf("the right side of '%s'", e.Op), "the case where that does not run"
		if e.Op == "||" {
			then, els = els, then
		}
		note = fmt.Sprintf("the right side of '%s' may not run, so it cannot use up a linear value made before it", e.Op)
	}
	conds := []static.Term{c, static.Not(c)}
	tys, dead := fs.branches([]branch{
		{cond: c, label: then, path: fmt.Sprintf("where %s (line %d)", src, e.Cond.Info().Pos.Line),
			body: e.Then, run: func(want expect) Ty { return fs.inferExpect(e.Then, want) }},
		{cond: conds[1], label: els, path: fmt.Sprintf("where not %s (line %d)", src, e.Cond.Info().Pos.Line), body: e.Else, run: func(want expect) Ty {
			if e.Else == nil {
				return TyUnit{}
			}
			return fs.inferExpect(e.Else, want)
		}},
	}, want, note)
	pos := e.Pos
	if e.Else == nil {
		if tt := tys[0]; tt != (TyUnit{}) {
			throw(diag.Errorf(pos, "'if' without 'else' must produce unit, but this branch produces %s", shape(tt)).
				Note("add an 'else' branch"))
		}
		return TyUnit{}
	}
	t, _ := joinArms(conds, tys, dead, []syntax.Expr{e.Then, e.Else})
	if t != nil {
		return t
	}
	tt, et := tys[0], tys[1]
	_, f1 := tt.(TyFn)
	_, f2 := et.(TyFn)
	if f1 && f2 {
		throw(diag.Errorf(pos, "'if' branches have different function types: %s and %s", tyString(tt), tyString(et)).
			Note("annotate the value with one function type that both functions fit, 'let f: <type> = if ...'; each is then checked against it"))
	}
	errf(pos, "'if' branches have different types: %s and %s", shape(tt), shape(et))
	return nil
}

// joinTy merges branch types, turning differing indices into ite terms.
func joinTy(c static.Term, x, y Ty) Ty {
	if hasErr(x) || hasErr(y) {
		return TyErr{}
	}
	switch a := x.(type) {
	case TyChan:
		if b, ok := y.(TyChan); ok && sameChan(a, b) {
			if a.Count != nil {
				a.Count = static.Ite(c, a.Count, b.Count)
			}
			if a.Res != b.Res {
				a.Res = nil // two spawns: join knows only the result type
			}
			return a
		}
	case TyFile:
		if sameHandle(a, y) {
			return a
		}
	case TyHandle:
		if b, ok := y.(TyHandle); ok && b.Name == a.Name {
			return a
		}
	case TyInt:
		if b, ok := y.(TyInt); ok {
			w := ""
			if a.Fixed == b.Fixed {
				w = a.Fixed // both branches give a u8: so does the 'if'
			}
			return TyInt{Idx: static.Ite(c, a.Idx, b.Idx), Fixed: w}
		}
		if b, ok := y.(TyU64); ok {
			if ai, ok := asU64(a); ok { // a constant: if c { 0 } else { x }
				return TyU64{static.Ite(c, ai, b.Idx)}
			}
		}
		if b, ok := y.(TyI128); ok {
			if ai, ok := asI128(a); ok {
				return TyI128{static.Ite(c, ai, b.Idx)}
			}
		}
	case TyU64:
		if bi, ok := asU64(y); ok {
			return TyU64{static.Ite(c, a.Idx, bi)}
		}
	case TyI128:
		if bi, ok := asI128(y); ok {
			return TyI128{static.Ite(c, a.Idx, bi)}
		}
	case TyBool:
		if b, ok := y.(TyBool); ok {
			return TyBool{static.Ite(c, a.Idx, b.Idx)}
		}
	case TyData:
		if b, ok := y.(TyData); ok && a.Idx.Sort() == b.Idx.Sort() {
			var n static.Term
			if a.Len != nil && b.Len != nil {
				n = static.Ite(c, a.Len, b.Len)
			}
			return TyData{Idx: static.Ite(c, a.Idx, b.Idx), Len: n}
		}
	case TyArr:
		if b, ok := y.(TyArr); ok && a.Elem == b.Elem {
			var data static.Term
			if a.Data != nil && b.Data != nil {
				data = static.Ite(c, a.Data, b.Data)
			}
			return TyArr{a.Elem, static.Ite(c, a.Len, b.Len), data}
		}
	case TyRec:
		if b, ok := y.(TyRec); ok && a.Name == b.Name {
			idx := make([]static.Term, len(a.Idx))
			for i := range a.Idx {
				idx[i] = static.Ite(c, a.Idx[i], b.Idx[i])
			}
			return TyRec{a.Name, idx, a.Copy}
		}
	case TyEnum:
		if b, ok := y.(TyEnum); ok && a.Name == b.Name {
			idx := make([]static.Term, len(a.Idx))
			for i := range a.Idx {
				idx[i] = static.Ite(c, a.Idx[i], b.Idx[i])
			}
			return TyEnum{a.Name, idx, a.Lin}
		}
	case TyFn:
		if b, ok := y.(TyFn); ok && b.key == a.key {
			return a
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
	case TyFloat:
		if b, ok := y.(TyFloat); ok && a.W32 == b.W32 {
			if a.Idx == nil || b.Idx == nil {
				return TyFloat{W32: a.W32} // some float (never one branch's value)
			}
			return TyFloat{static.Ite(c, a.Idx, b.Idx), a.W32}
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
	return fs.clo != nil && fs.clo.caps[b.name] == b
}

func (fs *fstate) block(e *syntax.BlockE) Ty {
	want := fs.expected()
	saved := fs.scope
	// Each statement recovers from its own structural error (recover.go),
	// so the next one is still checked.
	outer := fs.lastBirth()
	defer func() { fs.born(outer.line, outer.when) }()
	for _, s := range e.Stmts {
		fs.born(s.StmtPos().Line, bornAt)
		fs.recovering(&syntax.BlockE{Stmts: []syntax.Stmt{s}}, boundBy(s), func() { fs.stmt(s) })
	}
	var t Ty = TyUnit{}
	if e.Result != nil {
		fs.born(e.Result.Info().Pos.Line, bornAt)
		if !fs.recovering(e.Result, nil, func() { t = fs.inferExpect(e.Result, want) }) {
			t = TyErr{}
		}
	}
	for s := fs.scope; s != saved && fs.dead == alive; s = s.up {
		if fs.mustUse(s.b) {
			fs.report(fs.errdeferNote(fs.c.archLinear(leakErr(s.b), s.b.ty), s.b))
			fs.setLenient(s.b)
		}
	}
	fs.scope = saved
	return t
}

func (fs *fstate) stmt(s syntax.Stmt) {
	switch s := s.(type) {
	case *syntax.LetS:
		if s.Ghost {
			fs.ghostLet(s) // spec.go
			return
		}
		if s.Borrow {
			fs.borrowLet(s) // localborrow.go
			return
		}
		mark, errs := len(fs.vars), fs.errCount()
		t := fs.inferExpect(s.Val, fs.annotExpect(&s.Ty))
		if n, ok := t.(TyNever); ok {
			if strings.Contains(s.Name, "?") { // a part of an expression with a '?' after it or before it (try.go)
				throw(diag.Errorf(s.Val.Info().Pos, "the type of this value is not known: '%s' never gives one", n.by).
					Note("bind it first, with its type: 'let v: int = ...;'"))
			}
			throw(diag.Errorf(s.Val.Info().Pos, "the type of '%s' is not known: '%s' never gives a value", s.Name, n.by).
				Note("write it: 'let %s: int = %s(...);'", s.Name, n.by))
		}
		if s.Ty != nil {
			fs.checkAnnot(s, t)
			t = coerceAnnot(s.Ty, s.Val, t) // let x: u64 = 5;
		}
		b := fs.letBind(s.Name, t, s.Pos, mark)
		fs.lenientAfter(errs, b)
	case *syntax.LetTupS:
		fs.letTup(s)
	case *syntax.LetRecS:
		if fs.ghost {
			errf(s.Pos, "lemmas cannot take records apart")
		}
		if fs.sig.Decl.Owner != s.Type && !fs.c.isCStruct(s.Type) {
			throw(diag.Errorf(s.Pos, "only functions inside 'impl %s' can take %s %s apart", s.Type, article(s.Type), s.Type).
				Note("outside the impl block, use its functions; this keeps every %s change going through them", s.Type))
		}
		mark := len(fs.vars)
		t := fs.infer(s.Val)
		r, ok := t.(TyRec)
		if ok && fs.c.recs.at(r.Name).Generic == s.Type {
			s.Type = r.Name // let box { v } = b, for b: box[int]
		}
		if !ok || r.Name != s.Type {
			errf(s.Val.Info().Pos, "expected a %s, found %s", s.Type, shape(t))
		}
		def := fs.c.recs.at(r.Name)
		named := map[string]bool{}
		for _, fp := range s.Fields {
			fd, ok := def.field(fp.Field)
			if !ok {
				throw(fs.c.noField(fp.Pos, r.Name, fp.Field, def, false))
			}
			named[fp.Field] = true
			fs.letBind(fp.Name, fs.fieldTy(def.Params, r.Idx, fd, fp.Name), fp.Pos, mark)
		}
		// Taking a record apart moves its linear fields out; one left
		// unnamed would be lost without being freed.
		for _, fd := range def.Fields {
			if !named[fd.Name] && isLinear(fd.Ty) {
				throw(diag.Errorf(s.Pos, "taking %s apart here drops its field '%s' (%s) without freeing it", describe(s.Val), fd.Name, shape(fd.Ty)).
					Note("add '%s' to the fields of the 'let %s { ... }' pattern and use it up, e.g. with free(%s)", fd.Name, s.Type, fd.Name))
			}
		}
	case *syntax.VarS:
		if s.Ghost {
			fs.ghostVar(s) // ghost.go
			return
		}
		fs.varStmt(s)
	case *syntax.AssignS:
		if s.Ghost {
			fs.ghostAssign(s)
			return
		}
		fs.assign(s)
	case *syntax.WhileS:
		fs.while(s)
	case *syntax.ForS:
		fs.forLoop(s)
	case *syntax.BreakS:
		fs.jump(s.Pos, false)
	case *syntax.ContinueS:
		fs.jump(s.Pos, true)
	case *syntax.ReturnS:
		fs.earlyReturn(s)
	case *syntax.SpawnS:
		fs.spawn(s)
	case *syntax.AssertS:
		if s.Assume {
			fs.assumeStmt(s) // gradual.go
			return
		}
		fs.pure(s.Cond)
		if inInstanceOf(fs.sig.Decl) && !tryTracked(s.Cond, func(e syntax.Expr) { conv(e, fs.look, nil) }) {
			return // names contents not tracked in this instance (opaque.go)
		}
		fs.erased++
		c := fs.wantBool(s.Cond, fs.infer(s.Cond))
		fs.erased--
		if s.By != nil {
			fs.assertBy(s, c) // hints.go
			return
		}
		if fs.prove(c, s.Cond.Info().Pos, "assertion may not hold",
			"'assert' is checked at compile time and erased from the program") {
			fs.assume(c) // (a failed one is assumed by prove, if consistent)
		}
	case *syntax.RevealS:
		fs.reveal(s) // hints.go
	case *syntax.AssignFieldS:
		fs.assignField(s) // fieldwrite.go
	case *syntax.AssignIdxS:
		if fs.ghost {
			errf(s.Pos, "lemmas cannot modify arrays")
		}
		if fs.erased > 0 {
			errf(s.Pos, "erased code (an assert or a lemma argument) cannot write into an array: it never runs")
		}
		fs.parWrite(s.Arr, s.Pos)    // parallel.go
		fs.writesPlace(s.Arr, s.Pos) // localborrow.go
		fs.held(s.Arr, s.Idx, s.Val)
		fs.heldElem(s.Arr, s.Idx, s.Val)
		if fe, ok := s.Arr.(*syntax.FieldE); ok {
			if root, _ := fieldPath(fe); root == nil {
				if ie := elemRoot(fe); ie != nil {
					fs.writeElemField(s, fe, ie) // fieldwrite.go
					return
				}
			}
			fs.writeField(s, fe)
			return
		}
		if _, ok := s.Arr.(*syntax.IndexE); ok {
			fs.rowWrite(s.Arr) // a[i][j] = v: into a row in place (rows.go)
		}
		if v, ok := s.Arr.(*syntax.VarE); ok && fs.readOnly(v) {
			fs.borrow(s.Arr) // report a dead or unknown name first
			throw(fs.readOnlyErr(s.Arr, s.Pos, "cannot write into this array"))
		}
		own := fs.parPlace(s.Arr)
		a := fs.borrow(s.Arr)
		if a.Elem.Kind == syntax.RByte {
			throw(diag.Errorf(s.Pos, "cannot write into the text '%s': texts are immutable", exprName(s.Arr)).
				Note("build a new one with append_byte, append_text, concat or slice"))
		}
		if fs.c.linElem(a.Elem) {
			throw(fs.c.archElem(linStoreErr(s, a), TyEnum{Name: a.Elem.Name}))
		}
		root := fs.arrBinding(s.Arr)
		_, gone := fs.consumed[root]
		i := fs.wantIndex(s.Idx, fs.infer(s.Idx))
		fs.boundsCheck(s.Idx.Info().Pos, s.Arr, i, a, &s.RTCheck, &s.RTProved)
		fs.inRegion(own, i, s.Idx.Info().Pos)
		vt := fs.inferExpect(s.Val, fs.wantElem(a.Elem))
		if !fs.fitsElem(vt, a.Elem, s.Val, s.Val.Info().Pos, "the value") {
			errf(s.Val.Info().Pos, "cannot store %s in an array of %s", shape(vt), elemName(a.Elem))
		}
		fs.notUsedUpBy(root, gone, describe(s.Arr)+"[...]") // fieldwrite.go
		if a.Data != nil {
			v := fs.stored(a, vt)
			if b := fs.arrBinding(s.Arr); b != nil {
				if cur, ok := b.ty.(TyArr); ok {
					a = cur // the value may have written the array too
				}
				a.Data = static.Store(a.Data, i, v)
				b.ty = fs.named(b.name, a, len(fs.vars))
				fs.wrote = append(fs.wrote, b)
			} else if ie, ok := s.Arr.(*syntax.IndexE); ok {
				// g[r][i] = v: the row's new contents go back into g (rows.go)
				fs.reproveUp(fs.storeIntoRow(ie, func(row static.Term) static.Term { return static.SetCell(row, i, v) }, nil), s.Pos)
			}
		}
	case *syntax.ExprS:
		if call, ok := s.X.(*syntax.CallE); ok && inInstanceOf(fs.sig.Decl) && fs.lemmaCall(call) {
			// A lemma call whose arguments name contents not tracked in
			// this instance is skipped: it only adds facts (opaque.go).
			tryTracked(s.X, func(x syntax.Expr) { fs.infer(x) })
			return
		}
		if s.Defer != nil {
			fs.deferred(s)
			return
		}
		t := fs.infer(s.X)
		if isLinear(t) {
			fs.report(diag.Errorf(s.Pos, "this %s result is dropped and would leak", shape(t)).
				Note("bind it with 'let' and use it up"))
		}
	case *syntax.DeferS:
		if s.Bad != nil {
			throw(s.Bad)
		}
		errf(s.Pos, "'%s' cannot be used here", s.Keyword())
	}
}

// arrBinding is the binding an array expression names, if any.
func (fs *fstate) arrBinding(e syntax.Expr) *binding {
	if v, ok := e.(*syntax.VarE); ok {
		return fs.lookupBinding(v.Name)
	}
	return nil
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
// letTup takes a tuple apart: 'let (a, (b, c)) = e;'. A nested part is
// bound to its generated name first and then taken apart in turn, so
// a linear part is moved out exactly once.
func (fs *fstate) letTup(s *syntax.LetTupS) {
	mark, errs := len(fs.vars), fs.errCount()
	t := fs.infer(s.Val)
	tup, ok := t.(TyTup)
	if !ok || len(tup.Elems) != len(s.Names) {
		errf(s.Pos, "cannot unpack %s into %d names", shape(t), len(s.Names))
	}
	for i, n := range s.Names {
		fs.lenientAfter(errs, fs.letBind(n, tup.Elems[i], s.NamePos[i], mark))
	}
	for _, sub := range s.Sub {
		if sub != nil {
			fs.letTup(sub)
		}
	}
}

func (fs *fstate) letBind(name string, t Ty, pos diag.Pos, mark int) *binding {
	if prev := fs.lookupOwn(name); prev != nil && fs.mustUse(prev) {
		fs.report(diag.Errorf(pos, "this 'let' shadows '%s' while it is still live", name).
			Note("the previous '%s' (%s) would leak; use it up first or pick another name", name, shape(prev.ty)))
		fs.setLenient(prev)
	}
	nt := fs.named(name, t, mark)
	fs.recordBind(name, t, nt, pos)
	return fs.bind(name, nt, false, pos)
}

// named gives the index of a value bound to name a variable of that
// name, so later terms and counterexamples speak the user's language.
func (fs *fstate) named(name string, t Ty, mark int) Ty {
	switch tt := t.(type) {
	case TyArr:
		if v, isVar := tt.Data.(*static.Var); tt.Data != nil && !isVar {
			nv := fs.fresh(name, tt.Data.Sort())
			fs.c.markElems(nv, tt.Elem)
			fs.assume(static.Eq(nv, tt.Data))
			fs.followTerm(nv, tt.Data)
			tt.Data = nv
			t = tt
		} else if isVar && fs.isNew(v, mark) {
			v.Display = name
			fs.c.markElems(v, tt.Elem)
		}
	case TyInt:
		if v, isVar := tt.Idx.(*static.Var); !isVar {
			nv := fs.fresh(name, static.SInt)
			fs.assume(static.Eq(nv, tt.Idx))
			t = TyInt{Idx: nv, Fixed: tt.Fixed}
		} else if fs.isNew(v, mark) {
			v.Display = name
		}
	case TyBool:
		if _, isVar := tt.Idx.(*static.Var); !isVar {
			nv := fs.fresh(name, static.SBool)
			fs.assume(static.Eq(nv, tt.Idx))
			t = TyBool{nv}
		}
	case TyU64:
		if v, isVar := tt.Idx.(*static.Var); !isVar {
			nv := fs.fresh(name, static.SInt)
			fs.assume(static.Eq(nv, tt.Idx))
			t = TyU64{nv}
		} else if fs.isNew(v, mark) {
			v.Display = name
		}
	case TyI128:
		if v, isVar := tt.Idx.(*static.Var); !isVar {
			nv := fs.fresh(name, static.SInt)
			fs.assume(static.Eq(nv, tt.Idx))
			t = TyI128{nv}
		} else if fs.isNew(v, mark) {
			v.Display = name
		}
	case TyFloat:
		if v, isVar := tt.Idx.(*static.Var); !isVar {
			nv := fs.fresh(name, floatSort(tt.W32))
			if tt.Idx != nil {
				fs.assume(static.Eq(nv, tt.Idx))
			}
			t = TyFloat{nv, tt.W32}
		} else if fs.isNew(v, mark) {
			v.Display = name
		}
	case TyData:
		// Ghost contents: a variable of its own, so messages and
		// counterexamples say 's' (not the array's name, which later
		// means its new contents).
		if v, isVar := tt.Idx.(*static.Var); !isVar || !fs.isNew(v, mark) {
			nv := fs.fresh(name, tt.Idx.Sort())
			fs.assume(static.Eq(nv, tt.Idx))
			t = TyData{Idx: nv, Len: tt.Len}
		} else {
			v.Display = name
		}
	case TyChan:
		if _, isVar := tt.Count.(*static.Var); tt.Count != nil && !isVar {
			nv := fs.fresh("len("+name+")", static.SInt)
			fs.assume(static.Eq(nv, tt.Count))
			tt.Count = nv
			t = tt
		}
	case TyTup:
		es := make([]Ty, len(tt.Elems))
		for i, x := range tt.Elems {
			es[i] = fs.named(fmt.Sprintf("%s.%d", name, i), x, mark)
		}
		t = TyTup{es}
	case TyRec:
		// Indices and contents made by this statement are shown as
		// fields of the name: 'v.n', 'v.data'.
		def := fs.c.recs.at(tt.Name)
		idx := append([]static.Term(nil), tt.Idx...)
		for i, x := range idx {
			if i >= len(def.Params) {
				break
			}
			shown := subDisplay(name, def.Params[i].Display)
			if v, isVar := x.(*static.Var); isVar && fs.isNew(v, mark) {
				v.Display = shown
			} else if !isVar && x.Sort().IsStructArray() {
				// Joined at the end of an 'if', say. Every field of every
				// element is read from this term, so without a name a few
				// 'if' on one element that write another give terms of
				// megabytes.
				nv := fs.fresh(shown, x.Sort())
				nv.Names = def.Params[i].Names
				fs.assume(static.Eq(nv, x))
				idx[i] = nv
			}
		}
		t = TyRec{tt.Name, idx, tt.Copy}
	case TyEnum:
		// Payload slots made by this statement read 'c.xs', 'len(c.xs)'.
		if def := fs.c.enums.at(tt.Name); len(def.Slots) > 0 && len(tt.Idx) == len(def.Params) {
			for _, j := range def.Slots {
				if v, isVar := tt.Idx[j].(*static.Var); isVar && fs.isNew(v, mark) {
					v.Display = subDisplay(name, def.Params[j].Display)
				}
			}
		}
		if def := fs.c.enums.at(tt.Name); def.Tagged {
			switch v := tt.Idx[0].(type) {
			case *static.Var:
				if fs.isNew(v, mark) {
					v.Display = name
				}
			case static.EnumC:
			default:
				nv := fs.fresh(name, static.SInt)
				markTag(nv, def)
				fs.assume(static.Eq(nv, tt.Idx[0]))
				t = TyEnum{tt.Name, append([]static.Term{nv}, tt.Idx[1:]...), tt.Lin}
			}
		}
	}
	return t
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
		if a.Fixed == "" {
			fs.prove(static.Bin(">=", i, static.Int(0)), s.Pos, fmt.Sprintf("'%s' is annotated 'nat' but may be negative", s.Name))
		} else {
			fs.proveFit(natRange(a, i), s.Val, a.Fixed, s.Pos, fmt.Sprintf("'%s' is annotated '%s' but may not fit in %s", s.Name, a.Fixed, rangeText(a.Fixed)),
				fmt.Sprintf("bound it, or reduce it on purpose with wrap_%s(x)", a.Fixed))
		}
	case *syntax.TBool:
		b := fs.wantBool(s.Val, t)
		if a.Idx != nil {
			want := conv(a.Idx, look, nil)
			fs.prove(static.Eq(want, b), s.Pos, fmt.Sprintf("'%s' does not match its annotation", s.Name))
		}
	case *syntax.TArr:
		at, ok := t.(TyArr)
		if !ok || at.Elem != fs.c.arrElemOf(a.Elem) {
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
	case *syntax.TFloat:
		f, ok := t.(TyFloat)
		if !ok {
			errf(s.Pos, "expected %s, found %s", floatName(a.W32), shape(t))
		}
		if f.W32 != a.W32 {
			throw(mixWidths(s.Val.Info().Pos, "expected "+floatName(a.W32)+", found "+floatName(f.W32), s.Val, a.W32))
		}
	case *syntax.TU64:
		v := fs.wantU64(s.Val, t)
		if a.Idx != nil {
			want := conv(a.Idx, look, nil)
			fs.prove(static.Eq(want, v), s.Pos, fmt.Sprintf("'%s' does not match its annotation u64(%s)", s.Name, want))
		}
	case *syntax.TI128:
		v := fs.wantI128(s.Val, t)
		if a.Idx != nil {
			want := conv(a.Idx, look, nil)
			fs.prove(static.Eq(want, v), s.Pos, fmt.Sprintf("'%s' does not match its annotation i128(%s)", s.Name, want))
		}
	case *syntax.TNamed:
		bare := map[*static.Var]bool{}
		want := fs.c.namedType(a, look, nil, func(display string, sort static.Sort) *static.Var {
			v := fs.fresh(display, sort)
			bare[v] = true
			return v
		})
		if shape(want) != shape(t) {
			if strings.HasPrefix(s.Name, "result?") { // moved here by a 'defer' (defer.go)
				errf(s.Pos, "the result is declared as %s but this value is %s", shape(want), shape(t))
			}
			errf(s.Pos, "'%s' is annotated as %s but the value is %s", s.Name, shape(want), shape(t))
		}
		matchTy(want, t, s.Pos, func(w, h static.Term) {
			if v, ok := w.(*static.Var); ok && bare[v] {
				return
			}
			fs.prove(static.Eq(w, h), s.Pos, fmt.Sprintf("'%s' does not match its annotation %s", s.Name, fs.c.typeText(want)),
				fmt.Sprintf("the value is %s", fs.c.typeText(t)))
		})
	case *syntax.TRef:
		errf(s.Pos, "local variables cannot be borrowed references")
	case *syntax.TFn:
		want := fs.c.fnType(a)
		if g, ok := t.(TyFn); !ok || g.key != want.key {
			errf(s.Pos, "'%s' is annotated as %s but the value is %s", s.Name, fs.c.typeText(want), fs.c.typeText(t))
		}
	}
}

// pure rejects runtime effects in erased positions (asserts, lemma args).
func (fs *fstate) pure(e syntax.Expr) {
	walkExpr(e, func(x syntax.Expr) {
		if t, ok := x.(*syntax.TryE); ok && t.Bad != nil {
			throw(t.Bad) // try.go
		}
		if c, ok := x.(*syntax.CallE); ok && c.Name != "len" && c.Name != "byte_at" && c.Name != "arg_count" && c.Name != "old" && !fixedBuiltins[c.Name] && !u64Builtins[c.Name] && c.Name != "to_i128" && c.Name != "real" && c.Name != "same_value" && !static.FloatCalls[c.Name] && !isFloatConst(c.Name) && fs.c.variants[c.Name] == nil && fs.c.genVariants[c.Name] == nil && fs.c.specs[c.Name] == nil && !fs.c.isHashSpec(c.Name) {
			if sig, ok := fs.c.sig(c.Name); !ok || sig.Decl.Kind == syntax.KFn {
				if ok && sig.Decl.Extern {
					throw(diag.Errorf(c.Pos, "the extern fn '%s' cannot be called in erased code (asserts, lemma arguments)", c.Name).
						Note("C code runs only at run time; call it with 'let' first and state facts about the result"))
				}
				errf(c.Pos, "calls to '%s' are not allowed here: this expression is erased at compile time", c.Name)
			}
		}
	})
}

// borrowNote explains why a borrowed binding cannot be moved or freed.
func (fs *fstate) borrowNote(e *diag.Error, b *binding) {
	switch {
	case b.of != nil:
		e.Note("'%s' borrows '%s' (line %d) until the end of its block: you may read it, but '%s' keeps what it names", b.name, b.ofText, b.pos.Line, b.of.name)
	case b.mutable:
		e.Note("'%s' is a 'var' set from a borrowed %s: you may read it, but the caller still owns it", b.name, kindWord(b.ty))
	case b.captured:
		e.Note("'%s' is captured by an 'own fn' closure, which keeps it for every call: its body only borrows it", b.name).
			Note("to use it up in the body, make the closure a 'once fn' (called once): let f: once fn(...) -> R = |...| ...; to replace it between calls, capture a 'var' and give it a new value in the body ('%s = ...;')", b.name)
	case b.view:
		e.Note("'%s' is a part of a borrowed value (bound by a borrowed 'match' or a 'for' over a list): you may read it, but its owner keeps it", b.name)
	default:
		e.Note("'%s' is a '&' parameter: you may read it, but the caller still owns it", b.name)
		if how := fs.ownInstead(b); how != "" {
			e.Note("%s", how)
		}
	}
}
