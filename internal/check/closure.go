package check

import (
	"fmt"
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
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
// function that the body uses is captured (closureCtx.capture): its
// value at that point, which the body cannot assign.
//
// What a closure may capture depends on its kind (TFn.Kind):
//
//   - 'fn' (copyable): at most maxCaptures copyable values of one machine
//     word each (ints, bools, floats, strs, enums without payloads),
//     stored inline in the value (cgen: tl_fn is {code, env[4]}), so it
//     is copied like any function value and owns nothing.
//   - 'own fn' (linear): anything but channel endpoints, any number, in
//     a heap environment the value owns. Linear values (arrays, records,
//     linear enums, texts, trait objects, other linear function values)
//     are moved in when the closure is built; its body only borrows them
//     (read-only, like the parts of a borrowed value), since the closure
//     is called any number of times, through a borrow. 'free' frees it
//     with what it holds.
//   - 'once fn' (linear): the same environment, but a call uses the
//     value up and its body owns what was captured, so it may (and
//     must) use the linear captures up. It cannot be called through a
//     borrow.
//
// Without an expected type a closure is a 'fn' if what it captures
// fits, else an 'own fn'; 'once' is always asked for by the expected
// type. A heap environment cannot be copied without a count of its
// owners, which Tygin's linear values never need, so a closure that
// needs one is linear.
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
	// kind is the closure's kind when the expected type fixes it ("",
	// "own", "once"), or "auto": decided from the captures, linear ones
	// borrowed as in an 'own fn'.
	kind string
	caps map[string]*binding
	list []*binding // captured, in the order the body names them
	// src maps a captured linear value to the outer binding it moves out
	// of when the closure is built.
	src map[*binding]*binding
	// mut names the captures the body assigns (freeNames): state the
	// closure keeps between calls.
	mut map[string]bool
	// writes names the captures the body writes in place (writtenCaptures:
	// an element, a field, a '&' argument a callee may write).
	writes map[string]bool
	// state are the captured linear values the closure keeps and changes
	// between calls: owned by the body, and alive again at every return.
	state map[*binding]bool
	// entry is each capture's type at the start of every call.
	entry map[*binding]Ty
}

// writtenCaptures are the names the body may write in place without
// declaring them: 'a[i] = v', 'r.f = v', try_set/replace, and arguments
// of calls that may write what they borrow (a function that writes its
// '&' parameter, or a function value: any function may stand behind it).
func (c *checker) writtenCaptures(e *syntax.ClosureE, free []*freeName, outer *fstate) map[string]bool {
	local := syntax.DeclLocals(&syntax.FnDecl{Params: e.Params, Body: e.Body})
	out := map[string]bool{}
	c.assignedIn(e.Body, out)
	c.rowWritesIn(e.Body, out)
	walkWrites(e.Body, func(x syntax.Expr) {
		call, ok := x.(*syntax.CallE)
		if !ok {
			return
		}
		value := call.Field != nil || local[call.Name] || outer.visible(call.Name)
		w := callWrites(c.writeSets, call, baseName)
		for j, a := range call.Args {
			if v := rootVar(a); v != nil && (value || j < len(w) && w[j]) {
				out[v.Name] = true
			}
		}
	})
	// A name that is also bound inside may be written there only: it is
	// taken for state all the same, which promises less.
	taken := map[string]bool{}
	for _, n := range free {
		if out[n.name] {
			taken[n.name] = true
		}
	}
	return taken
}

// keepsState reports whether the closure changes what it captured
// between calls: a captured scalar 'var' it assigns, or a linear value
// it writes, kept in its environment.
func (cc *closureCtx) keepsState() bool {
	if len(cc.state) > 0 {
		return true
	}
	for _, b := range cc.list {
		if b.mutable && !isLinear(b.ty) {
			return true
		}
	}
	return false
}

// stateKept checks, where a call of the closure returns, that the linear
// values it keeps between calls are alive: the next call reads them.
func (fs *fstate) stateKept(pos diag.Pos, how string) {
	cc := fs.clo
	if cc == nil || fs.dead != alive {
		return
	}
	for _, b := range cc.list {
		if cc.kind != "once" {
			fs.stillKept(b, cc.captured(b), cc.entry[b], b.ty, pos, "the closure changes '%s' in a way its next call does not see", // kept.go
				"write or assign it directly in the closure")
		}
		if !cc.state[b] || fs.lenient[b] {
			continue
		}
		at, gone := fs.consumed[b]
		if !gone {
			continue
		}
		fs.report(diag.Errorf(pos, "the closure keeps '%s' between calls, but %s leaves it used up (on line %d)", b.name, how, at.Line).
			Note("give it a new value before the call returns ('%s = ...;'): the next call starts from what this one leaves", b.name))
		fs.setLenient(b)
	}
}

// reentryErr is the error for a closure that keeps state but whose
// parameters could hold the closure itself (nil if they cannot). A call
// of such a closure could reach the same value through an argument and
// call it again while the first call runs: the inner call would change
// (or free and replace) state the outer one still uses. A parameter that
// holds no linear function value and no trait object cannot lead back to
// it: the closure's own captures were built before it, and it has no
// other way to itself.
func (cc *closureCtx) reentryErr(fs *fstate, cs *Sig) *diag.Error {
	for i, p := range cs.Params {
		if fs.c.holdsLinFn(p.Ty, map[string]bool{}) {
			name := cc.e.Params[i].Name
			return diag.Errorf(cc.e.Pos, "this closure keeps state between calls, so its parameter '%s' cannot hold a linear function value or a trait object (it is %s)", name, tyString(p.Ty)).
				Note("such a parameter could hold this very closure (in a record or an enum that holds it, through a borrow), and calling it again in the middle of a call would change the state under the outer call").
				Note("return the new state from the closure instead, or pass what it calls as plain 'fn' values")
		}
	}
	return nil
}

// holdsLinFn reports whether a value of type t may hold (at any depth) a
// linear function value or a trait object: something with an
// environment that may lead to any closure.
func (c *checker) holdsLinFn(t Ty, seen map[string]bool) bool {
	switch t := t.(type) {
	case TyFn:
		return t.lin()
	case TyArr:
		return c.elemHoldsLinFn(t.Elem, seen)
	case TyChan:
		return c.elemHoldsLinFn(t.Elem, seen)
	case TyTup:
		for _, e := range t.Elems {
			if c.holdsLinFn(e, seen) {
				return true
			}
		}
	case TyRec:
		return c.namedHoldsLinFn(t.Name, seen)
	case TyEnum:
		return c.namedHoldsLinFn(t.Name, seen)
	}
	return false
}

func (c *checker) elemHoldsLinFn(e Elem, seen map[string]bool) bool {
	switch e.Kind {
	case syntax.RFn:
		return syntax.FnKeyKind(e.Name) != ""
	case syntax.REnum, syntax.RRec:
		return c.namedHoldsLinFn(e.Name, seen)
	case syntax.RArr:
		if e == textItem {
			return false
		}
		return c.elemHoldsLinFn(innerOf(e), seen)
	}
	return false
}

func (c *checker) namedHoldsLinFn(name string, seen map[string]bool) bool {
	if syntax.IsDyn(name) {
		return true
	}
	if seen[name] {
		return false
	}
	seen[name] = true
	if r, ok := c.recs.get(name); ok {
		for _, f := range r.Fields {
			if c.holdsLinFn(f.Ty, seen) {
				return true
			}
		}
		return false
	}
	if def, ok := c.enums.get(name); ok {
		if def.Dyn != "" {
			return true
		}
		for _, v := range def.Variants {
			for _, f := range v.Fields {
				if c.holdsLinFn(f.Ty, seen) {
					return true
				}
			}
		}
	}
	return false
}

// captureAll captures every name the body takes from around it, before
// the body is checked. Doing it at the first use instead would make the
// values of a capture differ by path: one first used inside a branch or a
// loop would be unknown to the join around it, and the facts about its
// type would hold on that path only.
func (cc *closureCtx) captureAll(fs *fstate, free []*freeName) {
	for _, n := range free {
		if n.called {
			// Only a function value is called by a local's name.
			ob := cc.outer.lookupBinding(n.name)
			if ob == nil {
				continue
			}
			switch ob.ty.(type) {
			case TyFn, TyErr:
			default:
				continue
			}
		}
		cc.capture(fs, n.name)
	}
}

// captured is the type b's value had where the closure is written.
func (cc *closureCtx) captured(b *binding) Ty {
	if ob := cc.outer.lookupBinding(b.name); ob != nil {
		return ob.ty
	}
	return b.ty
}

// onceOwned are the linear values a 'once fn' body owns and has not
// used up.
func (cc *closureCtx) onceOwned(fs *fstate) []*binding {
	var out []*binding
	for _, b := range cc.list {
		if fs.mustUse(b) {
			out = append(out, b)
		}
	}
	return out
}

// mutErr explains why the closure cannot keep and change its own copy
// of the local ob (nil if it can): only an 'own fn' (or a 'once fn')
// keeps state, of scalar 'var's (a copy) and of linear ones (moved in).
func (cc *closureCtx) mutErr(name string, ob *binding) *diag.Error {
	pos := firstAssign(cc.e.Body, name, cc.e.Pos)
	if !ob.mutable {
		return diag.Errorf(pos, "'%s' cannot be assigned in the closure: it is not a 'var'", name).
			Note("a closure that changes what it captured keeps its own copy of a 'var' (declare it with 'var %s = ...;'); or return the new value from the closure and assign it outside", name)
	}
	if isLinear(ob.ty) {
		// Moved into the closure: its value, not a copy, so assigning it
		// surprises nobody (the outer 'var' is used up by the closure).
		return nil
	}
	if !cc.outer.c.inlineCap(ob.ty) {
		return diag.Errorf(pos, "'%s' cannot be assigned in the closure: it is %s, and a closure keeps changing copies only of ints, bools, floats, strs and enums without payloads (and the linear values it owns)", name, shape(ob.ty)).
			Note("return the new value from the closure and assign it outside")
	}
	if cc.kind == "auto" {
		// Asked for explicitly: the closure changes a copy, never the
		// outer 'var', which surprises if it is not what was meant.
		return diag.Errorf(pos, "'%s' cannot be assigned in the closure: the closure has its own copy of it", name).
			Note("to keep state between calls, give the closure an 'own fn' type (let f: own fn(...) -> R = |...| ...): it then changes its own copy of '%s', starting from its value here, and the outer '%s' stays as it is", name, name).
			Note("to change the outer '%s', return the new value from the closure and assign it outside", name)
	}
	if cc.kind == "" {
		return diag.Errorf(pos, "'%s' cannot be assigned in the closure: the expected type %s is a copyable 'fn', whose copies would each change their own state", name, cc.ty.text).
			Note("expect an 'own fn' instead (its value is linear, so its state has one owner); or return the new value and assign it outside")
	}
	return nil
}

// firstAssign is where body first assigns name (else def).
func firstAssign(body syntax.Expr, name string, def diag.Pos) diag.Pos {
	var found *diag.Pos
	walkExpr(body, func(x syntax.Expr) {
		if b, ok := x.(*syntax.BlockE); ok {
			for _, s := range b.Stmts {
				if a, ok := s.(*syntax.AssignS); ok && a.Name == name {
					if p := a.Pos; found == nil || p.Line < found.Line || p.Line == found.Line && p.Col < found.Col {
						found = &p
					}
				}
			}
		}
	})
	if found == nil {
		return def
	}
	return *found
}

// capture is lookupBinding's fallback in a closure body: a local of
// the enclosing function (nil if there is none). captureAll has captured
// what the body's code names; only a name in a type annotation is
// captured here.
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
	if err := cc.captureErr(fs, name, ob); err != nil {
		b.ty = TyErr{} // reported; its uses are not errors of their own
		fs.report(err)
		return b
	}
	if cc.mut[name] {
		if err := cc.mutErr(name, ob); err != nil {
			b.ty, b.mutable = TyErr{}, true // reported: its assignments are not errors of their own
			fs.report(err)
			return b
		}
		// The closure's own copy: it starts as ob's value, but a call
		// sees what earlier calls left, so nothing but its type is known.
		b.mutable, b.nat, b.natInferred = true, ob.nat, ob.natInferred
		if !isLinear(ob.ty) {
			fs.havoc(b, true)
		}
	}
	if isLinear(ob.ty) {
		if at, gone := cc.outer.consumed[ob]; gone && !cc.outer.lenient[ob] {
			fs.report(usedUpErr(firstMention(cc.e.Body, name, cc.e.Pos), name, at))
			b.ty = TyErr{}
			return b
		}
		switch {
		case cc.kind == "once":
			// Owned by the body: its one call may do anything with it.
		case cc.mut[name] || cc.writes[name]:
			// State: the body owns it while it runs and leaves it alive
			// (stateKept); a call sees what earlier calls left, so only
			// its type is known (a 'var' assigned in the body: also its
			// length or indices).
			cc.state[b] = true
			fs.havoc(b, cc.mut[name])
			fw := map[string]map[string]bool{}
			fieldWritesIn(cc.e.Body, fw)
			fs.havocFields(b, fw[name]) // a field write may have changed indices
		default:
			// Kept by the closure for every call: the body borrows it.
			b.borrowed, b.lent, b.view = true, true, true
		}
		cc.src[b] = ob
	}
	cc.list = append(cc.list, b)
	cc.entry[b] = b.ty
	return b
}

// inlineCap reports whether a value of type t fits in one word of a
// copyable closure's inline environment.
func (c *checker) inlineCap(t Ty) bool {
	switch t := t.(type) {
	case TyInt, TyBool, TyFloat, TyStr, TyUnit, TyErr, TyU64: // not an i128: two words
		return true
	case TyEnum:
		if t.Lin {
			return false
		}
		def := c.enums.at(t.Name)
		for _, v := range def.Variants {
			if len(v.Fields) > 0 {
				return false
			}
		}
		return true
	case TyTup:
		// Its parts side by side, a word each.
		for _, e := range t.Elems {
			if !c.inlineCap(e) {
				return false
			}
		}
		return true
	}
	return false
}

// capWords is how many words of a copyable closure's inline
// environment the captured values bs take (a tuple: one per part).
func capWords(bs []*binding) int {
	var words func(t Ty) int
	words = func(t Ty) int {
		if tt, ok := t.(TyTup); ok {
			n := 0
			for _, e := range tt.Elems {
				n += words(e)
			}
			return n
		}
		return 1
	}
	n := 0
	for _, b := range bs {
		n += words(b.ty)
	}
	return n
}

// tupWords spells the words that w words of n captured values take,
// when tuples (a word per part) make them more than n.
func tupWords(w, n int) string {
	if w == n {
		return ""
	}
	return fmt.Sprintf(" in %d words (a tuple takes a word per part)", w)
}

// captureErr explains why the local ob cannot be captured (nil if it
// can).
func (cc *closureCtx) captureErr(fs *fstate, name string, ob *binding) *diag.Error {
	pos := firstMention(cc.e.Body, name, cc.e.Pos)
	t := ob.ty
	if ch, ok := t.(TyChan); ok && ch.Task {
		return diag.Errorf(pos, "the closure cannot capture the task '%s'", name).
			Note("join(%s) first and capture its result, or pass '%s' to a function that joins it", name, name)
	}
	if _, ok := t.(TyChan); ok {
		return diag.Errorf(pos, "the closure cannot capture the channel endpoint '%s'", name).
			Note("pass '%s' as an argument where the closure is called, or send from a task of its own", name)
	}
	if cc.kind == "" { // a copyable 'fn': word-sized copies only
		if fs.c.inlineCap(t) {
			return nil
		}
		var err *diag.Error
		switch t := t.(type) {
		case TyI128:
			err = diag.Errorf(pos, "the closure cannot capture '%s': an i128 takes two words, and the expected type %s is a copyable 'fn'", name, cc.ty.text)
		case TyFn:
			err = diag.Errorf(pos, "the closure cannot capture the function value '%s': the expected type %s is a copyable 'fn'", name, cc.ty.text)
		case TyEnum:
			if !t.Lin {
				err = diag.Errorf(pos, "the closure cannot capture '%s': %s has payloads, and the expected type %s is a copyable 'fn'", name, archDisplay(t.Name), cc.ty.text)
			}
		}
		if err == nil {
			err = diag.Errorf(pos, "the closure cannot capture '%s': it is %s, which is linear, and the expected type %s is a copyable 'fn'", name, shape(t), cc.ty.text)
		}
		return err.Note("a copyable 'fn' holds at most %d word-sized copies (ints, bools, floats, strs, enums without payloads; a tuple of them takes a word per part)", maxCaptures).
			Note("expect an 'own fn' (or a 'once fn') instead, which owns what it captures; or pass '%s' as a parameter of the closure", name)
	}
	if isLinear(t) && ob.borrowed {
		err := diag.Errorf(pos, "the closure cannot capture '%s': it is borrowed, and the closure would keep it after the borrow ends", name)
		fs.borrowNote(err, ob)
		return err.Note("pass '%s' as a parameter of the closure where it is called instead", name)
	}
	return nil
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
	if fs.par != nil {
		throw(diag.Errorf(e.Pos, "a closure cannot be made in a parallel loop").
			Note("a parallel loop calls no function values: write the code in place, or in a function"))
	}
	want, hasWant := fs.c.wantFn(fs.want)
	clauses := len(e.Requires)+len(e.Ensures) > 0
	inferRet := false
	kind := "auto"
	if hasWant {
		kind = want.kind()
	}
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
			name := p.Name
			if !clauses && !paramsNamed(e) {
				name = "" // the type 'fn(int) -> int', which names no parameter
			}
			ft.Params = append(ft.Params, syntax.Param{Name: name, Ty: p.Ty, Pos: p.Pos})
		}
		ft.Ret = e.Ret
		if hasWant {
			ft.Kind = kind
		}
		inferRet = e.Ret == nil && !clauses
		fs.closedClauses(e)
		t = fs.c.fnType(ft)
	}
	cs := fs.closureSig(e, t)
	body := fs.checkClosure(e, t, cs, inferRet, kind)
	if t.kind() != e.Kind { // it needs a heap environment
		ft := syntax.CloneType(t.syn).(*syntax.TFn)
		ft.Kind = e.Kind
		t = fs.c.fnType(ft)
	}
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

// paramsNamed reports whether a closure's parameter types mention its
// parameters by name (|n: int, a: &arr(int, n)|), so its type needs the
// names.
func paramsNamed(e *syntax.ClosureE) bool {
	names := map[string]bool{}
	for _, p := range e.Params {
		names[p.Name] = true
	}
	if e.Ret != nil {
		for _, n := range e.Ret.Names {
			names[n] = true
		}
	}
	found := false
	look := func(x syntax.Expr) {
		walkExpr(x, func(y syntax.Expr) {
			if v, ok := y.(*syntax.VarE); ok && names[v.Name] {
				found = true
			}
		})
	}
	var tys []syntax.TypeExpr
	for _, p := range e.Params {
		tys = append(tys, p.Ty)
	}
	if e.Ret != nil {
		tys = append(tys, e.Ret.Tys...)
	}
	for _, t := range tys {
		syntax.MapTypes(t, func(x syntax.TypeExpr) syntax.TypeExpr {
			switch x := x.(type) {
			case *syntax.TInt:
				look(x.Idx)
			case *syntax.TBool:
				look(x.Idx)
			case *syntax.TArr:
				look(x.Len)
			case *syntax.TNamed:
				for _, a := range x.Args {
					look(a)
				}
			}
			return x
		})
	}
	return found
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
	cs := &Sig{Decl: cd, from: fs.sig, Index: fs.sig.Index, Statics: statics, Names: map[string]*static.Var{},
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
		case TyFloat:
			if v, ok := pt.Idx.(*static.Var); ok {
				v.Display = name
				cs.Names[name] = v
			}
		case TyU64:
			if v, ok := pt.Idx.(*static.Var); ok {
				v.Display = name
				cs.Names[name] = v
			}
		case TyI128:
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
func (fs *fstate) checkClosure(e *syntax.ClosureE, t TyFn, cs *Sig, inferRet bool, kind string) (body Ty) {
	free := freeNames(e)
	fs.markIters(e.Body) // writtenCaptures sees the 'next's of loops
	cc := &closureCtx{outer: fs, e: e, ty: t, kind: kind, caps: map[string]*binding{}, src: map[*binding]*binding{},
		mut: map[string]bool{}, writes: fs.c.writtenCaptures(e, free, fs), state: map[*binding]bool{}, entry: map[*binding]Ty{}}
	for _, n := range free {
		if n.assigned {
			cc.mut[n.name] = true
		}
	}
	in := &fstate{c: fs.c, sig: cs, pass: fs.pass, consumed: map[*binding]diag.Pos{}, clo: cc,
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
		cc.captureAll(in, free)
		var params []*binding
		for i, p := range cs.Params {
			b := in.bind(p.Name, p.Ty, p.Borrow, e.Params[i].Pos)
			b.lent = p.Borrow
			in.recordParam(b)
			params = append(params, b)
		}
		in.params = params // an early '?' (try.go) returns from the closure
		checkJumps(e.Body, false, false)
		var want expect
		if !inferRet {
			want = wantVal(cs.RetTy)
		}
		in.recovering(e.Body, nil, func() { body = in.inferExpect(e.Body, want) })
		in.stateKept(resultPos(e.Body), "this call")
		in.assumePosts()
		if !inferRet && !hasErr(body) && in.dead != jumped {
			in.recovering(nil, nil, func() { in.checkReturn(body, e.Body) })
		}
		for _, b := range params {
			if in.mustUse(b) && in.dead == alive {
				in.report(in.c.archLinear(paramLeakErr(b), b.ty))
			}
		}
		if kind == "once" && in.dead == alive {
			for _, b := range cc.list {
				if in.mustUse(b) {
					in.report(diag.Errorf(resultPos(e.Body), "the 'once fn' closure owns the %s '%s' it captured, but does not use it up", kindWord(b.ty), b.name).
						Note("a 'once fn' gets what it captured when it is called: free(%s), return it or pass it on in the body", b.name))
				}
			}
		}
	}()
	if kind == "auto" {
		kind = ""
		for _, b := range cc.list {
			if !fs.c.inlineCap(b.ty) {
				kind = "own"
			}
		}
		if capWords(cc.list) > maxCaptures {
			kind = "own"
		}
	}
	if kind == "own" && cc.keepsState() {
		if err := cc.reentryErr(fs, cs); err != nil {
			in.errs = append(in.errs, err)
		}
	}
	if w := capWords(cc.list); kind == "" && w > maxCaptures {
		var names []string
		for _, b := range cc.list {
			names = append(names, "'"+b.name+"'")
		}
		in.errs = append(in.errs, diag.Errorf(e.Pos, "this closure captures %d values (%s)%s, but a copyable 'fn' holds at most %d words", len(cc.list), strings.Join(names, ", "), tupWords(w, len(cc.list)), maxCaptures).
			Note("compute fewer values before it (like 'let base = a * k + b;' to capture 'base' alone), pass some as parameters, or expect an 'own fn', which keeps any number on the heap"))
	}
	e.Kind = kind
	e.Captures = nil
	for _, b := range cc.list {
		e.Captures = append(e.Captures, syntax.Capture{Name: b.name, RT: rtOf(b.ty), Move: cc.src[b] != nil, Mut: b.mutable || cc.state[b]})
	}
	// Linear values move into the closure when it is built.
	for _, b := range cc.list {
		if ob := cc.src[b]; ob != nil {
			if _, poisoned := b.ty.(TyErr); !poisoned {
				fs.notBorrowed(ob, e.Pos, "captured")
				fs.consumed[ob] = e.Pos
			}
		}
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
		return one(&syntax.TFloat{W32: t.W32})
	case TyU64:
		return one(&syntax.TU64{})
	case TyI128:
		return one(&syntax.TI128{})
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
		case syntax.RFloat, syntax.RF32:
			el = &syntax.TFloat{W32: t.Elem.Kind == syntax.RF32}
		case syntax.RU64:
			el = &syntax.TU64{}
		case syntax.RI128:
			el = &syntax.TI128{}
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
	if ft.kind() == "once" {
		throw(diag.Errorf(e.Pos, "'%s' is a 'once fn', which its call uses up, so it cannot be called in place in a field", what).
			Note("take the record apart in its impl (let %s { %s } = %s;) and call the value you get", e.Field.X.Info().RT.Name, e.Field.Field, describe(e.Field.X)))
	}
	e.Indirect = ft.rt
	return ft
}

// fnConverts reports whether a value of function type f may be used
// where one of type w is expected: the same type but for the kind, in
// a direction that gives the value no use it did not have. A copyable
// 'fn' may be called any number of times and owns nothing, so it fits
// an 'own fn' (called through borrows, freed once) and a 'once fn'
// (called once); an 'own fn' fits a 'once fn' (its one call then drops
// what it owns). The other directions would copy a linear value or
// call a 'once fn' twice. cgen boxes the value (Node.FnConv).
func fnConverts(f, w TyFn) bool {
	fk, wk := f.kind(), w.kind()
	if fk == wk || wk == "" || fk == "once" {
		return false
	}
	return strings.TrimPrefix(f.key, syntax.FnKindPrefix(fk)) == strings.TrimPrefix(w.key, syntax.FnKindPrefix(wk))
}

// fnKindNote explains a mismatch between function types of different
// kinds (copyable 'fn', 'own fn', 'once fn').
func fnKindNote(got, want TyFn) string {
	if got.kind() == "once" {
		return "a 'once fn' is called at most once, so it fits no other kind; expect a 'once fn' there"
	}
	if got.kind() != "" && want.kind() == "" {
		return "the value is linear: a closure that captures linear values, function values, enums with payloads or more than four words of values owns them; write the closure where the value is expected (it then gets that type and must fit it), or expect an 'own fn'"
	}
	return fmt.Sprintf("a function value keeps its kind ('fn', 'own fn' or 'once fn'); write the closure where the value is expected, so it gets the type %s", want.text)
}

// closureNote is the note of a failed 'ensures' in a closure body.
func (fs *fstate) closureNote() string {
	return fmt.Sprintf("the closure's type %s promises it for every call", fs.clo.ty.text)
}
