package check

import (
	"runtime"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Error recovery. A structural error (a type mismatch, an unknown name,
// a wrong arity, ...) is a panic raised by errf/throw. Each statement of
// a block, each block result and the body itself are checked under
// recovering, which catches the panic, reports the error and puts the
// state back to a consistent point, so checking goes on with the next
// statement. To keep follow-on errors out:
//
//   - names the failed statement would have bound get the poison type
//     TyErr, which every check accepts silently;
//   - linear values it mentions become lenient: no use-after-move or
//     leak errors for them (the statement may have used them up);
//   - vars and arrays it may assign are havocked to fresh poison values;
//   - a structural error raised after a poisoned value was touched
//     (fs.taint moved) is a consequence of an earlier one and is dropped,
//     and a failed proof whose goal depends on a poison variable (through
//     the path facts) is not reported.
//
// Linearity errors and unknown names are reported where they are found
// (fs.report) and checking continues in the same statement.

// TyErr is the type of a value whose checking failed. It is compatible
// with everything and never causes an error itself.
type TyErr struct{}

func (TyErr) isTy() {}

func hasErr(t Ty) bool {
	switch t := t.(type) {
	case TyErr:
		return true
	case TyTup:
		for _, e := range t.Elems {
			if hasErr(e) {
				return true
			}
		}
	}
	return false
}

// report records an error found in a body and goes on; it reports
// whether the error is new (not a duplicate). At MaxErrors it stops the
// declaration.
func (fs *fstate) report(e *diag.Error) bool {
	for _, old := range fs.errs {
		if old.Pos == e.Pos && old.Msg == e.Msg {
			return false
		}
	}
	fs.errs = append(fs.errs, e)
	if e.Warning {
		return true // warnings do not count towards the limit
	}
	n := 0
	for _, old := range fs.errs {
		if !old.Warning {
			n++
		}
	}
	if fs.c.info != nil && fs.c.info.first {
		panic(tooMany{}) // mutation.go: the first one settles it
	}
	if n >= MaxErrors {
		e.Note("stopped checking '%s' after %d errors", fs.sig.Decl.Name, MaxErrors)
		panic(tooMany{})
	}
	return true
}

// recoverState is what recovering puts back after a failed statement.
type recoverState struct {
	hyps     int
	scope    *scope
	loop     *loopCtx
	dead     deadKind
	erased   int
	spawning bool
	taint    int
}

// boundName is a name a statement binds, poisoned if it fails.
type boundName struct {
	name    string
	pos     diag.Pos
	mutable bool
}

// boundBy lists the names a statement introduces.
func boundBy(s syntax.Stmt) []boundName {
	switch s := s.(type) {
	case *syntax.LetS:
		return []boundName{{s.Name, s.Pos, false}}
	case *syntax.VarS:
		return []boundName{{s.Name, s.Pos, true}}
	case *syntax.LetTupS:
		out := make([]boundName, len(s.Names))
		for i, n := range s.Names {
			out[i] = boundName{n, s.NamePos[i], false}
		}
		for _, sub := range s.Sub {
			if sub != nil {
				out = append(out, boundBy(sub)...)
			}
		}
		return out
	case *syntax.LetRecS:
		out := make([]boundName, len(s.Fields))
		for i, f := range s.Fields {
			out[i] = boundName{f.Name, f.Pos, false}
		}
		return out
	}
	return nil
}

// recovering runs f, which checks node (nil: nothing to poison). On a
// structural error it reports it (unless it follows from an earlier
// error), restores the state and poisons what node would have bound or
// changed. It reports whether f finished.
func (fs *fstate) recovering(node syntax.Expr, binds []boundName, f func()) (ok bool) {
	st := recoverState{len(fs.hyps), fs.scope, fs.loop, fs.dead, fs.erased, fs.spawning, fs.taint}
	defer func() {
		r := recover()
		if r == nil {
			return
		}
		var err *diag.Error
		switch x := r.(type) {
		case fail:
			err = x.err
		case runtime.Error:
			// A checker bug reached through a poison value: treat it as a
			// consequence of the earlier error. Anything else is a real bug.
			if fs.taint == st.taint {
				panic(r)
			}
		default:
			panic(r) // tooMany, or not ours
		}
		cascade := fs.taint > st.taint
		if len(fs.hyps) > st.hyps {
			fs.hyps = fs.hyps[:st.hyps]
		}
		fs.scope, fs.loop, fs.dead, fs.erased, fs.spawning = st.scope, st.loop, st.dead, st.erased, st.spawning
		fs.taint++
		fs.poisonAfter(node, binds)
		if !cascade && err != nil {
			fs.report(err)
		}
		ok = false
	}()
	f()
	return true
}

// poisonAfter makes the effects of a failed node harmless: linear values
// it mentions become lenient, the vars and arrays it may assign get
// fresh poison values, and the names it binds get TyErr.
func (fs *fstate) poisonAfter(node syntax.Expr, binds []boundName) {
	if node != nil {
		fs.lenientIn(node)
		fs.markIters(node)
		assigned, re := map[string]bool{}, map[string]bool{}
		fs.c.assignedIn(node, assigned)
		reassignedIn(node, re)
		fw := map[string]map[string]bool{}
		fieldWritesIn(node, fw)
		mark := len(fs.vars)
		rw := map[string]bool{}
		fs.c.rowWritesIn(node, rw)
		fs.fnValueWritesIn(node, assigned, rw)
		for _, b := range fs.mutables() {
			if assigned[b.name] {
				fs.havoc(b, re[b.name] || fw[b.name] != nil) // a field write may have changed indices
			} else if rw[b.name] {
				fs.havocRows(b, nil) // rows.go
			}
		}
		for _, v := range fs.vars[mark:] {
			fs.markPoison(v)
		}
	}
	for _, x := range binds {
		b := fs.bind(x.name, TyErr{}, false, x.pos)
		b.mutable = x.mutable
	}
}

// lenientIn makes every live linear value that node mentions lenient.
func (fs *fstate) lenientIn(node syntax.Expr) {
	names := map[string]bool{}
	fs.c.assignedIn(node, names)
	walkExpr(node, func(x syntax.Expr) {
		if v, ok := x.(*syntax.VarE); ok {
			names[v.Name] = true
		}
	})
	for name := range names {
		if b := fs.lookupOwn(name); b != nil && isLinear(b.ty) {
			fs.setLenient(b)
		}
	}
}

func (fs *fstate) setLenient(b *binding) {
	if fs.lenient == nil {
		fs.lenient = map[*binding]bool{}
	}
	fs.lenient[b] = true
}

// mustUse reports whether a linear binding still has to be used up: not
// when an earlier error may have used it up already.
func (fs *fstate) mustUse(b *binding) bool {
	if !b.linear() || fs.lenient[b] {
		return false
	}
	_, gone := fs.consumed[b]
	return !gone
}

func (fs *fstate) markPoison(v *static.Var) {
	if fs.poison == nil {
		fs.poison = map[string]bool{}
	}
	fs.poison[v.ID] = true
}

// errCount counts the errors reported so far (not warnings).
func (fs *fstate) errCount() int {
	n := 0
	for _, e := range fs.errs {
		if !e.Warning {
			n++
		}
	}
	return n
}

// lenientAfter makes b, just bound by a 'let', lenient when computing
// its value reported an error (since errCount was before): a call that
// failed a check would otherwise also report its result as leaked, ahead
// of (and in place of attention to) the call's own error. The leak is
// reported once the call is fixed.
func (fs *fstate) lenientAfter(before int, b *binding) {
	if b != nil && isLinear(b.ty) && fs.errCount() > before {
		fs.setLenient(b)
	}
}

// poisonVar is a fresh variable standing for a value whose checking
// failed. Goals that depend on it are not reported.
func (fs *fstate) poisonVar(s static.Sort) *static.Var {
	v := fs.fresh("", s)
	fs.markPoison(v)
	return v
}

// poisonLike is a value of t's shape with poison indices, standing for
// an erroneous argument where a t is expected.
func (fs *fstate) poisonLike(t Ty) Ty { return likeTy(t, fs.poisonVar) }

// likeTy is a value of t's shape whose indices come from fresh.
func likeTy(t Ty, fresh func(static.Sort) *static.Var) Ty {
	switch t := t.(type) {
	case TyInt:
		return TyInt{Idx: fresh(static.SInt)}
	case TyBool:
		return TyBool{fresh(static.SBool)}
	case TyFloat:
		return TyFloat{fresh(floatSort(t.W32)), t.W32}
	case TyU64:
		return TyU64{fresh(static.SInt)}
	case TyI128:
		return TyI128{fresh(static.SInt)}
	case TyData:
		return TyData{Idx: fresh(t.Idx.Sort())}
	case TyArr:
		a := TyArr{Elem: t.Elem, Len: fresh(static.SInt)}
		if t.Data != nil {
			a.Data = fresh(t.Data.Sort())
		}
		return a
	case TyRec:
		idx := make([]static.Term, len(t.Idx))
		for i, x := range t.Idx {
			idx[i] = fresh(x.Sort())
		}
		return TyRec{t.Name, idx, t.Copy}
	case TyEnum:
		idx := make([]static.Term, len(t.Idx))
		for i, x := range t.Idx {
			idx[i] = fresh(x.Sort())
		}
		return TyEnum{t.Name, idx, t.Lin}
	case TyChan:
		if t.Count != nil {
			t.Count = fresh(static.SInt)
		}
		return t
	case TyTup:
		es := make([]Ty, len(t.Elems))
		for i, x := range t.Elems {
			es[i] = likeTy(x, fresh)
		}
		return TyTup{es}
	}
	return t
}

// dependsOnPoison reports whether goal mentions a poison variable, or a
// variable that the path facts tie to one.
func (fs *fstate) dependsOnPoison(goal static.Term) bool {
	if len(fs.poison) == 0 {
		return false
	}
	for id := range fs.reachable(goal) {
		if fs.poison[id] {
			return true
		}
	}
	return false
}

// reachable gives the variables of goal and those that a chain of path
// facts ties to them.
func (fs *fstate) reachable(goal static.Term) map[string]*static.Var {
	reach := map[string]*static.Var{}
	static.FreeVars(goal, reach)
	hv := make([]map[string]*static.Var, len(fs.hyps))
	for i, h := range fs.hyps {
		hv[i] = map[string]*static.Var{}
		static.FreeVars(h, hv[i])
	}
	used := make([]bool, len(fs.hyps))
	for changed := true; changed; {
		changed = false
		for i, vs := range hv {
			if used[i] {
				continue
			}
			for id := range vs {
				if _, ok := reach[id]; ok {
					used[i], changed = true, true
					break
				}
			}
			if used[i] {
				for id, v := range vs {
					reach[id] = v
				}
			}
		}
	}
	return reach
}

// unknownName reports an unknown variable or function once per name and
// stands for it with an erroneous value.
func (fs *fstate) unknownName(pos diag.Pos, kind, name string, ask *diag.Ask) Ty {
	fs.taint++
	if fs.unknown == nil {
		fs.unknown = map[string]bool{}
	}
	if key := kind + " " + name; !fs.unknown[key] {
		fs.unknown[key] = true
		err := diag.Errorf(pos, "unknown %s '%s'", kind, name)
		err.Ask = ask
		fs.report(err)
	}
	return TyErr{}
}

// usedUpErr explains a use of a linear value that is gone.
func usedUpErr(pos diag.Pos, name string, at diag.Pos) *diag.Error {
	return diag.Errorf(pos, "'%s' was already used up at line %d:%d", name, at.Line, at.Col).
		Note("arrays, texts, files, records and recursive enums are linear: once freed, closed, matched, returned or passed by value, they are gone")
}
