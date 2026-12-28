package check

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Mutable locals are checked in SSA style: a 'var' binding's type is
// the type of its current value, so an assignment just gives it a new
// index. Joins (if, match) merge the values per path, and a loop forgets
// ("havocs") every var it assigns, keeping only its invariant.

func varElem(t Ty) bool {
	switch t.(type) {
	case TyInt, TyBool, TyStr, TyFloat, TyU64, TyArr, TyRec, TyFn, TyChan, TyI128:
		return true // records, arrays and endpoints stay linear in a 'var'
	case TyEnum:
		return true // a linear one (a list) stays linear, like an array
	case TyTup:
		return true // reassigned whole; linear if a part is (tuples.go)
	}
	return false
}

// borrowedSource returns the binding e names if it is a borrowed linear
// enum lent by the caller: a '&' parameter, a field bound by matching
// one, or a 'var' that borrows. All of them point into values the
// caller owns for the whole call, so a 'var' set from one never dangles
// (nothing in the call can free them).
func (fs *fstate) borrowedSource(e syntax.Expr) *binding {
	if v, ok := e.(*syntax.VarE); ok {
		if b := fs.lookupBinding(v.Name); b != nil && b.borrowed && b.lent {
			if t, ok := b.ty.(TyEnum); ok && t.Lin {
				return b
			}
		}
	}
	return nil
}

// borrowVal reads a borrowed linear enum without moving it.
func (fs *fstate) borrowVal(e syntax.Expr) Ty {
	v := e.(*syntax.VarE)
	b := fs.use(v)
	v.RT = rtOf(b.ty)
	return b.ty
}

func (fs *fstate) varStmt(s *syntax.VarS) {
	mark := len(fs.vars)
	var t Ty
	src := fs.borrowedSource(s.Val)
	borrows := src != nil
	if borrows {
		t = fs.borrowVal(s.Val)
	} else {
		t = fs.inferExpect(s.Val, fs.annotExpect(&s.Ty))
	}
	if !varElem(t) {
		throw(diag.Errorf(s.Val.Info().Pos, "a 'var' holds an int, bool, str, float, enum, array, record, tuple, channel endpoint or function value, not %s", shape(t)))
	}
	var nat *syntax.TNat
	if s.Ty != nil {
		if _, isArr := t.(TyArr); isArr {
			throw(diag.Errorf(s.Pos, "a 'var' array cannot have a type annotation: its length may change").
				Note("constrain len(%s) with a loop invariant or an 'assert' instead", s.Name))
		}
		fs.checkAnnot(&syntax.LetS{Pos: s.Pos, Name: s.Name, Ty: s.Ty, Val: s.Val}, t)
		nat, _ = s.Ty.(*syntax.TNat)
		t = coerceAnnot(s.Ty, s.Val, t) // var h: u64 = 0;
	} else if ti, ok := t.(TyInt); ok && ti.Fixed != "" {
		// 'var m = a[0]' with a: arr(u8): m is a u8, so its range is
		// proved at each assignment and known after a loop havocs it.
		nat = &syntax.TNat{Pos: s.Pos, Fixed: ti.Fixed}
	}
	fs.letBind(s.Name, t, s.Pos, mark)
	b := fs.scope.b
	b.mutable, b.nat, b.borrowed, b.lent = true, nat, borrows, borrows
	b.natInferred = s.Ty == nil && nat != nil
	if borrows {
		b.loan = src.loan
	}
}

func (fs *fstate) assign(s *syntax.AssignS) {
	b := fs.lookupBinding(s.Name)
	if b == nil {
		errf(s.Pos, "unknown variable '%s'", s.Name)
	}
	if fs.erased > 0 {
		errf(s.Pos, "erased code (an assert or a lemma argument) cannot assign to '%s': it never runs", s.Name)
	}
	if b.captured && !b.mutable {
		throw(diag.Errorf(s.Pos, "'%s' cannot be assigned in the closure: the closure has its own copy of it", s.Name).
			Note("a closure captures the value '%s' has where the closure is written; to change '%s', return the new value from the closure and assign it outside", s.Name, s.Name))
	}
	if b.ghost && b.mutable {
		throw(diag.Errorf(s.Pos, "'%s' is a ghost var: assign it with 'ghost %s = ...;'", s.Name, s.Name).
			Note("the 'ghost' marks the assignment as erased: it is checked like an assert and has no code"))
	}
	if b.ghost {
		throw(diag.Errorf(s.Pos, "'%s' cannot be assigned: it is a ghost, a name for one value", s.Name).
			Note("declare it with 'ghost var %s = ...;' and change it with 'ghost %s = ...;', or bind a new ghost: 'ghost let %s2 = ...;'", s.Name, s.Name, s.Name))
	}
	if b.counter {
		throw(diag.Errorf(s.Pos, "'%s' cannot be assigned: it is the counter of a 'for' loop, which steps it by itself", s.Name).
			Note("use a 'while' loop to step it another way, or copy it first: 'var j = %s;'", s.Name))
	}
	if !b.mutable {
		throw(diag.Errorf(s.Pos, "'%s' cannot be assigned: it was bound with 'let'", s.Name).
			Note("declare it with 'var %s = ...' to make it mutable", s.Name))
	}
	fs.notBorrowed(b, s.Pos, "assigned") // localborrow.go
	if fs.par != nil && fs.par.reds[b] != nil {
		fs.reduceAssign(fs.par.reds[b], s) // reduce.go
		return
	}
	fs.parAssign(b, s.Pos) // parallel.go
	mark := len(fs.vars)
	var t Ty
	if b.borrowed {
		src := fs.borrowedSource(s.Val)
		if src == nil {
			throw(diag.Errorf(s.Val.Info().Pos, "'%s' borrows a %s, so it can only be set to another borrowed %s", s.Name, kindWord(b.ty), kindWord(b.ty)).
				Note("a borrowed value is a '&' parameter, a field bound by matching one, or a 'var' that borrows; keep owned values in another 'var'"))
		}
		if src.loan != nil && src.loan != b.loan {
			throw(diag.Errorf(s.Val.Info().Pos, "'%s' points into '%s', which a 'for' loop borrows only while it runs, so '%s' (declared outside that loop) cannot keep it", src.name, src.loan.name, s.Name).
				Note("'%s' could still point into '%s' after the loop frees or moves it; declare the 'var' inside the loop, or borrow '%s' with a '&' parameter", s.Name, src.loan.name, src.loan.name))
		}
		t = fs.borrowVal(s.Val)
	} else {
		t = fs.inferTy(s.Val, b.ty)
	}
	if _, poisoned := b.ty.(TyErr); poisoned {
		b.ty = fs.named(s.Name, t, mark) // its 'var' failed: this is its type now
		fs.assigns++
		return
	}
	t = coerceWide(b.ty, s.Val, t) // h = 0;
	if shape(t) != shape(b.ty) {
		err := diag.Errorf(s.Val.Info().Pos, "cannot assign %s to '%s', which holds %s", shape(t), s.Name, shape(b.ty))
		if isU64(b.ty) || isU64(t) {
			err.Note("ints and u64 values do not mix implicitly: convert with to_u64(x) or to_int(x)")
		} else if isI128(b.ty) || isI128(t) {
			err.Note(i128Mix + "convert with to_i128(x) or to_int(x)")
		}
		throw(err)
	}
	if f, ok := b.ty.(TyFn); ok && t.(TyFn).key != f.key {
		errf(s.Val.Info().Pos, "cannot assign %s to '%s', which holds %s", fs.c.typeText(t), s.Name, fs.c.typeText(b.ty))
	}
	if b.nat != nil && b.nat.Fixed == "" {
		fs.prove(static.Bin(">=", t.(TyInt).Idx, static.Int(0)), s.Val.Info().Pos,
			fmt.Sprintf("'%s' is declared nat but may become negative", s.Name))
	} else if b.nat != nil {
		w := b.nat.Fixed
		if b.natInferred {
			fs.proveFit(natRange(b.nat, t.(TyInt).Idx), s.Val, w, s.Val.Info().Pos,
				fmt.Sprintf("'%s' is a %s (from its initial value) but the new value may not fit in %s", s.Name, w, rangeText(w)),
				fmt.Sprintf("bound it, reduce it on purpose with wrap_%s(x), or declare 'var %s: int = ...' to hold any int", w, s.Name))
		} else {
			fs.proveFit(natRange(b.nat, t.(TyInt).Idx), s.Val, w, s.Val.Info().Pos,
				fmt.Sprintf("'%s' is declared %s but the new value may not fit in %s", s.Name, w, rangeText(w)),
				fmt.Sprintf("bound it, or reduce it on purpose with wrap_%s(x)", w))
		}
	}
	if b.linear() {
		// A var array (or list) owns its value: the old one must be gone
		// (freed, matched or moved, possibly by the right side) before a
		// new one comes in.
		if fs.mustUse(b) {
			e := diag.Errorf(s.Pos, "assigning to '%s' would leak the %s it holds", s.Name, kindWord(b.ty))
			if _, isArr := b.ty.(TyArr); isArr {
				e.Note("free(%s) or pass it on first, e.g. 'free(%s); %s = ...;' or '%s = grow(%s);'", s.Name, s.Name, s.Name, s.Name, s.Name)
			} else if ch, isChan := b.ty.(TyChan); isChan && ch.Task {
				e.Note("join(%s) first, e.g. 'let r = join(%s); %s = spawn f(r);'", s.Name, s.Name, s.Name)
			} else if _, isChan := b.ty.(TyChan); isChan {
				e.Note("close(%s) or pass it on first, e.g. 'close(%s); %s = ...;' or '%s = put(%s);'", s.Name, s.Name, s.Name, s.Name, s.Name)
			} else if _, isTup := b.ty.(TyTup); isTup {
				e.Note("take it apart first: 'let (a, b) = %s;', then use up its linear parts", s.Name)
			} else if _, isRec := b.ty.(TyRec); isRec {
				e.Note("free(%s) or pass it on first, e.g. '%s = update(%s);'", s.Name, s.Name, s.Name)
			} else {
				e.Note("use it up first: 'match %s { ... }' takes it apart, free(%s) drops it", s.Name, s.Name)
			}
			fs.report(e)
		}
		delete(fs.consumed, b)
		if fs.refilled == nil {
			fs.refilled = map[*binding]diag.Pos{}
		}
		fs.refilled[b] = s.Pos
	}
	b.ty = fs.named(s.Name, t, mark)
	fs.assigns++
}

// visibleIn lists the bindings the code in scope sc can name, innermost
// first: the locals, then what a closure's body captured.
func (fs *fstate) visibleIn(sc *scope) []*binding {
	var out []*binding
	seen := map[string]bool{}
	add := func(name string, b *binding) {
		if !seen[name] { // else shadowed
			seen[name] = true
			out = append(out, b)
		}
	}
	for s := sc; s != nil; s = s.up {
		add(s.name, s.b)
	}
	if fs.clo != nil {
		for _, b := range fs.clo.list {
			add(b.name, b)
		}
	}
	return out
}

// mutables lists the bindings in scope whose type may change (a closure's
// captured state included), innermost first.
func (fs *fstate) mutables() []*binding {
	var out []*binding
	for _, b := range fs.visibleIn(fs.scope) {
		ch, isChan := b.ty.(TyChan)
		_, isTup := b.ty.(TyTup)
		if b.mutable || isTup || fs.hasContents(b.ty) || (isChan && ch.Count != nil) || fs.reindexable(b) {
			out = append(out, b) // arrays and records: their contents change by writes; counted endpoints: their counts; owned records: indices by field writes
		}
	}
	return out
}

// reindexable says whether b is an owned record with indices: a write
// into one of its fields may change them (fieldwrite.go).
func (fs *fstate) reindexable(b *binding) bool {
	r, ok := b.ty.(TyRec)
	return ok && !b.borrowed && len(fs.c.recs.at(r.Name).Params) > 0
}

// assignedIn collects the names assigned anywhere inside e: vars, and
// arrays written to directly or by a call that may write them.
func (c *checker) assignedIn(e syntax.Expr, out map[string]bool) {
	walkWrites(e, func(x syntax.Expr) {
		switch x := x.(type) {
		case *syntax.BlockE:
			for _, s := range x.Stmts {
				switch s := s.(type) {
				case *syntax.AssignS:
					out[s.Name] = true
				case *syntax.AssignIdxS:
					if v := rootVar(s.Arr); v != nil && !deepPlace(s.Arr) {
						out[v.Name] = true // a write into a row changes nothing tracked (rows.go)
					}
				case *syntax.AssignFieldS:
					if v := rootVar(s.Place); v != nil && !deepPlace(s.Place) {
						out[v.Name] = true // 'a[i].x = v' changes no length (rowWritesIn)
					}
				}
			}
		case *syntax.CallE:
			if n := chanOpTarget(x); n != "" {
				out[n] = true // a counted endpoint gets a new count
			}
			if (x.Name == "try_set" || x.Name == "replace") && len(x.Args) > 0 && !deepPlace(x.Args[0]) {
				// replace changes the rows' lengths of an array of arrays (rows.go)
				if v := rootVar(x.Args[0]); v != nil {
					out[v.Name] = true
				}
			}
			w := callWrites(c.dataWrites, x, baseName)
			for j, a := range x.Args {
				if v := rootVar(a); v != nil && j < len(w) && w[j] && !deepPlace(a) {
					out[v.Name] = true
				}
			}
		}
	})
}

// baseName is the name of the generic function an instance comes from.
func baseName(n string) string {
	if i := strings.IndexByte(n, '['); i >= 0 {
		return n[:i]
	}
	return n
}

// writes reports whether d may write to the array it borrows as
// parameter i.
func (c *checker) writes(d *syntax.FnDecl, i int) bool {
	if d.Name == fnDeclName {
		// A function type: any function may stand behind it, so it may
		// write every array or record it borrows (fnval.go).
		_, ref := d.Params[i].Ty.(*syntax.TRef)
		return ref
	}
	w := c.writeSets[baseName(d.Name)]
	return i < len(w) && w[i]
}

// writesData reports whether d may change the tracked contents of the
// array or record it borrows as parameter i: then the parameter gets a
// Post (sig.go). Writes into elements of an array do not count (rows.go).
func (c *checker) writesData(d *syntax.FnDecl, i int) bool {
	if d.Name == fnDeclName {
		return c.writes(d, i)
	}
	w := c.dataWrites[baseName(d.Name)]
	return i < len(w) && w[i]
}

// computeWrites finds, for every function, which borrowed array or
// record parameters it may write: directly (a[i] = v, p.items[i] = v)
// or by passing them (or a field of them) to a function that may write
// them. It iterates to a fixed point, so recursion is handled.
//
// The impls of a trait method ('hash[int]', 'hash[point]') share one
// entry, the method's name: a call 'hash(x)' may reach any of them, and
// each of them, like the trait's own contract, is taken to write what
// any of them writes (traits.go).
//
// With contents set it finds only the writes that may change tracked
// contents: a write into an element of an array (a[i][j] = v, or a[i]
// passed to a writing function) leaves them as they were (rows.go), so
// it does not count. An extern fn has no body: its 'writes' clause is
// where the fixed point starts, with the built-ins of builtinWrites. That
// set decides the Post of a borrowed parameter.
func computeWrites(decls []*syntax.FnDecl, contents bool) map[string][]bool {
	deep := func(e syntax.Expr) bool { return contents && deepPlace(e) }
	out := map[string][]bool{}
	for n, w := range builtinWrites { // binio.go
		out[n] = w
	}
	for _, d := range decls {
		if k := baseName(d.Name); len(out[k]) < len(d.Params) {
			out[k] = append(out[k], make([]bool, len(d.Params)-len(out[k]))...)
		}
		// C code is not seen: an extern fn says what it writes (ffi.go).
		for _, w := range d.Writes {
			for i, p := range d.Params {
				if p.Name == w.Name {
					out[baseName(d.Name)][i] = true
				}
			}
		}
	}
	borrowedArr := func(p syntax.Param) bool {
		r, ok := p.Ty.(*syntax.TRef)
		if !ok {
			return false
		}
		switch r.Inner.(type) {
		case *syntax.TArr, *syntax.TNamed, *syntax.TTuple:
			return true
		}
		return false
	}
	for changed := true; changed; {
		changed = false
		for _, d := range decls {
			if d.Body == nil {
				continue
			}
			index := map[string]int{}
			for i, p := range d.Params {
				if borrowedArr(p) {
					index[p.Name] = i
				}
			}
			// A call through a local may be through a function value, and one
			// through a field ('h.cb(a)') is: either may write every
			// argument it borrows.
			locals := syntax.DeclLocals(d)
			mark := func(name string) {
				if i, ok := index[name]; ok && !out[baseName(d.Name)][i] {
					out[baseName(d.Name)][i] = true
					changed = true
				}
			}
			walkWrites(d.Body, func(x syntax.Expr) {
				switch x := x.(type) {
				case *syntax.BlockE:
					for _, s := range x.Stmts {
						if a, ok := s.(*syntax.AssignIdxS); ok && !deep(a.Arr) {
							if v := rootVar(a.Arr); v != nil {
								mark(v.Name)
							}
						}
						if a, ok := s.(*syntax.AssignFieldS); ok && !deep(a.Place) {
							if v := rootVar(a.Place); v != nil {
								mark(v.Name) // a[i].price = v, r.id = v
							}
						}
					}
				case *syntax.CallE:
					if (x.Name == "replace" || x.Name == "try_set") && len(x.Args) > 0 {
						if v := rootVar(x.Args[0]); v != nil {
							mark(v.Name) // replace(a, i, v) and try_set(a, i, v) write a
						}
					}
					w := callWrites(out, x, sameName)
					for j, a := range x.Args {
						if v := rootVar(a); v != nil && !deep(a) && (x.Field == nil && j < len(w) && w[j] || x.Field != nil || locals[x.Name]) {
							mark(v.Name)
						}
					}
				}
			})
		}
	}
	return out
}

// havoc replaces a var's value by an arbitrary one of the same type
// (for an array: its contents, and its length when the var is
// reassigned; for an enum: its indices, named like 'cur.n', with the
// enum's invariant).
func (fs *fstate) havoc(b *binding, reassigned bool) {
	fs.havocKeep(b, reassigned, nil)
}

// havocKeep is havoc, except that a record that is not reassigned keeps
// the scalar slots that ws says nothing may write (floatslot.go; ws nil:
// every slot is forgotten).
func (fs *fstate) havocKeep(b *binding, reassigned bool, ws *slotWrites) {
	if _, poisoned := b.ty.(TyErr); poisoned {
		return
	}
	if t, ok := b.ty.(TyEnum); ok {
		def := fs.c.enums.at(t.Name)
		idx := make([]static.Term, len(def.Params))
		for i, p := range def.Params {
			display := b.name
			if !def.Tagged || i > 0 { // a tagged enum's tag is shown as the name
				display = subDisplay(b.name, p.Display)
			}
			v := fs.fresh(display, p.S)
			v.Names = p.Names
			idx[i] = v
		}
		t.Idx = idx
		for _, h := range fs.c.tyInvariants(t) {
			fs.assume(h)
		}
		b.ty = t
		return
	}
	if r, ok := b.ty.(TyRec); ok {
		// Unless a 'var' record is reassigned, only the contents of its
		// arrays change; the record satisfies its invariant after every
		// write (see slots.go). A reassigned one gets fresh indices too.
		def := fs.c.recs.at(r.Name)
		idx := append([]static.Term(nil), r.Idx...)
		if reassigned {
			for i, p := range def.Params {
				v := fs.fresh(subDisplay(b.name, p.Display), p.S)
				v.Names = p.Names
				idx[i] = v
			}
		}
		for _, q := range def.Paths {
			j := def.Slots[q]
			if !reassigned && ws != nil && !ws.may(b.name, q) {
				continue // a field the loop never writes
			}
			v := fs.fresh(b.name+"."+slotShown(def, q), idx[j].Sort())
			v.Names = def.Params[j].Names
			if !reassigned && ws != nil && writtenInside(v.S) {
				n := fs.c.slotLen(def, r.Idx, strings.Split(q, "."))
				if _, inside := elemPaths(ws.paths[b.name], q); inside && v.S.Is2D() {
					fs.assume(keepLens(v, idx[j], n))
				}
				fs.keepPaths(v, idx[j], n, ws.paths[b.name], q)
			}
			idx[j] = v
		}
		r.Idx = idx
		for _, h := range fs.c.tyInvariants(r) {
			fs.assume(h)
		}
		b.ty = r
		return
	}
	if a, ok := b.ty.(TyArr); ok {
		if reassigned {
			n := fs.fresh("len("+b.name+")", static.SInt)
			fs.assume(static.Bin(">=", n, static.Int(0)))
			a.Len = n
		}
		if a.Data != nil {
			v := fs.fresh(b.name, a.Data.Sort())
			fs.c.markElems(v, a.Elem)
			a.Data = v
		}
		b.ty = a
		return
	}
	if ch, ok := b.ty.(TyChan); ok {
		if ch.Count != nil {
			n := fs.fresh("len("+b.name+")", static.SInt)
			fs.assume(static.Bin(">=", n, static.Int(0)))
			ch.Count = n
		}
		ch.Res = nil // a task var may hold another task by now (task.go)
		b.ty = ch
		return
	}
	if _, ok := b.ty.(TyFn); ok {
		return // a function value carries no indices: its type stays
	}
	if t, ok := b.ty.(TyTup); ok {
		b.ty = fs.havocTuple(b.name, t) // tuples.go
		return
	}
	if d, ok := b.ty.(TyData); ok {
		var n static.Term
		if d.Len != nil { // a ghost var's length changes with it
			n = fs.fresh("len("+b.name+")", static.SInt)
			fs.assume(static.Bin(">=", n, static.Int(0)))
		}
		b.ty = TyData{Idx: fs.fresh(b.name, d.Idx.Sort()), Len: n} // a ghost var's contents
		return
	}
	el, _ := elemOfTy(b.ty)
	b.ty = fs.elemValue(el, b.name)
	if b.nat != nil {
		fs.assume(natRange(b.nat, b.ty.(TyInt).Idx))
	}
}

// reassignedIn collects the vars given a new value ('x = e') inside e.
func reassignedIn(e syntax.Expr, out map[string]bool) {
	walkExpr(e, func(x syntax.Expr) {
		if b, ok := x.(*syntax.BlockE); ok {
			for _, s := range b.Stmts {
				if a, ok := s.(*syntax.AssignS); ok {
					out[a.Name] = true
				}
			}
		}
	})
}

// loopCtx is the loop whose body is being checked: what 'break' and
// 'continue' need to record their state or to finish an iteration.
type loopCtx struct {
	muts  []*binding            // the vars (and written arrays) in scope at the loop
	start map[*binding]diag.Pos // what was used up when the loop was reached
	scope *scope                // the scope outside the body
	mark  int                   // len(fs.hyps) before the iteration's own facts
	exits []exitState           // one per 'break'
	outer *loopCtx              // the loop around it
	invs  []syntax.Expr         // its written invariants
	found *LoopFacts            // and those inferred (loopinfer.go)
	end   func(cont string)     // proves the invariant and the measure step (cont: "the 'continue' on line N", or "")
	paths [][]loopPath          // the alternatives of each if/match/select in the body
	par   bool                  // a parallel loop (parallel.go): no 'break'
}

// loopPath is one alternative of a branch in a loop body: its condition
// and how to name it in a note.
type loopPath struct {
	cond static.Term
	desc string
}

// exitState is the state at a 'break': the facts of its path through
// the iteration and the value of every var.
type exitState struct {
	facts static.Term
	tys   []Ty
}

// jump checks a 'break' or 'continue'. The path ends here: its state is
// recorded (break) or the iteration is finished (continue), and the
// rest of the path is unreachable, so it assumes false.
func (fs *fstate) jump(pos diag.Pos, cont bool) {
	l := fs.loop
	if fs.dead != alive {
		return
	}
	word := "break"
	if cont {
		word = "continue"
	} else if l.par {
		throw(diag.Errorf(pos, "'break' cannot leave a parallel loop: other iterations are running").
			Note("'continue' ends this iteration; to stop at the first hit, use an ordinary loop"))
	}
	// Linear values made inside the body must be gone before leaving it.
	for s := fs.scope; s != l.scope && s != nil; s = s.up {
		if fs.mustUse(s.b) && fs.lookupBinding(s.name) == s.b {
			fs.report(diag.Errorf(pos, "'%s' leaves %s '%s' alive, so it would leak", word, kindWord(s.b.ty), s.name).
				Note("use up '%s' (for an array: free(%s)) before '%s'", s.name, s.name, word))
			fs.setLenient(s.b)
		}
	}
	fs.loopLinear(l, pos)
	if cont {
		l.end(fmt.Sprintf("the 'continue' on line %d", pos.Line))
	} else {
		st := exitState{facts: static.And(fs.hyps[l.mark:]...), tys: make([]Ty, len(l.muts))}
		for k, b := range l.muts {
			st.tys[k] = b.ty
		}
		l.exits = append(l.exits, st)
	}
	fs.assume(static.Bool(false))
	fs.dead = jumped
}

// loopLinear checks that an iteration leaves every linear value from
// outside the loop as it found it: the body may run many times, so it
// may not use one up (a var array it empties must be refilled).
func (fs *fstate) loopLinear(l *loopCtx, pos diag.Pos) {
	for _, b := range fs.visibleIn(l.scope) {
		if !isLinear(b.ty) || b.borrowed || fs.lookupBinding(b.name) != b || fs.lenient[b] {
			continue
		}
		at, now := fs.consumed[b]
		_, before := l.start[b]
		switch {
		case now && !before:
			e := diag.Errorf(at, "'%s' is used up inside the loop, which may run many times", b.name).
				Note("a loop body may only use up linear values it creates itself")
			if b.mutable {
				e.Note("a 'var' may be used up if it gets a new %s before the iteration ends", kindWord(b.ty))
			}
			fs.report(e)
			fs.setLenient(b)
		case before && !now:
			p := fs.refilled[b]
			if p.Line == 0 {
				p = pos
			}
			fs.report(diag.Errorf(p, "'%s' gets a new %s inside the loop, but it was already used up when the loop started", b.name, kindWord(b.ty)).
				Note("after the loop '%s' must be used up or not on every path; free it inside the loop or fill it before the loop", b.name))
			fs.setLenient(b)
		}
	}
}

func (fs *fstate) while(s *syntax.WhileS) {
	if fs.ghost && len(s.Decreases) == 0 {
		e := diag.Errorf(s.Pos, "a loop in a lemma needs a 'decreases' clause to show it terminates")
		if m := measureFor(s.Cond, s.Body); m != nil { // howto.go
			e.Note("this loop steps towards its bound: write 'decreases %s'", srcText(m))
		}
		throw(e)
	}
	cond := func() static.Term {
		assigns, wrote, consumed := fs.assigns, len(fs.wrote), copyConsumed(fs.consumed)
		c := fs.wantBool(s.Cond, fs.infer(s.Cond))
		for b := range fs.consumed {
			if _, before := consumed[b]; !before && fs.inScope(b) { // (not one it made itself)
				errf(s.Cond.Info().Pos, "a loop condition runs many times, so it cannot use up a linear value")
			}
		}
		if fs.assigns != assigns {
			errf(s.Cond.Info().Pos, "a loop condition cannot assign to a 'var'")
		}
		// What it calls may write what it borrows ('while q.sql_step(db)? {'):
		// loopStmt forgets that at the loop head as it does for the body.
		if len(fs.wrote) != wrote && writesItself(s.Cond) {
			errf(s.Cond.Info().Pos, "a loop condition cannot write into an array")
		}
		return c
	}
	fs.loopStmt(s.Pos, s.Cond, cond, s.Invs, s.Decreases, s.Body, nil)
}

// writesItself reports whether e has a statement that writes into an array
// or a field, or a call of a built-in that does.
func writesItself(e syntax.Expr) bool {
	found := false
	walkExpr(e, func(x syntax.Expr) {
		switch x := x.(type) {
		case *syntax.BlockE:
			for _, s := range x.Stmts {
				switch s.(type) {
				case *syntax.AssignIdxS, *syntax.AssignFieldS:
					found = true
				}
			}
		case *syntax.CallE:
			if x.Name == "replace" || x.Name == "try_set" {
				found = true
			}
		}
	})
	return found
}

// forCtr is the counter of a 'for' loop: its binding and its range.
type forCtr struct {
	b   *binding
	rev bool
	forBounds
}

// forLoop checks 'for i in lo..hi invariant I { body }' as the loop
//
//	var i = lo;
//	while i < hi invariant lo <= i && i <= max(lo, hi) && I decreases hi - i { body; i = i + 1; }
//
// where only the loop steps i ('continue' steps it too). lo and hi are
// evaluated once. The measure needs no proof: every iteration adds 1 to
// i and i < hi holds in the body. On a normal exit i == max(lo, hi), so
// the user invariant holds at hi when the range is not empty; when it
// is empty, it holds at lo (it is proved there on entry), and the vars
// keep only what the invariant says, as after a 'while'. 'rev' and
// 'step k' change where i starts, how it moves and what holds at the
// loop head (rangeBounds in forin.go); 'for x in a' is desugared to a
// range over the indices of a (forin.go).
func (fs *fstate) forLoop(s *syntax.ForS) {
	if s.Par != nil {
		fs.parallelFor(s) // parallel.go
		return
	}
	if s.Iter != nil && fs.forIn(s) {
		return // a list: checked by forList (forin.go)
	}
	lo := fs.wantInt(s.Lo, fs.infer(s.Lo))
	hi := fs.wantInt(s.Hi, fs.infer(s.Hi))
	k, k1 := static.Term(static.Int(1)), int64(1)
	if s.Step != nil {
		k = fs.wantInt(s.Step, fs.infer(s.Step))
		k1 = 0
		if lit, ok := s.Step.(*syntax.IntE); ok {
			k1 = lit.Val
		}
		fs.prove(static.Bin(">", k, static.Int(0)), s.Step.Info().Pos, "the step of a 'for' loop must be positive, and this one may not be",
			"'step k' needs k > 0; for a loop that counts down write 'for i in lo..hi rev step k'")
	}
	if prev := fs.lookupOwn(s.Var); prev != nil && fs.mustUse(prev) {
		fs.report(diag.Errorf(s.VarPos, "this 'for' shadows '%s' while it is still live", s.Var).
			Note("the previous '%s' (%s) would leak; use it up first or pick another name", s.Var, shape(prev.ty)))
		fs.setLenient(prev)
	}
	outer := fs.scope
	defer func() { fs.scope = outer }()
	rb := rangeBounds(s.Var, lo, hi, k, k1, s.Rev)
	b := fs.bind(s.Var, TyInt{Idx: rb.start}, false, s.VarPos)
	b.counter = true
	fs.loopStmt(s.Pos, nil, nil, s.Invs, nil, s.Body, &forCtr{b: b, rev: s.Rev, forBounds: rb})
}

// loopStmt checks a loop: a 'while' (cond evaluates its condition test) or a
// 'for' (ctr is its counter, in scope, bound to lo).
func (fs *fstate) loopStmt(pos diag.Pos, test syntax.Expr, cond func() static.Term, invs []syntax.Expr, decs []syntax.Expr, body *syntax.BlockE, ctr *forCtr) {
	conv := func(e syntax.Expr) static.Term {
		fs.pure(e)
		fs.fieldsVisibleIn(e) // fieldvis.go
		t := conv(e, fs.look, nil)
		wantSort(e, t, static.SBool)
		return t
	}
	// In an instance of a generic, drop the conjuncts that need
	// contents not tracked there (opaque.go).
	invs = trackedClauses(inInstanceOf(fs.sig.Decl), invs, func(e syntax.Expr) { conv(e) })
	var entryNotes []string
	if ctr != nil {
		entryNotes = []string{ctr.startNote}
	}
	names := map[string]bool{}
	fs.markIters(body)
	fs.c.assignedIn(body, names)
	fs.c.assignedIn(test, names) // it may send and receive, and call what writes
	// 1. The invariant holds on entry.
	var cands []*cand
	if fs.pass.infer && fs.dead == alive {
		cands = fs.enter(fs.candidates(pos, test, body, invs, names, ctr)) // loopinfer.go
	}
	for _, inv := range invs {
		fs.prove(conv(inv), inv.Info().Pos, "the loop invariant may not hold when the loop starts", entryNotes...)
	}
	// 2. Forget what the loop may change, keeping the invariant.
	line := fs.lastBirth().line
	fs.born(line, bornLoop)
	re := map[string]bool{}
	reassignedIn(body, re)
	fw := map[string]map[string]bool{}
	fieldWritesIn(body, fw)
	rw := map[string]bool{}
	fs.c.rowWritesIn(body, rw)
	fs.fnValueWritesIn(body, names, rw)
	if test != nil {
		fs.c.rowWritesIn(test, rw)
		fs.fnValueWritesIn(test, names, rw)
	}
	sw := fs.slotWritesIn(test, body) // a '?' in the test may run a 'defer' that writes
	entryTy := map[*binding]Ty{}      // what each var was before the loop
	for _, b := range fs.mutables() {
		entryTy[b] = b.ty
		if t, isTup := b.ty.(TyTup); isTup && names[b.name] && !re[b.name] {
			b.ty = fs.havocParts(b.name, t, sw.paths[b.name]) // only the parts written (tuples.go)
			continue
		}
		if names[b.name] {
			fs.havocKeep(b, re[b.name], sw)
			if !re[b.name] {
				fs.havocFields(b, fw[b.name])
			}
		} else if rw[b.name] {
			fs.havocRows(b, sw) // writes into rows: lengths kept (rows.go)
		}
	}
	var iv static.Term
	if ctr != nil {
		// The counter at the head: lo <= i <= max(lo, hi) for lo..hi.
		iv = fs.fresh(ctr.b.name, static.SInt)
		ctr.b.ty = TyInt{Idx: iv}
		fs.assume(ctr.head(iv))
	}
	name, passed := "", (func(static.Term) static.Term)(nil)
	if ctr != nil {
		name, passed = ctr.b.name, ctr.passed
	}
	hits := fs.loopHits(test, body, names, name, passed) // the elements written: the others are kept (keptelems.go)
	for _, b := range fs.mutables() {
		if !re[b.name] {
			fs.follow(b.ty, entryTy[b])
			for _, t := range fs.elemFacts(entryTy[b], b.ty, hits[b.name]) {
				fs.assume(t)
			}
		}
	}
	for _, inv := range invs {
		fs.sliceBounds(inv) // its slices, after the invariants before it (spec.go)
		fs.assume(conv(inv))
	}
	found := fs.assumeCands(cands, pos)
	start := copyConsumed(fs.consumed)
	loopTy := map[*binding]Ty{} // each var at the loop head, before the condition
	for b := range entryTy {
		loopTy[b] = b.ty
	}
	var c static.Term
	if ctr != nil {
		c = ctr.cond(iv)
	} else {
		c = cond()
	}
	// 3. One arbitrary iteration preserves the invariant and makes
	// progress, on every path that goes on to the next iteration.
	mark := len(fs.hyps)
	muts := fs.mutables()
	saved := make([]Ty, len(muts))
	for k, b := range muts {
		saved[k] = b.ty
	}
	fs.assume(c)
	if ctr != nil && !hiddenIndex(ctr.b.name) { // the hidden index of 'for x in a' (forin.go)
		fs.recordBind(ctr.b.name, ctr.b.ty, ctr.b.ty, ctr.b.pos)
	}
	// The measure is taken where the end of the iteration takes it, before
	// the condition: one that writes would else hide what it does to it.
	var before []static.Term
	for _, b := range muts {
		if t, ok := loopTy[b]; ok {
			b.ty = t
		}
	}
	for _, dec := range decs {
		before = append(before, conv0(dec, fs))
	}
	for k, b := range muts {
		b.ty = saved[k]
	}
	var better syntax.Expr // a measure to suggest if these fail (howto.go)
	var betterAt static.Term
	if test != nil && len(decs) > 0 {
		better = measureFor(test, body)
		betterAt = fs.tryMeasure(better)
	}
	headTy := make([]Ty, len(muts)) // each var at the start of the iteration
	for k, b := range muts {
		headTy[k] = b.ty
	}
	l := &loopCtx{muts: muts, start: start, scope: fs.scope, mark: mark, outer: fs.loop, invs: invs, found: found}
	l.end = func(cont string) {
		at := ""
		if cont != "" {
			at = " (here: at " + cont + ")"
		}
		// The invariant speaks of the names outside the body, even at a
		// 'continue' in a block that shadows one of them.
		inner := fs.scope
		fs.scope = l.scope
		defer func() { fs.scope = inner }()
		var notes []string
		if ctr != nil {
			// The loop steps the counter before the next iteration.
			ctr.b.ty = TyInt{Idx: ctr.next(iv)}
			defer func() { ctr.b.ty = TyInt{Idx: iv} }()
			if hiddenIndex(ctr.b.name) {
				notes = append(notes, "the next iteration takes the next element")
			} else {
				notes = append(notes, fmt.Sprintf("the next iteration has '%s' %s", ctr.b.name, ctr.step))
			}
		}
		fs.proveCands(cands, atEnd)
		for _, inv := range invs {
			fs.prove(conv(inv), inv.Info().Pos, "the loop invariant may not be preserved by the loop body",
				append([]string{"it must hold again at the end of every iteration" + at}, notes...)...)
		}
		for _, b := range muts {
			if ctr == nil || b != ctr.b {
				fs.stillKept(b, entryTy[b], loopTy[b], b.ty, body.Pos, "the loop body changes '%s' in a way its start does not see", // kept.go
					"write or assign it directly in the body"+at)
				if !re[b.name] {
					fs.fieldsKept(b, entryTy[b], loopTy[b], b.ty, sw.paths[b.name], body.Pos, "the loop body changes '%s' in a way its start does not see",
						"write it directly in the body"+at)
					fs.elemsKept(b, entryTy[b], b.ty, hits[b.name], body.Pos, "the loop body changes '%s' in a way its start does not see",
						"write it directly in the body"+at)
				}
			}
		}
		if len(decs) > 0 {
			var after []static.Term
			var srcs []string
			for _, dec := range decs {
				after = append(after, conv0(dec, fs))
				srcs = append(srcs, srcText(dec))
			}
			measure := tupleText(srcs)
			fs.proveWhy(lexDecreases(before, after, true), decs[0].Info().Pos,
				"cannot show this loop terminates",
				&failure{
					shown: measureShown(measure, len(decs) > 1),
					explain: func(model map[string]string) []string {
						notes := fs.whyNoProgress(l, decs, measure, cont, before, after, headTy, model)
						if now := fs.tryMeasure(better); betterAt != nil && now != nil &&
							fs.cheaplyValid(lexDecreases([]static.Term{betterAt}, []static.Term{now}, true), decs[0].Info().Pos, "") {
							return append(notes, fmt.Sprintf("a measure that works here: 'decreases %s'", srcText(better)))
						}
						return notes
					},
				},
				"each iteration must keep the 'decreases' measure >= 0 and make it smaller"+lexHint(len(decs) > 1)+at)
		}
	}
	outer, wasDead := fs.loop, fs.dead
	fs.loop = l
	bt := fs.inferExpect(body, wantVal(TyUnit{}))
	if _, ok := bt.(TyUnit); !ok {
		errf(body.Pos, "a loop body must produce unit, but this one produces %s", shape(bt))
	}
	if fs.dead == alive {
		fs.loopLinear(l, body.Pos)
		l.end("")
	}
	fs.loop = outer
	found.done = true
	// 4. After the loop: the invariant and the negated condition, or the
	// state at one of the breaks.
	fs.hyps = fs.hyps[:mark]
	fs.consumed = start
	fs.dead = wasDead
	done := static.Not(c)
	if ctr != nil && ctr.exact != nil {
		// A normal exit of lo..hi leaves the counter at max(lo, hi).
		done = ctr.exact(iv)
	}
	if len(l.exits) == 0 {
		for k, b := range muts {
			b.ty = saved[k]
		}
		fs.assume(done)
		return
	}
	fs.born(line, bornAfter)
	// 'exit' says how the loop ended: 0 normally, i at the i-th break.
	exit := fs.fresh("exit", static.SInt)
	k := int64(len(l.exits))
	fs.assume(static.And(static.Bin(">=", exit, static.Int(0)), static.Bin("<=", exit, static.Int(k))))
	fs.assume(static.Implies(static.Eq(exit, static.Int(0)), done))
	for i, st := range l.exits {
		fs.assume(static.Implies(static.Eq(exit, static.Int(int64(i+1))), st.facts))
	}
	for j, b := range muts {
		t := saved[j]
		for i := len(l.exits) - 1; i >= 0; i-- {
			t = joinTy(static.Eq(exit, static.Int(int64(i+1))), l.exits[i].tys[j], t)
		}
		b.ty = fs.named(b.name, t, len(fs.vars))
	}
}

func conv0(e syntax.Expr, fs *fstate) static.Term {
	fs.pure(e)
	fs.fieldsVisibleIn(e)
	t := conv(e, fs.look, nil)
	wantSort(e, t, static.SInt)
	return t
}
