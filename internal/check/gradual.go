package check

import (
	"fmt"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Gradual verification (docs/language/gradual.md).
//
// Checked operations: try_get(a, i), try_set(a, i, v) and try_div(a, b)
// test their precondition at run time and say whether it held, so they
// need no proof. try_get and try_div return the built-in generic enum
// maybe[T] { Nothing, Just(value: T) }, with the facts the test gives.
//
// Checked and trusted fns: in a 'checked fn' an array index, a divisor,
// a 'match', an overflow of a runtime operator (where overflow is an
// error) or a runtime-testable callee 'requires' (callcheck.go) whose
// proof fails is not an error: the node is marked
// (RTCheck) and the C code tests it at run time, stopping the program
// with exit status 4 when the test fails. After the test the goal holds,
// so it is assumed. A 'trusted fn' does the same, and in addition its
// own contract is not proved: the indices of its result type and its
// 'ensures' (fs.contract, set by checkReturn), which callers then rely
// on like an axiom's. Everything else in its body (callee 'requires',
// record invariants, enum 'where's, loop invariants, asserts,
// termination, counted channels, every memory guard) is proved as in
// any function, so a trusted fn cannot break code outside it except
// through that contract. 'assume e;' is allowed only in a trusted fn.

var gradualBuiltins = map[string]bool{"try_get": true, "try_set": true, "try_div": true}

func init() {
	for n := range gradualBuiltins {
		builtins[n] = true
	}
}

// proveCheck proves a goal that a runtime test can stand for: in a
// checked or trusted fn (outside erased code), a goal the solver cannot
// prove with little work sets *flag, so the C code tests it, and is then assumed.
// Elsewhere it is fs.prove.
func (fs *fstate) proveCheck(goal static.Term, pos diag.Pos, msg string, flag *bool, notes ...string) bool {
	if !fs.checked || fs.ghost || fs.erased > 0 {
		return fs.prove(goal, pos, msg, notes...)
	}
	if fs.cheaplyValid(goal, pos, msg) { // stability.go
		return true
	}
	*flag = true
	fs.pass.tested()
	fs.assume(goal) // the program stops when the test fails
	return true
}

// proveGuard is proveCheck for a goal that keeps the C code within its
// memory: an index, a view, a divisor, the arms of a match. With
// --hardened the C code tests such a goal although it is proved (*proved),
// in every fn: that catches a hole in the checker or a false contract
// taken on trust. The proof is required all the same, and nothing else in
// the checker may depend on *proved.
func (fs *fstate) proveGuard(goal static.Term, pos diag.Pos, msg string, flag, proved *bool, notes ...string) bool {
	if fs.hardens() {
		*proved = true
	}
	return fs.proveCheck(goal, pos, msg, flag, notes...)
}

// hardens tells whether the code being checked runs in a hardened build.
func (fs *fstate) hardens() bool {
	return fs.c.hardened && !fs.ghost && fs.erased == 0
}

// proveOverflow proves that a runtime operation does not overflow (the
// caller has decided overflow is an error at pos). In a checked or
// trusted fn a failed proof marks the operation instead (*flag): the C
// code computes it with an overflow test (cgen/gradual.go) and the
// result is in range afterwards. 'overflow warn' and 'overflow off' keep
// their meaning there: the caller does not come here for them.
func (fs *fstate) proveOverflow(goal static.Term, pos diag.Pos, msg string, flag *bool, notes ...string) bool {
	if flag == nil {
		return fs.prove(goal, pos, msg, notes...)
	}
	return fs.proveCheck(goal, pos, msg, flag, notes...)
}

// assumeStmt checks 'assume e;'.
func (fs *fstate) assumeStmt(s *syntax.AssertS) {
	if d := fs.sig.Decl; !d.Trusted {
		err := diag.Errorf(s.Pos, "'assume' is allowed only in a 'trusted fn'")
		switch {
		case d.Kind == syntax.KLemma:
			err.Note("a lemma must prove what it claims; state an unproved fact as an 'axiom' instead")
		default:
			err.Note("mark the function 'trusted fn %s' to take responsibility for the fact, or prove it with 'assert' and lemma calls", d.Name)
		}
		throw(err)
	}
	fs.pure(s.Cond)
	fs.erased++
	c := fs.wantBool(s.Cond, fs.infer(s.Cond))
	fs.erased--
	fs.assume(c)
}

func (fs *fstate) gradualBuiltin(e *syntax.CallE) Ty {
	fs.noGhost(e)
	switch e.Name {
	case "try_get":
		fs.arity(e, 2)
		a := fs.borrowArr(e.Args[0], lendView|lendTemp)
		if fs.c.linElem(a.Elem) {
			throw(diag.Errorf(e.Pos, "try_get copies an element out, but the elements of '%s' are linear", exprName(e.Args[0])).
				Note("look at an element in place: 'if 0 <= i && i < len(%s) { match %s[i] { ... } }'", exprName(e.Args[0]), exprName(e.Args[0])))
		}
		i := fs.wantInt(e.Args[1], fs.infer(e.Args[1]))
		in := static.And(static.Bin("<=", static.Int(0), i), static.Bin("<", i, a.Len))
		var elem syntax.TypeExpr
		var val static.Term
		switch a.Elem.Kind {
		case syntax.RInt, syntax.RByte:
			elem = &syntax.TInt{Pos: e.Pos}
		case syntax.RBool:
			elem = &syntax.TBool{Pos: e.Pos}
		case syntax.RStr:
			elem = &syntax.TStr{Pos: e.Pos}
		case syntax.RFloat, syntax.RF32:
			elem = &syntax.TFloat{Pos: e.Pos, W32: a.Elem.Kind == syntax.RF32}
		case syntax.RU64:
			elem = &syntax.TU64{Pos: e.Pos}
		case syntax.RI128:
			elem = &syntax.TI128{Pos: e.Pos}
		case syntax.REnum:
			elem = &syntax.TNamed{Pos: e.Pos, Name: a.Elem.Name}
		case syntax.RFn: // copyable here: maybe[fn(int) -> int]
			elem = fs.c.elemTypeArgFor(a.Elem, e.Args[0].Info().Pos)
		default:
			errf(e.Args[0].Info().Pos, "try_get reads arrays and texts, not %s", shape(a))
		}
		if a.Data != nil {
			val = static.Select(a.Data, i)
		}
		t := fs.maybeValue(e.Pos, elem, in)
		if val != nil {
			if v := fs.justValue(t); v != nil {
				fs.assume(static.Implies(in, static.Eq(v, val)))
			}
		}
		if a.Elem.Kind == syntax.RByte {
			if v := fs.justValue(t); v != nil {
				fs.assume(static.Implies(in, static.And(static.Bin(">=", v, static.Int(0)), static.Bin("<=", v, static.Int(255)))))
			}
		}
		if w := fixedElem(a.Elem); w != "" {
			if v := fs.justValue(t); v != nil {
				fs.assume(static.Implies(in, fixedRange(w, v))) // stored in that width
			}
		}
		return t
	case "try_div":
		fs.arity(e, 2)
		l := fs.wantInt(e.Args[0], fs.infer(e.Args[0]))
		r := fs.wantInt(e.Args[1], fs.infer(e.Args[1]))
		nz := static.Bin("distinct", r, static.Int(0))
		// The C test also refuses INT64_MIN / -1, whose quotient does not
		// fit: Just only says the divisor was nonzero.
		t := fs.maybeValue(e.Pos, &syntax.TInt{Pos: e.Pos}, nil)
		def := fs.c.enums.at(t.Name)
		isJust := static.Eq(t.Idx[0], def.variant("Just").tagConst())
		fs.assume(static.Implies(static.Not(nz), static.Not(isJust)))
		fs.assume(static.Implies(isJust, nz))
		if v := fs.justValue(t); v != nil {
			fs.assume(static.Implies(isJust, static.Eq(v, TruncDiv(l, r))))
		}
		return t
	case "try_set":
		fs.arity(e, 3)
		if fs.erased > 0 {
			errf(e.Pos, "erased code (an assert or a lemma argument) cannot write into an array: it never runs")
		}
		v, ok := e.Args[0].(*syntax.VarE)
		if !ok {
			throw(diag.Errorf(e.Args[0].Info().Pos, "try_set writes into an array variable or a '&' parameter, not %s", srcText(e.Args[0])).
				Note("for an array field, write 'p.items[i] = v' inside a 'checked fn' (the index is then tested at run time if it is not proved)"))
		}
		fs.parWrite(v, e.Pos) // parallel.go
		fs.writesPlace(v, e.Pos)
		if fs.readOnly(v) {
			fs.borrow(e.Args[0])
			throw(fs.readOnlyErr(e.Args[0], e.Pos, "cannot write into this array"))
		}
		a := fs.borrow(e.Args[0])
		if a.Elem.Kind == syntax.RByte {
			throw(diag.Errorf(e.Pos, "cannot write into the text '%s': texts are immutable", v.Name).
				Note("build a new one with append_byte, append_text, concat or slice"))
		}
		if fs.c.linElem(a.Elem) {
			throw(diag.Errorf(e.Pos, "try_set cannot store into '%s': its elements are linear", v.Name).
				Note("swap an element with replace(%s, i, v), after testing 'i < len(%s)'", v.Name, v.Name))
		}
		i := fs.wantInt(e.Args[1], fs.infer(e.Args[1]))
		vt := fs.inferExpect(e.Args[2], fs.wantElem(a.Elem))
		if !hasErr(vt) && !fs.fitsElem(vt, a.Elem, e.Args[2], e.Args[2].Info().Pos, "the value") {
			errf(e.Args[2].Info().Pos, "cannot store %s in an array of %s", shape(vt), elemName(a.Elem))
		}
		in := static.And(static.Bin("<=", static.Int(0), i), static.Bin("<", i, a.Len))
		b := fs.lookupBinding(v.Name)
		if b != nil {
			if cur, ok := b.ty.(TyArr); ok && a.Data != nil {
				a = cur // the value may have written the array too
				if a.Data != nil {
					a.Data = static.Ite(in, static.Store(a.Data, i, fs.stored(a, vt)), a.Data)
					b.ty = fs.named(b.name, a, len(fs.vars))
				}
			}
			fs.wrote = append(fs.wrote, b)
		}
		return TyBool{in}
	}
	errf(e.Pos, "unknown built-in %s", e.Name)
	return nil
}

// maybeValue is a fresh value of maybe[elem] (the built-in enum), which
// is Just exactly when 'just' holds (if not nil).
func (fs *fstate) maybeValue(pos diag.Pos, elem syntax.TypeExpr, just static.Term) TyEnum {
	key := fs.c.instType(&syntax.TNamed{Pos: pos, Name: "maybe", TypeArgs: []syntax.TypeExpr{elem}})
	t := fs.elemValue(Elem{Kind: syntax.REnum, Name: key}, key).(TyEnum)
	if just != nil {
		def := fs.c.enums.at(key)
		fs.assume(static.Eq(static.Eq(t.Idx[0], def.variant("Just").tagConst()), just))
	}
	return t
}

// justValue is the index of the payload of a maybe value (an int or bool
// element), or nil.
func (fs *fstate) justValue(t TyEnum) static.Term {
	def := fs.c.enums.at(t.Name)
	just := def.variant("Just")
	if just == nil || len(just.Fields) != 1 {
		return nil
	}
	if x := elemIdx(just.Fields[0].Ty); x != nil {
		return static.Subst(x, def.inst(t.Idx))
	}
	return nil
}

// gradualNote names the rule for an error a checked fn still reports.
func gradualNote(d *syntax.FnDecl) string {
	if d.Checked {
		return fmt.Sprintf("'%s' is a checked fn: only array indices, divisors, 'match' coverage, overflow, shift amounts, conversions, fixed-width stores, built-in bounds and callee 'requires' over plain argument values become runtime checks; this must still be proved", d.Name)
	}
	if d.Trusted {
		return fmt.Sprintf("'%s' is a trusted fn: only its own 'ensures' and result type are trusted, and indices, divisors, 'match' coverage, overflow, shift amounts, conversions, fixed-width stores, built-in bounds and callee 'requires' over plain argument values become runtime checks; this must still be proved (or stated with 'assume')", d.Name)
	}
	return ""
}
