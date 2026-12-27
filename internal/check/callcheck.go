package check

import (
	"fmt"
	"math/big"
	"reflect"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Preconditions tested at run time (gradual verification,
// docs/language/gradual.md). In a checked or trusted fn, a callee's
// 'requires' conjunct (or a parameter's type range) that the solver
// cannot prove becomes a test before the call, if it can be computed
// from the call's arguments: ints, bools, u64 and i128 values,
// comparisons, + - * and unary minus, && || ! ==> and if-then-else,
// lengths of arrays and texts, int and bool fields of records, and tags
// of simple enums. Contents of arrays, quantifiers, spec fns, division
// and static indices no argument carries cannot be tested: such a
// conjunct stays an error, with a note saying why.
//
// The test is the conjunct itself, the same term the solver was asked
// about, evaluated on the argument values: cgen binds the arguments to
// temporaries (evaluated once, left to right), tests each failed
// conjunct and then calls. Terms are mathematical integers; the C code
// computes them in __int128, and a conjunct is admitted only if every
// intermediate value provably fits there (each leaf's range is known: an
// int or a length is at most 2^63 in absolute value, a u64 below 2^64,
// an i128 at most 2^127, and + - * grow those bounds), so the test
// never overflows and agrees with the proof's meaning exactly.
//
// The bounds of slice, byte_at, arg, append_byte and the length of
// arr_new are tested the same way (builtinCheck).

// rtLimit bounds the absolute value of every intermediate value of a
// tested condition: it is computed in a signed 128-bit integer.
var rtLimit = new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 127), big.NewInt(1))

// proveReq proves the precondition h of the call e (sub is h at the
// call). In a checked fn, conjuncts it cannot prove that the C code can
// test become tests (e.ReqChecks) and are assumed; the others are
// reported as usual.
func (fs *fstate) proveReq(e *syntax.CallE, callee *Sig, h, sub static.Term, m map[string]static.Term, msg, note, why string, testable bool) {
	if !fs.checked || fs.ghost || fs.erased > 0 || !testable {
		fs.prove(sub, e.Pos, msg, note)
		return
	}
	if fs.cheaplyValid(sub, e.Pos, msg) {
		return
	}
	conj := termConjuncts(h)
	for _, c := range conj {
		sc := static.Subst(c, m)
		if len(conj) > 1 && fs.cheaplyValid(sc, e.Pos, msg) {
			continue
		}
		n := note
		if len(conj) > 1 && why == "" {
			n = fmt.Sprintf("'%s' (%s) requires %s (part of %s)", e.Name, lineRef(e.Pos, callee.Decl.Pos), c, h)
		}
		ct, whyNot := fs.c.rtCond(callee, c)
		if ct == nil {
			fs.prove(sc, e.Pos, msg, n, "this part cannot become a runtime check: "+whyNot)
			continue
		}
		rmsg := fmt.Sprintf("precondition of '%s' does not hold: %s", e.Name, c)
		if why != "" {
			rmsg = fmt.Sprintf("argument of '%s' is outside the range of its type: %s", e.Name, why)
		}
		fs.pass.tested()
		addReqCheck(e, syntax.ReqCheck{Cond: ct, Pos: e.Pos, Msg: rmsg})
		fs.assume(sc) // the program stops when the test fails
	}
}

// addReqCheck adds a test to a call once (a call may be checked more
// than once).
func addReqCheck(e *syntax.CallE, rc syntax.ReqCheck) {
	for i, o := range e.ReqChecks {
		if o.Msg == rc.Msg && o.Pos == rc.Pos && reflect.DeepEqual(o.Cond, rc.Cond) {
			e.ReqChecks[i].Proved = o.Proved && rc.Proved
			return
		}
	}
	e.ReqChecks = append(e.ReqChecks, rc)
}

// termConjuncts splits a term at its top-level 'and's.
func termConjuncts(t static.Term) []static.Term {
	if a, ok := t.(*static.App); ok && a.Op == "and" {
		var out []static.Term
		for _, x := range a.Args {
			out = append(out, termConjuncts(x)...)
		}
		return out
	}
	return []static.Term{t}
}

// builtinCheck proves a built-in's precondition goal; in a checked fn a
// failure becomes the runtime test cond (over the call's arguments)
// with the message rmsg, and the goal is assumed. With --hardened the
// test is there although the goal is proved (see proveGuard), except for
// the status of an exit, which no memory depends on.
func (fs *fstate) builtinCheck(e *syntax.CallE, goal static.Term, pos diag.Pos, msg string, cond *syntax.CheckTerm, rmsg string, notes ...string) {
	if fs.hardens() && e.Name != "exit" {
		addReqCheck(e, syntax.ReqCheck{Cond: cond, Pos: pos, Msg: rmsg, Proved: true})
	}
	if !fs.checked || fs.ghost || fs.erased > 0 {
		fs.prove(goal, pos, msg, notes...)
		return
	}
	if fs.cheaplyValid(goal, pos, msg) {
		return
	}
	fs.pass.tested()
	addReqCheck(e, syntax.ReqCheck{Cond: cond, Pos: pos, Msg: rmsg})
	fs.assume(goal)
}

// Builders of runtime conditions over a call's arguments.

func ctArg(i int, get string) *syntax.CheckTerm {
	return &syntax.CheckTerm{Op: "arg", Arg: i, Get: get}
}

func ctInt(v int64) *syntax.CheckTerm {
	return &syntax.CheckTerm{Op: "int", Val: fmt.Sprint(v)}
}

func ctBin(op string, l, r *syntax.CheckTerm) *syntax.CheckTerm {
	return &syntax.CheckTerm{Op: op, Args: []*syntax.CheckTerm{l, r}}
}

// ctRange is lo <= x && x < hi (lt) or x <= hi.
func ctRange(lo, x, hi *syntax.CheckTerm, lt bool) *syntax.CheckTerm {
	op := "<="
	if lt {
		op = "<"
	}
	return ctBin("&&", ctBin("<=", lo, x), ctBin(op, x, hi))
}

// rtCond translates a conjunct t of callee's precondition (over its
// statics) into a condition over the call's arguments, or says why it
// cannot.
func (c *checker) rtCond(callee *Sig, t static.Term) (*syntax.CheckTerm, string) {
	ct, _, why := c.rtTerm(callee, t)
	if ct == nil {
		return nil, why
	}
	return ct, ""
}

// rtTerm translates t; for an int term it also gives a bound on its
// absolute value.
func (c *checker) rtTerm(callee *Sig, t static.Term) (*syntax.CheckTerm, *big.Int, string) {
	switch t := t.(type) {
	case static.BoolC:
		return &syntax.CheckTerm{Op: "bool", Val: fmt.Sprint(t.V)}, nil, ""
	case static.EnumC:
		return ctInt(t.V), big.NewInt(abs64(t.V)), ""
	case *static.Var:
		return c.rtVar(callee, t)
	case *static.Quant:
		return nil, nil, "it has a quantifier ('forall' or 'exists')"
	case *static.App:
		return c.rtApp(callee, t)
	}
	if v, ok := static.ConstBig(t); ok {
		b := new(big.Int).Abs(v)
		if b.Cmp(rtLimit) > 0 {
			return nil, nil, "a constant is too large"
		}
		return &syntax.CheckTerm{Op: "int", Val: v.String()}, b, ""
	}
	return nil, nil, fmt.Sprintf("'%s' is not a plain expression over the arguments (a spec fn, array contents or a float)", t)
}

func abs64(v int64) int64 {
	if v < 0 {
		return -v
	}
	return v
}

func (c *checker) rtApp(callee *Sig, t *static.App) (*syntax.CheckTerm, *big.Int, string) {
	var args []*syntax.CheckTerm
	var bounds []*big.Int
	sub := func() string {
		for _, a := range t.Args {
			ct, b, why := c.rtTerm(callee, a)
			if ct == nil {
				return why
			}
			args = append(args, ct)
			bounds = append(bounds, b)
		}
		return ""
	}
	op := t.Op
	switch op {
	case "+", "-", "*", "neg":
		if t.Args[0].Sort() != static.SInt {
			return nil, nil, fmt.Sprintf("'%s' is not integer arithmetic", t)
		}
		if why := sub(); why != "" {
			return nil, nil, why
		}
		var b *big.Int
		switch op {
		case "neg":
			b = new(big.Int).Set(bounds[0])
		case "*":
			b = new(big.Int).Mul(bounds[0], bounds[1])
		default:
			b = new(big.Int).Add(bounds[0], bounds[1])
		}
		if b.Cmp(rtLimit) > 0 {
			return nil, nil, fmt.Sprintf("the arithmetic in '%s' may not fit in 128 bits", t)
		}
		return &syntax.CheckTerm{Op: op, Args: args}, b, ""
	case "<", "<=", ">", ">=", "=", "distinct":
		if s := t.Args[0].Sort(); s != static.SInt && s != static.SBool {
			return nil, nil, fmt.Sprintf("'%s' does not compare ints or bools", t)
		}
		if why := sub(); why != "" {
			return nil, nil, why
		}
		switch op {
		case "=":
			op = "=="
		case "distinct":
			op = "!="
		}
		return &syntax.CheckTerm{Op: op, Args: args}, nil, ""
	case "and", "or", "=>", "not":
		if why := sub(); why != "" {
			return nil, nil, why
		}
		name := map[string]string{"and": "&&", "or": "||", "=>": "==>", "not": "!"}[op]
		if len(args) > 2 { // n-ary and/or
			r := args[0]
			for _, a := range args[1:] {
				r = ctBin(name, r, a)
			}
			return r, nil, ""
		}
		return &syntax.CheckTerm{Op: name, Args: args}, nil, ""
	case "ite":
		if s := t.Args[1].Sort(); s != static.SInt && s != static.SBool {
			return nil, nil, fmt.Sprintf("'%s' is not over ints or bools", t)
		}
		if why := sub(); why != "" {
			return nil, nil, why
		}
		var b *big.Int
		if bounds[1] != nil {
			b = bounds[1]
			if bounds[2].Cmp(b) > 0 {
				b = bounds[2]
			}
		}
		return &syntax.CheckTerm{Op: "ite", Args: args}, b, ""
	case "/", "%", "div", "mod":
		return nil, nil, fmt.Sprintf("it divides ('%s'); test the condition with an 'if' before the call", t)
	case "select", "store", "seg", "const", "row", "cells", "rowlen":
		return nil, nil, fmt.Sprintf("it reads array contents ('%s'), which are not kept at run time", t)
	}
	return nil, nil, fmt.Sprintf("'%s' is not a plain expression over the arguments", t)
}

// rtVar finds a static of the callee among the values its arguments
// carry: a parameter's value, an array's or text's length, an int,
// bool or simple-enum field of a record (as deep as lenPath goes).
func (c *checker) rtVar(callee *Sig, v *static.Var) (*syntax.CheckTerm, *big.Int, string) {
	for i, p := range callee.Params {
		if ct, b := c.rtPath(p.Ty, v, 0); ct != nil {
			ct.Arg = i
			ct.Label = v.Display
			return ct, b, ""
		}
	}
	name := v.Display
	if name == "" {
		name = v.ID
	}
	return nil, nil, fmt.Sprintf("'%s' is not a value the call's arguments carry at run time", name)
}

var (
	bound63  = new(big.Int).Lsh(big.NewInt(1), 63)
	bound64  = new(big.Int).Lsh(big.NewInt(1), 64)
	bound127 = new(big.Int).Lsh(big.NewInt(1), 127)
)

// rtPath finds v in a value of type t: the condition that reads it
// (Arg left to the caller) and a bound on its absolute value (nil for a
// bool).
func (c *checker) rtPath(t Ty, v *static.Var, depth int) (*syntax.CheckTerm, *big.Int) {
	is := func(x static.Term) bool {
		iv, ok := x.(*static.Var)
		return ok && iv.ID == v.ID
	}
	switch t := t.(type) {
	case TyInt:
		if is(t.Idx) {
			return &syntax.CheckTerm{Op: "arg", Get: "val"}, bound63
		}
	case TyBool:
		if is(t.Idx) {
			return &syntax.CheckTerm{Op: "arg", Get: "bool"}, nil
		}
	case TyU64:
		if is(t.Idx) {
			return &syntax.CheckTerm{Op: "arg", Get: "val"}, bound64
		}
	case TyI128:
		if is(t.Idx) {
			return &syntax.CheckTerm{Op: "arg", Get: "val"}, bound127
		}
	case TyArr:
		if is(t.Len) {
			return &syntax.CheckTerm{Op: "arg", Get: "len"}, bound63
		}
	case TyEnum:
		def := c.enums.at(t.Name)
		if def.Simple && !def.Linear && len(t.Idx) > 0 && is(t.Idx[0]) {
			return &syntax.CheckTerm{Op: "arg", Get: "tag"}, bound63
		}
	case TyRec:
		if depth > 4 {
			return nil, nil
		}
		def := c.recs.at(t.Name)
		m := def.inst(t.Idx)
		for _, f := range def.Fields {
			if ct, b := c.rtPath(substTy(f.Ty, m), v, depth+1); ct != nil {
				ct.Path = append([]string{f.Name}, ct.Path...)
				return ct, b
			}
		}
	}
	return nil, nil
}

// reqTestable reports whether a call's preconditions can become runtime
// tests: a direct call of a function (not a lemma, not through a
// function value or a trait object, not spawned).
func reqTestable(e *syntax.CallE, callee *Sig, spawned bool) bool {
	return !spawned && e.Indirect == nil && e.Dyn == nil && e.Field == nil && !e.Erased &&
		callee.Decl != nil && callee.Decl.Kind == syntax.KFn && !strings.HasPrefix(e.Name, "dyn ")
}
