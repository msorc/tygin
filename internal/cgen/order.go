package cgen

import (
	"fmt"
	"slices"
	"strings"

	"github.com/msorc/tygin/internal/syntax"
)

// Evaluation order. Tygin evaluates the arguments of a call and the
// operands of an operator left to right, as the checker reads them; C
// leaves that order unspecified (gcc evaluates f(read_int(),
// read_int())'s arguments right to left). Where two operands could
// tell the difference, the earlier ones are evaluated first into
// __auto_type temporaries of a statement expression; everywhere else
// the C keeps the operands in place.
//
// Two operands conflict when both may have an effect (input or output,
// a channel, a call to a fn that is not a known pure built-in, a
// runtime check that may stop the program), or when one may write a
// variable the other reads. Tygin has no global state, so a call
// writes only what it is lent (&x) or moved (a linear value, which the
// callee may free). Of a conflicting pair, the earlier operand is
// bound; the last operand that is evaluated is never bound.

// fx is what evaluating an expression may do (conservatively).
type fx struct {
	eff      bool
	reads    map[string]bool // variables read (and written)
	writes   map[string]bool // variables written: lent or moved into a call
	readAll  bool
	writeAll bool
}

func (f *fx) read(name string) {
	if f.reads == nil {
		f.reads = map[string]bool{}
	}
	f.reads[name] = true
}

func (f *fx) write(name string) {
	if f.writes == nil {
		f.writes = map[string]bool{}
	}
	f.writes[name] = true
	f.read(name)
}

func (f *fx) add(o *fx) {
	f.eff = f.eff || o.eff
	f.readAll = f.readAll || o.readAll
	f.writeAll = f.writeAll || o.writeAll
	for n := range o.reads {
		f.read(n)
	}
	for n := range o.writes {
		f.write(n)
	}
}

// everything is an expression that may do anything.
func everything() *fx { return &fx{eff: true, readAll: true, writeAll: true} }

// writesInto tells whether w may write a variable r reads.
func writesInto(w, r *fx) bool {
	if w.writeAll && (r.readAll || len(r.reads) > 0) || r.readAll && len(w.writes) > 0 {
		return true
	}
	for n := range w.writes {
		if r.reads[n] {
			return true
		}
	}
	return false
}

func conflict(a, b *fx) bool {
	return a.eff && b.eff || writesInto(a, b) || writesInto(b, a)
}

// nonConsuming are built-ins that only look at their array arguments.
var nonConsuming = map[string]bool{
	"len": true, "byte_at": true, "text_eq": true, "text_cmp": true, "try_get": true,
}

// pureBuiltin tells whether the built-in call e only computes: it may
// allocate and free, and write the arrays it is given (callEffects
// counts those as written), which is not observable otherwise.
func pureBuiltin(e *syntax.CallE) bool {
	switch e.Name {
	case "free", "replace", "arr_push", "arr_pop", "try_set":
		return true
	case "len", "byte_at", "text_eq", "text_cmp", "try_get", "try_div", "to_i128", "to_u64", "wrap_u64",
		"text_of", "concat", "append_text", "append_byte", "slice", "int_to_text", "u64_to_text",
		"parse_int", "parse_u64", "arr_new", "arr_empty", syntax.FmtName:
		return true
	}
	return fixedBuiltins[e.Name] || floatBuiltins[e.Name]
}

// root is the variable a place (x, x.f, x[i]) is part of, or "".
func root(e syntax.Expr) string {
	switch e := e.(type) {
	case *syntax.VarE:
		if e.LenOf != "" || e.Ctor != nil || e.Fn != "" {
			return ""
		}
		return e.Name
	case *syntax.FieldE:
		return root(e.X)
	case *syntax.IndexE:
		return root(e.Arr)
	case *syntax.SliceE:
		return root(e.Arr)
	}
	return ""
}

// effects is what evaluating e may do.
func (g *gen) effects(e syntax.Expr) *fx {
	if e == nil {
		return &fx{}
	}
	if f, ok := g.fxMemo[e]; ok {
		return f
	}
	f := g.effects0(e)
	if e.Info().RTFit != "" { // a tested store value may stop the program
		c := *f
		c.eff = true
		f = &c
	}
	if g.fxMemo == nil {
		g.fxMemo = map[syntax.Expr]*fx{}
	}
	g.fxMemo[e] = f
	return f
}

func (g *gen) effects0(e syntax.Expr) *fx {
	f := &fx{}
	switch e := e.(type) {
	case *syntax.IntE, *syntax.BoolE, *syntax.StrE, *syntax.FloatE, *syntax.UnitE:
	case *syntax.VarE:
		switch {
		case e.LenOf != "":
			r, _, _ := strings.Cut(strings.TrimPrefix(e.LenOf, "="), ".")
			f.read(r)
		case e.Ctor == nil && e.Fn == "":
			f.read(e.Name)
		}
	case *syntax.UnE:
		if e.Call != nil {
			return g.effects(e.Call)
		}
		f.add(g.effects(e.X))
		f.eff = f.eff || e.RTOverflow
	case *syntax.BinE:
		if e.Call != nil {
			return g.effects(e.Call)
		}
		f.add(g.effects(e.L))
		f.add(g.effects(e.R))
		f.eff = f.eff || e.RTCheck || e.RTOverflow || e.RTShift
	case *syntax.IndexE:
		f.add(g.effects(e.Arr))
		f.add(g.effects(e.Idx))
		f.eff = f.eff || e.RTCheck
	case *syntax.SliceE: // a view
		f.add(g.effects(e.Arr))
		f.add(g.effects(e.Lo))
		f.add(g.effects(e.Hi))
		f.eff = f.eff || e.RTCheck
	case *syntax.FieldE:
		f.add(g.effects(e.X))
	case *syntax.IfE:
		f.add(g.effects(e.Cond))
		f.add(g.effects(e.Then))
		f.add(g.effects(e.Else))
	case *syntax.BlockE:
		if len(e.Stmts) > 0 {
			return everything()
		}
		f.add(g.effects(e.Result))
	case *syntax.TupleE:
		for _, x := range e.Elems {
			f.add(g.effects(x))
		}
	case *syntax.RecE:
		for _, x := range e.Fields {
			f.add(g.effects(x.Val))
		}
	case *syntax.MatchE:
		f.add(g.effects(e.Scrut))
		for _, a := range e.Arms {
			f.add(g.effects(a.Body))
		}
		f.eff = f.eff || e.RTCheck
		if r := root(e.Scrut); e.Owned && r != "" {
			f.write(r) // its nodes are freed
		}
	case *syntax.ClosureE:
		f.readAll = true // its captures
	case *syntax.CallE:
		return g.callEffects(e)
	default: // a select, ...
		return everything()
	}
	return f
}

// mayFail tells whether a precondition of the call e is tested because
// its proof failed. The tests a hardened build adds are no effect: they
// were proved, and pinning the order for them would cost time.
func mayFail(e *syntax.CallE) bool {
	return slices.ContainsFunc(e.ReqChecks, func(rc syntax.ReqCheck) bool { return !rc.Proved })
}

func (g *gen) callEffects(e *syntax.CallE) *fx {
	f := &fx{}
	if e.Erased || e.FnValue {
		return f
	}
	for _, a := range e.Args {
		f.add(g.effects(a))
	}
	if e.Ctor != nil {
		return f // builds a value
	}
	if stopsProgram[e.Name] && g.fnCallee(e) == nil && e.Indirect == nil {
		return everything() // what comes after it was proved only because it never runs
	}
	if e.Field != nil {
		f.add(g.effects(e.Field))
	}
	d := g.fnCallee(e)
	user := d != nil || e.Indirect != nil || e.Field != nil || e.Dyn != nil || e.DynPack != nil
	if e.Indirect != nil && e.Field == nil {
		f.read(e.Name)
	}
	switch {
	case e.RTCheck || e.RTConv || mayFail(e) || e.Indirect != nil || e.Field != nil || e.Dyn != nil:
		f.eff = true
	case e.DynPack != nil:
	case d != nil:
		f.eff = f.eff || !g.pureFn(d)
	default:
		f.eff = f.eff || !pureBuiltin(e)
	}
	if !user && nonConsuming[e.Name] {
		return f
	}
	prts := g.paramRTs(e)
	for i, a := range e.Args {
		rt := a.Info().RT
		lent := prts[i] != nil && prts[i].Ref
		if r := root(a); r != "" && (lent || rt == nil || !g.copyable(rt)) {
			f.write(r)
		}
	}
	return f
}

// operands are the operands of e whose relative order the C of e
// leaves open, which of them must stay in place (a record lent as a
// place, or an extern fn's callback) and which are lent arrays
// (lentArray). nil when e has none, or evaluates them in order
// already.
func (g *gen) operands(e syntax.Expr) (ops []syntax.Expr, keep, lent []bool) {
	switch e := e.(type) {
	case *syntax.BinE:
		switch {
		case e.Call != nil, e.Op == "&&", e.Op == "||", e.Op == "==>", e.RTCheck, e.RTProved, e.RTOverflow, e.RTShift, e.Op == ">>":
			return nil, nil, nil // a call, short-circuits, or temporaries in order (gradual.go)
		}
		return []syntax.Expr{e.L, e.R}, nil, nil
	case *syntax.IndexE:
		if e.RTCheck || e.RTProved {
			return nil, nil, nil
		}
		return []syntax.Expr{e.Arr, e.Idx}, nil, nil
	case *syntax.CallE:
		if e.Erased || e.FnValue || e.Ctor != nil || len(e.ReqChecks) > 0 || len(e.Args) < 2 || e.Name == syntax.FmtName {
			return nil, nil, nil
		}
		keep, lent = g.lentArgs(e)
		return e.Args, keep, lent
	}
	return nil, nil, nil
}

// lentArgs tells which arguments of the call e must stay in place, and which
// are lent arrays (see operands).
func (g *gen) lentArgs(e *syntax.CallE) (keep, lent []bool) {
	prts := g.paramRTs(e)
	keep, lent = make([]bool, len(e.Args)), make([]bool, len(e.Args))
	d := g.fdecls[e.Name]
	for i := range e.Args {
		keep[i] = prts[i] != nil && prts[i].Ref
		lent[i] = g.lentArray(e, i)
		if d != nil && d.Extern && e.CName == "" && i < len(d.Params) {
			if _, ok := d.Params[i].Ty.(*syntax.TFn); ok {
				keep[i] = true
			}
		}
	}
	return keep, lent
}

// lentArray tells whether argument i of the call e is an array variable
// (or an array field of one) lent to a '&' parameter: C passes the
// array's struct, which no other operand can change (a borrow writes
// elements, never the length or the buffer), so its evaluation reads
// nothing that matters.
func (g *gen) lentArray(e *syntax.CallE, i int) bool {
	x := e.Args[i]
	if rt := x.Info().RT; rt == nil || rt.Kind != syntax.RArr {
		return false
	}
	for f, ok := x.(*syntax.FieldE); ok; f, ok = x.(*syntax.FieldE) {
		x = f.X
	}
	if v, ok := x.(*syntax.VarE); !ok || root(v) == "" {
		return false
	}
	if d := g.fnCallee(e); d != nil {
		if i < len(d.Params) {
			_, ok := d.Params[i].Ty.(*syntax.TRef)
			return ok
		}
		return false
	}
	return e.Indirect == nil && e.Dyn == nil && nonConsuming[e.Name]
}

// lentFx is what evaluating a lent array variable may do: nothing,
// but it must not move past code that may assign the variable.
func lentFx(e syntax.Expr) *fx {
	f := &fx{}
	f.read("\x00" + root(e)) // written only by writeAll
	return f
}

// order binds the operands ops that must be evaluated before later ones: it
// returns their declarations, "" if none is needed. An operand marked keep is
// a place: it is bound only if finding it has an effect, as in 'r[pick()]',
// and then by its address. Until done is called, g.expr gives the bound
// operands' temporaries.
//
// temps are the temporaries that operands are parts of (temp.go). They are
// bound too, each in its operand's place.
func (g *gen) order(ops []syntax.Expr, keep, lent []bool, temps ...syntax.Expr) (pre string, done func()) {
	n := len(ops)
	fxs := make([]*fx, n)
	for i, x := range ops {
		fxs[i] = g.effects(x)
		if lent != nil && lent[i] {
			fxs[i] = lentFx(x)
		}
	}
	bind := make([]bool, n)
	any := len(temps) > 0
	for i := 0; i < n-1; i++ {
		if keep != nil && keep[i] && !fxs[i].eff {
			continue
		}
		for j := i + 1; j < n; j++ {
			if conflict(fxs[i], fxs[j]) {
				bind[i], any = true, true
				break
			}
		}
	}
	if !any {
		return "", func() {}
	}
	var b strings.Builder
	var bound []syntax.Expr
	hold := func(x syntax.Expr, place bool) {
		if _, ok := g.bound[x]; ok {
			return // around e already (withTemps)
		}
		var c, use string
		if place && isPlace(x) {
			c, use = "&("+g.lvalue(x)+")", "(*o_%d)"
		} else {
			c, use = g.expr(x), "o_%d"
		}
		g.counter++
		fmt.Fprintf(&b, "__auto_type o_%d = %s; ", g.counter, c)
		if g.bound == nil {
			g.bound = map[syntax.Expr]string{}
		}
		g.bound[x] = fmt.Sprintf(use, g.counter)
		bound = append(bound, x)
	}
	for i, x := range ops {
		t := tempRoot(x)
		if slices.Contains(temps, t) {
			hold(t, false)
		}
		if bind[i] {
			hold(x, keep != nil && keep[i])
		}
	}
	return b.String(), func() {
		for _, x := range bound {
			delete(g.bound, x)
		}
	}
}

// fnCallee is the fn a direct call e calls, or nil (a built-in, a
// function value, a trait object).
func (g *gen) fnCallee(e *syntax.CallE) *syntax.FnDecl {
	if e.Indirect != nil || e.Field != nil || e.Dyn != nil {
		return nil
	}
	if e.CName != "" {
		if d := g.fdecls[e.CName]; d != nil {
			return d
		}
	}
	return g.fdecls[e.Name]
}

// pureFn tells whether a call of d only computes: it does no input or
// output, uses no channel or task, calls no function value, trait
// object or extern fn (but 'parallel' ones), has no runtime check that
// may stop the program, and ends (no loop without 'decreases', no
// recursion without it). Found once for every fn of the program: a fn
// is impure if it does one of these itself or calls an impure fn.
func (g *gen) pureFn(d *syntax.FnDecl) bool {
	if g.impure == nil {
		g.findImpure()
	}
	return !g.impure[d]
}

func (g *gen) findImpure() {
	g.impure = map[*syntax.FnDecl]bool{}
	callees := map[*syntax.FnDecl][]*syntax.FnDecl{}
	callers := map[*syntax.FnDecl][]*syntax.FnDecl{}
	var work []*syntax.FnDecl
	for _, d := range g.fdecls {
		if _, done := callees[d]; done {
			continue // a generic instance is listed under two names
		}
		callees[d] = nil
		bad := false
		switch {
		case d.Extern:
			bad = !d.Parallel
		case d.Body == nil:
		default:
			bad = g.walkCode(d.Body, func(c *syntax.CallE) { callees[d] = append(callees[d], g.fnCallee(c)) })
		}
		if bad {
			g.impure[d] = true
			work = append(work, d)
		}
	}
	for d, cs := range callees {
		for _, c := range cs {
			callers[c] = append(callers[c], d)
		}
	}
	// Recursion without a measure may not end.
	for d := range callees {
		if g.impure[d] || len(d.Decreases) > 0 {
			continue
		}
		seen := map[*syntax.FnDecl]bool{}
		stack := append([]*syntax.FnDecl(nil), callees[d]...)
		for len(stack) > 0 && !g.impure[d] {
			c := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			if c == d {
				g.impure[d] = true
				work = append(work, d)
			} else if !seen[c] {
				seen[c] = true
				stack = append(stack, callees[c]...)
			}
		}
	}
	for len(work) > 0 {
		d := work[len(work)-1]
		work = work[:len(work)-1]
		for _, c := range callers[d] {
			if !g.impure[c] {
				g.impure[c] = true
				work = append(work, c)
			}
		}
	}
}

// walkCode reports whether the code e itself may do more than compute
// (see pureFn), and calls call for each direct call of a fn it makes.
// Erased code is skipped; a statement or expression it does not know
// counts as an effect.
func (g *gen) walkCode(e syntax.Expr, call func(*syntax.CallE)) bool {
	bad := false
	var w func(syntax.Expr)
	w = func(e syntax.Expr) {
		if bad {
			return
		}
		if e != nil && e.Info().RTFit != "" {
			bad = true
			return
		}
		switch e := e.(type) {
		case nil, *syntax.IntE, *syntax.BoolE, *syntax.StrE, *syntax.FloatE, *syntax.UnitE, *syntax.VarE, *syntax.ClosureE:
		case *syntax.UnE:
			if e.Call != nil {
				w(e.Call)
				return
			}
			bad = e.RTOverflow
			w(e.X)
		case *syntax.BinE:
			if e.Call != nil {
				w(e.Call)
				return
			}
			bad = e.RTCheck || e.RTOverflow || e.RTShift
			w(e.L)
			w(e.R)
		case *syntax.IndexE:
			bad = e.RTCheck
			w(e.Arr)
			w(e.Idx)
		case *syntax.SliceE:
			bad = e.RTCheck
			w(e.Arr)
			w(e.Lo)
			w(e.Hi)
		case *syntax.FieldE:
			w(e.X)
		case *syntax.TupleE:
			for _, x := range e.Elems {
				w(x)
			}
		case *syntax.RecE:
			for _, x := range e.Fields {
				w(x.Val)
			}
		case *syntax.IfE:
			w(e.Cond)
			w(e.Then)
			w(e.Else)
		case *syntax.MatchE:
			bad = e.RTCheck
			w(e.Scrut)
			for _, a := range e.Arms {
				w(a.Body)
			}
		case *syntax.CallE:
			if e.Erased {
				return
			}
			for _, a := range e.Args {
				w(a)
			}
			if e.Field != nil {
				w(e.Field)
			}
			switch {
			case e.RTCheck || e.RTConv || mayFail(e) || e.Indirect != nil || e.Field != nil || e.Dyn != nil:
				bad = true
			case e.Ctor != nil || e.FnValue || e.DynPack != nil:
			case g.fnCallee(e) != nil:
				call(e)
			default:
				bad = !pureBuiltin(e)
			}
		case *syntax.BlockE:
			for _, s := range e.Stmts {
				switch s := s.(type) {
				case *syntax.AssertS, *syntax.RevealS, *syntax.BreakS, *syntax.ContinueS:
				case *syntax.LetS:
					if !s.Ghost {
						w(s.Val)
					}
				case *syntax.VarS:
					if !s.Ghost {
						w(s.Val)
					}
				case *syntax.AssignS:
					if !s.Ghost {
						w(s.Val)
					}
				case *syntax.LetTupS:
					w(s.Val)
				case *syntax.LetRecS:
					w(s.Val)
				case *syntax.AssignIdxS:
					bad = bad || s.RTCheck
					w(s.Arr)
					w(s.Idx)
					w(s.Val)
				case *syntax.AssignFieldS:
					w(s.Place)
					w(s.Val)
				case *syntax.ExprS:
					w(s.X)
				case *syntax.ReturnS:
					w(s.Val)
				case *syntax.WhileS:
					bad = bad || len(s.Decreases) == 0
					w(s.Cond)
					w(s.Body)
				case *syntax.ForS:
					w(s.Iter)
					w(s.Lo)
					w(s.Hi)
					w(s.Step)
					w(s.Body)
				default: // spawn, ...
					bad = true
				}
			}
			w(e.Result)
		default: // select, ...
			bad = true
		}
	}
	w(e)
	return bad
}

// parentFirst reports whether the heap node of the constructor call e is
// allocated before its payload is evaluated: a payload that calls
// functions may build a tree, and a parent in front of its children
// lies in memory in the order in which a walk from the root reads it
// (summing a tree of 2^25 nodes took half the time). The program cannot
// tell. An expression that may leave through a break or '?' would leak
// the node, so a payload has to consist of calls and operators.
func parentFirst(e *syntax.CallE) bool {
	calls := false
	var plain func(x syntax.Expr) bool
	plain = func(x syntax.Expr) bool {
		switch x := x.(type) {
		case *syntax.IntE, *syntax.BoolE, *syntax.StrE, *syntax.FloatE, *syntax.UnitE, *syntax.VarE:
			return true
		case *syntax.UnE:
			return plain(x.X)
		case *syntax.BinE:
			return plain(x.L) && plain(x.R)
		case *syntax.FieldE:
			return plain(x.X)
		case *syntax.IndexE:
			return plain(x.Arr) && plain(x.Idx)
		case *syntax.SliceE:
			return plain(x.Arr) && plain(x.Lo) && plain(x.Hi)
		case *syntax.CallE:
			if x.Ctor == nil {
				calls = true
			}
			for _, a := range x.Args {
				if !plain(a) {
					return false
				}
			}
			return true
		}
		return false
	}
	for _, a := range e.Args {
		if !plain(a) {
			return false
		}
	}
	return calls
}
