package check

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
)

// The propagation operator 'e?'.
//
// Before anything else is checked, desugarTry rewrites every '?' in a
// function that returns result[U, E] (option[U]) into a 'match' that
// holds the rest of the function's result in its Ok (Some) arm:
//
//	let x = f(a)?; rest   =>   match f(a) { Ok(f?) => { let x = f?; rest }, Err(error) => Err(error) }
//
// The 'match' is marked (MatchE.Try), so the checker can say what is
// wrong in terms of '?' (tryCheck). A '?' is rewritten only where the
// rest of its block is the rest of the function: in the statements and
// result of the body, and of the branches of an if/match/select that
// is the body's result (tail positions). Elsewhere the rest of the
// function is not a 'match' arm, so a '?' returns at once (ReturnS):
// in loop bodies, and in the branches of an if/match/select or a block
// that is a statement (its value dropped), the Err arm is
// '{ return Err(error); }' (stmtMode). Inside a statement or result,
// the operands of its '?'s are evaluated first, in source order (they
// are hoisted), except where they would run conditionally: in
// branches, on the right of '&&'/'||', in nested blocks, loop
// conditions and invariants; a '?' there gets an error (TryE.Bad), as
// does one in a function that returns something else, in a lemma or in
// erased code. In a closure, a '?' returns from the closure.

// tryKind is "result" or "option" when d's declared result allows '?'.
func tryKind(d *syntax.FnDecl) string {
	if d.Ret == nil || len(d.Ret.Tys) != 1 {
		return ""
	}
	if n, ok := d.Ret.Tys[0].(*syntax.TNamed); ok && len(n.TypeArgs) > 0 && (n.Name == "result" || n.Name == "option") {
		return n.Name
	}
	return ""
}

// desugarTry rewrites the '?'s of every function of prog (see above).
func desugarTry(prog *syntax.Program) {
	for _, d := range withTraitMethods(prog) {
		desugarFors(d)   // forin.go: 'for x in a' becomes a counted loop
		desugarDefers(d) // defer.go: deferred code goes to the exits
		desugarClosures(d)
		if !hasTry(d) {
			continue
		}
		ds := &desugarer{d: d, kind: tryKind(d), used: map[string]int{}}
		switch {
		case d.Kind != syntax.KFn:
			ds.why = func(t *syntax.TryE) *diag.Error {
				return diag.Errorf(t.Pos, "'?' cannot be used in a %s: it returns early at run time, and %ss do not run", d.Kind, d.Kind).
					Note("match the value instead")
			}
		case ds.kind == "":
			ret := "unit"
			if d.Ret != nil {
				var ts []string
				for _, t := range d.Ret.Tys {
					ts = append(ts, syntax.TypeString(t))
				}
				ret = strings.Join(ts, ", ")
				if len(ts) > 1 {
					ret = "(" + ret + ")"
				}
			}
			ds.why = func(t *syntax.TryE) *diag.Error {
				return diag.Errorf(t.Pos, "'?' can only be used in a function that returns result[T, E] or option[T], but '%s' returns %s", d.Name, ret).
					Note("'?' returns the Err (or None) from the whole function; here, take the value apart with 'match' instead")
			}
		default:
			ds.ret = true
			if d.Body != nil {
				d.Body = ds.tail(d.Body)
			}
		}
		// Every '?' left over gets an error saying why.
		mark := func(e syntax.Expr) {
			walkExpr(e, func(x syntax.Expr) {
				if t, ok := x.(*syntax.TryE); ok && t.Bad == nil {
					if ds.why != nil {
						t.Bad = ds.why(t)
					} else {
						t.Bad = misplacedTry(t.Pos)
					}
				}
			})
		}
		mark(d.Body)
		clause := func(what string, es []syntax.Expr) {
			for _, e := range es {
				walkExpr(e, func(x syntax.Expr) {
					if t, ok := x.(*syntax.TryE); ok && t.Bad == nil {
						t.Bad = diag.Errorf(t.Pos, "'?' cannot be used in a '%s' clause: it is a fact for proofs, never run", what).
							Note("state the fact about a value the function has, e.g. with a parameter of the Ok type")
					}
				})
			}
		}
		clause("requires", d.Requires)
		clause("ensures", d.Ensures)
		clause("decreases", d.Decreases)
	}
}

// desugarClosures rewrites the '?'s in the closures of d, innermost
// first: a '?' returns from the closure, so it is allowed when the
// closure's written result type is result[T, E] or option[T].
func desugarClosures(d *syntax.FnDecl) {
	var cls []*syntax.ClosureE
	walkExpr(d.Body, func(x syntax.Expr) {
		if c, ok := x.(*syntax.ClosureE); ok {
			cls = append(cls, c)
		}
	})
	for i := len(cls) - 1; i >= 0; i-- {
		c := cls[i]
		cd := &syntax.FnDecl{Pos: c.Pos, Kind: syntax.KFn, Name: closureName, Ret: c.Ret, Body: c.Body}
		if !hasTry(cd) {
			continue
		}
		ds := &desugarer{d: cd, kind: tryKind(cd), used: map[string]int{}}
		if ds.kind == "" {
			ds.why = func(t *syntax.TryE) *diag.Error {
				return diag.Errorf(t.Pos, "'?' in a closure needs the closure's result type written as result[T, E] or option[T]").
					Note("'?' returns the Err (or None) from the closure: write it like |x: int| -> result[int, E] { ... }")
			}
		} else {
			ds.ret = true // an early '?' returns from the closure
			c.Body = ds.tail(c.Body)
		}
		walkExpr(c.Body, func(x syntax.Expr) {
			if t, ok := x.(*syntax.TryE); ok && t.Bad == nil {
				if ds.why != nil {
					t.Bad = ds.why(t)
				} else {
					t.Bad = misplacedTry(t.Pos)
				}
			}
		})
	}
}

func hasTry(d *syntax.FnDecl) bool {
	found := false
	f := func(x syntax.Expr) {
		if _, ok := x.(*syntax.TryE); ok {
			found = true
		}
	}
	walkExpr(d.Body, f)
	for _, e := range d.Requires {
		walkExpr(e, f)
	}
	for _, e := range d.Ensures {
		walkExpr(e, f)
	}
	for _, e := range d.Decreases {
		walkExpr(e, f)
	}
	return found
}

func misplacedTry(pos diag.Pos) *diag.Error {
	return diag.Errorf(pos, "'?' cannot be used here: it may only return early from a statement of the function body, or from a branch that gives the function's result").
		Note("move it into a 'let' before this expression: let v = e?;")
}

type desugarer struct {
	d        *syntax.FnDecl
	kind     string
	used     map[string]int
	why      func(t *syntax.TryE) *diag.Error // set when no '?' is allowed
	ret      bool                             // a '?' may return at once (ReturnS) from the function or closure
	stmtMode bool                             // the Err arm returns at once (in a loop body or a statement's branches)
}

// tryBind is one hoisted '?': its operand, and the name its value gets.
type tryBind struct {
	name    string
	x       syntax.Expr
	pos     diag.Pos
	cleanup []syntax.Stmt // what the early return runs first (defer.go)
}

// tail rewrites the '?'s of e, an expression in tail position.
func (ds *desugarer) tail(e syntax.Expr) syntax.Expr {
	switch x := e.(type) {
	case nil:
		return nil
	case *syntax.BlockE:
		return ds.block(x, 0)
	case *syntax.IfE:
		var bs []tryBind
		x.Cond = ds.hoist(x.Cond, &bs)
		x.Then = ds.tail(x.Then)
		x.Else = ds.tail(x.Else)
		return ds.wrap(bs, x)
	case *syntax.MatchE:
		var bs []tryBind
		x.Scrut = ds.hoist(x.Scrut, &bs)
		for _, a := range x.Arms {
			a.Body = ds.tail(a.Body)
		}
		return ds.wrap(bs, x)
	case *syntax.SelectE:
		for _, a := range x.Arms {
			a.Body = ds.tail(a.Body)
		}
		return x
	}
	var bs []tryBind
	e = ds.hoist(e, &bs)
	return ds.wrap(bs, e)
}

// block rewrites b's statements from the from-th on and its result,
// all in tail position. A statement with a '?' and everything after
// it become the Ok arm of the 'match' that is b's new result.
func (ds *desugarer) block(b *syntax.BlockE, from int) *syntax.BlockE {
	for i := from; i < len(b.Stmts); i++ {
		var bs []tryBind
		ds.stmt(b.Stmts[i], &bs)
		if len(bs) == 0 {
			continue
		}
		rest := &syntax.BlockE{Node: syntax.Node{Pos: b.Stmts[i].StmtPos()}, Stmts: b.Stmts[i:], Result: b.Result}
		rest = ds.block(rest, 1)
		b.Stmts = b.Stmts[:i:i]
		b.Result = ds.wrap(bs, rest)
		return b
	}
	b.Result = ds.tail(b.Result)
	return b
}

// ghostTry marks the '?'s in a ghost's value: it is erased, never run.
func ghostTry(e syntax.Expr, what string) {
	walkExpr(e, func(x syntax.Expr) {
		if t, ok := x.(*syntax.TryE); ok && t.Bad == nil {
			t.Bad = diag.Errorf(t.Pos, "'?' cannot be used in a '%s': ghosts are erased and never run", what).
				Note("bind the value first: let v = e?; ghost let g = v;")
		}
	})
}

// stmt hoists the '?'s of s into bs.
func (ds *desugarer) stmt(s syntax.Stmt, bs *[]tryBind) {
	switch s := s.(type) {
	case *syntax.LetS:
		if s.Ghost {
			ghostTry(s.Val, "ghost let")
			return
		}
		s.Val = ds.hoist(s.Val, bs)
	case *syntax.VarS:
		if s.Ghost {
			ghostTry(s.Val, "ghost var")
			return
		}
		s.Val = ds.hoist(s.Val, bs)
	case *syntax.AssignS:
		if s.Ghost {
			ghostTry(s.Val, "ghost assignment")
			return
		}
		s.Val = ds.hoist(s.Val, bs)
	case *syntax.ExprS:
		s.X = ds.hoist(s.X, bs)
		ds.stmtBranches(s.X)
	case *syntax.LetTupS:
		s.Val = ds.hoist(s.Val, bs)
	case *syntax.LetRecS:
		s.Val = ds.hoist(s.Val, bs)
	case *syntax.AssignIdxS:
		s.Idx = ds.hoist(s.Idx, bs)
		s.Val = ds.hoist(s.Val, bs)
	case *syntax.AssignFieldS:
		s.Val = ds.hoist(s.Val, bs)
	case *syntax.SpawnS:
		for i, a := range s.Call.Args {
			s.Call.Args[i] = ds.hoist(a, bs)
		}
	case *syntax.ForS:
		s.Lo = ds.hoist(s.Lo, bs)
		s.Hi = ds.hoist(s.Hi, bs)
		s.Step = ds.hoist(s.Step, bs)
		ds.loopBody(s.Body)
		for _, inv := range s.Clauses() {
			ds.inLoop(inv)
		}
	case *syntax.WhileS:
		ds.inLoop(s.Cond)
		ds.loopBody(s.Body)
		for _, inv := range s.Invs {
			ds.inLoop(inv)
		}
		for _, m := range s.Decreases {
			ds.inLoop(m)
		}
	case *syntax.AssertS:
		var by syntax.Expr = s.Cond
		if s.By != nil {
			by = &syntax.TupleE{Elems: []syntax.Expr{s.Cond, s.By}} // both parts, one walk
		}
		walkExpr(by, func(x syntax.Expr) {
			if t, ok := x.(*syntax.TryE); ok && t.Bad == nil {
				t.Bad = diag.Errorf(t.Pos, "'?' cannot be used in an 'assert': asserts are erased and never run").
					Note("bind the value first: let v = e?; assert ...")
			}
		})
	}
}

// inLoop rejects every '?' in e, a loop's condition, invariant or
// measure: they are evaluated many times or only in proofs.
func (ds *desugarer) inLoop(e syntax.Expr) {
	walkExpr(e, func(x syntax.Expr) {
		if t, ok := x.(*syntax.TryE); ok && t.Bad == nil {
			t.Bad = diag.Errorf(t.Pos, "'?' cannot be used in a loop's condition, invariant or measure").
				Note("bind the value before the loop (let v = e?;) or in the body, and test that")
		}
	})
}

// loopBody rewrites the '?'s of a loop body: each returns at once from
// the function (or closure).
func (ds *desugarer) loopBody(b *syntax.BlockE) {
	if !ds.ret {
		return
	}
	saved := ds.stmtMode
	ds.stmtMode = true
	ds.block(b, 0)
	ds.stmtMode = saved
}

// stmtBranches rewrites the '?'s in the branches of x, the expression of
// a statement: its value is dropped, so a '?' there returns at once.
func (ds *desugarer) stmtBranches(x syntax.Expr) {
	if !ds.ret {
		return
	}
	saved := ds.stmtMode
	ds.stmtMode = true
	defer func() { ds.stmtMode = saved }()
	switch x := x.(type) {
	case *syntax.IfE:
		x.Then = ds.tail(x.Then)
		x.Else = ds.tail(x.Else)
	case *syntax.MatchE:
		for _, a := range x.Arms {
			a.Body = ds.tail(a.Body)
		}
	case *syntax.SelectE:
		for _, a := range x.Arms {
			a.Body = ds.tail(a.Body)
		}
	case *syntax.BlockE:
		ds.block(x, 0)
	}
}

// hoist replaces each '?' evaluated unconditionally in e (innermost
// first, left to right) by a name for its Ok value, and appends the
// operand to bs. A '?' that would run conditionally is left for the
// error pass.
func (ds *desugarer) hoist(e syntax.Expr, bs *[]tryBind) syntax.Expr {
	switch x := e.(type) {
	case nil:
		return nil
	case *syntax.TryE:
		if x.Bad != nil {
			return x
		}
		op := ds.hoist(x.X, bs)
		name := ds.fresh(op)
		*bs = append(*bs, tryBind{name: name, x: op, pos: x.Pos, cleanup: x.Cleanup})
		return &syntax.VarE{Node: syntax.Node{Pos: x.Pos}, Name: name}
	case *syntax.BinE:
		x.L = ds.hoist(x.L, bs)
		if x.Op != "&&" && x.Op != "||" && x.Op != "==>" {
			x.R = ds.hoist(x.R, bs)
		}
	case *syntax.UnE:
		x.X = ds.hoist(x.X, bs)
	case *syntax.CallE:
		for i, a := range x.Args {
			x.Args[i] = ds.hoist(a, bs)
		}
	case *syntax.IndexE:
		x.Arr = ds.hoist(x.Arr, bs)
		x.Idx = ds.hoist(x.Idx, bs)
	case *syntax.FieldE:
		x.X = ds.hoist(x.X, bs)
	case *syntax.TupleE:
		for i, a := range x.Elems {
			x.Elems[i] = ds.hoist(a, bs)
		}
	case *syntax.RecE:
		for i := range x.Fields {
			x.Fields[i].Val = ds.hoist(x.Fields[i].Val, bs)
		}
	case *syntax.IfE:
		x.Cond = ds.hoist(x.Cond, bs)
	case *syntax.MatchE:
		x.Scrut = ds.hoist(x.Scrut, bs)
	}
	return e
}

// fresh names the Ok value of the operand x: 'f?' for a call of f. The
// '?' keeps it apart from every name the program can write.
func (ds *desugarer) fresh(x syntax.Expr) string {
	base := "value"
	switch x := x.(type) {
	case *syntax.CallE:
		base = x.Name
	case *syntax.VarE:
		base = x.Name
	}
	base += "?"
	ds.used[base]++
	if n := ds.used[base]; n > 1 {
		return fmt.Sprintf("%s%d", base, n)
	}
	return base
}

// wrap puts body inside the matches of bs, the first outermost.
func (ds *desugarer) wrap(bs []tryBind, body syntax.Expr) syntax.Expr {
	ok, bad := "Ok", "Err"
	if ds.kind == "option" {
		ok, bad = "Some", "None"
	}
	for i := len(bs) - 1; i >= 0; i-- {
		b := bs[i]
		errArm := &syntax.MatchArm{Pos: b.pos, Variant: bad, Body: &syntax.VarE{Node: syntax.Node{Pos: b.pos}, Name: bad}}
		if ds.kind == "result" {
			errArm.Binds, errArm.BindPos = []string{"error?"}, []diag.Pos{b.pos}
			errArm.Body = &syntax.CallE{Node: syntax.Node{Pos: b.pos}, Name: bad,
				Args: []syntax.Expr{&syntax.VarE{Node: syntax.Node{Pos: b.pos}, Name: "error?"}}}
		}
		info := &syntax.TryInfo{Kind: ds.kind, Pos: b.pos}
		if ds.stmtMode {
			// The rest of the function is not this match's arm: return now.
			errArm.Body = &syntax.BlockE{Node: syntax.Node{Pos: b.pos},
				Stmts: append(b.cleanup, &syntax.ReturnS{Pos: b.pos, Val: errArm.Body})}
		} else if len(b.cleanup) > 0 {
			errArm.Body = &syntax.BlockE{Node: syntax.Node{Pos: b.pos}, Stmts: b.cleanup, Result: errArm.Body}
		}
		if len(b.cleanup) > 0 {
			info.Cleaned = map[string]bool{}
			for _, st := range b.cleanup {
				walkExpr(st.(*syntax.ExprS).X, func(x syntax.Expr) {
					if v, ok := x.(*syntax.VarE); ok {
						info.Cleaned[v.Name] = true
					}
				})
			}
		}
		body = &syntax.MatchE{Node: syntax.Node{Pos: b.pos}, Scrut: b.x, Try: info,
			Arms: []*syntax.MatchArm{
				{Pos: b.pos, Variant: ok, Binds: []string{b.name}, BindPos: []diag.Pos{b.pos}, Body: body},
				errArm,
			}}
	}
	return body
}

// outsideLoop reports whether b was bound before the loop l.
func outsideLoop(l *loopCtx, b *binding) bool {
	for s := l.scope; s != nil; s = s.up {
		if s.b == b {
			return true
		}
	}
	return false
}

// tryCheck checks the scrutinee of a match made from '?' (of enum type
// et) against the function's result, and that no linear value would be
// left behind by the early return.
func (fs *fstate) tryCheck(e *syntax.MatchE, et TyEnum) {
	t := e.Try
	def := fs.c.enums.at(et.Name)
	ret, _ := fs.sig.RetTy.(TyEnum)
	rdef, _ := fs.c.enums.get(ret.Name)
	want := "result[T, E]"
	if t.Kind == "option" {
		want = "option[T]"
	}
	if def.Generic != t.Kind || rdef == nil {
		throw(diag.Errorf(t.Pos, "'?' needs %s here, since '%s' returns %s, but this is %s", want, fs.sig.Decl.Name, ret.Name, et.Name).
			Note("turn the value into %s with 'match' first", want))
	}
	if t.Kind == "result" {
		g := fs.c.genEnums[t.Kind]
		if g != nil && len(g.TypeParams) > 0 {
			p := g.TypeParams[len(g.TypeParams)-1].Name
			have, need := syntax.TypeString(def.TypeArgs[p]), syntax.TypeString(rdef.TypeArgs[p])
			if have != need && !fs.convertErr(e, have, need) { // convert.go
				throw(diag.Errorf(t.Pos, "'?' would return an error of type %s, but '%s' returns errors of type %s", have, fs.sig.Decl.Name, need).
					Note("declare the conversion '?' should apply: convert fn %s_to_%s(e: %s) -> %s = ...", ident(have), ident(need), have, need))
			}
		}
	}
	for s := fs.scope; s != nil; s = s.up {
		b := s.b
		if !fs.mustUse(b) || t.Cleaned[b.name] {
			continue
		}
		e := diag.Errorf(t.Pos, "'%s' would leak if this '?' returns early", b.name)
		if fs.loop != nil && outsideLoop(fs.loop, b) {
			e.Note("a '?' in a loop returns from the whole function, and '%s' (declared on line %d, before the loop) is linear and still owned there", b.name, b.pos.Line).
				Note("free it on every exit with 'defer free(%s);' after its declaration, or 'errdefer free(%s);' to free it only when a '?' returns early", b.name, b.name)
		} else {
			e.Note("'%s' (declared on line %d) is linear: use it up before the '?', or write 'defer free(%s);' (or 'errdefer free(%s);' to free it only when a '?' returns early) after its declaration", b.name, b.pos.Line, b.name, b.name)
		}
		fs.report(e)
		fs.setLenient(b)
	}
	// A 'once fn' owns what it captures, also what it names only after
	// the '?': an early return leaves that behind too.
	if cc := fs.clo; cc != nil && cc.kind == "once" {
		for _, b := range cc.onceOwned(fs) {
			fs.report(diag.Errorf(t.Pos, "'%s' would leak if this '?' returns early", b.name).
				Note("the 'once fn' closure owns '%s', which it captured: use it up before the '?', or take the value apart with 'match' and use up '%s' in both arms", b.name, b.name))
			fs.setLenient(b)
		}
	}
}
