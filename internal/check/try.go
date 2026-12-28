package check

import (
	"cmp"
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
// in loop bodies and conditions, and in the branches of any other
// if/match/select, block or right side of '&&'/'||', the Err arm is
// '{ return Err(error); }' (early).
//
// Inside a statement or result, the operands of its '?'s are evaluated
// first, in source order (they are hoisted). One that may not run (in a
// branch, or on the right of '&&'/'||', which becomes an 'if') stays in
// its branch. The whole 'if' is then what is hoisted, so that it keeps
// its place among the other '?'s and nothing of the statement has been
// evaluated (and could leak) when it returns; where nothing comes
// before it, it stays where it is, and so keeps its expected type
// (place). A '?' left in an invariant or erased code, in a lemma or in
// a function that returns something else gets an error (TryE.Bad). In a
// closure, a '?' returns from the closure.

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
	variants := map[string]*syntax.EnumDecl{}
	for _, ed := range prog.Enums {
		if ed.Pos.File == PreludeFile && (ed.Name == "result" || ed.Name == "option") {
			for _, v := range ed.Variants {
				variants[v.Name] = ed
			}
		}
	}
	for _, d := range withTraitMethods(prog) {
		desugarFors(d)   // forin.go: 'for x in a' becomes a counted loop
		desugarDefers(d) // defer.go: deferred code goes to the exits
		desugarClosures(d, variants)
		if !hasTry(d) {
			continue
		}
		ds := &desugarer{d: d, kind: tryKind(d), used: map[string]int{}, locals: localNames(d), variants: variants}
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
				err := diag.Errorf(t.Pos, "'?' can only be used in a function that returns result[T, E] or option[T], but '%s' returns %s", d.Name, ret)
				if d.Test {
					return err.Note("write '%s fn %s() -> result[unit, E]' with the type E of the error, and Ok(()) as the last expression: an Err fails the test and is printed", testWord(d), d.Name)
				}
				return err.Note("'?' returns the Err (or None) from the whole function; here, take the value apart with 'match' instead")
			}
		default:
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
func desugarClosures(d *syntax.FnDecl, variants map[string]*syntax.EnumDecl) {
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
		ds := &desugarer{d: cd, kind: tryKind(cd), used: map[string]int{}, locals: localNames(d), variants: variants}
		if ds.kind == "" {
			ds.why = func(t *syntax.TryE) *diag.Error {
				return diag.Errorf(t.Pos, "'?' in a closure needs the closure's result type written as result[T, E] or option[T]").
					Note("'?' returns the Err (or None) from the closure: write it like |x: int| -> result[int, E] { ... }")
			}
		} else {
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
	return diag.Errorf(pos, "'?' cannot be used here: only code that runs as a part of a statement, a result or a loop's condition may return early").
		Note("move it into a 'let' before this expression: let v = e?;")
}

type desugarer struct {
	d       *syntax.FnDecl
	kind    string
	used    map[string]int
	why     func(t *syntax.TryE) *diag.Error // set when no '?' is allowed
	early   bool                             // the Err arm returns at once: the rest of the function is not the Ok arm
	returns int                              // the early returns made so far
	locals  map[string]bool                  // every name the function binds

	variants map[string]*syntax.EnumDecl // Ok, Err, Some, None: their built-in enum
}

// tryBind is one hoisted '?': its operand, and the name its value gets.
// With let set it is a whole expression with early returns inside.
type tryBind struct {
	name    string
	x       syntax.Expr
	pos     diag.Pos
	let     bool
	cleanup []syntax.Stmt // what the early return runs first (defer.go)
	src     string        // the '?' as written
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
		x.Cond = ds.place(x.Cond, &bs)
		x.Then = ds.tail(x.Then)
		x.Else = ds.tail(x.Else)
		return ds.wrap(bs, x)
	case *syntax.MatchE:
		var bs []tryBind
		x.Scrut = ds.place(x.Scrut, &bs)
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
	e = ds.place(e, &bs)
	return ds.wrap(bs, e)
}

// inner rewrites the '?'s of e, whose value is used (or dropped) by the
// code after it, or that runs several times: each returns at once.
func (ds *desugarer) inner(e syntax.Expr) syntax.Expr {
	saved := ds.early
	ds.early = true
	e = ds.tail(e)
	ds.early = saved
	return e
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
		s.Val = ds.place(s.Val, bs)
	case *syntax.VarS:
		if s.Ghost {
			ghostTry(s.Val, "ghost var")
			return
		}
		s.Val = ds.place(s.Val, bs)
	case *syntax.AssignS:
		if s.Ghost {
			ghostTry(s.Val, "ghost assignment")
			return
		}
		s.Val = ds.place(s.Val, bs)
	case *syntax.ExprS:
		s.X = ds.place(s.X, bs)
	case *syntax.LetTupS:
		s.Val = ds.place(s.Val, bs)
	case *syntax.LetRecS:
		s.Val = ds.place(s.Val, bs)
	case *syntax.AssignIdxS:
		if _, ok := s.Idx.(*syntax.VarE); ok || literal(s.Idx) {
			s.Val = ds.place(s.Val, bs)
			return
		}
		s.Idx = ds.hoist(s.Idx, bs)
		s.Val = ds.hoist(s.Val, bs)
	case *syntax.AssignFieldS:
		s.Val = ds.place(s.Val, bs)
	case *syntax.SpawnS:
		for i, a := range s.Call.Args {
			s.Call.Args[i] = ds.hoist(a, bs)
		}
	case *syntax.ForS:
		s.Lo = ds.hoist(s.Lo, bs)
		s.Hi = ds.hoist(s.Hi, bs)
		s.Step = ds.hoist(s.Step, bs)
		ds.inner(s.Body)
		for _, inv := range s.Clauses() {
			ds.inLoop(inv)
		}
	case *syntax.WhileS:
		s.Cond = ds.inner(s.Cond) // evaluated again for every test
		ds.inner(s.Body)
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

// inLoop rejects every '?' in e, a loop's invariant or measure: they
// are evaluated only in proofs.
func (ds *desugarer) inLoop(e syntax.Expr) {
	walkExpr(e, func(x syntax.Expr) {
		if t, ok := x.(*syntax.TryE); ok && t.Bad == nil {
			t.Bad = diag.Errorf(t.Pos, "'?' cannot be used in a loop's invariant or measure: they are erased and never run").
				Note("bind the value before the loop (let v = e?;), and state the fact about that")
		}
	})
}

// place rewrites e where nothing of its statement is evaluated before
// it, and nothing with a '?' after it: the parts of e that may not run
// keep their '?'s, which return at once, and stay where they are. The
// other '?'s go to bs (hoist).
func (ds *desugarer) place(e syntax.Expr, bs *[]tryBind) syntax.Expr {
	if !tryIn(e) {
		return e
	}
	switch x := e.(type) {
	case *syntax.BlockE, *syntax.SelectE:
		return ds.inner(e)
	case *syntax.IfE:
		x.Cond = ds.place(x.Cond, bs)
		x.Then = ds.inner(x.Then)
		x.Else = ds.inner(x.Else)
		return x
	case *syntax.MatchE:
		x.Scrut = ds.place(x.Scrut, bs)
		for _, a := range x.Arms {
			a.Body = ds.inner(a.Body)
		}
		return x
	case *syntax.BinE:
		if (x.Op == "&&" || x.Op == "||") && tryIn(x.R) {
			// a && b  =>  if a { b } else { false }
			// a || b  =>  if a { true } else { b }
			r := &syntax.IfE{Node: syntax.Node{Pos: x.Pos}, Op: x.Op, Cond: ds.place(x.L, bs), Then: ds.inner(x.R)}
			r.Else = &syntax.BoolE{Node: syntax.Node{Pos: x.Pos}, Val: x.Op == "||"}
			if x.Op == "||" {
				r.Then, r.Else = r.Else, r.Then
			}
			return r
		}
	}
	// An operand with the only '?'s of e and nothing but literals before
	// it is in place too.
	var first *syntax.Expr
	if c, ok := e.(*syntax.CallE); ok && (c.Field != nil || ds.locals[c.Name]) {
		return ds.hoist(e, bs) // the function value comes first, and a 'once fn' is used up
	}
	for _, p := range operands(e) {
		if tryIn(*p) {
			if first != nil {
				return ds.hoist(e, bs)
			}
			first = p
		} else if first == nil && !literal(*p) {
			return ds.hoist(e, bs)
		}
	}
	if first == nil {
		return ds.hoist(e, bs)
	}
	*first = ds.place(*first, bs)
	return e
}

// deadTry is the message of the 'abort' that stands for the value of a '?'
// that always returns. It never runs.
const deadTry = "after a '?' that always returns"

// afterTry tells whether c is that 'abort'.
func afterTry(c *syntax.CallE) bool {
	s, ok := c.Args[0].(*syntax.StrE)
	return ok && s.Val == deadTry
}

// hoist replaces each '?' evaluated unconditionally in e (innermost
// first, left to right) by a name for its Ok value, and appends the
// operand to bs. A part of e with a '?' that may not run is replaced as
// a whole.
func (ds *desugarer) hoist(e syntax.Expr, bs *[]tryBind) syntax.Expr {
	if !tryIn(e) {
		return e
	}
	bin, _ := e.(*syntax.BinE)
	_, sel := e.(*syntax.SelectE)
	_, ifE := e.(*syntax.IfE)
	_, mat := e.(*syntax.MatchE)
	_, blk := e.(*syntax.BlockE)
	if sel || ifE || mat || blk || bin != nil && (bin.Op == "&&" || bin.Op == "||") && tryIn(bin.R) {
		n := ds.returns
		if e = ds.place(e, bs); ds.returns == n {
			return e
		}
		b := tryBind{name: ds.fresh(e), x: e, pos: e.Info().Pos, let: true}
		*bs = append(*bs, b)
		return &syntax.VarE{Node: syntax.Node{Pos: b.pos}, Name: b.name}
	}
	if x, ok := e.(*syntax.TryE); ok {
		src := srcText(x)
		op, returns := ds.written(ds.hoist(x.X, bs))
		name := ds.fresh(op)
		*bs = append(*bs, tryBind{name: name, x: op, pos: x.Pos, cleanup: x.Cleanup, src: src})
		if returns {
			// There is no value, so one of any type fits: what follows is
			// checked like the code after an abort, and never runs.
			return &syntax.CallE{Node: syntax.Node{Pos: x.Pos}, Name: "abort",
				Args: []syntax.Expr{&syntax.StrE{Node: syntax.Node{Pos: x.Pos}, Val: deadTry}}}
		}
		return &syntax.VarE{Node: syntax.Node{Pos: x.Pos}, Name: name}
	}
	for _, p := range operands(e) {
		*p = ds.hoist(*p, bs)
	}
	return e
}

// operands are the parts of e that are always evaluated, in order. The
// other kinds of expressions have none, or only erased ones.
func operands(e syntax.Expr) []*syntax.Expr {
	var out []*syntax.Expr
	switch x := e.(type) {
	case *syntax.BinE:
		out = append(out, &x.L)
		if x.Op != "==>" {
			out = append(out, &x.R)
		}
	case *syntax.UnE:
		out = append(out, &x.X)
	case *syntax.CallE:
		for i := range x.Args {
			out = append(out, &x.Args[i])
		}
	case *syntax.IndexE:
		out = append(out, &x.Arr, &x.Idx)
	case *syntax.SliceE: // a view
		out = append(out, &x.Arr, &x.Lo, &x.Hi)
	case *syntax.FieldE:
		out = append(out, &x.X)
	case *syntax.TupleE:
		for i := range x.Elems {
			out = append(out, &x.Elems[i])
		}
	case *syntax.RecE:
		for i := range x.Fields {
			out = append(out, &x.Fields[i].Val)
		}
	}
	return out
}

// localNames are the names d binds, its parameters included.
func localNames(d *syntax.FnDecl) map[string]bool {
	names := map[string]bool{}
	for _, p := range d.Params {
		names[p.Name] = true
	}
	rebinds(d.Body, func(name string, _ diag.Pos) { names[name] = true })
	return names
}

// written gives the operand op of a '?' that is a constructor the type
// arguments it cannot tell itself: 'Ok(x)?' has the error type of the
// function, and 'Err(e)?' and 'None?' (returns is true: they always
// return early) have no value, so any type does for it.
func (ds *desugarer) written(op syntax.Expr) (_ syntax.Expr, returns bool) {
	c, ok := op.(*syntax.CallE)
	if v, isVar := op.(*syntax.VarE); isVar {
		c, ok = &syntax.CallE{Node: v.Node, Name: v.Name, Bare: true}, true
	}
	if !ok || c.Field != nil || ds.locals[c.Name] || ds.variants[c.Name] == nil {
		return op, false
	}
	ed := ds.variants[c.Name]
	any := &syntax.TInt{Pos: c.Pos}
	give := func(i int, t syntax.TypeExpr) {
		n := ed.TypeParams[i].Name
		for _, sa := range c.StaticArgs {
			if sa.Name == n {
				return
			}
		}
		c.StaticArgs = append(c.StaticArgs, syntax.StaticArg{Name: n, Ty: t, Pos: c.Pos})
	}
	switch c.Name {
	case "Err", "None":
		give(0, any)
		return c, ed.Name == ds.kind
	case "Ok":
		if ed.Name != ds.kind {
			give(1, any) // the wrong kind of value: tryCheck says so
		} else if args := ds.d.Ret.Tys[0].(*syntax.TNamed).TypeArgs; len(args) == len(ed.TypeParams) {
			give(1, syntax.CloneType(args[1]))
		}
	}
	return c, false
}

func literal(e syntax.Expr) bool {
	switch e.(type) {
	case *syntax.IntE, *syntax.BoolE, *syntax.StrE, *syntax.FloatE, *syntax.UnitE:
		return true
	}
	return false
}

// tryIn reports whether e has a '?' to rewrite. (Those of a closure are
// its own, and were rewritten before.)
func tryIn(e syntax.Expr) bool {
	found := false
	walkExpr(e, func(x syntax.Expr) {
		if t, ok := x.(*syntax.TryE); ok && t.Bad == nil {
			found = true
		}
	})
	return found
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

// unnamed tells whether b is a part of an expression that a '?' split:
// its name (fresh) is none that a program can write.
func (b *binding) unnamed() bool { return strings.Contains(b.name, "?") }

// written is the source of an unnamed value, "..." if that is long.
func (b *binding) written() string { return cmp.Or(b.src, "...") }

// called names an unnamed value in a message.
func (b *binding) called() string {
	if b.src == "" {
		return "this " + shape(b.ty)
	}
	return fmt.Sprintf("the %s of '%s'", shape(b.ty), b.src)
}

// wrap puts body inside the matches of bs, the first outermost.
func (ds *desugarer) wrap(bs []tryBind, body syntax.Expr) syntax.Expr {
	ok, bad := "Ok", "Err"
	if ds.kind == "option" {
		ok, bad = "Some", "None"
	}
	for i := len(bs) - 1; i >= 0; i-- {
		b := bs[i]
		if b.let {
			let := &syntax.LetS{Pos: b.pos, Name: b.name, Val: b.x}
			if blk, ok := body.(*syntax.BlockE); ok {
				blk.Stmts = append([]syntax.Stmt{let}, blk.Stmts...)
			} else {
				body = &syntax.BlockE{Node: syntax.Node{Pos: b.pos}, Stmts: []syntax.Stmt{let}, Result: body}
			}
			continue
		}
		errArm := &syntax.MatchArm{Pos: b.pos, Variant: bad, Body: &syntax.VarE{Node: syntax.Node{Pos: b.pos}, Name: bad}}
		if ds.kind == "result" {
			errArm.Binds, errArm.BindPos = []string{"error?"}, []diag.Pos{b.pos}
			errArm.Body = &syntax.CallE{Node: syntax.Node{Pos: b.pos}, Name: bad,
				Args: []syntax.Expr{&syntax.VarE{Node: syntax.Node{Pos: b.pos}, Name: "error?"}}}
		}
		info := &syntax.TryInfo{Kind: ds.kind, Pos: b.pos, Value: b.src}
		if ds.early {
			// The rest of the function is not this match's arm: return now.
			info.Early = true
			ds.returns++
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

// tryScrut checks the operand of a '?', the scrutinee of the match e.
// When it has a structural error, or a type '?' cannot take, the error
// is reported and the type is nil. infer gives its type.
func (fs *fstate) tryScrut(e *syntax.MatchE, infer func() Ty) Ty {
	var st Ty
	ok := fs.recovering(e.Scrut, nil, func() {
		st = infer()
		if et, isEnum := st.(TyEnum); isEnum {
			fs.tryCheck(e, et)
		} else if !hasErr(st) {
			if n, never := st.(TyNever); never {
				throw(diag.Errorf(e.Try.Pos, "'?' needs a result[T, E] or option[T], and '%s' never gives a value", n.by).
					Note("use it without the '?': '%s' fits where a value of any type is expected", n.by))
			}
			throw(diag.Errorf(e.Try.Pos, "'?' needs a result[T, E] or option[T], but this is %s", shape(st)).
				Note("only a value that may be an Err (or None) can return early: use it without the '?'"))
		}
	})
	if !ok || hasErr(st) {
		return nil
	}
	return st
}

// afterBadTry checks the code after a '?' whose operand has an error (it
// is the body of the match's Ok arm), with an unknown value for the '?'.
func (fs *fstate) afterBadTry(e *syntax.MatchE, want expect) Ty {
	ok := e.Arms[0]
	saved := fs.scope
	fs.bind(ok.Binds[0], TyErr{}, false, e.Try.Pos)
	t := fs.inferExpect(ok.Body, want)
	fs.scope = saved
	return t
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
	if fs.dead != alive {
		return // after an abort: the process has ended (stop.go)
	}
	for s := fs.scope; s != nil; s = s.up {
		b := s.b
		if !fs.mustUse(b) || t.Cleaned[b.name] {
			continue
		}
		e := diag.Errorf(t.Pos, "'%s' would leak if this '?' returns early", b.name)
		if b.unnamed() {
			e = diag.Errorf(t.Pos, "%s would leak if this '?' returns early", b.called())
			e.Note("name it first, so that it is freed then too: write 'let tmp = %s; errdefer %s' before this statement, and use 'tmp' here", b.written(), dropCode(b.ty, "tmp"))
		} else if fs.loop != nil && outsideLoop(fs.loop, b) {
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
