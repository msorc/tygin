package check

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
)

// 'defer e;' and 'errdefer e;'.
//
// Before '?' is desugared (try.go), desugarDefers puts copies of each
// deferred expression at the exits of its block and removes the
// 'defer'. A 'defer' runs at every exit:
//
//   - the end of the block: after its last statement, or around its
//     result (into the branches of an if/match/select/block result,
//     else 'let r = result; e; r');
//   - a 'break' or 'continue' that leaves the block (the deferred
//     expressions of the blocks inside the loop body);
//   - the early return of a '?' in the block: the copies go into the
//     TryE's Cleanup, which the desugaring puts in the Err arm.
//
// An 'errdefer' runs only at the last kind. The latest one runs first.
// The checker then sees ordinary statements: frees are proved, counted
// and compiled like written ones, with no new rule and no run-time
// cost. Each copy is an ExprS with Defer set, so the checker can say
// that a value used up before its deferred free was still owed to it,
// and require a unit value (a defer's result would be lost).
//
// A 'defer' must not see another binding of its names than the one
// it was written next to: a name it uses that is bound again later in
// its block is an error. A 'defer' has no place where nothing runs: in
// a lemma, a spec fn, or an 'assert ... by' proof.

// desugarDefers rewrites the 'defer's of d (its closures included).
func desugarDefers(d *syntax.FnDecl) {
	if d.Body == nil || !hasDefer(d.Body) {
		return
	}
	df := &deferer{loopBase: -1, locals: localNames(d)}
	if d.Kind != syntax.KFn {
		df.erased = fmt.Sprintf("a %s", d.Kind)
	}
	walkExpr(d.Body, func(x syntax.Expr) {
		if b, ok := x.(*syntax.BlockE); ok {
			for _, s := range b.Stmts {
				if s, ok := s.(*syntax.DeferS); ok && s.Err {
					d.ErrDefers = append(d.ErrDefers, s)
				}
			}
		}
	})
	df.tail(d.Body, enumRet(d.Ret))
}

// errdeferNote is for an error about the linear value b that some path
// does not use up: where an 'errdefer' uses it, the writer took a branch
// that gives an Err for one of the exits that runs it.
func (fs *fstate) errdeferNote(err *diag.Error, b *binding) *diag.Error {
	if fs.sig == nil || fs.sig.Decl == nil {
		return err
	}
	d := fs.sig.Decl
	for _, s := range d.ErrDefers {
		if s.Pos.Line < b.pos.Line {
			continue
		}
		used := false
		walkExpr(s.X, func(x syntax.Expr) {
			if v, ok := x.(*syntax.VarE); ok && v.Name == b.name {
				used = true
			}
		})
		if !used {
			continue
		}
		fail := "Err(..)"
		if enum, ok := enumRet(d.Ret).(*syntax.TNamed); ok && strings.HasPrefix(enum.Name, "option") {
			fail = "None"
		}
		do := "free it"
		if c, ok := s.X.(*syntax.CallE); ok && c.Name == "free" {
			do = "free(" + b.name + ")"
		}
		return err.Note("the 'errdefer' on line %d runs only where a '?' returns early, not where a branch gives %s as its value: write '%s?' there, or %s", s.Pos.Line, fail, fail, do)
	}
	return err
}

// enumRet is the result type r declares when it is a generic enum
// (result[T, E], option[T]): a bare Ok or None in a result that a
// 'defer' moves into a 'let' still needs it.
func enumRet(r *syntax.Ret) syntax.TypeExpr {
	if r == nil || len(r.Tys) != 1 {
		return nil
	}
	if n, ok := r.Tys[0].(*syntax.TNamed); ok && len(n.TypeArgs) > 0 {
		return n
	}
	return nil
}

// tail rewrites e, which gives the value of type ty (nil: unknown).
func (df *deferer) tail(e syntax.Expr, ty syntax.TypeExpr) {
	switch x := e.(type) {
	case *syntax.BlockE:
		df.block(x, ty)
	case *syntax.IfE:
		df.expr(x.Cond)
		df.tail(x.Then, ty)
		df.tail(x.Else, ty)
	case *syntax.MatchE:
		df.expr(x.Scrut)
		for _, a := range x.Arms {
			df.tail(a.Body, ty)
		}
	case *syntax.SelectE:
		for _, a := range x.Arms {
			df.expr(a.Op)
			df.tail(a.Body, ty)
		}
	default:
		df.expr(e)
	}
}

func hasDefer(e syntax.Expr) bool {
	found := false
	walkExpr(e, func(x syntax.Expr) {
		if b, ok := x.(*syntax.BlockE); ok {
			for _, s := range b.Stmts {
				if _, ok := s.(*syntax.DeferS); ok {
					found = true
				}
			}
		}
	})
	return found
}

type deferer struct {
	stack    []*syntax.DeferS // in scope, outermost first
	loopBase int              // stack index where the innermost loop body starts; -1: not in a loop
	erased   string           // set where nothing runs: what the code is
	n        int              // results named so far
	locals   map[string]bool  // every name the function binds
}

// cleanup copies the expressions of ds as statements, the latest first;
// with onErr also those of errdefers.
func cleanup(ds []*syntax.DeferS, onErr bool) []syntax.Stmt {
	var out []syntax.Stmt
	for i := len(ds) - 1; i >= 0; i-- {
		d := ds[i]
		if d.Err && !onErr {
			continue
		}
		out = append(out, &syntax.ExprS{Pos: d.Pos, X: syntax.CloneExpr(d.X), Defer: d})
	}
	return out
}

func (df *deferer) block(b *syntax.BlockE, ty syntax.TypeExpr) {
	if b == nil {
		return
	}
	base := len(df.stack)
	var out []syntax.Stmt
	for i, s := range b.Stmts {
		switch s := s.(type) {
		case *syntax.DeferS:
			if s.Bad = df.deferBad(s, b, i); s.Bad != nil {
				out = append(out, s)
				continue
			}
			s.Block = b.Stmts[0].StmtPos()
			df.stack = append(df.stack, s)
			continue
		case *syntax.BreakS, *syntax.ContinueS:
			if df.loopBase >= 0 {
				out = append(out, cleanup(df.stack[df.loopBase:], false)...)
			}
		default:
			df.stmt(s)
		}
		out = append(out, s)
	}
	b.Stmts = out
	df.tail(b.Result, ty)
	own := df.stack[base:]
	df.stack = df.stack[:base]
	if cl := cleanup(own, false); len(cl) > 0 {
		df.atEnd(b, cl, ty)
	}
}

// atEnd puts cl at the end of b, around its result.
func (df *deferer) atEnd(b *syntax.BlockE, cl []syntax.Stmt, ty syntax.TypeExpr) {
	if b.Result == nil {
		if n := len(b.Stmts); n > 0 {
			switch b.Stmts[n-1].(type) {
			case *syntax.BreakS, *syntax.ContinueS:
				return // never reached: the jump ran them
			}
		}
		b.Stmts = append(b.Stmts, cl...)
		return
	}
	b.Result = df.around(b.Result, cl, ty)
}

// around gives e followed by the statements cl, with e's value.
func (df *deferer) around(e syntax.Expr, cl []syntax.Stmt, ty syntax.TypeExpr) syntax.Expr {
	switch x := e.(type) {
	case *syntax.BlockE:
		df.atEnd(x, cl, ty)
		return x
	case *syntax.IfE:
		x.Then = df.around(x.Then, cl, ty)
		if x.Else == nil {
			x.Else = &syntax.BlockE{Node: syntax.Node{Pos: x.Pos}, Stmts: copies(cl)}
		} else {
			x.Else = df.around(x.Else, copies(cl), ty)
		}
		return x
	case *syntax.MatchE:
		for i, a := range x.Arms {
			c := cl
			if i > 0 {
				c = copies(cl)
			}
			a.Body = df.around(a.Body, c, ty)
		}
		return x
	case *syntax.SelectE:
		for i, a := range x.Arms {
			c := cl
			if i > 0 {
				c = copies(cl)
			}
			a.Body = df.around(a.Body, c, ty)
		}
		return x
	case *syntax.CallE:
		if stopBuiltins[x.Name] && x.Field == nil && !df.locals[x.Name] {
			return x // the program ends: nothing after it runs
		}
	}
	df.n++
	name := "result?"
	if df.n > 1 {
		name = fmt.Sprintf("result?%d", df.n)
	}
	pos := e.Info().Pos
	stmts := append([]syntax.Stmt{&syntax.LetS{Pos: pos, Name: name, Ty: syntax.CloneType(ty), Val: e}}, cl...)
	return &syntax.BlockE{Node: syntax.Node{Pos: pos}, Stmts: stmts,
		Result: &syntax.VarE{Node: syntax.Node{Pos: pos}, Name: name}}
}

// copies clones deferred statements for one more exit.
func copies(cl []syntax.Stmt) []syntax.Stmt {
	out := make([]syntax.Stmt, len(cl))
	for i, s := range cl {
		es := s.(*syntax.ExprS)
		out[i] = &syntax.ExprS{Pos: es.Pos, X: syntax.CloneExpr(es.X), Defer: es.Defer}
	}
	return out
}

// deferBad is why the 'defer' s, the i-th statement of b, is not
// allowed, or nil. Its expression is rewritten on its own: a 'defer'
// inside it belongs to its own blocks.
func (df *deferer) deferBad(s *syntax.DeferS, b *syntax.BlockE, i int) *diag.Error {
	kw := s.Keyword()
	if df.erased != "" {
		return diag.Errorf(s.Pos, "'%s' cannot be used in %s: it is erased and never runs", kw, df.erased).
			Note("deferred code belongs in a 'fn', whose code runs")
	}
	var bad *diag.Error
	loops := 0
	var visit func(x syntax.Expr)
	visit = func(x syntax.Expr) {
		switch x := x.(type) {
		case *syntax.TryE:
			if bad == nil {
				bad = diag.Errorf(x.Pos, "'?' cannot be used in a '%s': it runs while the block is left", kw).
					Note("bind the value first: let v = e?; %s ...", kw)
			}
		case *syntax.BlockE:
			for _, st := range x.Stmts {
				switch st := st.(type) {
				case *syntax.BreakS, *syntax.ContinueS:
					if loops == 0 && bad == nil {
						bad = diag.Errorf(st.StmtPos(), "'break' and 'continue' cannot leave a '%s'", kw).
							Note("a deferred expression runs to its end at the block's exit")
					}
				case *syntax.WhileS:
					loops++
					walkExpr(st.Body, visit)
					loops--
				case *syntax.ForS:
					loops++
					walkExpr(st.Body, visit)
					loops--
				}
			}
		}
	}
	walkExpr(s.X, visit)
	if bad != nil {
		return bad
	}
	// Its own expression: nested blocks, closures, '?'s are its own.
	saved := *df
	*df = deferer{loopBase: -1, n: saved.n, locals: saved.locals}
	df.expr(s.X)
	saved.n = df.n
	*df = saved

	used := map[string]bool{} // read, assigned or called there
	for _, n := range freeNames(&syntax.ClosureE{Body: s.X}) {
		used[n.name] = true
	}
	rest := &syntax.BlockE{Stmts: b.Stmts[i+1:], Result: b.Result}
	var again *diag.Error
	rebinds(rest, func(name string, pos diag.Pos) {
		if used[name] && again == nil {
			again = diag.Errorf(pos, "'%s' is bound again here, but the '%s' on line %d uses '%s' when the block is left", name, kw, s.Pos.Line, name).
				Note("give the new value another name, or use a 'var' and assign it: the '%s' then uses its value at the exit", kw)
		}
	})
	return again
}

// rebinds calls f for every name a statement or pattern in e binds.
func rebinds(e syntax.Expr, f func(string, diag.Pos)) {
	walkExpr(e, func(x syntax.Expr) {
		switch x := x.(type) {
		case *syntax.BlockE:
			for _, s := range x.Stmts {
				switch s := s.(type) {
				case *syntax.LetS:
					f(s.Name, s.Pos)
				case *syntax.VarS:
					f(s.Name, s.Pos)
				case *syntax.LetTupS:
					for _, n := range s.AllNames() {
						f(n, s.Pos)
					}
				case *syntax.LetRecS:
					for _, fp := range s.Fields {
						f(fp.Name, fp.Pos)
					}
				case *syntax.ForS:
					f(s.Var, s.VarPos)
					f(s.Elem, s.ElemPos)
				}
			}
		case *syntax.MatchE:
			for _, a := range x.Arms {
				for _, n := range a.Binds {
					f(n, a.Pos)
				}
			}
		case *syntax.SelectE:
			for _, a := range x.Arms {
				f(a.Bind, a.BindPos)
			}
		case *syntax.ClosureE:
			for _, p := range x.Params {
				f(p.Name, p.Pos)
			}
		}
	})
}

// stmt rewrites the blocks and '?'s inside s.
func (df *deferer) stmt(s syntax.Stmt) {
	switch s := s.(type) {
	case *syntax.LetS:
		df.expr(s.Val)
	case *syntax.VarS:
		df.expr(s.Val)
	case *syntax.AssignS:
		df.expr(s.Val)
	case *syntax.ExprS:
		df.expr(s.X)
	case *syntax.LetTupS:
		df.expr(s.Val)
	case *syntax.LetRecS:
		df.expr(s.Val)
	case *syntax.AssignIdxS:
		df.expr(s.Arr)
		df.expr(s.Idx)
		df.expr(s.Val)
	case *syntax.AssignFieldS:
		df.expr(s.Place)
		df.expr(s.Val)
	case *syntax.SpawnS:
		df.expr(s.Call)
	case *syntax.AssertS:
		if s.By != nil {
			saved := df.erased
			df.erased = "a proof"
			df.block(s.By, nil)
			df.erased = saved
		}
	case *syntax.WhileS:
		df.expr(s.Cond)
		df.loop(s.Body)
	case *syntax.ForS:
		df.expr(s.Iter)
		df.expr(s.Lo)
		df.expr(s.Hi)
		df.expr(s.Step)
		df.loop(s.Body)
	}
}

func (df *deferer) loop(body *syntax.BlockE) {
	saved := df.loopBase
	df.loopBase = len(df.stack)
	df.block(body, nil)
	df.loopBase = saved
}

// expr rewrites the blocks of e and gives each '?' the cleanup of the
// 'defer's in scope.
func (df *deferer) expr(e syntax.Expr) {
	switch x := e.(type) {
	case nil:
	case *syntax.BlockE:
		df.block(x, nil)
	case *syntax.ClosureE:
		saved := *df
		*df = deferer{loopBase: -1, n: saved.n, erased: saved.erased, locals: saved.locals}
		df.tail(x.Body, enumRet(x.Ret))
		saved.n = df.n
		*df = saved
	case *syntax.TryE:
		df.expr(x.X)
		x.Cleanup = cleanup(df.stack, true)
	case *syntax.BinE:
		df.expr(x.L)
		df.expr(x.R)
	case *syntax.UnE:
		df.expr(x.X)
	case *syntax.CallE:
		for _, a := range x.Args {
			df.expr(a)
		}
		if x.Field != nil {
			df.expr(x.Field)
		}
	case *syntax.IndexE:
		df.expr(x.Arr)
		df.expr(x.Idx)
	case *syntax.SliceE:
		df.expr(x.Arr)
		df.expr(x.Lo)
		df.expr(x.Hi)
	case *syntax.UpdE:
		df.expr(x.Arr)
		df.expr(x.Idx)
		df.expr(x.Val)
	case *syntax.FieldE:
		df.expr(x.X)
	case *syntax.TupleE:
		for _, a := range x.Elems {
			df.expr(a)
		}
	case *syntax.RecE:
		for _, f := range x.Fields {
			df.expr(f.Val)
		}
	case *syntax.MatchE:
		df.expr(x.Scrut)
		for _, a := range x.Arms {
			df.expr(a.Body)
		}
	case *syntax.SelectE:
		for _, a := range x.Arms {
			df.expr(a.Op)
			df.expr(a.Body)
		}
	case *syntax.IfE:
		df.expr(x.Cond)
		df.expr(x.Then)
		df.expr(x.Else)
	}
}

// deferRun is the check of one copy of a deferred expression.
type deferRun struct {
	s     *syntax.DeferS
	scope *scope                // the names in scope where it runs
	ended map[*binding]diag.Pos // the borrowed locals whose borrow it ended
	outer *deferRun             // the deferred expression it is in
}

// endBorrow ends the borrow of the borrowed local t for a write at pos,
// if the code there is deferred and t can have no use any more: t belongs
// to the block being left, and the deferred expression does not name it.
// (If it did, a loop, an operand or a 'match' on t could read it after the
// write.) A local of an outer block lives on: the write is an error.
func (fs *fstate) endBorrow(t *binding, pos diag.Pos) bool {
	for r := fs.deferRun; r != nil; r = r.outer {
		from := r.s.Block
		if t.pos.Line < from.Line || t.pos.Line == from.Line && t.pos.Col < from.Col {
			continue // of a block around the one being left
		}
		visible := false
		for s := r.scope; s != nil && !visible; s = s.up {
			visible = s.b == t
		}
		if !visible {
			continue // made by the deferred expression itself
		}
		named := false
		for _, n := range freeNames(&syntax.ClosureE{Body: r.s.X}) {
			named = named || n.name == t.name
		}
		if named {
			continue
		}
		if r.ended == nil {
			r.ended = map[*binding]diag.Pos{}
		}
		r.ended[t] = pos
		return true
	}
	return false
}

// deferred checks a copy of a deferred expression at an exit.
func (fs *fstate) deferred(s *syntax.ExprS) {
	saved := fs.deferring
	fs.deferring = s.Defer
	run := &deferRun{s: s.Defer, scope: fs.scope, outer: fs.deferRun}
	fs.deferRun = run
	defer func() {
		fs.deferring, fs.deferRun = saved, run.outer
		for t, at := range run.ended {
			fs.consumed[t] = at // for the deferred code that runs next
		}
	}()
	t := fs.infer(s.X)
	if _, ok := t.(TyUnit); !ok {
		if _, bad := t.(TyErr); !bad {
			fs.report(diag.Errorf(s.Pos, "a '%s' runs its expression for its effect only, but this one gives a %s, which would be lost", s.Defer.Keyword(), shape(t)).
				Note("call it where its result is used instead (e.g. check what close_file returns before the block ends)"))
		}
	}
}
