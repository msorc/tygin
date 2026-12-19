package check

import "github.com/msorc/tygin/internal/syntax"

// freeName is a name a closure body takes from around it.
type freeName struct {
	name     string
	assigned bool // 'x = e;' somewhere in the body
	called   bool // named only as the callee of a call: a function value, or a top-level fn
}

// freeNames lists the names the closure e takes from around it, in the
// order they are written: every name its body mentions outside the scope
// of a binder of its own. An inner closure's free names count too (they
// pass through this one). Names that only a type annotation mentions are
// left out: nothing is written through one.
func freeNames(e *syntax.ClosureE) []*freeName {
	w := &freeWalker{at: map[string]*freeName{}}
	w.closure(e)
	return w.out
}

type freeWalker struct {
	bound []string // the binders in scope, innermost last
	out   []*freeName
	at    map[string]*freeName
}

func (w *freeWalker) bind(names ...string) { w.bound = append(w.bound, names...) }

// scoped runs f and drops the binders it added.
func (w *freeWalker) scoped(f func()) {
	n := len(w.bound)
	f()
	w.bound = w.bound[:n]
}

func (w *freeWalker) use(name string, assigned, called bool) {
	for _, b := range w.bound {
		if b == name {
			return
		}
	}
	n := w.at[name]
	if n == nil {
		n = &freeName{name: name, called: called}
		w.at[name] = n
		w.out = append(w.out, n)
	}
	n.assigned = n.assigned || assigned
	n.called = n.called && called
}

func (w *freeWalker) closure(e *syntax.ClosureE) {
	w.scoped(func() {
		for _, p := range e.Params {
			w.bind(p.Name)
		}
		w.expr(e.Body)
	})
}

func (w *freeWalker) exprs(es []syntax.Expr) {
	for _, e := range es {
		w.expr(e)
	}
}

func (w *freeWalker) expr(e syntax.Expr) {
	switch e := e.(type) {
	case *syntax.VarE:
		w.use(e.Name, false, false)
	case *syntax.BinE:
		w.expr(e.L)
		w.expr(e.R)
	case *syntax.UnE:
		w.expr(e.X)
	case *syntax.CallE:
		if e.Field != nil {
			w.expr(e.Field)
		} else {
			w.use(e.Name, false, true)
		}
		w.exprs(e.Args)
	case *syntax.ClosureE:
		w.closure(e)
	case *syntax.IndexE:
		w.expr(e.Arr)
		w.expr(e.Idx)
	case *syntax.UpdE:
		w.expr(e.Arr)
		w.expr(e.Idx)
		w.expr(e.Val)
	case *syntax.SliceE:
		w.expr(e.Arr)
		w.expr(e.Lo)
		w.expr(e.Hi)
	case *syntax.FieldE:
		w.expr(e.X)
	case *syntax.TryE:
		w.expr(e.X)
	case *syntax.TupleE:
		w.exprs(e.Elems)
	case *syntax.RecE:
		for _, f := range e.Fields {
			w.expr(f.Val)
		}
	case *syntax.QuantE:
		w.scoped(func() {
			w.bind(e.Vars...)
			for _, g := range e.Triggers {
				w.exprs(g)
			}
			w.expr(e.Body)
		})
	case *syntax.MatchE:
		w.expr(e.Scrut)
		for _, a := range e.Arms {
			w.scoped(func() {
				w.bind(a.Binds...)
				w.expr(a.Body)
			})
		}
	case *syntax.SelectE:
		for _, a := range e.Arms {
			w.expr(a.Op)
			w.scoped(func() {
				w.bind(a.Bind)
				w.expr(a.Body)
			})
		}
	case *syntax.IfE:
		w.expr(e.Cond)
		w.expr(e.Then)
		w.expr(e.Else)
	case *syntax.BlockE:
		if e == nil {
			return
		}
		w.scoped(func() {
			for _, s := range e.Stmts {
				w.stmt(s)
			}
			w.expr(e.Result)
		})
	}
}

// stmt walks s; what it binds stays in scope for the rest of its block.
func (w *freeWalker) stmt(s syntax.Stmt) {
	switch s := s.(type) {
	case *syntax.LetS:
		w.expr(s.Val)
		w.bind(s.Name)
	case *syntax.VarS:
		w.expr(s.Val)
		w.bind(s.Name)
	case *syntax.LetTupS:
		w.expr(s.Val)
		w.bind(s.AllNames()...)
	case *syntax.LetRecS:
		w.expr(s.Val)
		for _, f := range s.Fields {
			w.bind(f.Name)
		}
	case *syntax.AssignS:
		w.use(s.Name, !s.Ghost, false)
		w.expr(s.Val)
	case *syntax.AssignIdxS:
		w.expr(s.Arr)
		w.expr(s.Idx)
		w.expr(s.Val)
	case *syntax.AssignFieldS:
		w.expr(s.Place)
		w.expr(s.Val)
	case *syntax.ExprS:
		w.expr(s.X)
	case *syntax.DeferS:
		w.expr(s.X)
	case *syntax.SpawnS:
		w.expr(s.Call)
	case *syntax.ReturnS:
		w.expr(s.Val)
	case *syntax.AssertS:
		w.expr(s.Cond)
		if s.By != nil {
			w.expr(s.By)
		}
	case *syntax.WhileS:
		w.expr(s.Cond)
		w.exprs(s.Invs)
		w.exprs(s.Decreases)
		w.expr(s.Body)
	case *syntax.ForS:
		w.expr(s.Iter)
		w.expr(s.Lo)
		w.expr(s.Hi)
		w.expr(s.Step)
		w.scoped(func() {
			w.bind(s.Var, s.Elem)
			if s.Par != nil {
				for _, r := range s.Par.Reduce {
					w.use(r.Name, false, false)
				}
			}
			w.exprs(s.Clauses())
			w.expr(s.Body)
		})
	}
}
