package check

import (
	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
)

// checkJumps rejects 'break' and 'continue' outside a loop, inside an
// expression (they must be statements of the loop body, possibly
// nested in blocks, 'if' branches and 'match' arms), and before code
// that could never run. stmt says whether e is in such a position.
func checkJumps(e syntax.Expr, inLoop, stmt bool) {
	sub := func(x syntax.Expr) { checkJumps(x, inLoop, false) }
	switch e := e.(type) {
	case nil:
	case *syntax.BlockE:
		for i, s := range e.Stmts {
			switch s := s.(type) {
			case *syntax.BreakS, *syntax.ContinueS:
				word := "break"
				if _, ok := s.(*syntax.ContinueS); ok {
					word = "continue"
				}
				if !inLoop {
					throw(diag.Errorf(s.StmtPos(), "'%s' outside of a loop", word).
						Note("'%s' may only appear in the body of a 'while' or 'for'", word))
				}
				if !stmt {
					throw(diag.Errorf(s.StmtPos(), "'%s' cannot be used inside an expression", word).
						Note("use it as a statement of the loop body, or of an 'if' or 'match' there"))
				}
				if i != len(e.Stmts)-1 || e.Result != nil {
					var next diag.Pos
					if i+1 < len(e.Stmts) {
						next = e.Stmts[i+1].StmtPos()
					} else {
						next = e.Result.Info().Pos
					}
					throw(diag.Errorf(next, "this code never runs: it comes after '%s'", word).
						Note("remove it, or put the '%s' in an 'if'", word))
				}
			case *syntax.ExprS:
				checkJumps(s.X, inLoop, stmt && blockLike(s.X))
			case *syntax.WhileS:
				sub(s.Cond)
				for _, inv := range s.Invs {
					sub(inv)
				}
				for _, m := range s.Decreases {
					sub(m)
				}
				checkJumps(s.Body, true, true)
			case *syntax.ForS:
				sub(s.Iter)
				sub(s.Lo)
				sub(s.Hi)
				sub(s.Step)
				for _, inv := range s.Clauses() {
					sub(inv)
				}
				checkJumps(s.Body, true, true)
			case *syntax.LetS:
				sub(s.Val)
			case *syntax.VarS:
				sub(s.Val)
			case *syntax.AssignS:
				sub(s.Val)
			case *syntax.AssertS:
				sub(s.Cond)
				if s.By != nil {
					checkJumps(s.By, false, false) // a proof: no jumps out of it
				}
			case *syntax.AssignIdxS:
				sub(s.Arr)
				sub(s.Idx)
				sub(s.Val)
			case *syntax.AssignFieldS:
				sub(s.Place)
				sub(s.Val)
			case *syntax.LetTupS:
				sub(s.Val)
			case *syntax.LetRecS:
				sub(s.Val)
			case *syntax.SpawnS:
				sub(s.Call)
			case *syntax.ReturnS:
				sub(s.Val)
			}
		}
		checkJumps(e.Result, inLoop, stmt && blockLike(e.Result))
	case *syntax.IfE:
		sub(e.Cond)
		checkJumps(e.Then, inLoop, stmt)
		checkJumps(e.Else, inLoop, stmt)
	case *syntax.MatchE:
		sub(e.Scrut)
		for _, a := range e.Arms {
			checkJumps(a.Body, inLoop, stmt)
		}
	case *syntax.SelectE:
		for _, a := range e.Arms {
			for _, x := range a.Op.Args {
				sub(x)
			}
			checkJumps(a.Body, inLoop, stmt)
		}
	case *syntax.BinE:
		sub(e.L)
		sub(e.R)
	case *syntax.UnE:
		sub(e.X)
	case *syntax.CallE:
		for _, a := range e.Args {
			sub(a)
		}
	case *syntax.IndexE:
		sub(e.Arr)
		sub(e.Idx)
	case *syntax.SliceE:
		sub(e.Arr)
		sub(e.Lo)
		sub(e.Hi)
	case *syntax.FieldE:
		sub(e.X)
	case *syntax.TupleE:
		for _, x := range e.Elems {
			sub(x)
		}
	case *syntax.RecE:
		for _, f := range e.Fields {
			sub(f.Val)
		}
	case *syntax.QuantE:
		sub(e.Body)
	}
}

func blockLike(e syntax.Expr) bool {
	switch e.(type) {
	case *syntax.IfE, *syntax.BlockE, *syntax.MatchE, *syntax.SelectE:
		return true
	}
	return false
}
