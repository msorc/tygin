package cgen

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/syntax"
)

// Temporaries (check/temp.go): a linear value made where it is only
// borrowed, 'text_eq(int_to_text(n), "4")'. The call, comparison or read
// that borrows it keeps it in a variable and frees it when it is done:
//
//	({ __auto_type o_1 = tl_int_to_text(n); __auto_type e_2 = tl_text_eq(o_1, ..); free(o_1.data); e_2; })

// tempRoot is what the place e is a part of: e itself for a value.
func tempRoot(e syntax.Expr) syntax.Expr {
	for {
		switch x := e.(type) {
		case *syntax.FieldE:
			e = x.X
		case *syntax.IndexE:
			e = x.Arr
		case *syntax.SliceE:
			e = x.Arr
		default:
			return e
		}
	}
}

// temps gives the operands of e and the temporaries among them, or of which
// they are parts, that e has to free: those that nothing around e keeps
// already. A read of a part ('make().n') frees its temporary itself, unless
// it is an argument.
func (g *gen) temps(e syntax.Expr) (ops, temps []syntax.Expr) {
	switch e := e.(type) {
	case *syntax.CallE:
		if e.Erased || e.FnValue || e.Spawn || e.Ctor != nil {
			return nil, nil
		}
		ops = e.Args
	case *syntax.BinE:
		if e.Call != nil {
			return nil, nil
		}
		switch e.Op {
		case "==", "!=", "<", "<=", ">", ">=":
			ops = []syntax.Expr{e.L, e.R}
		}
	case *syntax.FieldE, *syntax.IndexE:
		if !tempRoot(e).Info().Temp {
			return nil, nil
		}
		ops = []syntax.Expr{e}
	}
	for _, x := range ops {
		t := tempRoot(x)
		if _, bound := g.bound[t]; t.Info().Temp && !bound {
			temps = append(temps, t)
		}
	}
	return ops, temps
}

// withTemps is the C for e, whose operands ops hold the temporaries temps.
func (g *gen) withTemps(e syntax.Expr, ops, temps []syntax.Expr) string {
	var keep, lent []bool
	if c, ok := e.(*syntax.CallE); ok {
		keep, lent = g.lentArgs(c)
	}
	pre, done := g.order(ops, keep, lent, temps...)
	c := g.expr(e)
	var b strings.Builder
	for _, t := range temps {
		drop := &syntax.CallE{Name: "free", Args: []syntax.Expr{t}}
		b.WriteString(g.callArgs(drop, []string{g.bound[t]}) + "; ")
	}
	done()
	g.counter++
	return fmt.Sprintf("({ %s__auto_type e_%d = %s; %se_%d; })", pre, g.counter, c, b.String(), g.counter)
}
