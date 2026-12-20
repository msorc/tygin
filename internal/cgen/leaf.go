package cgen

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/syntax"
)

// Leaf calls. In a recursion over a tree, half the calls or more are for
// leaves: they test one thing and return. A function f that calls itself
// in two places or more gets a second, inline function tlq_f for those
// calls: it has f's body up to the branches that are not leaves, and
// calls f there. So
//
//	fn sum(t: &tree) -> int = match t { Nil => 0, Node(v, l, r) => v + sum(l) + sum(r) }
//
// makes one C call for each Node and none for a Nil. f tests again what
// tlq_f tested, so that must be cheap and have no effect but stopping the
// program in a runtime check, which both do alike. C compilers do inline
// recursive calls, but whole bodies to some depth, not this. With one
// recursive call there is at most one leaf per walk, and nothing to gain.

const (
	leafMax  = 24 // nodes of the tests and leaves that each call repeats
	leafUses = 8  // recursive calls in the body
)

// leafCuts are the branches of d's body where tlq_d calls d, or nil when
// d has no tlq_d. With -g it has none: backtraces show calls as written.
func (g *gen) leafCuts(d *syntax.FnDecl) []syntax.Expr {
	if g.debug || d.Extern || d.Body == nil {
		return nil
	}
	if n := g.selfCalls(d, d.Body); n < 2 || n > leafUses {
		return nil
	}
	size := 0
	body := d.Body
	converted := func(e syntax.Expr) bool { return e.Info().AsText || e.Info().FnConv != "" }
	for !converted(body) {
		b, ok := body.(*syntax.BlockE)
		if !ok {
			break
		}
		for _, s := range b.Stmts {
			switch s := s.(type) {
			case *syntax.AssertS, *syntax.RevealS:
			case *syntax.LetS:
				if !s.Ghost && !quick(s.Val, &size) {
					return nil
				}
			default:
				return nil
			}
		}
		if body = b.Result; body == nil {
			return nil
		}
	}
	if converted(body) {
		return nil // what the cuts give is converted already
	}
	var branches []syntax.Expr
	switch e := body.(type) {
	case *syntax.IfE:
		if e.Else == nil || !quick(e.Cond, &size) {
			return nil
		}
		branches = []syntax.Expr{e.Then, e.Else}
	case *syntax.MatchE:
		if e.Try != nil || !quick(e.Scrut, &size) {
			return nil
		}
		for _, a := range e.Arms {
			branches = append(branches, a.Body)
		}
	default:
		return nil
	}
	var cuts []syntax.Expr
	for _, x := range branches {
		if n := size; g.selfCalls(d, x) == 0 && g.leaf(x, &n) && n <= leafMax {
			size = n
			continue
		}
		cuts = append(cuts, x)
	}
	if size > leafMax || len(cuts) == 0 || len(cuts) == len(branches) {
		return nil
	}
	return cuts
}

// selfCalls counts the calls of d in e.
func (g *gen) selfCalls(d *syntax.FnDecl, e syntax.Expr) int {
	n := 0
	syntax.Walk(e, func(x syntax.Expr) {
		if c, ok := x.(*syntax.CallE); ok && g.selfCall(d, c) {
			n++
		}
	})
	return n
}

func (g *gen) selfCall(d *syntax.FnDecl, c *syntax.CallE) bool {
	return !c.Erased && !c.FnValue && !c.Spawn && c.Ctor == nil && g.fnCallee(c) == d
}

// quick reports whether e only looks at variables, fields and elements
// and computes with them, so that evaluating it twice is cheap and
// changes nothing. It adds e's nodes to size.
func quick(e syntax.Expr, size *int) bool {
	*size++
	if e.Info().AsText || e.Info().FnConv != "" {
		return false
	}
	switch e := e.(type) {
	case *syntax.IntE, *syntax.BoolE, *syntax.FloatE, *syntax.UnitE:
		return true
	case *syntax.VarE:
		return e.Fn == ""
	case *syntax.UnE:
		return e.Call == nil && quick(e.X, size)
	case *syntax.BinE:
		return e.Call == nil && !e.StructEq && !e.StructOrd && quick(e.L, size) && quick(e.R, size)
	case *syntax.FieldE:
		return quick(e.X, size)
	case *syntax.IndexE:
		return quick(e.Arr, size) && quick(e.Idx, size)
	case *syntax.CallE:
		if e.Name == "len" && e.CName == "" && len(e.Args) == 1 {
			return quick(e.Args[0], size)
		}
	}
	return false
}

// leaf reports whether a branch is straight code, small enough to repeat
// at each recursive call. It adds e's nodes to size.
func (g *gen) leaf(e syntax.Expr, size *int) bool {
	ok := true
	syntax.Walk(e, func(x syntax.Expr) {
		*size++
		switch x := x.(type) {
		case *syntax.ClosureE, *syntax.SelectE, *syntax.MatchE:
			ok = false
		case *syntax.CallE:
			ok = ok && !x.Spawn
		case *syntax.BlockE:
			for _, s := range x.Stmts {
				switch s.(type) {
				case *syntax.AssertS, *syntax.RevealS, *syntax.LetS, *syntax.LetTupS, *syntax.LetRecS,
					*syntax.AssignIdxS, *syntax.AssignFieldS, *syntax.ExprS:
				default:
					ok = false
				}
			}
		}
	})
	return ok
}

// leafHead is the head of tlq_d, and the call of d that its cuts make.
// The parameters are in scope after it.
func (g *gen) leafHead(d *syntax.FnDecl) (head, call string) {
	var ps, args []string
	g.env = nil
	for _, p := range d.Params {
		rt := g.surfRT(p.Ty)
		c := g.param(p.Name, rt)
		ps = append(ps, g.ctype(rt)+" "+c)
		args = append(args, c)
	}
	return fmt.Sprintf("static inline __attribute__((unused, always_inline)) %s tlq_%s(%s)", g.retType(d), cname(d), strings.Join(ps, ", ")),
		fmt.Sprintf("%s(%s)", cname(d), strings.Join(args, ", "))
}

// scalars reports whether d computes a number from numbers. gcc finds the
// calls with equal arguments in such a recursion and makes one of them
// (fib(41) takes 4 million cycles, and 200 million with leaf calls), so
// there tlq_d only calls d. clang does not: its fib gains a third.
func (g *gen) scalars(d *syntax.FnDecl) bool {
	scalar := func(rt *syntax.RType) bool {
		switch rt.Kind {
		case syntax.RInt, syntax.RBool, syntax.RU64, syntax.RI128, syntax.RFloat, syntax.RF32:
			return !rt.Ref
		}
		return false
	}
	for _, p := range d.Params {
		if !scalar(g.surfRT(p.Ty)) {
			return false
		}
	}
	return d.Ret != nil && len(d.Ret.Tys) == 1 && scalar(g.surfRT(d.Ret.Tys[0]))
}

// leafFn is the definition of tlq_d.
func (g *gen) leafFn(d *syntax.FnDecl, cuts []syntax.Expr) string {
	g.counter = 0
	head, call := g.leafHead(d)
	if g.bound == nil {
		g.bound = map[syntax.Expr]string{}
	}
	for _, x := range cuts {
		g.bound[x] = call
	}
	body := g.expr(d.Body)
	for _, x := range cuts {
		delete(g.bound, x)
	}
	if g.scalars(d) {
		body = fmt.Sprintf("\n#ifdef __clang__\n\t%s;\n#else\n\t%s", body, call)
		return fmt.Sprintf("\n%s {\n\treturn %s;\n#endif\n}\n", head, body)
	}
	return fmt.Sprintf("\n%s {\n\treturn %s;\n}\n", head, body)
}

// cutArms is the call that a default makes for all cut arms of a match at
// once, so that the C tests only for the leaves; "" when nothing is cut,
// or when a leaf is the '_' arm and the cut arms need their tags.
func (g *gen) cutArms(e *syntax.MatchE) string {
	call := ""
	for _, a := range e.Arms {
		if c, ok := g.bound[a.Body]; ok {
			call = c
		} else if a.Tag < 0 {
			return ""
		}
	}
	return call
}
