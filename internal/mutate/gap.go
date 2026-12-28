package mutate

import (
	"math"
	"slices"
	"strconv"

	"github.com/msorc/tygin/internal/syntax"
)

// Gap is an int that a function might give back although no case of its
// contract is about it: 'r == -1 ==> ..' and 'r >= 0 ==> ..' say nothing of
// an r of -2. The contract allows it if the program verifies with one of
// the Changes, each of which puts Value in one place where the body ends.
type Gap struct {
	Result  string // its name in the contract
	Value   int64
	Changes []Change
}

// gaps finds what may be a gap in the contract of d. Only a contract that
// tells apart at least two cases by the result itself can have one: with a
// single 'r >= 0 ==> ..' the other case is plain to see.
func (m *mutator) gaps(d *syntax.FnDecl) []Gap {
	last, ok := m.at[m.offset(d.BodyEnd)]
	if d.Ret == nil || !ok {
		return nil
	}
	m.stop = last + 1
	var out []Gap
	for i, t := range d.Ret.Tys {
		name := "result"
		if i < len(d.Ret.Names) && d.Ret.Names[i] != "" {
			name = d.Ret.Names[i]
		} else if len(d.Ret.Tys) > 1 {
			continue
		}
		if kind(t) != "int" {
			continue
		}
		c := &cases{name: name}
		for _, e := range d.Ensures {
			c.clause(e)
		}
		for _, v := range c.open() {
			m.out = nil
			m.leaves(d.Body, i, len(d.Ret.Tys), strconv.FormatInt(v, 10))
			if len(m.out) > 0 {
				out = append(out, Gap{Result: name, Value: v, Changes: m.out})
			}
		}
	}
	m.out = nil
	return out
}

// leaves adds the changes of result i of n into the value v, where e, at
// the end of a body, gives it.
func (m *mutator) leaves(e syntax.Expr, i, n int, v string) {
	switch e := e.(type) {
	case nil:
	case *syntax.BlockE:
		m.leaves(e.Result, i, n, v)
	case *syntax.IfE:
		m.leaves(e.Then, i, n, v)
		m.leaves(e.Else, i, n, v)
	case *syntax.MatchE:
		for _, a := range e.Arms {
			m.leaves(a.Body, i, n, v)
		}
	case *syntax.SelectE:
		for _, a := range e.Arms {
			m.leaves(a.Body, i, n, v)
		}
	case *syntax.TupleE:
		if at, ok := m.at[m.offset(e.Pos)]; ok && len(e.Elems) == n && m.toks[at].Text == "(" {
			first := at + 1
			for ; i > 0; i-- {
				first = m.exprEnd(first) + 1
			}
			m.replace(first, m.exprEnd(first), v)
		}
	default:
		at, ok := m.at[m.offset(e.Info().Pos)]
		if !ok || n != 1 {
			return
		}
		// The position of 'x.f(a)' or '(a + b) * c' may be inside it.
		for at > 0 && !m.punct(at-1, "{", "}", ";", "=>", "=") {
			at--
		}
		m.replace(at, m.exprEnd(at), v)
	}
}

// punct tells whether token i is one of these.
func (m *mutator) punct(i int, texts ...string) bool {
	return m.toks[i].Kind == syntax.Punct && slices.Contains(texts, m.toks[i].Text)
}

// exprEnd is the token after the expression that starts at token i: a ',',
// what closes the brackets around it, or m.stop.
func (m *mutator) exprEnd(i int) int {
	for depth := 0; i < m.stop; i++ {
		switch {
		case m.punct(i, "(", "[", "{"):
			depth++
		case depth == 0 && m.punct(i, ",", ")", "]", "}"):
			return i
		case m.punct(i, ")", "]", "}"):
			depth--
		}
	}
	return i
}

// replace adds the change of the tokens from first up to end into v.
func (m *mutator) replace(first, end int, v string) {
	if end <= first {
		return
	}
	last := m.toks[end-1]
	from, to := m.offset(m.toks[first].Pos), m.offset(last.Pos)+len(last.Text)
	if m.src[from:to] != v {
		m.out = append(m.out, Change{Pos: m.toks[first].Pos, From: from, To: to, New: v})
	}
}

// cases are the conditions by which a contract tells results apart.
type cases struct {
	name  string
	conds []syntax.Expr
	lits  []int64 // that the result is compared with
}

// clause adds the conditions of an 'ensures': what stands before '==>' and
// beside '<==>'.
func (c *cases) clause(e syntax.Expr) {
	b, ok := e.(*syntax.BinE)
	switch {
	case !ok:
	case b.Op == "&&":
		c.clause(b.L)
		c.clause(b.R)
	case b.Op == "==>":
		c.cond(b.L)
		c.clause(b.R)
	case b.Iff:
		c.cond(b.L)
		c.cond(b.R)
	}
}

func (c *cases) cond(e syntax.Expr) {
	before := len(c.lits)
	syntax.Walk(e, func(e syntax.Expr) {
		if b, ok := e.(*syntax.BinE); ok {
			if _, v, ok := c.compare(b); ok {
				c.lits = append(c.lits, v)
			}
		}
	})
	if len(c.lits) > before {
		c.conds = append(c.conds, e)
	}
}

// open lists results that make every condition false, smallest first: of
// those next to the numbers in the conditions, since between two of these
// all are alike.
func (c *cases) open() []int64 {
	var try []int64
	for _, v := range c.lits {
		try = append(try, v-1, v, v+1)
	}
	slices.Sort(try)
	try = slices.Compact(try)
	kinds := map[string]bool{} // of conditions, by the values that they leave out
	for _, e := range c.conds {
		k := ""
		for _, v := range try {
			k += strconv.FormatBool(c.eval(e, v) == no)
		}
		kinds[k] = true
	}
	if len(kinds) < 2 {
		return nil
	}
	return slices.DeleteFunc(try, func(v int64) bool {
		return slices.ContainsFunc(c.conds, func(e syntax.Expr) bool { return c.eval(e, v) != no })
	})
}

// What eval says of a condition.
const (
	unknown = iota
	no
	yes
)

func truth(b bool) int {
	if b {
		return yes
	}
	return no
}

// eval is e for a result of v, unknown if that depends on more.
func (c *cases) eval(e syntax.Expr, v int64) int {
	switch e := e.(type) {
	case *syntax.UnE:
		if x := c.eval(e.X, v); e.Op == "!" && x != unknown {
			return truth(x == no)
		}
	case *syntax.BinE:
		switch e.Op {
		case "&&", "||":
			l, r, wins := c.eval(e.L, v), c.eval(e.R, v), truth(e.Op == "||")
			switch {
			case l == wins || r == wins:
				return wins
			case l != unknown && r != unknown:
				return l
			}
			return unknown
		}
		if op, w, ok := c.compare(e); ok {
			switch op {
			case "==":
				return truth(v == w)
			case "!=":
				return truth(v != w)
			case "<":
				return truth(v < w)
			case "<=":
				return truth(v <= w)
			case ">":
				return truth(v > w)
			case ">=":
				return truth(v >= w)
			}
		}
	}
	return unknown
}

// flip is the operator with its sides exchanged.
var flip = map[string]string{"==": "==", "!=": "!=", "<": ">", "<=": ">=", ">": "<", ">=": "<="}

// compare takes 'r op 3', or '3 op r', apart.
func (c *cases) compare(b *syntax.BinE) (op string, v int64, ok bool) {
	if flip[b.Op] == "" {
		return "", 0, false
	}
	is := func(e syntax.Expr) bool { x, ok := e.(*syntax.VarE); return ok && x.Name == c.name }
	if v, ok := number(b.R); ok && is(b.L) {
		return b.Op, v, true
	}
	if v, ok := number(b.L); ok && is(b.R) {
		return flip[b.Op], v, true
	}
	return "", 0, false
}

// number is the value of a literal, with a '-' or without.
func number(e syntax.Expr) (int64, bool) {
	switch e := e.(type) {
	case *syntax.IntE:
		return e.Val, !e.Wide && e.Val > math.MinInt64/2 && e.Val < math.MaxInt64/2
	case *syntax.UnE:
		if v, ok := number(e.X); ok && e.Op == "-" {
			return -v, true
		}
	}
	return 0, false
}
