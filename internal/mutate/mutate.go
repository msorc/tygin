// Package mutate finds small changes to the functions of a file, for
// 'tygin mutate' (cmd/tygin/mutate.go): each is an edit of the source text
// that leaves the function's contract as it is.
package mutate

import (
	"cmp"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/syntax"
)

// Change replaces Src[From:To] by New.
type Change struct {
	Pos      diag.Pos
	From, To int
	New      string
	// Before and After show the change to people: the line it is in, or
	// "" and the new body, or the statement and "" where it is left out.
	Before, After string
	Body          bool // the whole body is replaced
}

// Apply is src with the change made.
func (c Change) Apply(src string) string { return src[:c.From] + c.New + src[c.To:] }

// Fn is a function that may be changed.
type Fn struct {
	Decl *syntax.FnDecl
	Name string // "point.show" for a method
	// Says tells whether anything is claimed about what it does: an
	// 'ensures', its own or its trait's, or a result type with an index.
	Says bool
	// Bodies replace the whole body, Changes are inside it.
	Bodies, Changes []Change
	Gaps            []Gap
}

// Fns lists the functions of the file src, parsed as prog, that run as part
// of a program: not specs, lemmas, tests, 'main', functions that only
// tests call, or trusted functions, whose contracts are not proved. all
// are the files of the program, prog's among them.
func Fns(src string, prog *syntax.Program, all []*syntax.Program) []*Fn {
	m := &mutator{src: src, starts: []int{0}, at: map[int]int{}, ghost: map[string]bool{}}
	toks, comments, err := syntax.LexFile("", src)
	if err != nil {
		return nil // not reached: it was loaded
	}
	m.toks, m.comments = toks, comments
	for i, c := range src {
		if c == '\n' {
			m.starts = append(m.starts, i+1)
		}
	}
	for i, t := range toks {
		m.at[m.offset(t.Pos)] = i
	}
	traits, facts := map[string]*syntax.FnDecl{}, map[string]bool{}
	for _, p := range all {
		for _, d := range p.Decls {
			if d.Kind == syntax.KLemma || d.Kind == syntax.KAxiom {
				m.ghost[lastPart(d.Name)] = true
			}
		}
		for _, t := range p.Traits {
			for _, d := range t.Methods {
				traits[t.Name+"."+d.Name] = d
			}
		}
		for _, t := range p.Types {
			facts[t.Name] = len(t.Requires) > 0
		}
	}
	var out []*Fn
	add := func(owner string, d *syntax.FnDecl) {
		if d.Kind != syntax.KFn || d.Body == nil || d.Test || d.Bench || d.Trusted || d.Extern || d.Name == "main" {
			return
		}
		f := &Fn{Decl: d, Name: owner + d.Name, Says: len(d.Ensures) > 0 || d.Ret != nil && slices.ContainsFunc(d.Ret.Tys, func(t syntax.TypeExpr) bool { return says(t, facts) })}
		if t := traits[lastPart(d.Trait)+"."+d.Name]; d.For != nil && t != nil && len(t.Ensures) > 0 {
			f.Says = true
		}
		m.out = nil
		m.bodies(d)
		f.Bodies, m.out = m.out, nil
		m.expr(d.Body)
		f.Changes = m.out
		f.Gaps = m.gaps(d)
		out = append(out, f)
	}
	for _, it := range prog.Items {
		switch {
		case it.Fn != nil:
			add("", it.Fn)
		case it.Impl != nil:
			owner := it.Impl.Type
			if it.Impl.For != nil {
				owner = format.TypeString(it.Impl.For)
			}
			for _, d := range it.Impl.Fns {
				add(owner+".", d)
			}
		case it.Trait != nil:
			for _, d := range it.Trait.Methods {
				add(it.Trait.Name+".", d)
			}
		}
	}
	used := inUse(prog)
	return slices.DeleteFunc(out, func(f *Fn) bool { return !used[f.Decl] })
}

// says tells whether values of type t are described by it: 'int(n)', a
// record with indices or an invariant.
func says(t syntax.TypeExpr, facts map[string]bool) bool {
	switch t := t.(type) {
	case *syntax.TInt:
		return t.Idx != nil
	case *syntax.TBool:
		return t.Idx != nil
	case *syntax.TU64:
		return t.Idx != nil
	case *syntax.TI128:
		return t.Idx != nil
	case *syntax.TNamed:
		return len(t.Args) > 0 || facts[t.Name] || slices.ContainsFunc(t.TypeArgs, func(a syntax.TypeExpr) bool { return says(a, facts) })
	case *syntax.TTuple:
		return slices.ContainsFunc(t.Elems, func(a syntax.TypeExpr) bool { return says(a, facts) })
	}
	return false
}

func lastPart(n string) string { return n[strings.LastIndexByte(n, '.')+1:] }

// inUse finds the functions that others can reach: 'pub' ones, methods of
// traits, and what they and 'main' call. If there is none of these, all are.
func inUse(prog *syntax.Program) map[*syntax.FnDecl]bool {
	byName := map[string][]*syntax.FnDecl{}
	used := map[*syntax.FnDecl]bool{}
	var todo []*syntax.FnDecl
	reach := func(d *syntax.FnDecl) {
		if !used[d] && !d.Test && !d.Bench {
			used[d] = true
			todo = append(todo, d)
		}
	}
	var fns []*syntax.FnDecl
	for _, it := range prog.Items {
		switch {
		case it.Fn != nil:
			fns = append(fns, it.Fn)
		case it.Impl != nil:
			fns = append(fns, it.Impl.Fns...)
		case it.Trait != nil:
			fns = append(fns, it.Trait.Methods...)
		}
	}
	for _, d := range fns {
		byName[d.Name] = append(byName[d.Name], d)
		if d.Pub || d.Trait != "" || d.Name == "main" {
			reach(d)
		}
	}
	if len(todo) == 0 {
		for _, d := range fns {
			reach(d)
		}
	}
	for len(todo) > 0 {
		d := todo[0]
		todo = todo[1:]
		syntax.Walk(d.Body, func(e syntax.Expr) {
			n := ""
			switch e := e.(type) {
			case *syntax.CallE:
				n = e.Name
				if e.Method != "" {
					n = e.Method
				}
				if e.Field != nil {
					n = e.Field.Field
				}
			case *syntax.VarE:
				n = e.Name
			}
			for _, c := range byName[lastPart(n)] {
				reach(c)
			}
		})
	}
	return used
}

type mutator struct {
	src      string
	toks     []syntax.Token
	comments []syntax.Comment
	starts   []int           // of the lines, in src
	at       map[int]int     // the token that starts at an offset
	ghost    map[string]bool // the lemmas and axioms
	stop     int             // the token after the body, for gaps
	out      []Change
}

func (m *mutator) offset(p diag.Pos) int {
	if p.Line < 1 || p.Line > len(m.starts) {
		return -1
	}
	return m.starts[p.Line-1] + p.Col - 1
}

// swap adds the change of old, which must stand at p, into new.
func (m *mutator) swap(p diag.Pos, old, new string) {
	from := m.offset(p)
	if from < 0 || !strings.HasPrefix(m.src[from:], old) {
		return // made by the parser
	}
	ls := m.starts[p.Line-1]
	line, _, _ := strings.Cut(m.src[ls:], "\n")
	i := from - ls
	c := Change{Pos: p, From: from, To: from + len(old), New: new}
	c.Before, c.After = strings.TrimSpace(line), strings.TrimSpace(line[:i]+new+line[i+len(old):])
	m.out = append(m.out, c)
}

// bodies adds what may stand for the whole body: a value that says
// "nothing", or a parameter of the result's type.
func (m *mutator) bodies(d *syntax.FnDecl) {
	var vals []string
	switch {
	case d.Ret == nil:
		if len(d.Ensures) == 0 {
			return // that it does nothing is no surprise
		}
		vals = []string{""}
	case len(d.Ret.Tys) != 1:
		return
	default:
		vals = values(d.Ret.Tys[0])
		for _, p := range d.Params {
			if _, lent := p.Ty.(*syntax.TRef); !lent && p.Name != "_" && kind(p.Ty) == kind(d.Ret.Tys[0]) {
				vals = append(vals, p.Name)
			}
		}
	}
	from, to := m.offset(d.BodyPos), m.offset(d.BodyEnd)
	end, ok := m.at[to]
	if _, block := d.Body.(*syntax.BlockE); !ok || !block && end+1 >= len(m.toks) {
		return
	}
	block := strings.HasPrefix(m.src[from:], "{") && m.toks[end].Text == "}"
	if block {
		to++
	} else { // '= expr': up to the next token or comment, but for the space before it
		next := m.offset(m.toks[end+1].Pos)
		for _, c := range m.comments {
			if at := m.offset(c.Pos); at > to {
				next = min(next, at)
			}
		}
		to = from + len(strings.TrimRight(m.src[from:next], " \t\r\n;"))
	}
	now := strings.Join(strings.Fields(m.src[from:to]), " ")
	for _, v := range vals {
		n := v
		if block {
			n = "{ " + v + " }"
		}
		if n == now || block && strings.Trim(now, "{ }") == v {
			continue
		}
		m.out = append(m.out, Change{Pos: d.Pos, From: from, To: to, New: n, After: v, Body: true})
	}
}

// values are the simplest values of type t.
func values(t syntax.TypeExpr) []string {
	switch kind(t) {
	case "int":
		return []string{"0", "-1"}
	case "u64", "i128":
		return []string{"0"}
	case "bool":
		return []string{"false", "true"}
	case "float", "f32":
		return []string{"0.0"}
	case "str":
		return []string{`""`}
	case "text":
		return []string{`f""`}
	}
	if n, ok := t.(*syntax.TNamed); ok && n.Name == "option" {
		return []string{"None"}
	}
	return nil
}

// kind is t without its indices; nat, u8, ... are ints.
func kind(t syntax.TypeExpr) string {
	if _, ok := t.(*syntax.TNat); ok {
		return "int"
	}
	return syntax.TypeString(t)
}

// swaps are the operators and what stands for each. A type error is no
// loss: the change is then one that is noticed.
var swaps = map[string]string{"<": "<=", "<=": "<", ">": ">=", ">=": ">", "==": "!=", "!=": "==", "+": "-", "-": "+", "&&": "||", "||": "&&", "<==>": "==>"}

// noContract are functions whose effect no contract can speak of
// (log_end ends a line of std/log), or that the checker asks for anyway.
var noContract = map[string]bool{"print": true, "println": true, "eprint": true, "eprintln": true, "free": true, "close": true, "sleep_ms": true, "yield_now": true,
	"log_end": true, "abort": true, "todo": true, "expect": true, "expect_eq": true, "black_box": true}

// literal is a number at the start of a text (not a character literal).
var literal = regexp.MustCompile(`^[0-9][0-9A-Za-z_]*`)

func (m *mutator) silent(c *syntax.CallE) bool {
	n := lastPart(cmp.Or(c.Method, c.Name)) // of x.f(a), and of m.f(a) for an import 'as m'
	return noContract[n] || m.ghost[n]
}

func (m *mutator) exprs(es ...syntax.Expr) {
	for _, e := range es {
		m.expr(e)
	}
}

// expr adds the changes in code that runs: no invariant, assert, lemma
// call or type.
func (m *mutator) expr(e syntax.Expr) {
	switch e := e.(type) {
	case nil:
	case *syntax.IntE:
		if from := m.offset(e.Pos); from >= 0 && !e.Wide && e.Val < 1<<62 {
			if old := literal.FindString(m.src[from:]); old != "" {
				m.swap(e.Pos, old, strconv.FormatInt(e.Val+1, 10))
			}
		}
	case *syntax.BoolE:
		m.swap(e.Pos, strconv.FormatBool(e.Val), strconv.FormatBool(!e.Val))
	case *syntax.BinE:
		// Of ints, 'x < 5' to 'x < 6' is what 'x <= 5' does already.
		if !literalInt(e.L) || e.Op != "<=" && e.Op != ">" {
			m.expr(e.L)
		}
		if to := swaps[e.Sym()]; to != "" {
			m.swap(e.OpPos, e.Sym(), to)
		}
		if !literalInt(e.R) || e.Op != "<" && e.Op != ">=" {
			m.expr(e.R)
		}
	case *syntax.UnE:
		m.expr(e.X)
	case *syntax.CallE:
		if m.silent(e) {
			return
		}
		if e.Field != nil {
			m.expr(e.Field)
		}
		m.exprs(e.Args...)
	case *syntax.ClosureE:
		m.expr(e.Body)
	case *syntax.IndexE:
		m.exprs(e.Arr, e.Idx)
	case *syntax.UpdE:
		m.exprs(e.Arr, e.Idx, e.Val)
	case *syntax.SliceE:
		m.exprs(e.Arr, e.Lo, e.Hi)
	case *syntax.IfE:
		if c, ok := e.Cond.(*syntax.BinE); ok && isPick(c, e.Then, e.Else) {
			m.exprs(c.L, c.R, e.Then, e.Else)
			return
		}
		m.exprs(e.Cond, e.Then, e.Else)
	case *syntax.RecE:
		for _, f := range e.Fields {
			m.expr(f.Val)
		}
	case *syntax.FieldE:
		m.expr(e.X)
	case *syntax.TupleE:
		m.exprs(e.Elems...)
	case *syntax.MatchE:
		m.expr(e.Scrut)
		for _, a := range e.Arms {
			m.expr(a.Body)
		}
	case *syntax.TryE:
		m.expr(e.X)
	case *syntax.SelectE:
		for _, a := range e.Arms {
			m.expr(a.Op)
			m.expr(a.Body)
		}
	case *syntax.BlockE:
		for _, s := range e.Stmts {
			m.stmt(s)
		}
		m.expr(e.Result)
	}
}

// isPick tells whether 'if c { then } else { els }' is the smaller or the larger
// of the two values that c compares. Whether that says '<' or '<=' makes no
// difference: where they are equal, both branches give the same.
func isPick(c *syntax.BinE, then, els syntax.Expr) bool {
	if c.Op != "<" && c.Op != "<=" && c.Op != ">" && c.Op != ">=" {
		return false
	}
	l, r, t, e := plain(c.L), plain(c.R), plain(then), plain(els)
	return l != "" && r != "" && (l == t && r == e || l == e && r == t)
}

// plain is the source of a name, a field of one or a number, alone or as the
// value of a block; "" for anything else.
func plain(e syntax.Expr) string {
	switch e := e.(type) {
	case *syntax.BlockE:
		if len(e.Stmts) == 0 && e.Result != nil {
			return plain(e.Result)
		}
	case *syntax.VarE:
		return e.Name
	case *syntax.IntE:
		return strconv.FormatInt(e.Val, 10)
	case *syntax.FieldE:
		if x := plain(e.X); x != "" {
			return x + "." + e.Field
		}
	}
	return ""
}

func literalInt(e syntax.Expr) bool {
	_, ok := e.(*syntax.IntE)
	return ok
}

func (m *mutator) stmt(s syntax.Stmt) {
	switch s := s.(type) {
	case *syntax.LetS:
		if !s.Ghost {
			m.expr(s.Val)
		}
	case *syntax.VarS:
		if !s.Ghost {
			m.expr(s.Val)
		}
	case *syntax.LetTupS:
		m.expr(s.Val)
	case *syntax.LetRecS:
		m.expr(s.Val)
	case *syntax.AssignS:
		if !s.Ghost {
			m.leaveOut(s.Pos)
			m.assigned(s.Val, s.Op)
		}
	case *syntax.AssignIdxS:
		m.leaveOut(s.Pos)
		m.expr(s.Idx)
		m.assigned(s.Val, s.Op)
	case *syntax.AssignFieldS:
		m.leaveOut(s.Pos)
		m.assigned(s.Val, s.Op)
	case *syntax.ExprS:
		if c, ok := s.X.(*syntax.CallE); ok && !m.silent(c) {
			m.leaveOut(s.Pos)
		}
		m.expr(s.X)
	case *syntax.SpawnS:
		m.expr(s.Call)
	case *syntax.WhileS:
		m.exprs(s.Cond, s.Body)
	case *syntax.ForS:
		m.exprs(s.Iter, s.Lo, s.Hi, s.Step, s.Body)
	}
}

// assigned is expr for the value of an assignment: that of 'x += v' is
// 'x + v', where x was read already.
func (m *mutator) assigned(v syntax.Expr, op string) {
	b, ok := v.(*syntax.BinE)
	if op == "" || !ok {
		m.expr(v)
		return
	}
	if to := swaps[b.Op]; to != "" {
		m.swap(b.OpPos, b.Op, to)
	}
	m.expr(b.R)
}

// leaveOut adds the change that drops the statement around p, which is at
// its start or at its '='.
func (m *mutator) leaveOut(p diag.Pos) {
	i, ok := m.at[m.offset(p)]
	if !ok {
		return
	}
	ends := func(j int) bool {
		t := m.toks[j]
		return t.Kind == syntax.Punct && (t.Text == ";" || t.Text == "{" || t.Text == "}")
	}
	first := i
	for first > 0 && !ends(first-1) {
		first--
	}
	last := i
	for depth := 0; ; last++ {
		if t := m.toks[last]; t.Kind == syntax.Punct {
			switch t.Text {
			case "(", "[", "{":
				depth++
			case ")", "]", "}":
				depth--
			}
			if depth == 0 && t.Text == ";" {
				break
			}
		} else if t.Kind == syntax.EOF {
			return
		}
	}
	from, to := m.offset(m.toks[first].Pos), m.offset(m.toks[last].Pos)+1
	m.out = append(m.out, Change{Pos: m.toks[first].Pos, From: from, To: to, Before: strings.Join(strings.Fields(m.src[from:to]), " ")})
}
