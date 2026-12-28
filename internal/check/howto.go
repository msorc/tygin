package check

import (
	"fmt"
	"slices"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Notes that state a fix as code to paste, with the program's own names.

// unusedName is base, or base2, base3, ..: the first that names nothing
// here.
func (fs *fstate) unusedName(base string) string {
	taken := func(n string) bool {
		if fs.lookupOwn(n) != nil || fs.sig.Names[n] != nil {
			return true
		}
		_, isFn := fs.c.sig(n)
		return isFn || fs.c.generics[n] != nil
	}
	name := base
	for k := 2; taken(name); k++ {
		name = fmt.Sprintf("%s%d", base, k)
	}
	return name
}

// dropCode is the statement that uses up the value of type t in name.
func dropCode(t Ty, name string) string {
	f := "free"
	switch t := t.(type) {
	case TyFile:
		f = map[string]string{"": "close_file", "conn": "close_conn", "listener": "close_listener", "udp": "close_udp", "process": "wait_process"}[t.Kind]
	case TyChan:
		f = "close"
		if t.Task {
			f = "join"
		}
	}
	return fmt.Sprintf("%s(%s);", f, name)
}

// bindFirst is the note that names the value of e before it is borrowed.
func (fs *fstate) bindFirst(val string, t Ty) string {
	name := fs.unusedName("tmp")
	return fmt.Sprintf("write 'let %s = %s;' before this statement, use '%s' here, and '%s' after its last use (a result needed later is bound before that: 'let r = ...; %s r')",
		name, val, name, dropCode(t, name), dropCode(t, name))
}

// tempLeak is the error for a linear value made where it is only
// borrowed.
func (fs *fstate) tempLeak(e syntax.Expr, t Ty) *diag.Error {
	return fs.c.archLinear(diag.Errorf(e.Info().Pos, "this temporary %s would be leaked; bind it with 'let' first", shape(t)).
		Note("it is only borrowed here, so nothing would free it").
		Note("%s", fs.bindFirst(fs.written(e), t)), t)
}

// written is srcText with each value of a '?' as the program has it
// (try.go), not under the name that the checker gave it.
func (fs *fstate) written(e syntax.Expr) string {
	src := map[string]string{}
	var names []string
	walkExpr(e, func(x syntax.Expr) {
		if v, ok := x.(*syntax.VarE); ok && strings.Contains(v.Name, "?") {
			if b := fs.lookupOwn(v.Name); b != nil && b.src != "" && src[v.Name] == "" {
				src[v.Name] = b.src
				names = append(names, v.Name)
			}
		}
	})
	slices.SortFunc(names, func(a, b string) int { return len(b) - len(a) }) // 'get?2' before 'get?'
	s := srcText(e)
	for _, n := range names {
		s = strings.ReplaceAll(s, n, src[n])
	}
	return s
}

// ownInstead is the note for a '&' parameter that is moved: how to copy
// it or to own it.
func (fs *fstate) ownInstead(b *binding) string {
	ty := ""
	for _, p := range fs.sig.Decl.Params {
		if r, ok := p.Ty.(*syntax.TRef); ok && p.Name == b.name {
			ty = format.TypeString(r.Inner)
		}
	}
	var how []string
	if a, ok := b.ty.(TyArr); ok {
		switch a.Elem.Kind {
		case syntax.RByte, syntax.RInt, syntax.RBool, syntax.RFloat, syntax.RF32, syntax.RU64, syntax.RI128:
			how = append(how, fmt.Sprintf("for an owned copy write slice(%s, 0, len(%s))", b.name, b.name))
		}
	}
	if ty != "" {
		how = append(how, fmt.Sprintf("to take it over from the caller, declare '%s: %s' without the '&'", b.name, ty))
	}
	return strings.Join(how, "; ")
}

// recIndexAtRun says how to read the index of the record value v at run
// time: the field or the array length that is the index, or a function
// that returns it ("" if there is none).
func (fs *fstate) recIndexAtRun(v string, def *RecDef, index string, pos diag.Pos) string {
	var id string
	for _, p := range def.Params {
		if p.Display == index {
			id = p.ID
		}
	}
	is := func(t static.Term) bool {
		x, ok := t.(*static.Var)
		return ok && x.ID == id
	}
	for _, f := range def.Fields {
		if fs.c.privateField(def.Decl.Name, f.Name, pos, fs.sig.Decl.Owner) != nil {
			continue
		}
		switch t := f.Ty.(type) {
		case TyInt:
			if is(t.Idx) {
				return fmt.Sprintf("%s.%s", v, f.Name)
			}
		case TyArr:
			if is(t.Len) {
				return fmt.Sprintf("len(%s.%s)", v, f.Name)
			}
		}
	}
	rec := def.Decl.Name
	if def.Generic != "" {
		rec = def.Generic
	}
	best := ""
	try := func(d *syntax.FnDecl) {
		if (d.Pub || d.Pos.File == pos.File) && givesIndex(d, rec, index, def) && (best == "" || d.Name < best) {
			best = d.Name
		}
	}
	for _, g := range fs.c.generics {
		try(g.decl)
	}
	fs.c.mu.RLock()
	for _, s := range fs.c.sigs {
		if s.Decl != nil {
			try(s.Decl)
		}
	}
	fs.c.mu.RUnlock()
	if best != "" {
		return best + "(" + v + ")"
	}
	return ""
}

// givesIndex reports whether d is 'fn d(x: &rec(.., i, ..)) -> int(i)',
// with i in the place of the index.
func givesIndex(d *syntax.FnDecl, rec, index string, def *RecDef) bool {
	if d.Kind != syntax.KFn || len(d.Params) != 1 || d.Ret == nil || len(d.Ret.Tys) != 1 || len(d.Requires) > 0 {
		return false
	}
	ref, ok := d.Params[0].Ty.(*syntax.TRef)
	if !ok {
		return false
	}
	t, ok := ref.Inner.(*syntax.TNamed)
	ret, isInt := d.Ret.Tys[0].(*syntax.TInt)
	if !ok || !isInt || t.Name != rec || ret.Idx == nil {
		return false
	}
	r, ok := ret.Idx.(*syntax.VarE)
	for i, a := range t.Args {
		if x, isVar := a.(*syntax.VarE); ok && isVar && x.Name == r.Name && i < len(def.Params) {
			return def.Params[i].Display == index
		}
	}
	return false
}

// lenNeeded is the error for an array type without a length in d.
func lenNeeded(t *syntax.TArr, d *syntax.FnDecl, result bool) *diag.Error {
	used := map[string]bool{}
	note := func(ty syntax.TypeExpr) {
		for _, w := range strings.FieldsFunc(format.TypeString(ty), func(r rune) bool {
			return !(r == '_' || r >= '0' && r <= '9' || r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z')
		}) {
			used[w] = true
		}
	}
	if d != nil {
		for _, p := range d.Params {
			used[p.Name] = true
			note(p.Ty)
		}
		if d.Ret != nil {
			for i, ty := range d.Ret.Tys {
				if i < len(d.Ret.Names) {
					used[d.Ret.Names[i]] = true
				}
				note(ty)
			}
		}
	}
	n := ""
	for _, n = range []string{"n", "m", "k", "n2", "n3", "n4"} {
		if !used[n] {
			break
		}
	}
	e := diag.Errorf(t.Pos, "an array type needs a length here: arr(T, n)")
	code := fmt.Sprintf("arr(%s, %s)", format.TypeString(t.Elem), n)
	if result {
		return e.Note("write %s: a new name stands for some length, which callers read with len(..); write the length itself if it is known, like arr(%s, 3)", code, format.TypeString(t.Elem))
	}
	return e.Note("write %s: a new name stands for whatever length the caller's array has, and the body may use it ('%s' is the array's len)", code, n)
}

// measureFor suggests a 'decreases' for a loop whose condition compares
// a counter with a bound and whose body steps it by a constant: 'n - i'
// for 'while i < n' with 'i = i + 1' (nil for any other loop).
func measureFor(cond syntax.Expr, body *syntax.BlockE) syntax.Expr {
	steps := map[string]int{} // 1: only counts up, -1: only down, 2: anything else
	walkExpr(body, func(x syntax.Expr) {
		b, ok := x.(*syntax.BlockE)
		if !ok {
			return
		}
		for _, s := range b.Stmts {
			a, ok := s.(*syntax.AssignS)
			if !ok {
				continue
			}
			dir := 2
			if v, ok := a.Val.(*syntax.BinE); ok && (v.Op == "+" || v.Op == "-") {
				l, isVar := v.L.(*syntax.VarE)
				by, isInt := v.R.(*syntax.IntE)
				if isVar && isInt && l.Name == a.Name && by.Val > 0 {
					dir = map[string]int{"+": 1, "-": -1}[v.Op]
				}
			}
			if old := steps[a.Name]; old != 0 && old != dir {
				dir = 2
			}
			steps[a.Name] = dir
		}
	})
	// A bound that the loop leaves alone.
	var fixed func(e syntax.Expr) bool
	fixed = func(e syntax.Expr) bool {
		switch e := e.(type) {
		case *syntax.IntE:
			return true
		case *syntax.VarE:
			return steps[e.Name] == 0
		case *syntax.BinE:
			return (e.Op == "+" || e.Op == "-" || e.Op == "*") && fixed(e.L) && fixed(e.R)
		case *syntax.CallE:
			return e.Name == "len" && len(e.Args) == 1 && fixed(e.Args[0])
		}
		return false
	}
	var find func(e syntax.Expr) syntax.Expr
	find = func(e syntax.Expr) syntax.Expr {
		c, ok := e.(*syntax.BinE)
		if !ok {
			return nil
		}
		l, r, op := c.L, c.R, c.Op
		switch op {
		case "&&":
			if m := find(l); m != nil {
				return m
			}
			return find(r)
		case ">", ">=": // low < high
			l, r, op = r, l, map[string]string{">": "<", ">=": "<="}[op]
		case "<", "<=":
		default:
			return nil
		}
		low, high := l, r
		lv, _ := low.(*syntax.VarE)
		hv, _ := high.(*syntax.VarE)
		up := lv != nil && steps[lv.Name] == 1 && fixed(high)
		down := hv != nil && steps[hv.Name] == -1 && fixed(low)
		if !up && !down {
			return nil
		}
		at := func(op string, l, r syntax.Expr) syntax.Expr {
			return &syntax.BinE{Node: syntax.Node{Pos: cond.Info().Pos}, Op: op, L: l, R: r}
		}
		m := high
		if z, ok := low.(*syntax.IntE); !ok || z.Val != 0 {
			m = at("-", high, low)
		}
		if op == "<=" {
			m = at("+", m, &syntax.IntE{Node: syntax.Node{Pos: cond.Info().Pos}, Val: 1})
		}
		return m
	}
	return find(cond)
}

// tryMeasure is the value of a suggested measure here (nil if it has
// none: the loop compares values that are not ints).
func (fs *fstate) tryMeasure(m syntax.Expr) (t static.Term) {
	if m == nil {
		return nil
	}
	defer func() {
		if r := recover(); r != nil {
			if _, ok := r.(fail); !ok {
				panic(r)
			}
			t = nil
		}
	}()
	return conv0(syntax.CloneExpr(m), fs)
}
