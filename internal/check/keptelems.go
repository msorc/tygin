package check

import (
	"maps"
	"slices"
	"strconv"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Which elements of an array of rows or records a loop or a call may write.
//
// 'for j in 0..w { g[i][j] = 0; }' writes the row i only, so the other rows
// are as before the loop. 'for i in 0..h { clear(g[i]); }' has written, when
// it comes to i, the rows before i. A function whose writes all go to g[r],
// r a parameter, leaves its caller the rows but r. As with the fields that are
// written (fieldpaths.go) this is found from the syntax: where the index of
// every write is known at the loop head, the rest is kept (keepElems). And it
// is proved, where the iteration or the function ends (elemsKept, kept.go).

// elemWrite is a write into the array at path q: into its element idx, or,
// when idx is nil, anywhere.
type elemWrite struct {
	q   string
	idx syntax.Expr
}

// elemWrites maps a function's base name to where it writes the arrays in
// each parameter: a path, elemSep and the index, "#2" for the value of
// parameter 2, "=5" for a literal, "" for any.
type elemWrites map[string][]map[string]bool

const elemSep = "\x00"

// elemPlace is the array nearest to the root of the place e: the root, the
// path to the array, and the index of e in it. In 'p.g[i].xs[j]' that is p, "g"
// and i. If e is in no element, q is the path of e and in is false. idx is nil
// for an index into a view g[a..b], which counts from a.
func elemPlace(e syntax.Expr) (root *syntax.VarE, q string, idx syntax.Expr, in bool) {
	var parts []string
	for {
		switch x := e.(type) {
		case *syntax.VarE:
			return x, strings.Join(parts, "."), idx, in
		case *syntax.FieldE:
			parts = append([]string{x.Field}, parts...)
			e = x.X
		case *syntax.IndexE:
			parts, idx, in = nil, x.Idx, true
			e = x.Arr
		case *syntax.SliceE:
			idx, in = nil, true
			parts = nil
			e = x.Arr
		default:
			return nil, "", nil, false
		}
	}
}

// computeElemWrites is computeFieldWrites for elements.
func computeElemWrites(decls []*syntax.FnDecl, writes map[string][]bool) elemWrites {
	out := elemWrites{}
	add := func(fn string, i int, key string) bool {
		for len(out[fn]) <= i {
			out[fn] = append(out[fn], map[string]bool{})
		}
		m := out[fn][i]
		if m[key] || m[elemSep] {
			return false
		}
		if len(m) >= maxPaths {
			key = elemSep // too many to tell apart: anywhere in the parameter
		}
		m[key] = true
		return true
	}
	bodies := map[string]bool{}
	for _, d := range decls {
		if d.Body != nil {
			bodies[baseName(d.Name)] = true
		}
	}
	for n, ws := range writes {
		for i, w := range ws {
			if w && !bodies[n] {
				add(n, i, elemSep)
			}
		}
	}
	type fn struct {
		d      *syntax.FnDecl
		borrow map[string]int
		value  map[string]int // the parameters whose name means the same everywhere in the body
		isFn   func(*syntax.CallE) bool
	}
	var fns []fn
	for _, d := range decls {
		f := fn{d: d, borrow: map[string]int{}, value: map[string]int{}}
		if d.Body == nil {
			continue
		}
		inner := syntax.DeclLocals(&syntax.FnDecl{Body: d.Body})
		for i, p := range d.Params {
			if _, ok := p.Ty.(*syntax.TRef); ok {
				f.borrow[p.Name] = i
			} else if !inner[p.Name] {
				f.value[p.Name] = i
			}
		}
		if len(f.borrow) == 0 {
			continue
		}
		locals := syntax.DeclLocals(d)
		f.isFn = func(x *syntax.CallE) bool { return x.Field != nil || locals[x.Name] }
		fns = append(fns, f)
	}
	for changed := true; changed; {
		changed = false
		for _, f := range fns {
			out.in(f.d.Body, f.isFn, func(root string, w elemWrite) {
				i, ok := f.borrow[root]
				if !ok {
					return
				}
				key := w.q + elemSep
				switch x := w.idx.(type) {
				case *syntax.VarE:
					if j, ok := f.value[x.Name]; ok {
						key += "#" + strconv.Itoa(j)
					}
				case *syntax.IntE:
					key += "=" + strconv.FormatInt(x.Val, 10)
				}
				if add(baseName(f.d.Name), i, key) {
					changed = true
				}
			})
		}
	}
	return out
}

// in reports the writes inside e, each with the variable it goes through.
func (w elemWrites) in(e syntax.Expr, isFn func(*syntax.CallE) bool, found func(root string, w elemWrite)) {
	// write is a write of the place x, of its element idx if that is given.
	write := func(x, idx syntax.Expr) {
		root, q, at, in := elemPlace(x)
		if root == nil {
			return
		}
		if in {
			idx = at
		}
		found(root.Name, elemWrite{q, idx})
	}
	walkWrites(e, func(x syntax.Expr) {
		switch x := x.(type) {
		case *syntax.BlockE:
			for _, s := range x.Stmts {
				switch s := s.(type) {
				case *syntax.AssignFieldS:
					write(s.Place, nil)
				case *syntax.AssignIdxS:
					write(s.Arr, s.Idx)
				}
			}
		case *syntax.CallE:
			if (x.Name == "replace" || x.Name == "try_set") && len(x.Args) > 1 {
				write(x.Args[0], x.Args[1])
			}
			if isFn(x) {
				for _, a := range x.Args {
					write(a, nil)
				}
				return
			}
			for _, n := range calleeNames(x) {
				for j, m := range w[baseName(n)] {
					if j >= len(x.Args) || len(m) == 0 {
						continue
					}
					root, q, at, in := elemPlace(x.Args[j])
					if root == nil {
						continue
					}
					if in { // f(g[i]) writes the element i, wherever f writes
						found(root.Name, elemWrite{q, at})
						continue
					}
					for _, key := range slices.Sorted(maps.Keys(m)) {
						p, how, _ := strings.Cut(key, elemSep)
						found(root.Name, elemWrite{joinPath(splitPath(q), p), indexArg(how, x)})
					}
				}
			}
		}
	})
}

func splitPath(q string) []string {
	if q == "" {
		return nil
	}
	return strings.Split(q, ".")
}

// indexArg is the index how of elemWrites at the call x, nil for any.
func indexArg(how string, x *syntax.CallE) syntax.Expr {
	switch {
	case strings.HasPrefix(how, "#"):
		if j, err := strconv.Atoi(how[1:]); err == nil && j < len(x.Args) {
			return x.Args[j]
		}
	case strings.HasPrefix(how, "="):
		if v, err := strconv.ParseInt(how[1:], 10, 64); err == nil {
			return &syntax.IntE{Node: syntax.Node{Pos: x.Pos}, Val: v}
		}
	}
	return nil
}

// elemHit is an elemWrite whose index has a term: hit says whether it, or an
// earlier iteration of the loop, may write element k. It is nil for a write
// that may go anywhere.
type elemHit struct {
	q   string
	hit func(k static.Term) static.Term
}

// loopHits are the writes of a loop, its test (or nil) and its body, into the
// arrays in each variable. A write counts when its index is the same in every
// iteration, or is the counter ctr of the loop ("": none), which has written
// the elements that passed says. assigned are the names that the loop assigns.
func (fs *fstate) loopHits(test, body syntax.Expr, assigned map[string]bool, ctr string, passed func(k static.Term) static.Term) map[string][]elemHit {
	inner := syntax.DeclLocals(&syntax.FnDecl{Body: body})
	moving := func(name string) bool { return assigned[name] || inner[name] || name == ctr }
	out := map[string][]elemHit{}
	found := func(root string, w elemWrite) {
		h := elemHit{q: w.q}
		if v, ok := w.idx.(*syntax.VarE); ok && v.Name == ctr && !inner[ctr] {
			h.hit = passed
		} else if t := fs.fixedIndex(w.idx, moving); t != nil {
			h.hit = func(k static.Term) static.Term { return static.Eq(k, t) }
		}
		out[root] = append(out[root], h)
	}
	for _, e := range []syntax.Expr{test, body} {
		if e != nil {
			fs.c.elemWrites.in(e, fs.fnValues(e), found)
		}
	}
	return out
}

// passed says which values the counter had before the one it has now. A step
// may take it beyond the end, so there the body's condition bounds them too.
func (ctr *forCtr) passed(k static.Term) static.Term {
	now := ctr.b.ty.(TyInt).Idx
	in := static.And(static.Bin("<=", ctr.start, k), static.Bin("<", k, now))
	if ctr.rev {
		in = static.And(static.Bin("<", now, k), static.Bin("<=", k, ctr.start))
	}
	if ctr.by != 1 && ctr.by != -1 {
		in = static.And(in, ctr.cond(k))
	}
	return in
}

// fixedIndex is the term of an index that has one value all through a loop:
// a literal, or a name that is not moving, or a sum or difference of them.
func (fs *fstate) fixedIndex(e syntax.Expr, moving func(string) bool) static.Term {
	switch e := e.(type) {
	case *syntax.IntE:
		return intLit(e)
	case *syntax.VarE:
		if moving(e.Name) {
			return nil
		}
		if s, ok := fs.look(e.Name); ok && s.term != nil && s.term.Sort() == static.SInt {
			return s.term
		}
	case *syntax.BinE:
		if e.Op == "+" || e.Op == "-" {
			l, r := fs.fixedIndex(e.L, moving), fs.fixedIndex(e.R, moving)
			if l != nil && r != nil {
				return static.Bin(e.Op, l, r)
			}
		}
	}
	return nil
}

// callHits are the writes of callee into its parameter i, m being what its
// statics stand for (nil: themselves, in its own body).
func (c *checker) callHits(callee *Sig, i int, m map[string]static.Term) []elemHit {
	if callee.Decl == nil || callee.Decl.Name == fnDeclName {
		return []elemHit{{}}
	}
	ws := c.elemWrites[baseName(callee.Decl.Name)]
	if i >= len(ws) {
		return nil
	}
	var out []elemHit
	for _, key := range slices.Sorted(maps.Keys(ws[i])) {
		q, how, _ := strings.Cut(key, elemSep)
		var t static.Term
		if j, err := strconv.Atoi(strings.TrimPrefix(how, "#")); err == nil && strings.HasPrefix(how, "#") && j < len(callee.Params) {
			if x, ok := callee.Params[j].Ty.(TyInt); ok {
				t = static.Subst(x.Idx, m)
			}
		} else if v, err := strconv.ParseInt(strings.TrimPrefix(how, "="), 10, 64); err == nil && strings.HasPrefix(how, "=") {
			t = static.Int(v)
		}
		h := elemHit{q: q}
		if t != nil {
			h.hit = func(k static.Term) static.Term { return static.Eq(k, t) }
		}
		out = append(out, h)
	}
	return out
}

// keepElems is what holds of the contents now of an array of n elements at path
// q, was before the writes hits: the elements that none of them writes are the
// same. It is nil when nothing is known.
func keepElems(now, was, n static.Term, q string, hits []elemHit) static.Term {
	if now == nil || was == nil || now.Sort() != was.Sort() || !writtenInside(now.Sort()) || now.SMT() == was.SMT() {
		return nil
	}
	k := &static.Var{ID: boundID(), Display: "k", S: static.SInt}
	var guard []static.Term
	if n != nil {
		guard = append(guard, static.Bin("<=", static.Int(0), k), static.Bin("<", k, n))
	}
	seen, some := map[string]bool{}, false
	for _, h := range hits {
		if !overlap(h.q, q) {
			continue
		}
		if h.q != q || h.hit == nil {
			return nil
		}
		some = true
		if t := static.Not(h.hit(k)); !seen[t.SMT()] {
			seen[t.SMT()] = true
			guard = append(guard, t)
		}
	}
	if !some {
		return nil // written in a way not seen here
	}
	same := static.Eq(static.Select(now, k), static.Select(was, k))
	return &static.Quant{All: true, Vars: []*static.Var{k}, Body: static.Implies(static.And(guard...), same), Triggers: [][]static.Term{{static.Select(now, k)}}}
}

// elemFacts are the keepElems of the arrays in a value that was was and is now.
func (fs *fstate) elemFacts(was, now Ty, hits []elemHit) (out []static.Term) {
	fs.elemSlots(was, now, hits, func(is, _ static.Term, facts func(static.Term) []static.Term) {
		out = append(out, facts(is)...)
	})
	return out
}

// elemSlots calls f for each array in such a value with its contents now and
// what is known of contents in their place.
func (fs *fstate) elemSlots(was, now Ty, hits []elemHit, f func(is, was static.Term, facts func(static.Term) []static.Term)) {
	if len(hits) == 0 {
		return
	}
	slot := func(is, was, n static.Term, q string) {
		f(is, was, func(is static.Term) []static.Term {
			if t := keepElems(is, was, n, q, hits); t != nil {
				return []static.Term{t}
			}
			return nil
		})
	}
	switch is := now.(type) {
	case TyArr:
		if was, ok := was.(TyArr); ok {
			slot(is.Data, was.Data, is.Len, "")
		}
	case TyRec:
		was, ok := was.(TyRec)
		if !ok || was.Name != is.Name {
			return
		}
		def := fs.c.recs.at(is.Name)
		for _, q := range def.Paths {
			j := def.Slots[q]
			slot(is.Idx[j], was.Idx[j], fs.c.slotLen(def, is.Idx, strings.Split(q, ".")), q)
		}
	}
}

// elemsKept proves, where the code that writes ends, what elemFacts tells the
// code around it.
func (fs *fstate) elemsKept(b *binding, was, now Ty, hits []elemHit, pos diag.Pos, msg, note string) {
	defer func(mark int) { fs.hyps = fs.hyps[:mark] }(len(fs.hyps)) // keptGoal's
	var goal []static.Term
	fs.elemSlots(was, now, hits, func(is, was static.Term, facts func(static.Term) []static.Term) {
		goal = append(goal, fs.keptGoal(is, was, facts)...)
	})
	if len(goal) > 0 {
		fs.prove(static.And(goal...), pos, strings.Replace(msg, "%s", b.name, 1), note)
	}
}
