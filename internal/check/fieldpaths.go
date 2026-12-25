package check

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Which fields of a borrowed record a function may write.
//
// computeWrites (loop.go) says whether a function may write a parameter at
// all. For the scalar slots of a record (float fields, and the int and bool
// fields of extern structs: floatslot.go) that is too coarse: a function
// that moves 'p.x' would make its caller forget 'p.id'. So the paths are
// collected too, from the syntax, as a loop does for its body
// (slotWritesIn): 'p.pos.x = v' writes "pos.x", a write of or into p itself
// "", and 'f(p.pos)' writes under "pos" what f writes of its parameter. A
// slot outside every path keeps its value, and the parameter gets no
// post-state for it (recPost): callers know it without an 'ensures'.

// maxWritePath bounds the length of a path. Types keep real paths short; a
// program that does not type-check may call itself with 'f(p.a)'. A cut
// path names more fields, which is safe.
const maxWritePath = 8

// fieldWrites maps a function's base name to the paths it may write of
// each parameter.
type fieldWrites map[string][]map[string]bool

// inElem is the step of a path into an element of an array: 'p.items[i].x = v'
// writes "items.[].x".
const inElem = "[]"

// writePath is the place e as a root variable and the path of fields and
// elements to it.
func writePath(e syntax.Expr) (*syntax.VarE, []string) {
	var parts []string
	for {
		switch x := e.(type) {
		case *syntax.VarE:
			for i, j := 0, len(parts)-1; i < j; i, j = i+1, j-1 {
				parts[i], parts[j] = parts[j], parts[i]
			}
			return x, parts
		case *syntax.FieldE:
			parts = append(parts, x.Field)
			e = x.X
		case *syntax.IndexE:
			parts = append(parts, inElem)
			e = x.Arr
		case *syntax.SliceE:
			e = x.Arr
		default:
			return nil, nil
		}
	}
}

// joinPath is the path q inside the place parts.
func joinPath(parts []string, q string) string {
	if q != "" {
		parts = append(append([]string(nil), parts...), strings.Split(q, ".")...)
	}
	if len(parts) > maxWritePath {
		parts = parts[:maxWritePath]
	}
	return strings.Join(parts, ".")
}

// covers reports whether a write at path p may change the slot at path q.
// One inside an element changes the contents of the array.
func covers(p, q string) bool {
	if i := strings.Index(p, inElem); i >= 0 {
		p = strings.TrimSuffix(p[:i], ".")
	}
	return overlap(p, q)
}

// overlap reports whether one of the paths p and q is inside the other.
func overlap(p, q string) bool {
	return p == "" || p == q || strings.HasPrefix(q, p+".") || strings.HasPrefix(p, q+".")
}

// maxPaths is how many paths of a parameter are told apart; of more, only the
// first fields. The impls of a trait's method count as one function here, so
// a method that hands x.a, x.b, .. on to itself has paths of every length.
const maxPaths = 256

// computeFieldWrites finds the paths of every function's parameters that it
// may write, to a fixed point. writes is computeWrites' answer: a
// parameter of a function without a body is written as a whole if it says
// so.
func computeFieldWrites(decls []*syntax.FnDecl, writes map[string][]bool) fieldWrites {
	out := fieldWrites{}
	add := func(fn string, i int, path string) bool {
		for len(out[fn]) <= i {
			out[fn] = append(out[fn], map[string]bool{})
		}
		if out[fn][i][path] || out[fn][i][""] {
			return false
		}
		if m := out[fn][i]; len(m) >= maxPaths {
			changed := false
			for _, p := range append(slices.Collect(maps.Keys(m)), path) {
				p, _, _ = strings.Cut(p, ".")
				changed = changed || !m[p]
				m[p] = true
			}
			return changed
		}
		out[fn][i][path] = true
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
				add(n, i, "")
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for _, d := range decls {
			if d.Body == nil {
				continue
			}
			index := map[string]int{}
			for i, p := range d.Params {
				if _, ok := p.Ty.(*syntax.TRef); ok {
					index[p.Name] = i
				}
			}
			if len(index) == 0 {
				continue
			}
			locals := syntax.DeclLocals(d)
			isFn := func(x *syntax.CallE) bool { return x.Field != nil || locals[x.Name] }
			out.in(d.Body, isFn, func(root, path string) {
				if i, ok := index[root]; ok && add(baseName(d.Name), i, path) {
					changed = true
				}
			})
		}
	}
	return out
}

// in reports the writes inside e as a root variable and a path. A call
// that isFn tells may be through a function value may write whatever it
// borrows.
func (w fieldWrites) in(e syntax.Expr, isFn func(*syntax.CallE) bool, found func(root, path string)) {
	place := func(x syntax.Expr, q string) {
		if root, parts := writePath(x); root != nil {
			found(root.Name, joinPath(parts, q))
		}
	}
	walkWrites(e, func(x syntax.Expr) {
		switch x := x.(type) {
		case *syntax.BlockE:
			for _, s := range x.Stmts {
				switch s := s.(type) {
				case *syntax.AssignFieldS:
					place(s.Place, "")
				case *syntax.AssignIdxS:
					place(s.Arr, "")
				}
			}
		case *syntax.CallE:
			if (x.Name == "replace" || x.Name == "try_set") && len(x.Args) > 0 {
				place(x.Args[0], "")
			}
			var ps []map[string]bool
			for _, n := range calleeNames(x) { // every candidate of a shared method name
				for j, m := range w[baseName(n)] {
					for len(ps) <= j {
						ps = append(ps, map[string]bool{})
					}
					for q := range m {
						ps[j][q] = true
					}
				}
			}
			for j, a := range x.Args {
				if isFn(x) {
					place(a, "")
				} else if j < len(ps) {
					for q := range ps[j] {
						place(a, q)
					}
				}
			}
		}
	})
}

// writesSlot reports whether d may write the slot at path q of the record
// it borrows as parameter i.
func (c *checker) writesSlot(d *syntax.FnDecl, i int, q string) bool {
	if d.Name == fnDeclName {
		return c.writes(d, i) // a function type: any function (loop.go)
	}
	ws := c.fieldWrites[baseName(d.Name)]
	if i >= len(ws) {
		return false
	}
	for p := range ws[i] {
		if covers(p, q) {
			return true
		}
	}
	return false
}

// elemPaths is where in the elements of the array at path q the writes at
// paths ps go: "x" for 'items.[].x' at "items", "" for the whole element. ok
// is false when a write may also change which elements there are.
func elemPaths(ps []string, q string) (in []string, ok bool) {
	for _, p := range ps {
		if !covers(p, q) {
			continue
		}
		if q != "" {
			p = strings.TrimPrefix(p, q+".")
		}
		rest, isElem := strings.CutPrefix(p, inElem)
		if !isElem {
			return nil, false
		}
		in = append(in, strings.TrimPrefix(rest, "."))
	}
	return in, true
}

// paramPaths are the paths of its parameter i that d may write.
func (c *checker) paramPaths(d *syntax.FnDecl, i int) []string {
	if ws := c.fieldWrites[baseName(d.Name)]; d.Name != fnDeclName && i < len(ws) {
		return slices.Sorted(maps.Keys(ws[i]))
	}
	return []string{""}
}

// keepFields is what holds of the contents after of an array of n structs
// (nil: not known), before in place of them, when writes inside its elements
// went only to the paths in: an element is the one from before with new
// values in the fields written. It is one fact per element, not one per
// field. ok is false when nothing is kept.
func (c *checker) keepFields(after, before, n static.Term, in []string) (static.Term, bool) {
	k := &static.Var{ID: boundID(), Display: "k", S: static.SInt}
	body, ok := c.sameFields(static.Select(after, k), static.Select(before, k), in)
	if !ok {
		return nil, false
	}
	if n != nil {
		body = static.Implies(static.And(static.Bin("<=", static.Int(0), k), static.Bin("<", k, n)), body)
	}
	return &static.Quant{All: true, Vars: []*static.Var{k}, Body: body}, true
}

// sameFields is keepFields for one struct, was before and now after.
func (c *checker) sameFields(now, was static.Term, in []string) (static.Term, bool) {
	s := now.Sort()
	may := c.changedFields(s, in)
	fields := make([]static.Term, len(may))
	kept := false
	for i := range may {
		fields[i] = static.Field(was, i)
		if may[i] {
			fields[i] = static.Field(now, i)
		} else {
			kept = true
		}
	}
	if !kept {
		return nil, false
	}
	return static.Eq(now, static.Struct(s, fields)), true
}

// keepInner is keepLens one level down and more: what holds of the elements of
// the rows of after, before in place of them, when the writes inside the rows
// went only to the paths in. Where each of them goes through an element of a
// row, 'g[i][j][k] = v', the lengths len(g[i][j]) are as before, and so on for
// rows in those; of structs in rows, 'g[i][j].x = v', the other fields.
func (c *checker) keepInner(after, before, n static.Term, in []string) (out []static.Term) {
	now, was := after, before
	var vars []*static.Var
	var guard []static.Term
	enter := func(n static.Term) {
		v := &static.Var{ID: boundID(), Display: string(rune('i' + len(vars))), S: static.SInt}
		vars = append(vars, v)
		if n != nil {
			guard = append(guard, static.Bin("<=", static.Int(0), v), static.Bin("<", v, n))
		}
		now, was = static.Select(now, v), static.Select(was, v)
	}
	enter(n)
	for {
		rest := make([]string, 0, len(in))
		for _, p := range in {
			p, isElem := strings.CutPrefix(p, inElem)
			if !isElem {
				return out // a row gets other elements
			}
			rest = append(rest, strings.TrimPrefix(p, "."))
		}
		in = rest
		size := static.RowLen(was)
		now, was = static.RowCells(now), static.RowCells(was)
		s := now.Sort()
		enter(size)
		var same static.Term
		switch {
		case s.Is2D():
			same = static.Eq(static.RowLen(now), static.RowLen(was))
		case s.IsStructArray():
			t, ok := c.sameFields(now, was, in)
			if !ok {
				return out
			}
			same = t
		default:
			same = static.Eq(now, was) // the cells are the lengths of the elements
		}
		out = append(out, &static.Quant{All: true, Vars: slices.Clone(vars), Body: static.Implies(static.And(slices.Clone(guard)...), same),
			Triggers: [][]static.Term{{now}}})
		if !s.Is2D() {
			return out
		}
	}
}

// changedFields tells which fields of a value of the struct sort s writes in
// place at the paths in may change.
func (c *checker) changedFields(s static.Sort, in []string) []bool {
	fs := s.StructFields()
	may := make([]bool, len(fs))
	hit := func(q string) bool {
		return slices.ContainsFunc(in, func(p string) bool { return covers(p, q) })
	}
	def, ok := c.recs.get(s.StructName())
	if !ok || def == nil { // a tuple
		for i, f := range fs {
			may[i] = hit(f.Name)
		}
		return may
	}
	for q, j := range def.Slots {
		// A frozen slot (the bytes of a text, a length) goes only with the
		// whole record.
		may[j] = !slices.Contains(def.Frozen, q) && hit(q)
	}
	for _, fd := range def.Fields {
		if !hit(fd.Name) {
			continue
		}
		vars := map[string]bool{} // the indices that the field carries
		for _, t := range fieldTerms(fd.Ty) {
			collectVars(t, vars)
		}
		for i, p := range def.Params[:len(def.Params)-def.Extra] {
			may[i] = may[i] || vars[p.ID]
		}
	}
	return may
}

// keepWritten is what a call leaves of the contents before of an array of n
// elements at path q of the callee's parameter i, now after: the lengths of
// rows, the fields of structs that it does not write, and the elements that it
// does not. m is what the statics of the callee stand for, nil if the parameter
// is a view, whose elements count from another place.
func (fs *fstate) keepWritten(after, before, n static.Term, callee *Sig, i int, q string, m map[string]static.Term) {
	if callee.Decl == nil || before == nil || after.Sort() != before.Sort() {
		return
	}
	fs.followTerm(after, before)
	if m != nil {
		if t := keepElems(after, before, n, q, fs.c.callHits(callee, i, m)); t != nil {
			fs.assume(t)
		}
	}
	switch s := after.Sort(); {
	case s.Is2D():
		if _, inside := elemPaths(fs.c.paramPaths(callee.Decl, i), q); inside || !fs.c.writesData(callee.Decl, i) {
			fs.assume(keepLens(after, before, n)) // 'replace(g[i], j, v)' keeps len(g[i]) too
		}
		fallthrough
	case s.IsStructArray():
		fs.keepPaths(after, before, n, fs.c.paramPaths(callee.Decl, i), q)
	}
}

// keepPaths assumes pathFacts for the array at path q.
func (fs *fstate) keepPaths(after, before, n static.Term, ps []string, q string) {
	for _, t := range fs.c.pathFacts(after, before, n, ps, q) {
		fs.assume(t)
	}
}

// pathFacts is what code that writes the paths ps keeps of the elements of
// the array of n structs or rows at path q: keepFields or keepInner.
func (c *checker) pathFacts(after, before, n static.Term, ps []string, q string) []static.Term {
	in, ok := elemPaths(ps, q)
	if !ok {
		return nil
	}
	if after.Sort().Is2D() {
		return c.keepInner(after, before, n, in)
	}
	if t, ok := c.keepFields(after, before, n, in); ok {
		return []static.Term{t}
	}
	return nil
}

// fieldsKept proves what keepPaths assumes elsewhere of the arrays of structs and rows
// in b, where a loop body or a function that writes the paths ps of it ends:
// now against before. start is what b was where the code began, equal to now
// if nothing was written.
func (fs *fstate) fieldsKept(b *binding, before, start, now Ty, ps []string, pos diag.Pos, msg, note string) {
	defer func(mark int) { fs.hyps = fs.hyps[:mark] }(len(fs.hyps)) // keptGoal's
	var kept []static.Term
	check := func(was, head, is, n static.Term, q string) {
		if was == nil || head == nil || is == nil || !writtenInside(is.Sort()) || was.Sort() != is.Sort() || is.SMT() == head.SMT() {
			return
		}
		kept = append(kept, fs.keptGoal(is, was, func(is static.Term) []static.Term { return fs.c.pathFacts(is, was, n, ps, q) })...)
	}
	switch is := now.(type) {
	case TyArr:
		was, ok1 := before.(TyArr)
		head, ok2 := start.(TyArr)
		if ok1 && ok2 {
			check(was.Data, head.Data, is.Data, is.Len, "")
		}
	case TyRec:
		was, ok1 := before.(TyRec)
		head, ok2 := start.(TyRec)
		if !ok1 || !ok2 || was.Name != is.Name || head.Name != is.Name {
			return
		}
		def := fs.c.recs.at(is.Name)
		for _, q := range def.Paths {
			j := def.Slots[q]
			check(was.Idx[j], head.Idx[j], is.Idx[j], fs.c.slotLen(def, is.Idx, strings.Split(q, ".")), q)
		}
	}
	if len(kept) > 0 {
		fs.prove(static.And(kept...), pos, fmt.Sprintf(msg, b.name), note)
	}
}
