package check

import (
	"maps"
	"slices"
	"strings"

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

// writePath is the place e as a root variable and the path of fields to
// it. A place inside an array ('p.items[i].x') writes the array's field.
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
			parts, e = nil, x.Arr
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
func covers(p, q string) bool {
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
