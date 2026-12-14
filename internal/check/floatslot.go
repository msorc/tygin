package check

import (
	"strings"

	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Float fields and payloads carry their values.
//
// A float field of a record ('x: float', 'w: f32') is a slot (slots.go)
// of a float sort: an index of the record that no type writes, like the
// contents of an int array field. Construction records each field's
// value, 'r.x' reads it (the same value at every read), a contract names
// it by its path ('r.x', 'old(p.x)', 'b.pos.x' through a record field),
// and a record's invariant may mention it. A write 'r.x = v' gives the
// slot v's value, on a local record and on a '&' parameter alike (the
// parameter's post-state carries it to the caller, as for an array
// field), and through fields of fields ('b.pos.x = v'); the invariants
// on the path are proved again right after it. Joins, loops (which
// forget the slots of a record they write) and generic instances
// (slots of 'T = float' fields) need nothing new. A float payload of an
// enum is a slot of the enum value (enumSlots): payloads never change
// in place, so 'Circle(r)' records r and a 'match' hands it back, and
// 'o.value' of an 'option[float]' is its value. An element of an array
// of records is read fresh each time (linarr.go), so 'a[i].x = v' keeps
// the old rule. Elements of arrays of floats are contents, like ints.

// writeFloatSlot checks the write 'x.f = v' of a float field whose
// value is a slot of the record bound at the root of the place, and
// gives the slot v's value. It reports false (nothing done) for any
// other field.
func (fs *fstate) writeFloatSlot(fe *syntax.FieldE, fd FieldDef, vt Ty, s *syntax.AssignFieldS) bool {
	ft, ok := fd.Ty.(TyFloat)
	if !ok {
		return false
	}
	var b *binding
	root, parts := fieldPath(fe)
	if root != nil {
		b = fs.lookupBinding(root.Name)
	} else {
		// Inside an array element ('a[i].pos.x = v'): a stand-in for the
		// element as it was read, whose invariants are proved for the
		// new value and then forgotten (the next read is fresh).
		b, parts = fs.elemStandIn(fe, "")
	}
	if b == nil {
		return false
	}
	before, ok := b.ty.(TyRec)
	if !ok {
		return false
	}
	j, ok := fs.c.recs.at(before.Name).Slots[strings.Join(parts, ".")]
	if !ok {
		return false
	}
	v := fs.wantFloat(s.Val, vt, ft.W32)
	fs.setSlots(b, map[int]static.Term{j: v})
	fs.reprove(b, before, parts, s.Pos)
	return true
}

// floatWrites is what a loop body may write of the float fields of the
// records it changes: per variable, the field paths written ('pos.x')
// and the places lent to a function that may write them ('pos', or ""
// for the whole record). A loop forgets a float slot only if one of
// them is the slot's path or a prefix of it, so a loop that moves
// 'b.pos.x' keeps what is known about 'b.m'.
type floatWrites struct {
	paths map[string][]string
}

// may reports whether the slot at path q of the variable name may be
// written.
func (w *floatWrites) may(name, q string) bool {
	for _, p := range w.paths[name] {
		if p == "" || p == q || strings.HasPrefix(q, p+".") {
			return true
		}
	}
	return false
}

// floatWritesIn finds the float-field writes inside e (floatWrites):
// direct writes 'r.f.g = v', and arguments passed to a function that
// may write them (dataWrites), to a function value or a function field
// (which may write anything they borrow). Built-ins never write a
// record's scalar fields; a place inside an array element is not a
// slot of the record.
func (fs *fstate) floatWritesIn(e syntax.Expr) *floatWrites {
	w := &floatWrites{paths: map[string][]string{}}
	add := func(x syntax.Expr) {
		if deepPlace(x) {
			return
		}
		root, parts := fieldPath(x)
		if root == nil {
			return
		}
		w.paths[root.Name] = append(w.paths[root.Name], strings.Join(parts, "."))
	}
	var locals map[string]bool
	if fs.sig != nil && fs.sig.Decl != nil {
		locals = syntax.DeclLocals(fs.sig.Decl)
	}
	walkExpr(e, func(x syntax.Expr) {
		switch x := x.(type) {
		case *syntax.BlockE:
			for _, s := range x.Stmts {
				if a, ok := s.(*syntax.AssignFieldS); ok {
					add(a.Place)
				}
			}
		case *syntax.CallE:
			ws, known := fs.c.dataWrites[baseName(x.Name)]
			fnVal := x.Field != nil || locals[x.Name]
			if b := fs.lookupBinding(x.Name); b != nil {
				_, isFn := b.ty.(TyFn)
				fnVal = fnVal || isFn
			}
			for j, a := range x.Args {
				if fnVal || known && j < len(ws) && ws[j] {
					add(a)
				}
			}
		}
	})
	return w
}
