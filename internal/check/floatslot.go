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

// The int and bool fields of an extern struct are slots in the same way
// (cstruct.go), so a struct's fields behave alike whatever their types. A
// record's are not: an int field that no index carries is read fresh.

// writeSlot checks the write 'x.f = v' of a field whose value is a slot of
// the record bound at the root of the place (a scalar, or a struct, whose
// fields are), and gives the slots v's values. It reports false (nothing
// done) for any other field.
func (fs *fstate) writeSlot(fe *syntax.FieldE, owner string, fd FieldDef, vt Ty, s *syntax.AssignFieldS) bool {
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
	slots, path := fs.c.recs.at(before.Name).Slots, strings.Join(parts, ".")
	upd := map[int]static.Term{}
	if ft, isFloat := fd.Ty.(TyFloat); isFloat {
		j, ok := slots[path]
		if !ok {
			return false
		}
		upd[j] = fs.wantFloat(s.Val, vt, ft.W32)
	} else {
		// The slots of the field in the type that declares it.
		def := fs.c.recs.at(owner)
		own := map[string]*static.Var{} // by the path inside the field
		for q, j := range def.Slots {
			if q == fd.Name && scalarSort(def.Params[j].S) {
				own[""] = def.Params[j]
			} else if rest, ok := strings.CutPrefix(q, fd.Name+"."); ok && fs.c.isCStruct(recName(fd.Ty)) {
				own[rest] = def.Params[j]
			}
		}
		if len(own) == 0 {
			return false
		}
		var params []*static.Var
		for _, p := range own {
			params = append(params, p)
		}
		vals := []fieldVal{{fd: fd, val: s.Val, pre: vt}}
		m := map[string]static.Term{}
		fs.fillFields(owner, params, m, vals) // the params are the whole of its type
		fs.proveFields(owner, m, vals, nil)
		for rest, p := range own {
			q := path
			if rest != "" {
				q += "." + rest
			}
			j, ok := slots[q]
			if !ok {
				return false
			}
			upd[j] = m[p.ID]
		}
	}
	fs.setSlots(b, upd)
	fs.reprove(b, before, parts, s.Pos)
	return true
}

// recName is the name of the record type t, or "".
func recName(t Ty) string {
	r, _ := t.(TyRec)
	return r.Name
}

// slotWrites is what a loop body may write of the scalar fields of the
// records it changes: per variable, the field paths written ('pos.x') and
// what the functions it calls write of the places lent to them
// (fieldpaths.go). A loop that moves 'b.pos.x' keeps what is known about
// 'b.m'.
type slotWrites struct {
	paths map[string][]string
}

// may reports whether the slot at path q of the variable name may be
// written.
func (w *slotWrites) may(name, q string) bool {
	for _, p := range w.paths[name] {
		if covers(p, q) {
			return true
		}
	}
	return false
}

// slotWritesIn finds the writes inside e.
func (fs *fstate) slotWritesIn(e syntax.Expr) *slotWrites {
	locals := map[string]bool{}
	if fs.sig != nil && fs.sig.Decl != nil {
		for n := range syntax.DeclLocals(fs.sig.Decl) {
			locals[n] = true
		}
	}
	walkExpr(e, func(x syntax.Expr) {
		if c, ok := x.(*syntax.CallE); ok {
			if b := fs.lookupBinding(c.Name); b != nil {
				if _, isFn := b.ty.(TyFn); isFn {
					locals[c.Name] = true
				}
			}
		}
	})
	w := &slotWrites{paths: map[string][]string{}}
	fs.c.fieldWrites.in(e, locals, func(root, path string) {
		w.paths[root] = append(w.paths[root], path)
	})
	return w
}
