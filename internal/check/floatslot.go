package check

import (
	"slices"
	"strings"

	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Float fields and payloads carry their values, and so do the other
// scalar fields of a record.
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

// Every int, nat, fixed-width, u64, i128 and bool field that no index
// carries ('id: int', 'qty: u8') is a slot in the same way
// (scalarFieldSlot), as are all such fields of an extern struct
// (cstruct.go): 'o.id = 7; assert o.id == 7' holds, a callee's 'ensures'
// names 'o.id', and a callee that never writes 'o.id' keeps it for its
// callers (fieldpaths.go). An enum held in a field ('st: status') is
// tracked as its parts: the variant (a slot unless an index carries it,
// with the enum's range in the record's invariant), its scalar payloads
// ('j.st.code', shown without the variant) and float payloads. A write
// 'j.st = Failed(3)' gives them all new values together; contracts name
// them through the enum's own meaning (fieldSymsAt), so 'j.st ==
// Failed && j.st.code == 3' reads them. The array payloads of an enum in
// a field stay frozen: the field is linear then, and only a new record
// value changes it.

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
	if sb, rest, commit, ok := fs.tupleStandIn(b, parts); ok {
		// Inside a record held by a tuple ('t.0.x = v'; tuples.go).
		defer commit()
		b, parts = sb, rest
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
		_, isEnum := fd.Ty.(TyEnum)
		_, isTup := fd.Ty.(TyTup)
		for q, j := range def.Slots {
			if q == fd.Name && scalarSort(def.Params[j].S) {
				own[""] = def.Params[j]
			} else if rest, ok := strings.CutPrefix(q, fd.Name+"."); ok && (isEnum || isTup || fs.c.isCStruct(recName(fd.Ty))) {
				if slices.Contains(def.Frozen, q) {
					// An array or float payload, which only a new
					// record value changes (assignField).
					return false
				}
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
		eqs := fs.fillFields(owner, params, m, vals) // the params are the whole of its type
		if isTup && len(eqs) > 0 && owner != before.Name {
			return false // through a record field: the field's indices are fixed (assignField)
		}
		if isTup {
			// The parts that carry an index of the record keep it.
			for i := range eqs {
				eqs[i].want = static.Subst(eqs[i].want, fs.c.recs.at(before.Name).inst(before.Idx))
			}
		} else {
			eqs = nil
		}
		fs.proveFields(owner, m, vals, eqs)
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
