package check

import (
	"strings"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/syntax"
)

// The enums and records of a program are elaborated as one group, so
// that they may refer to each other in any order (tree and forest):
//
//  1. shells: every enum's variants and every type's name are known;
//  2. indices of every enum and record (and enum invariants);
//  3. linearity, from the declarations alone: an enum is linear if a
//     payload holds an array, a record, a channel or a linear enum, or if
//     it is part of a cycle of types (its values are then heap nodes);
//  4. the slots of enums and records: an index for the contents of each
//     int/bool array inside one, and for the length of an array a
//     payload leaves without one (slots.go);
//  5. fields and payloads, then record invariants (after the spec fns
//     if those are not known yet, since an invariant may use them).
//
// Step 3 comes before any field is elaborated because field types (and
// instances of generic types, which are elaborated on the spot) record
// whether the enums they mention are linear.

// elabTypes elaborates the non-generic enums and records of prog. guard
// runs a step and records its error; it reports whether it succeeded.
func (c *checker) elabTypes(prog *syntax.Program, guard func(func()) bool) bool {
	var enums []*syntax.EnumDecl
	var recs []*syntax.TypeDecl
	for _, ed := range prog.Enums {
		if len(ed.TypeParams) == 0 {
			enums = append(enums, ed)
		}
	}
	for _, td := range prog.Types {
		if len(td.TypeParams) == 0 {
			recs = append(recs, td)
		}
	}
	ok := true
	edefs := make([]*EnumDef, len(enums))
	for i, ed := range enums {
		ok = guard(func() {
			edefs[i] = c.enumShell(ed, false)
			c.enums.put(ed.Name, edefs[i])
		}) && ok
	}
	if !ok {
		return false
	}
	enames := make([]map[string]sym, len(enums))
	for i := range enums {
		ok = guard(func() { enames[i] = c.enumParams(edefs[i]) }) && ok
	}
	rdefs := make([]*RecDef, len(recs))
	rlooks := make([]lookupFn, len(recs))
	for i, td := range recs {
		ok = guard(func() {
			rdefs[i], rlooks[i] = c.recShell(td, false)
			c.recs.put(td.Name, rdefs[i])
		}) && ok
	}
	if !ok || !guard(func() { c.linearity(enums, recs) }) {
		return false
	}
	// The contents of the arrays inside records and payloads are indices
	// too (slots.go): they must exist before any field or payload names
	// the type. An enum's slots may be made on demand, when an early
	// generic instance or another payload names it first.
	for _, def := range edefs {
		def.slots = slotsPending
	}
	for i := range enums {
		ok = guard(func() { c.enumSlots(edefs[i]) }) && ok
	}
	for i := range recs {
		ok = guard(func() { c.recSlots(rdefs[i], nil) }) && ok
	}
	for i := range enums {
		ok = guard(func() {
			def := edefs[i]
			lin := def.Linear
			c.enumBody(def, enames[i])
			if def.Linear != lin {
				// The analysis of step 3 missed a linear payload: types
				// built from the shell disagree with the definition.
				errf(def.Decl.Pos, "internal error: the linearity of '%s' changed while its payloads were elaborated", def.Name)
			}
		}) && ok
	}
	for i := range recs {
		ok = guard(func() { c.recBody(rdefs[i], rlooks[i]) }) && ok
	}
	if ok {
		for _, def := range rdefs {
			c.recInvLater(def)
		}
	}
	return ok
}

// linearity decides which enums of the group are linear, and rejects
// records that contain themselves (records are stored inline, so only a
// linear enum, which is a pointer, can close a cycle).
func (c *checker) linearity(enums []*syntax.EnumDecl, recs []*syntax.TypeDecl) {
	isEnum := map[string]*syntax.EnumDecl{}
	isRec := map[string]*syntax.TypeDecl{}
	for _, ed := range enums {
		isEnum[ed.Name] = ed
	}
	for _, td := range recs {
		isRec[td.Name] = td
	}
	fieldsOf := func(name string) []syntax.FieldDecl {
		if ed := isEnum[name]; ed != nil {
			var out []syntax.FieldDecl
			for _, v := range ed.Variants {
				out = append(out, v.Fields...)
			}
			return out
		}
		return isRec[name].Fields
	}
	var nodes []string
	for _, ed := range enums {
		nodes = append(nodes, ed.Name)
	}
	for _, td := range recs {
		nodes = append(nodes, td.Name)
	}
	// Every type of the group that a field mentions, at any depth (in
	// type arguments and array elements too).
	edges := map[string][]string{}
	for _, n := range nodes {
		seen := map[string]bool{}
		for _, f := range fieldsOf(n) {
			// A function value holds nothing: the types its parameters
			// mention are not part of it.
			syntax.MapTypes(c.heldTypes(syntax.StripFns(f.Ty)), func(x syntax.TypeExpr) syntax.TypeExpr {
				if t, ok := x.(*syntax.TNamed); ok && (isEnum[t.Name] != nil || isRec[t.Name] != nil) && !seen[t.Name] {
					seen[t.Name] = true
					edges[n] = append(edges[n], t.Name)
				}
				return x
			})
		}
	}
	lin := map[string]bool{}
	for _, comp := range sccs(nodes, edges) {
		cyclic := len(comp) > 1
		for _, x := range edges[comp[0]] {
			cyclic = cyclic || x == comp[0]
		}
		if !cyclic {
			continue
		}
		for _, n := range comp {
			if isEnum[n] != nil {
				lin[n] = true
			}
		}
	}
	// Records that hold records directly must not form a cycle. An array
	// of records (or a generic record over one) counts: C defines the
	// element's struct before the array's.
	direct := map[string][]string{}
	var rnames []string
	inline := map[string]bool{} // "a/b": a holds b inline, not only in arrays
	var refs func(from string, t syntax.TypeExpr, inArr bool)
	refs = func(from string, t syntax.TypeExpr, inArr bool) {
		switch t := t.(type) {
		case *syntax.TArr:
			refs(from, t.Elem, true)
		case *syntax.TTuple: // a tuple holds its parts inline
			for _, e := range t.Elems {
				refs(from, e, inArr)
			}
		case *syntax.TNamed:
			if isRec[t.Name] != nil {
				direct[from] = append(direct[from], t.Name)
				if !inArr {
					inline[from+"/"+t.Name] = true
				}
			}
			if c.genRecs[t.Name] != nil {
				for _, a := range t.TypeArgs {
					refs(from, a, inArr)
				}
			}
		}
	}
	for _, td := range recs {
		rnames = append(rnames, td.Name)
		for _, f := range td.Fields {
			refs(td.Name, c.heldTypes(f.Ty), false)
		}
	}
	for _, comp := range sccs(rnames, direct) {
		self := false
		for _, x := range direct[comp[0]] {
			self = self || x == comp[0]
		}
		if len(comp) > 1 || self {
			td := isRec[comp[0]]
			msg := "record '" + td.Name + "' contains itself, so its values would be infinite"
			if len(comp) > 1 {
				msg = "records '" + strings.Join(comp, "', '") + "' contain each other, so their values would be infinite"
			} else if !inline[td.Name+"/"+td.Name] {
				msg = "record '" + td.Name + "' contains itself through an array, which is not supported (an array of records stores their layout)"
			}
			throw(diag.Errorf(td.Pos, "%s", msg).
				Note("a record holds its fields inline (and an array of records its elements' layout); put the recursive part in an enum, e.g. 'enum more { End, Next(r: %s) }', whose values are heap nodes", td.Name))
		}
	}
	genMemo := map[string]int{} // 0 unknown, 1 visiting, 2 no, 3 yes
	var linTE func(t syntax.TypeExpr, tparams map[string]bool) bool
	var genLinear func(ed *syntax.EnumDecl) bool
	linTE = func(t syntax.TypeExpr, tparams map[string]bool) bool {
		switch t := t.(type) {
		case *syntax.TArr:
			return true
		case *syntax.TTuple: // linear if a part is
			for _, e := range t.Elems {
				if linTE(e, tparams) {
					return true
				}
			}
		case *syntax.TFn:
			return t.Kind != "" // own fn / once fn own a heap environment
		case *syntax.TNamed:
			switch {
			case tparams[t.Name] && len(t.TypeArgs) == 0:
				return false
			case t.Name == "sender" || t.Name == "receiver" || t.Name == "task" || t.Name == "text" || isHandleName(t.Name) || syntax.IsDyn(t.Name):
				return true
			case isRec[t.Name] != nil:
				return !isRec[t.Name].CStruct // an extern struct is a copyable C value
			case c.genRecs[t.Name] != nil && c.genRecs[t.Name].CStruct:
				return false // and so is an instance of a generic one
			case c.genRecs[t.Name] != nil || c.externs[t.Name] != nil:
				return true
			case isEnum[t.Name] != nil:
				return lin[t.Name]
			case c.genEnums[t.Name] != nil:
				if genLinear(c.genEnums[t.Name]) {
					return true
				}
				for _, a := range t.TypeArgs {
					if linTE(a, tparams) {
						return true
					}
				}
			default:
				if def, ok := c.recs.get(t.Name); ok && def != nil {
					return !def.Decl.CStruct
				}
				if def, ok := c.enums.get(t.Name); ok && def != nil && isEnum[t.Name] == nil {
					return def.Linear // an instance made already
				}
			}
		}
		return false
	}
	// genLinear: is every instance of a generic enum linear, whatever its
	// type arguments are (a payload holds itself, an array, ...)?
	genLinear = func(ed *syntax.EnumDecl) bool {
		switch genMemo[ed.Name] {
		case 1, 2:
			return false
		case 3:
			return true
		}
		genMemo[ed.Name] = 1
		tps := map[string]bool{}
		for _, tp := range ed.TypeParams {
			tps[tp.Name] = true
		}
		res := false
		for _, v := range ed.Variants {
			for _, f := range v.Fields {
				if n, ok := f.Ty.(*syntax.TNamed); ok && n.Name == ed.Name {
					res = true
				} else if linTE(f.Ty, tps) {
					res = true
				}
			}
		}
		genMemo[ed.Name] = 2
		if res {
			genMemo[ed.Name] = 3
		}
		return res
	}
	for changed := true; changed; {
		changed = false
		for _, ed := range enums {
			if lin[ed.Name] {
				continue
			}
			for _, f := range fieldsOf(ed.Name) {
				if linTE(f.Ty, nil) {
					lin[ed.Name], changed = true, true
					break
				}
			}
		}
	}
	for _, ed := range enums {
		c.enums.at(ed.Name).Linear = lin[ed.Name]
		ed.Linear = lin[ed.Name]
	}
}

// sccs returns the strongly connected components of a graph (Tarjan),
// each in the order of nodes.
func sccs(nodes []string, edges map[string][]string) [][]string {
	index := map[string]int{}
	low := map[string]int{}
	on := map[string]bool{}
	var stack []string
	var out [][]string
	next := 0
	var visit func(n string)
	visit = func(n string) {
		index[n], low[n] = next, next
		next++
		stack = append(stack, n)
		on[n] = true
		for _, m := range edges[n] {
			if _, seen := index[m]; !seen {
				visit(m)
				low[n] = min(low[n], low[m])
			} else if on[m] {
				low[n] = min(low[n], index[m])
			}
		}
		if low[n] == index[n] {
			var comp []string
			for {
				m := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				on[m] = false
				comp = append(comp, m)
				if m == n {
					break
				}
			}
			pos := map[string]int{}
			for i, x := range nodes {
				pos[x] = i
			}
			for i := 1; i < len(comp); i++ { // insertion sort by declaration order
				for j := i; j > 0 && pos[comp[j]] < pos[comp[j-1]]; j-- {
					comp[j], comp[j-1] = comp[j-1], comp[j]
				}
			}
			out = append(out, comp)
		}
	}
	for _, n := range nodes {
		if _, seen := index[n]; !seen {
			visit(n)
		}
	}
	return out
}
