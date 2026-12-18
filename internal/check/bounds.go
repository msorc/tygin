package check

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Bounds on type parameters ('fn max[T: Ord](a: T, b: T) -> T').
//
// A call checks that each type argument satisfies its parameter's
// bounds (checkBounds), so a wrong type is reported where it is passed.
// A generic function with at least one bound is also checked once on
// its own, against its bounds: it is instantiated with an *archetype*
// for each type parameter, a placeholder enum named 'T@f' (shown as
// 'T') that has no variants and no indices, is linear unless the bounds
// allow copying, and supports '==', '<' and 'print' only as far as the
// bounds say (the hooks call needCap). That instance is never compiled;
// its errors point into the declaration itself. Real instances are
// still checked per type as before, so a proof the archetype cannot
// state is still verified for every concrete type.
//
// A generic whose type parameters all say 'type' has no archetype
// instance: it keeps the per-instance checking (backwards compatible).

// caps is what a type parameter's bounds allow; traits are the
// user-defined bounds (traits.go).
type caps struct {
	eq, ord, copy, show bool
	traits              []string
}

// capsOf normalizes a list of bounds: Ord implies Eq. Only Copy makes
// the archetype copyable: linear types have Eq, Ord and Show too (texts,
// records whose fields have them) and records implement traits, so a
// 'T: Ord' value is used exactly once in the declaration's own check
// ('==', '<' and print borrow). A body meant for linear types takes
// '&T' (copied when T is copyable), moves each owned value once and
// drops one with free(x); one meant for scalars says 'T: Ord + Copy'.
func capsOf(bounds []string) caps {
	var k caps
	for _, b := range bounds {
		switch b {
		case "Eq":
			k.eq = true
		case "Ord":
			k.eq, k.ord = true, true
		case "Show":
			k.show = true
		case "Copy":
			k.copy = true
		default:
			k.traits = append(k.traits, b)
		}
	}
	return k
}

func (k caps) has(bound string) bool {
	switch bound {
	case "Eq":
		return k.eq
	case "Ord":
		return k.ord
	case "Copy":
		return k.copy
	case "Show":
		return k.show
	}
	for _, t := range k.traits {
		if t == bound {
			return true
		}
	}
	return false
}

// archInfo marks the EnumDef of an archetype.
type archInfo struct {
	param  string   // T
	fn     string   // the generic function declaring it
	bounds []string // as written
	caps   caps
	pos    diag.Pos // of the type parameter
	// proj are the function's bounds on the parameter's associated
	// types ('[I: Iter, I.Item: Copy]'), by "Trait.Name" (assoc.go).
	proj map[string]syntax.StaticParam
	// eqs fix associated types ('I: Iter[Item = int]'); their types are
	// read with sub, the declaration's type parameters as archetypes.
	eqs []syntax.AssocEq
	sub map[string]syntax.TypeExpr
}

// bounded tells whether some type parameter of d has a bound.
func bounded(d *syntax.FnDecl) bool {
	for _, tp := range d.TypeParams {
		if len(tp.Bounds) > 0 {
			return true
		}
	}
	return false
}

// isArch tells whether a type name is, or is built from, an archetype.
func isArch(name string) bool { return strings.Contains(name, "@") }

// archDisplay removes the '@f' parts of archetype names: 'option[T@f]'
// shows as 'option[T]'.
func archDisplay(s string) string {
	if !strings.Contains(s, "@") {
		return s
	}
	var b strings.Builder
	for i := 0; i < len(s); i++ {
		if s[i] != '@' {
			b.WriteByte(s[i])
			continue
		}
		for i+1 < len(s) && isNameByte(s[i+1]) {
			i++
		}
	}
	return b.String()
}

func isNameByte(c byte) bool {
	return c == '_' || c == '.' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9'
}

// archClean shows archetypes by their parameter names in an error.
func archClean(e *diag.Error) {
	e.Msg = archDisplay(e.Msg)
	for i, n := range e.Notes {
		e.Notes[i] = archDisplay(n)
	}
	e.Goal = archDisplay(e.Goal)
	for i, v := range e.Counterexample {
		e.Counterexample[i] = diag.Value{Name: archDisplay(v.Name), Value: archDisplay(v.Value)}
	}
}

// boundsText writes a type parameter's bounds as in a declaration.
func boundsText(param string, bounds []string) string {
	if len(bounds) == 0 {
		return param + ": type"
	}
	return param + ": " + strings.Join(bounds, " + ")
}

// archetypes creates (once) the archetype of each type parameter of g
// and returns them as type arguments.
func (c *checker) archetypes(g *generic) []syntax.TypeExpr {
	d := g.decl
	out := make([]syntax.TypeExpr, len(d.TypeParams))
	sub := map[string]syntax.TypeExpr{}
	for i, tp := range d.TypeParams {
		out[i] = c.newArch(tp, d.Name, d.Name, d.AssocBounds...)
		sub[tp.Name] = out[i]
	}
	for i, tp := range d.TypeParams {
		if def, ok := c.enums.get(out[i].(*syntax.TNamed).Name); ok && def.Arch != nil {
			def.Arch.eqs, def.Arch.sub = tp.Eqs, sub // assoc.go
		}
	}
	return out
}

// newArch registers the archetype 'T@label' of type parameter tp,
// declared by fn (as messages name it).
// assoc are the declaration's bounds on associated types; those of tp's
// go with its archetype.
func (c *checker) newArch(tp syntax.StaticParam, label, fn string, assoc ...syntax.StaticParam) syntax.TypeExpr {
	name := tp.Name + "@" + label
	k := capsOf(c.boundClosure(tp.Bounds)) // supertraits too (traits.go)
	def := &EnumDef{
		Decl:   &syntax.EnumDecl{Pos: tp.Pos, Name: name},
		Name:   name,
		Linear: !k.copy,
		Arch:   &archInfo{param: tp.Name, fn: fn, bounds: tp.Bounds, caps: k, pos: tp.Pos},
	}
	for _, sp := range assoc {
		if b, ok := sp.Proj.Base.(*syntax.TNamed); ok && b.Name == tp.Name {
			if def.Arch.proj == nil {
				def.Arch.proj = map[string]syntax.StaticParam{}
			}
			def.Arch.proj[sp.Proj.Trait+"."+sp.Proj.Name] = sp
		}
	}
	c.enums.putNew(name, def)
	return &syntax.TNamed{Pos: tp.Pos, Name: name}
}

// archOf returns the archetype info of t, if t is a type parameter's
// archetype.
func (c *checker) archOf(t Ty) *archInfo {
	if et, ok := t.(TyEnum); ok && isArch(et.Name) {
		if def, ok := c.enums.get(et.Name); ok && def.Arch != nil {
			return def.Arch
		}
	}
	return nil
}

// needCap reports an operation on a value of a type parameter that its
// bounds do not allow.
func (fs *fstate) needCap(a *archInfo, bound string, pos diag.Pos, what string) {
	if a.caps.has(bound) {
		return
	}
	throw(diag.Errorf(pos, "%s needs the bound '%s' on type parameter '%s'", what, bound, a.param).
		Note("'%s' declares [%s] at %s; add it: [%s]", a.fn, boundsText(a.param, a.bounds), lineRef(pos, a.pos),
			boundsText(a.param, append(append([]string(nil), a.bounds...), bound))))
}

// ArchCopyNote starts the note that linearity errors on a value of a
// type parameter without Copy carry; the LSP offers its quick fix (add
// '+ Copy' to the bound) for diagnostics with this note.
const ArchCopyNote = "add '+ Copy' to the bound"

// archLinear adds to err, when t is a linear type parameter's archetype,
// the note saying why its values are used exactly once and the two
// fixes: Copy (scalars only) or borrowing. Earlier notes about the
// value's kind are replaced.
func (c *checker) archLinear(err *diag.Error, t Ty) *diag.Error {
	if n := c.archNote(t); n != "" {
		err.Notes = []string{n}
	}
	return err
}

// archElem is archLinear for an array of t values: the note comes
// first, the notes err has (how to use an element in place) stay.
func (c *checker) archElem(err *diag.Error, t Ty) *diag.Error {
	if n := c.archNote(t); n != "" {
		err.Notes = append([]string{n}, err.Notes...)
	}
	return err
}

// archNote is the note of archLinear, or "" when t is not the archetype
// of a type parameter without Copy.
func (c *checker) archNote(t Ty) string {
	et, ok := t.(TyEnum)
	if !ok || !isArch(et.Name) {
		return ""
	}
	def, ok := c.enums.get(et.Name)
	if !ok || def.Arch == nil || def.Arch.caps.copy {
		return ""
	}
	a := def.Arch
	only := strings.Join(a.bounds, " + ")
	if only == "" { // an associated type without bounds (assoc.go)
		only = "type"
	}
	return fmt.Sprintf("'%s' is only '%s' here, so its values must be used exactly once; %s (%s) if this works only for copyable types, or take '&%s' (and free the values it drops) so it works for texts and records too",
		a.param, only, ArchCopyNote, boundsText(a.param, append(append([]string(nil), a.bounds...), "Copy")), a.param)
}

// satisfies tells whether the type argument t has bound b, and if not,
// why.
func (c *checker) satisfies(t syntax.TypeExpr, b string) (bool, string) {
	if c.isTrait(b) {
		return c.satisfiesTrait(t, b) // traits.go
	}
	switch t := t.(type) {
	case *syntax.TInt, *syntax.TNat, *syntax.TFloat, *syntax.TU64, *syntax.TI128:
		return true, ""
	case *syntax.TBool:
		if b == "Ord" {
			return false, "bools have '==' but no order ('<')"
		}
		return true, ""
	case *syntax.TStr:
		if b == "Eq" || b == "Ord" {
			return false, "str values cannot be compared; texts can, with text_eq and text_cmp"
		}
		return true, ""
	case *syntax.TUnit:
		if b == "Copy" {
			return true, ""
		}
		return false, "unit has no '==', '<' or print"
	case *syntax.TTuple: // a tuple has a bound if every part has it
		if b == "Eq" || b == "Ord" || b == "Show" {
			return c.fieldSat(t, b, map[string]bool{}) // structural.go
		}
		for i, e := range t.Elems {
			if ok, why := c.satisfies(e, b); !ok {
				if why == "" {
					why = fmt.Sprintf("%s does not have it", syntax.TypeString(e))
				}
				return false, fmt.Sprintf("part %d of %s: %s", i, syntax.TypeString(t), why)
			}
		}
		return true, ""
	case *syntax.TFn:
		if b != "Copy" {
			return false, "function values have no '==', '<' or print"
		}
		if t.Kind != "" {
			return false, "an '" + t.Kind + " fn' value is linear (it owns what its closure captured), so it is not Copy; take it by '&' or use a generic without the bound"
		}
		return true, ""
	case *syntax.TNamed:
		if def, ok := c.enums.get(t.Name); ok {
			switch {
			case def.Arch != nil:
				if def.Arch.caps.has(b) {
					return true, ""
				}
				return false, "'" + def.Arch.fn + "' declares [" + boundsText(def.Arch.param, def.Arch.bounds) + "]; add '" + b + "' there"
			case def.Dyn != "":
				return false, dynWhy(def) // dyn.go
			case def.Simple:
				return true, ""
			case b == "Eq" || b == "Show":
				return c.structural(t, b, map[string]bool{}) // structural.go
			case def.Linear:
				return false, "'" + archDisplay(t.Name) + "' is linear (each value is used exactly once), so it is not Copy and has no order; take it by '&' to use it with Eq or Show"
			case b == "Copy":
				return true, ""
			}
			return false, "'" + archDisplay(t.Name) + "' has payloads or indices; only enums like 'enum Color { Red, Green }' have '<'"
		}
		if _, ok := c.recs.get(t.Name); ok {
			if b == "Eq" || b == "Show" || b == "Ord" {
				return c.structural(t, b, map[string]bool{})
			}
			if c.isCStruct(t.Name) {
				return true, "" // an extern struct owns nothing (cstruct.go)
			}
			return false, "records are linear (each value is used exactly once), so they are not Copy; take them by '&' to use them with Eq, Ord or Show"
		}
		if t.Name == "sender" || t.Name == "receiver" || t.Name == "task" {
			return false, "channel endpoints and task handles are linear, so they have none of Copy, Eq, Ord and Show"
		}
		if isTextType(t) {
			if b == "Copy" {
				return false, "texts are linear (each value is used exactly once), so they are not Copy; take them by '&' to use them with Eq, Ord or Show"
			}
			return true, "" // '==' and '<' compare bytes, print shows them
		}
	}
	return false, ""
}

// checkBounds checks the type arguments of a call to the generic d.
func (c *checker) checkBounds(d *syntax.FnDecl, targs []syntax.TypeExpr, pos diag.Pos) {
	for i, tp := range d.TypeParams {
		for _, b := range tp.Bounds {
			ok, why := c.satisfies(targs[i], b)
			if ok {
				continue
			}
			name := archDisplay(syntax.TypeString(targs[i]))
			err := diag.Errorf(pos, "type '%s' does not satisfy '%s' required by '%s'", name, b, d.Name).
				Note("'%s' declares [%s] at %s", d.Name, boundsText(tp.Name, tp.Bounds), lineRef(pos, tp.Pos))
			if d.Trait != "" { // a trait's method (traits.go)
				err = diag.Errorf(pos, "type '%s' does not implement trait '%s', so '%s' cannot be called on it", name, b, d.Name).
					Note("'%s' is a method of trait '%s' (%s)", d.Name, b, lineRef(pos, tp.Pos))
			}
			if why != "" {
				err = err.Note("%s", why)
			}
			throw(err)
		}
	}
	c.checkEqs(d, targs, pos)         // assoc.go
	c.checkAssocBounds(d, targs, pos) // assoc.go
}

// noBoundName rejects a user type named like a built-in bound: '[s: Ord]'
// would read as a bounded type parameter.
func noBoundName(name string, pos diag.Pos) {
	if name == "Self" {
		errf(pos, "'Self' names the implementing type inside traits and impls; pick another name")
	}
	if syntax.BoundNames[name] {
		errf(pos, "'%s' is the name of a built-in bound (Eq, Ord, Copy, Show); pick another name", name)
	}
}

// enumOrder checks '<', '<=', '>' or '>=' on enum values: a simple enum
// is ordered by declaration (its tags), an archetype needs 'Ord'.
func (fs *fstate) enumOrder(e *syntax.BinE, a TyEnum, rt Ty) Ty {
	if hasErr(rt) {
		return TyBool{fs.fresh("", static.SBool)}
	}
	b, ok := rt.(TyEnum)
	if !ok || b.Name != a.Name {
		errf(e.R.Info().Pos, "cannot compare %s with %s", shape(a), shape(rt))
	}
	if arch := fs.c.archOf(a); arch != nil {
		fs.needCap(arch, "Ord", e.Pos, "'"+e.Op+"'")
		return TyBool{fs.fresh("("+srcText(e)+")", static.SBool)}
	}
	if !fs.c.enums.at(a.Name).Simple {
		errf(e.Pos, "'%s' orders only enums without payloads or indices (by declaration order); use 'match' to look inside a %s", e.Op, archDisplay(a.Name))
	}
	return TyBool{static.Bin(e.Op, a.Idx[0], b.Idx[0])}
}
