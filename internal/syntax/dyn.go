package syntax

import "strings"

// Trait objects ('dyn Shape'). The type is a TNamed whose Name is "dyn "
// plus the trait's name, and packing a value is a CallE with that Name
// and one argument: 'dyn Shape(r)'. The space keeps both apart from
// every user name, and every pass that handles named types and calls
// (clone, fmt, the walkers) handles them unchanged; rename.go renames
// the trait part.

const dynPrefix = "dyn "

// DynName is the type name of the trait objects of trait.
func DynName(trait string) string { return dynPrefix + trait }

// DynTrait returns the trait of a trait object's type name. The
// checker names a trait object that fixes associated types with them,
// 'dyn Iter[Item = int]' (check/dyn.go); its trait is 'Iter'.
func DynTrait(name string) (string, bool) {
	tr, ok := strings.CutPrefix(name, dynPrefix)
	if i := strings.IndexByte(tr, '['); ok && i >= 0 {
		tr = tr[:i]
	}
	return tr, ok
}

// DynKey returns what follows 'dyn ' in a trait object's type name:
// the trait and the associated types it fixes ('Iter[Item = int]'), so
// that DynName(DynKey(n)) == n.
func DynKey(name string) (string, bool) {
	return strings.CutPrefix(name, dynPrefix)
}

// IsDyn tells whether name is a trait object's type name.
func IsDyn(name string) bool { return strings.HasPrefix(name, dynPrefix) }

// DynMethod is one entry of a trait object's method table (after the
// drop function): the C types of the method's parameters after the
// 'Self' one, of its result, and whether it takes Self by value (the
// call uses the object up).
type DynMethod struct {
	Name    string
	Params  []*RType
	Ret     *RType
	Consume bool
}

// DynPack is set by the checker on the CallE of 'dyn Tr(x)': the
// trait, the packed value's type (Key spells it, Value is its runtime
// type) and, per method of the table, the C name of the impl's function
// and the method's shape.
type DynPack struct {
	Trait   string
	Key     string
	Value   *RType
	Fns     []string
	Methods []DynMethod
}

// DynCall is set by the checker on a call of a trait method whose Self
// is a trait object: the call goes through entry Slot (1-based: 0 is the
// drop function) of the object's table, the object is the first
// argument.
type DynCall struct {
	Slot   int
	Method DynMethod
}
