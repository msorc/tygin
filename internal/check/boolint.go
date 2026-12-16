package check

import "github.com/msorc/tygin/internal/static"

// Bools as ints in instances of generics.
//
// Library spec fns about keys are written over int contents (std/hashmap's
// hashmap_dom(keys: arr(int), n), std/map's map_in_keys), since arrays
// are indexed by ints, and a generic's clauses apply them to its
// 'arr(K)' fields and index their results with a 'K' key. At K = int or
// a simple enum the sorts agree. At K = bool the clause
// would need bool contents where int contents are expected; such a
// clause used to be dropped (opaque.go), so bool keys lost
// the key set, values and exact sizes. (Specs about values are generic
// instead: genspec.go.)
//
// Now, in an instance of a generic function or record (only there: in
// ordinary code a bool for an int stays an error), a static expression
// reads a bool where an int is expected as 0/1 and bool contents where
// int contents are expected as the contents of those ints
// (static.B2I): spec fn and lemma arguments, the index and the value of
// a[i] and a[i := v], and the sides of '==' / '!='. The reading is
// injective, so equalities and membership mean at bool exactly what
// they mean at int, and the clause is proved by the instance's body and
// assumed by its callers in the same form: it is sound for the same
// reason any instance clause is.
//
// The mode travels with the lookup function: a lookup that answers
// boolIntKey turns it on (fs.look in an instance, elabSig's names for
// an instance, recInv for an instance's invariant).

// boolIntKey is the name a lookup answers when bools may be read as
// ints. It cannot be a Tygin name.
const boolIntKey = "\x00bool-as-int"

// boolAsInt reports whether look allows reading bools as ints.
func boolAsInt(look lookupFn) bool {
	if look == nil {
		return false
	}
	_, ok := look(boolIntKey)
	return ok
}

// withBoolInt is look with bools read as ints.
func withBoolInt(look lookupFn) lookupFn {
	return func(n string) (sym, bool) {
		if n == boolIntKey {
			return sym{}, true
		}
		return look(n)
	}
}

// coerceTo reads t (a bool, or bool contents) as sort s (an int, or int
// contents) when look allows it; any other t is returned unchanged.
func coerceTo(t static.Term, s static.Sort, look lookupFn) static.Term {
	if t.Sort() == s {
		return t
	}
	if (t.Sort() == static.SBool && s == static.SInt || t.Sort() == static.SArrBool && s == static.SArrInt) && boolAsInt(look) {
		return static.B2I(t)
	}
	return t
}
