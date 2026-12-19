package check

import (
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// The hash as a static function.
//
// Every impl of the standard Hash trait is deterministic (hashagree.go),
// so for a key type whose values are static terms (int and its ranges,
// bool, simple enums by tag: there == is equality of the terms) the
// hash is a function of the term. It is the uninterpreted function
// 'hash[Self = T]' (one per type T): each runtime call of the impl
// assumes 'result == hash[Self = T](x)' (hashFact), and specifications
// may write hash[Self = T](x) (hashSpec). The hash map's invariant
// (std/hashmap.tgn) states its probe sequences with it. Nothing else is
// known about the function, so no proof depends on what an impl
// computes, only on its computing the same for equal keys.

// stdHashMethod is the (possibly qualified) name of the method 'hash'
// of the standard library's Hash trait, or "" if the program has none.
func (c *checker) stdHashMethod() string {
	for name, t := range c.traits {
		if t.decl.Pos.File != hashTraitFile || (name != "Hash" && !strings.HasSuffix(name, ".Hash")) {
			continue
		}
		for m := range t.methods {
			if m == "hash" || strings.HasSuffix(m, ".hash") {
				return m
			}
		}
	}
	return ""
}

// isHashSpec tells whether a call of name is the standard hash, which
// erased code reads as the static function.
func (c *checker) isHashSpec(name string) bool {
	return name != "" && name == c.hashName
}

// hashUF is the static hash of a value of the type with impl key key
// and sort s.
func hashUF(key string, s static.Sort, arg static.Term) static.Term {
	return &static.UF{Name: "tg_hash@" + key, Display: "hash[Self = " + key + "]",
		ArgSorts: []static.Sort{s}, Ret: static.SInt, Args: []static.Term{arg}}
}

// hashKey is the impl key and term sort of a key type whose values are
// static terms, or ok false.
func (c *checker) hashKey(t syntax.TypeExpr) (key string, s static.Sort, ok bool) {
	switch t := t.(type) {
	case *syntax.TInt, *syntax.TNat:
		return "int", static.SInt, true
	case *syntax.TBool:
		return "bool", static.SBool, true
	case *syntax.TU64:
		return "u64", static.SInt, true
	case *syntax.TI128:
		return "i128", static.SInt, true
	case *syntax.TNamed:
		if len(t.Args) > 0 || len(t.TypeArgs) > 0 {
			return "", 0, false
		}
		if def, found := c.enums.get(t.Name); found && def != nil && def.Simple && def.Tagged && def.Arch == nil {
			return t.Name, static.SInt, true
		}
	}
	return "", 0, false
}

// hashSpec converts hash[Self = T](x) in a static expression.
func (c *checker) hashSpec(e *syntax.CallE, look lookupFn, implicit implicitFn) static.Term {
	if len(e.Args) != 1 || len(e.StaticArgs) != 1 || e.StaticArgs[0].Name != selfParam {
		throw(diag.Errorf(e.Pos, "in a static expression, '%s' is the hash at one key type: write %s[Self = T](x)", e.Name, e.Name).
			Note("for example 'hash[Self = int](k)'; T is int, bool or a simple enum (with an impl of Hash)"))
	}
	arg := conv(e.Args[0], look, implicit) // an untracked key fails here (opaque)
	t := c.resolveType(c.explicitTypeArg(e.StaticArgs[0]))
	if n, ok := t.(*syntax.TNamed); ok && isArch(n.Name) {
		throwIf(true, diag.Errorf(e.Pos, "the hash of a value of a type parameter has no static meaning"))
	}
	key, s, ok := c.hashKey(t)
	if !ok {
		throw(diag.Errorf(e.Pos, "hash[Self = %s] has no static meaning: only the hash of an int, a bool or a simple enum is a function the solver knows of", syntax.TypeString(t)).
			Note("the hash of other key types is still computed at run time"))
	}
	c.needImpls(func() {
		if c.impls[c.hashTrait][key] == nil {
			errf(e.Pos, "'%s' has no impl of Hash", key)
		}
	})
	wantSort(e.Args[0], arg, s)
	return hashUF(key, s, arg)
}

// hashFact is what a runtime call of a Hash impl tells: its result is
// the static hash of its argument.
func (fs *fstate) hashFact(callee *Sig, m map[string]static.Term, ret Ty) {
	cd := callee.Decl
	if cd.For == nil || fs.c.hashTrait == "" || cd.Trait != fs.c.hashTrait || len(callee.Params) != 1 {
		return
	}
	key, s, ok := fs.c.hashKey(cd.For)
	if !ok {
		return
	}
	r, ok := ret.(TyInt)
	if !ok || r.Idx == nil {
		return
	}
	var arg static.Term
	switch p := substTy(callee.Params[0].Ty, m).(type) {
	case TyInt:
		arg = p.Idx
	case TyU64:
		arg = p.Idx
	case TyI128:
		arg = p.Idx
	case TyBool:
		arg = p.Idx
	case TyEnum:
		if len(p.Idx) == 1 {
			arg = p.Idx[0]
		}
	}
	if arg == nil || arg.Sort() != s {
		return
	}
	fs.assume(static.Eq(r.Idx, hashUF(key, s, arg)))
}
