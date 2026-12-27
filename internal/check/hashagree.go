package check

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
)

// The Hash/Eq agreement.
//
// The hash map (std/hashmap.tgn) finds a key by probing from the slot
// of its hash, so it needs keys that are equal (==) to hash alike. A
// trait's contract cannot say that (it speaks of ints and bools, never
// of two Self values), so it is a rule on every impl of the standard
// library's Hash trait (the trait 'Hash' declared in std/hash.tgn):
//
//  1. hash is deterministic: its body, and every function it may call
//     (user functions, generics, other trait impls), calls only
//     built-ins whose result depends on their arguments alone (no
//     input, clocks, random numbers, files, sockets or channels), no
//     extern fn and no function value, and has no 'select'. Tygin has
//     no global state, so such a function gives equal results for
//     equal arguments. (hash_seed() is one value until the program ends,
//     as arg(i) is, so two calls of hash cannot see different ones.)
//  2. the key type holds no float: for every other type Eq accepts,
//     == is equality of the values themselves (ints, bools, simple
//     enums by tag, texts by bytes, records and enums field by field),
//     so equal keys are the same value and (1) gives the same hash. A
//     float breaks it: 0.0 == -0.0, yet float_to_text tells them apart.

// hashTrait is the file that declares the Hash trait the rule is for.
const hashTraitFile = "std/hash.tgn"

// pureBuiltins are the built-ins whose result depends only on their
// arguments (printing is allowed: it does not change the result).
var pureBuiltins = map[string]bool{
	"len": true, "arr_new": true, "replace": true, "free": true, "print": true, "println": true,
	"arr_empty": true, "arr_push": true, "arr_pop": true,
	"try_get": true, "try_set": true, "try_div": true,
	"text_of": true, "concat": true, "append_text": true, "append_byte": true, "slice": true,
	"text_to_bytes": true, "bytes_to_text": true, "bytes_to_ints": true, "ints_to_bytes": true,
	"byte_at": true, "text_eq": true, "text_cmp": true, "int_to_text": true, "parse_int": true, "parse_u64": true, "u64_to_text": true,
	"arg_count": true, "arg": true, "get_env": true, "process_id": true, syntax.FmtName: true,
	"hash_seed": true, // one value until the program ends
}

func init() {
	for n := range floatBuiltins {
		pureBuiltins[n] = true
	}
	for n := range fixedBuiltins {
		pureBuiltins[n] = true
	}
	pureBuiltins["to_i128"] = true
	for n := range u64Builtins {
		pureBuiltins[n] = true
	}
}

// hashAgreement checks rules 1 and 2 for every impl of the standard
// Hash trait.
func (c *checker) hashAgreement(prog *syntax.Program, decls []*syntax.FnDecl, guard func(func())) {
	trait := ""
	for _, t := range prog.Traits {
		if t.Pos.File == hashTraitFile && (t.Name == "Hash" || strings.HasSuffix(t.Name, ".Hash")) {
			trait = t.Name
		}
	}
	if trait == "" {
		return
	}
	for _, d := range decls {
		if d.Trait != trait || d.For == nil || d.Body == nil {
			continue
		}
		guard(func() { c.hashImpl(d, decls) })
	}
}

func (c *checker) hashImpl(d *syntax.FnDecl, decls []*syntax.FnDecl) {
	if sig := c.sigs[d.Name]; sig != nil {
		for _, p := range sig.Params {
			if c.holdsFloat(p.Ty, map[string]bool{}) {
				throw(diag.Errorf(d.For.TPos(), "a type that holds a float cannot implement Hash: equal keys must hash alike, and 0.0 == -0.0 although the two differ").
					Note("use a key type without floats: ints, bools, simple enums, texts, or records and enums made of them"))
			}
		}
	}
	ops := map[*syntax.FnDecl][]opCall{}
	for _, oc := range c.opCalls {
		ops[decls[oc.from]] = append(ops[decls[oc.from]], oc)
	}
	seen := map[*syntax.FnDecl]bool{}
	var visit func(f *syntax.FnDecl, via []string)
	visit = func(f *syntax.FnDecl, via []string) {
		if f == nil || seen[f] || f.Body == nil {
			return
		}
		seen[f] = true
		bad := func(pos diag.Pos, what string) {
			err := diag.Errorf(pos, "this Hash impl may not be deterministic: %s", what).
				Note("the hash map needs equal keys to hash alike, so 'hash' may compute only from its argument (no input, clocks, random numbers, files, sockets, channels, extern fns or function values)")
			if len(via) > 0 {
				err.Note("reached from the impl at %s through %s", lineRef(pos, d.Pos), strings.Join(via, " -> "))
			}
			throw(err)
		}
		for _, oc := range ops[f] {
			to := decls[oc.to]
			if to.Extern {
				bad(oc.pos, fmt.Sprintf("this '%s' calls the extern fn '%s' (C code may read anything)", oc.op, to.Name))
			}
			visit(to, append(via, to.Name))
		}
		walkExpr(f.Body, func(e syntax.Expr) {
			switch e := e.(type) {
			case *syntax.SelectE:
				bad(e.Pos, "'select' receives from channels")
			case *syntax.CallE:
				if e.Field != nil {
					bad(e.Pos, fmt.Sprintf("it calls the function value '%s'", describe(e.Field)))
				}
				name := e.Name
				switch {
				case name == "old" || c.specs[name] != nil:
					// erased
				case builtins[name]:
					if !pureBuiltins[name] {
						bad(e.Pos, fmt.Sprintf("it calls '%s', whose result does not depend on its arguments alone", name))
					}
				case c.variants[name] != nil || c.genVariants[name] != nil:
					// a constructor
				case c.methodOf[name] != "":
					for _, t := range c.callTargets(name) {
						if s := c.sigs[t]; s != nil {
							visit(s.Decl, append(via, t))
						}
					}
				case c.sigs[name] != nil:
					s := c.sigs[name]
					if s.Decl.Extern {
						bad(e.Pos, fmt.Sprintf("it calls the extern fn '%s' (C code may read anything)", name))
					}
					visit(s.Decl, append(via, name))
				case c.generics[name] != nil:
					visit(c.generics[name].decl, append(via, name))
				default:
					bad(e.Pos, fmt.Sprintf("it calls '%s', a function value", name))
				}
			}
		})
	}
	visit(d, nil)
}

// hashOperators checks the Hash impls again once bodies are checked: the
// functions that declared operators call are known only then
// (operators.go). An error found before is not reported twice.
func (c *checker) hashOperators(prog *syntax.Program, decls []*syntax.FnDecl, guard func(func())) {
	if len(c.opCalls) > 0 {
		c.hashAgreement(prog, decls, guard)
	}
}

// holdsFloat tells whether values of t contain a float.
func (c *checker) holdsFloat(t Ty, seen map[string]bool) bool {
	switch t := t.(type) {
	case TyFloat:
		return true
	case TyArr:
		return t.Elem.Kind == syntax.RFloat || t.Elem.Kind == syntax.RF32
	case TyRec:
		if seen[t.Name] {
			return false
		}
		seen[t.Name] = true
		for _, f := range c.recs.at(t.Name).Fields {
			if c.holdsFloat(f.Ty, seen) {
				return true
			}
		}
	case TyEnum:
		if seen[t.Name] {
			return false
		}
		seen[t.Name] = true
		def, ok := c.enums.get(t.Name)
		if !ok {
			return false
		}
		for _, v := range def.Variants {
			for _, f := range v.Fields {
				if c.holdsFloat(f.Ty, seen) {
					return true
				}
			}
		}
	}
	return false
}
