package cgen

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/syntax"
)

// Arrays passed through a recursion. A function that builds a tree in an
// arena takes the array and gives it back, with the index of what it made:
//
//	fn build(pool: arr(node, n), depth: nat) -> (at: int, q: arr(node, m))
//
// By the C calling conventions its three words go in and its four words
// come out in memory, copied at every call. Such a function f is compiled
// as tlp_f: each array comes in registers, word by word, the first number
// of the result goes back in one, and the rest of the result is written
// through pointers. f is an inline function that calls it, so callers keep
// the types of the source, and tlb_f, inlined in tlp_f, is the body.
//
// Only for functions that call themselves: a call from outside is one
// call, or inlined. Not if a recursive call is the last thing f does,
// which the C compiler makes a jump: reading back the results after it
// would cost a stack frame each.

// flat reports whether d is compiled as tlp_d.
func (g *gen) flat(d *syntax.FnDecl) bool {
	if g.debug || d.Extern || d.Body == nil || d.Ret == nil {
		return false
	}
	owned := false
	for _, p := range d.Params {
		owned = owned || g.ownedArr(p.Ty)
	}
	return owned && g.selfCalls(d, d.Body) > 0 && !g.tailCalls(d, d.Body)
}

// ownedArr reports whether a parameter of type t owns an array. (A text
// has two words, which go in registers as they are.)
func (g *gen) ownedArr(t syntax.TypeExpr) bool {
	if _, ok := t.(*syntax.TRef); ok {
		return false
	}
	rt := g.surfRT(t)
	return !rt.Ref && rt.Kind == syntax.RArr && rt.Elem.Kind != syntax.RByte
}

// tailCalls reports whether e may end in a call of d.
func (g *gen) tailCalls(d *syntax.FnDecl, e syntax.Expr) bool {
	switch e := e.(type) {
	case *syntax.BlockE:
		return e.Result != nil && g.tailCalls(d, e.Result)
	case *syntax.IfE:
		return g.tailCalls(d, e.Then) || e.Else != nil && g.tailCalls(d, e.Else)
	case *syntax.MatchE:
		for _, a := range e.Arms {
			if g.tailCalls(d, a.Body) {
				return true
			}
		}
	case *syntax.CallE:
		return g.selfCall(d, e)
	}
	return false
}

// flatC is the prototype of tlp_d with the definition of d, and the head
// of tlb_d with the definition of tlp_d, which follows that of tlb_d.
func (g *gen) flatC(d *syntax.FnDecl) (proto, def string) {
	ret := g.retType(d)
	var full, flat, in, body []string
	for i, p := range d.Params {
		ct, a := g.ptype(p.Ty), fmt.Sprintf("a%d", i)
		full = append(full, ct+" "+a)
		borrowed := g.viewRT(p.Ty)
		if borrowed == nil && !g.ownedArr(p.Ty) {
			flat, in, body = append(flat, ct+" "+a), append(in, a), append(body, a)
			continue
		}
		flat = append(flat, "int64_t "+a+"_n", "void *"+a+"_d")
		in = append(in, a+".len", a+".data")
		if borrowed != nil {
			body = append(body, fmt.Sprintf("(%s){ %s_n, %s_d }", ct, a, a))
			continue
		}
		flat, in = append(flat, "int64_t "+a+"_c"), append(in, a+".cap")
		body = append(body, fmt.Sprintf("(%s){ %s_n, %s_d, %s_c }", ct, a, a, a))
	}
	// Of a tuple, its first number comes back in a register.
	direct, elems := -1, []*syntax.RType(nil)
	if rt := g.retRT(d); rt.Kind == syntax.RTup {
		elems = rt.Elems
		for i, el := range elems {
			if scalarRT(el) {
				direct = i
				break
			}
		}
	}
	name := cname(d)
	if direct < 0 {
		proto = fmt.Sprintf("static %s tlp_%s(%s);\nstatic inline __attribute__((unused, always_inline)) %s %s(%s) { return tlp_%s(%s); }\n",
			ret, name, strings.Join(flat, ", "), ret, name, strings.Join(full, ", "), name, strings.Join(in, ", "))
		def = fmt.Sprintf("static %s tlp_%s(%s) {\n\treturn tlb_%s(%s);\n}\n", ret, name, strings.Join(flat, ", "), name, strings.Join(body, ", "))
		return proto, def
	}
	vars, stores, parts := "", "", make([]string, len(elems))
	for i, el := range elems {
		if i == direct {
			parts[i] = "r"
			continue
		}
		o := fmt.Sprintf("o%d", i)
		vars += fmt.Sprintf("%s %s; ", g.ctype(el), o)
		stores += fmt.Sprintf("\t*%s = r.f%d;\n", o, i)
		flat = append(flat, g.ctype(el)+" *"+o)
		in = append(in, "&"+o)
		parts[i] = o
	}
	rt := g.ctype(elems[direct])
	proto = fmt.Sprintf("static %s tlp_%s(%s);\nstatic inline __attribute__((unused, always_inline)) %s %s(%s) { %s%s r = tlp_%s(%s); return (%s){ %s }; }\n",
		rt, name, strings.Join(flat, ", "), ret, name, strings.Join(full, ", "), vars, rt, name, strings.Join(in, ", "), ret, strings.Join(parts, ", "))
	def = fmt.Sprintf("static %s tlp_%s(%s) {\n\t%s r = tlb_%s(%s);\n%s\treturn r.f%d;\n}\n",
		rt, name, strings.Join(flat, ", "), ret, name, strings.Join(body, ", "), stores, direct)
	return proto, def
}

// retRT is the runtime type of d's result.
func (g *gen) retRT(d *syntax.FnDecl) *syntax.RType {
	if len(d.Ret.Tys) == 1 {
		return g.surfRT(d.Ret.Tys[0])
	}
	return g.surfRT(&syntax.TTuple{Elems: d.Ret.Tys})
}

// scalarRT reports whether a value of type rt is one number.
func scalarRT(rt *syntax.RType) bool {
	switch rt.Kind {
	case syntax.RInt, syntax.RBool, syntax.RU64, syntax.RI128, syntax.RFloat, syntax.RF32:
		return !rt.Ref
	}
	return false
}
