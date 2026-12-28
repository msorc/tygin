package cgen

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/syntax"
)

// Tail calls. A call of f that is the last thing f does must not cost a
// stack frame: programs loop that way for as long as they like. For numbers
// and pointers the C compiler makes it a jump. For a struct of more than
// 16 bytes, which is every owned array, that depends on the machine: x86-64
// passes it in the argument area, which a jump can reuse, but arm64 passes
// the address of a copy in the caller's frame, so there the frame must stay
// and the call is a real one. So a function that takes structs by value
// assigns its parameters and jumps to its start itself:
//
//	checked fn count(a: arr(int, n), i: int) -> .. { .. count(a, i - 1) }
//
// A borrowed array alone needs that only where it arrives as a struct, with
// gcc and without a tlv_f (view.go): there the jump is for gcc only. With
// clang its two words are in registers, the C compiler makes the loop, and
// a binary search took a quarter more cycles with our jump than with its.
//
// Not if the call lends another record than the one f was lent: that may be
// a variable of the frame that the jump gives up. Arrays may differ, as
// their elements are never in a frame.

// againLabel is the label before the body of a function that jumps.
const againLabel = "tl_again"

// setTails finds the calls of d to compile as jumps. It must follow the
// header of d, when only the parameters are in scope.
func (g *gen) setTails(d *syntax.FnDecl) {
	g.tails, g.params, g.jumped, g.gccJump = nil, nil, false, false
	if g.debug || d.Extern || d.Body == nil {
		return // with -g, backtraces show calls as written
	}
	structs, lent := false, false
	for _, p := range d.Params {
		if rt := g.surfRT(p.Ty); g.viewRT(p.Ty) != nil {
			lent = lent || g.byStruct(rt)
		} else {
			structs = structs || g.byStruct(rt)
		}
	}
	if !structs {
		if !lent || g.viewBoth(d) {
			return
		}
		g.gccJump = true
	}
	g.tails = map[*syntax.CallE]bool{}
	g.addTails(d, d.Body)
	g.params = make([]string, len(d.Params))
	e := g.env
	for i := len(d.Params) - 1; i >= 0; i-- {
		g.params[i], e = e.c, e.up
	}
}

// byStruct reports whether a parameter of type rt is a C struct that may
// not fit in two registers. (A text and a trait object have two words.)
func (g *gen) byStruct(rt *syntax.RType) bool {
	switch rt.Kind {
	case syntax.RArr:
		return rt.Elem.Kind != syntax.RByte
	case syntax.RRec, syntax.RTup:
		return !rt.Ref
	case syntax.REnum:
		return !g.boxed[rt.Name]
	case syntax.RFn:
		return true
	}
	return false
}

// addTails adds the calls of d whose value is the value of e, untouched.
func (g *gen) addTails(d *syntax.FnDecl, e syntax.Expr) {
	if e == nil || e.Info().AsText || e.Info().FnConv != "" || e.Info().RTFit != "" {
		return // converted or tested after the call
	}
	switch e := e.(type) {
	case *syntax.BlockE:
		if e.Result != nil {
			g.addTails(d, e.Result)
		}
	case *syntax.IfE:
		g.addTails(d, e.Then)
		if e.Else != nil {
			g.addTails(d, e.Else)
		}
	case *syntax.MatchE:
		for i, a := range e.Arms {
			if e.Try == nil || !e.Try.Early || i == 0 {
				g.addTails(d, a.Body)
			}
		}
	case *syntax.CallE:
		if _, temps := g.temps(e); g.selfCall(d, e) && !e.RTConv && temps == nil { // temporaries go after the call
			g.tails[e] = true
		}
	}
}

// again is the label of a function that jumps, to follow its head.
func (g *gen) again() string {
	switch {
	case !g.jumped:
		return ""
	case g.gccJump:
		return "\n#ifndef __clang__\n" + againLabel + ":\n#endif"
	}
	return "\n" + againLabel + ":"
}

// jump is the C for the tail call e with the arguments args: new values
// for the parameters, all computed before the first is assigned, and a
// jump; call is the C for e as a call. It is "" if e must stay a call.
func (g *gen) jump(e *syntax.CallE, args []string, call string) string {
	if !g.tails[e] || len(args) != len(g.params) {
		return ""
	}
	var vals, sets strings.Builder
	for i, p := range g.fn.Params {
		rt, v := g.surfRT(p.Ty), g.params[i]
		if g.isVar(e.Args[i], v) {
			continue // keeps its value
		}
		if rt.Ref {
			return ""
		}
		g.counter++
		fmt.Fprintf(&vals, "%s j_%d = %s; ", g.ctype(rt), g.counter, args[i])
		fmt.Fprintf(&sets, "%s = j_%d; ", v, g.counter)
	}
	g.jumped = true
	// The block has the type of the call; its value is never reached.
	g.counter++
	c := fmt.Sprintf("({ %s%sgoto %s; %s j_%d; j_%d; })", vals.String(), sets.String(), againLabel, g.retType(g.fn), g.counter, g.counter)
	if g.gccJump {
		return "\n#ifdef __clang__\n" + call + "\n#else\n" + c + "\n#endif\n"
	}
	return c
}

// isVar reports whether e is the variable v (its C name) as it is now, and
// not its value before a later argument changed it (order.go).
func (g *gen) isVar(e syntax.Expr, v string) bool {
	x, ok := e.(*syntax.VarE)
	if !ok || x.Ctor != nil || x.Fn != "" || x.LenOf != "" || x.AsText || x.FnConv != "" || x.RTFit != "" {
		return false
	}
	_, bound := g.bound[e]
	return !bound && g.lookup(x.Name) == v
}
