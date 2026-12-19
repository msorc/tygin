package check

import (
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
)

// Error conversion for '?'.
//
// 'convert fn f(e: E1) -> E2 = ...' declares the conversion that a '?'
// applies when its operand's error type is E1 and the function returns
// errors of type E2: the desugared Err arm 'Err(error?)' becomes
// 'Err(f(error?))' (convertErr, called by tryCheck once the operand's
// type is known). A conversion is an ordinary function, checked and
// callable as one; it takes one error by value, without 'requires' (so
// every error converts), and there is at most one per pair of types,
// so which function '?' calls is never a choice. Types are compared as
// written (syntax.TypeString), like tryCheck compares error types.
//
// The call graph has an edge from every function with a '?' on a
// result to every conversion (scc.go), so termination stays sound even
// though the call appears only while the body is checked.

// convertKey is the key of the conversion from errors of type from to to.
func convertKey(from, to string) string { return from + " -> " + to }

// registerConverts checks the 'convert fn' declarations and fills c.converts.
func (c *checker) registerConverts(prog *syntax.Program) []*diag.Error {
	c.converts = map[string]*syntax.FnDecl{}
	var errs []*diag.Error
	for _, d := range prog.Decls {
		if !d.Convert {
			continue
		}
		bad := func(format string, args ...any) {
			errs = append(errs, diag.Errorf(d.Pos, "'convert fn "+d.Name+"' "+format, args...).
				Note("a conversion takes one error by value and returns the other: convert fn %s(e: E1) -> E2 = ...", d.Name))
		}
		switch {
		case d.Trait != "" || d.Checked || d.Trusted:
			bad("cannot be a trait method, 'checked' or 'trusted'")
			continue
		case len(d.TypeParams) > 0 || len(d.StaticParams) > 0:
			bad("cannot be generic or take static parameters")
			continue
		case len(d.Params) != 1:
			bad("takes %d parameters, but a conversion takes exactly one (the error)", len(d.Params))
			continue
		case d.Ret == nil || len(d.Ret.Tys) != 1:
			bad("must return one error value")
			continue
		case len(d.Requires) > 0:
			errs = append(errs, diag.Errorf(d.Requires[0].Info().Pos, "'convert fn %s' cannot have 'requires': '?' converts every error of its type", d.Name).
				Note("state facts about the result with 'ensures' instead"))
			continue
		}
		from, to := d.Params[0].Ty, d.Ret.Tys[0]
		if !indexFree(from) {
			errs = append(errs, diag.Errorf(d.Params[0].Pos, "the parameter of 'convert fn %s' must be an error type written without indices, by value, found %s", d.Name, syntax.TypeString(from)).
				Note("'?' converts any error of the type: write e: %s", plainName(from)))
			continue
		}
		if !indexFree(to) {
			errs = append(errs, diag.Errorf(to.TPos(), "the result of 'convert fn %s' must be an error type written without indices, found %s", d.Name, syntax.TypeString(to)).
				Note("write the type as in result[T, E]: -> %s", plainName(to)))
			continue
		}
		fs, ts := syntax.TypeString(from), syntax.TypeString(to)
		if fs == ts {
			bad("converts %s to itself: '?' needs no conversion there", fs)
			continue
		}
		key := convertKey(fs, ts)
		if prev := c.converts[key]; prev != nil {
			errs = append(errs, diag.Errorf(d.Pos, "a second conversion from %s to %s: '%s' is one already (%s)", fs, ts, prev.Name, lineRef(d.Pos, prev.Pos)).
				Note("'?' must know which one to call: keep one 'convert fn' per pair of error types"))
			continue
		}
		c.converts[key] = d
	}
	return errs
}

// indexFree tells whether t is a type written without indices or a
// borrow, as error types are in result[T, E].
func indexFree(t syntax.TypeExpr) bool {
	switch t := t.(type) {
	case *syntax.TNamed:
		return len(t.Args) == 0
	case *syntax.TInt:
		return t.Idx == nil
	case *syntax.TBool:
		return t.Idx == nil
	case *syntax.TNat, *syntax.TStr, *syntax.TFloat, *syntax.TUnit, *syntax.TU64, *syntax.TI128:
		return true
	}
	return false
}

// plainName is t without indices or a borrow, for notes.
func plainName(t syntax.TypeExpr) string {
	switch t := t.(type) {
	case *syntax.TRef:
		return plainName(t.Inner)
	case *syntax.TNamed:
		return syntax.TypeString(&syntax.TNamed{Name: t.Name, TypeArgs: t.TypeArgs})
	case *syntax.TInt:
		return "int"
	case *syntax.TBool:
		return "bool"
	}
	return syntax.TypeString(t)
}

// convertNames lists the conversions' names in a fixed order.
func (c *checker) convertNames() []string {
	var out []string
	for _, d := range c.converts {
		out = append(out, d.Name)
	}
	sort.Strings(out)
	return out
}

// convertErr makes the Err arm of the '?' match e return
// Err(conv(error?)), for the conversion from have to need. It returns
// false when there is no such conversion.
func (fs *fstate) convertErr(e *syntax.MatchE, have, need string) bool {
	d := fs.c.converts[convertKey(have, need)]
	if d == nil {
		return false
	}
	for _, a := range e.Arms {
		if a.Variant != "Err" {
			continue
		}
		// Err(error?), after the deferred code of the exit if there is
		// any, returned at once or the value of the arm (desugarer.wrap).
		body := a.Body
		if b, ok := body.(*syntax.BlockE); ok {
			body = b.Result
			if n := len(b.Stmts); n > 0 && body == nil {
				if r, ok := b.Stmts[n-1].(*syntax.ReturnS); ok {
					body = r.Val
				}
			}
		}
		call, ok := body.(*syntax.CallE)
		if !ok || call.Name != "Err" || len(call.Args) != 1 {
			return false
		}
		if v, ok := call.Args[0].(*syntax.VarE); ok && v.Name == "error?" {
			call.Args[0] = &syntax.CallE{Node: syntax.Node{Pos: v.Pos}, Name: d.Name, Args: []syntax.Expr{v}}
		}
		return true
	}
	return false
}

// ident turns a type's spelling into a part of a function name.
func ident(t string) string {
	var b []byte
	for i := 0; i < len(t); i++ {
		ch := t[i]
		switch {
		case ch >= 'a' && ch <= 'z', ch >= 'A' && ch <= 'Z', ch >= '0' && ch <= '9', ch == '_':
			b = append(b, ch)
		case len(b) > 0 && b[len(b)-1] != '_':
			b = append(b, '_')
		}
	}
	return strings.TrimRight(string(b), "_")
}
