package check

import (
	"sort"
	"strings"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/syntax"
)

// Method-call syntax: x.f(a, b) is the call f(x, a, b).
//
// The parser makes every x.f(args) a CallE with Field (the FieldE x.f)
// and Method (the name f, renamed like a function name by qualified
// imports). Before anything walks bodies (the prelude, '?', the call
// graph, write sets), desugarMethods decides by syntax alone which
// calls are method calls: x.f(args) calls through a field when some
// record of the program declares a field f of function type, and is a
// method call otherwise. A method call becomes the plain call
// f(x, args) (Field nil, Name f, Method still set): x is passed exactly
// as f's first parameter says (moved, borrowed or copied), and f
// resolves like any call's name (a local function value, a function, a
// generic, a trait method, a built-in or a variant).
//
// The rule is syntactic so that every pass sees the same call. When f
// is both such a field and a function, x.f(args) is ambiguous: the
// checker reports it at the call (methodAmbiguous), never picks one.

// fieldNames returns the names of the record fields (only those whose
// declared type is a function type, when fnOnly), with the record that
// declares each.
func fieldNames(prog *syntax.Program, fnOnly bool) map[string]string {
	m := map[string]string{}
	for _, td := range prog.Types {
		for _, f := range td.Fields {
			if _, ok := f.Ty.(*syntax.TFn); ok || !fnOnly {
				if _, dup := m[f.Name]; !dup {
					m[f.Name] = td.Name
				}
			}
		}
	}
	return m
}

// desugarMethods rewrites the method calls of every function, clause
// and invariant of prog (see above).
func desugarMethods(prog *syntax.Program) map[string]string {
	fields := fieldNames(prog, true)
	var rewrite func(x syntax.Expr)
	rewrite = func(x syntax.Expr) {
		if cl, ok := x.(*syntax.ClosureE); ok { // walkExpr skips its clauses
			for _, c := range append(append([]syntax.Expr(nil), cl.Requires...), cl.Ensures...) {
				walkExpr(c, rewrite)
			}
		}
		e, ok := x.(*syntax.CallE)
		if !ok || e.Field == nil || e.Method == "" {
			return
		}
		if _, field := fields[e.Field.Field]; field {
			return
		}
		e.Name = e.Method
		e.Args = append([]syntax.Expr{e.Field.X}, e.Args...)
		e.Field = nil
	}
	all := func(es []syntax.Expr) {
		for _, e := range es {
			walkExpr(e, rewrite)
		}
	}
	for _, d := range withTraitMethods(prog) {
		walkExpr(d.Body, rewrite)
		all(d.Requires)
		all(d.Ensures)
		all(d.Decreases)
	}
	for _, td := range prog.Types {
		all(td.Requires)
	}
	for _, ed := range prog.Enums {
		for _, v := range ed.Variants {
			walkExpr(v.Where, rewrite)
		}
	}
	return fields
}

// isFunctionName tells whether a call named name may reach a function:
// a declared or generic function, a trait method or a built-in.
func (c *checker) isFunctionName(name string) bool {
	if _, ok := c.sig(name); ok {
		return true
	}
	return c.generics[name] != nil || c.methodOf[name] != "" || builtins[name]
}

// methodCheck runs before x.f(args) is checked as a call through the
// field f: it rejects the call when f is also a function.
func (fs *fstate) methodCheck(e *syntax.CallE) {
	if e.Method == "" || !fs.c.isFunctionName(e.Method) {
		return
	}
	what := describe(e.Field)
	x := describe(e.Field.X)
	owner := fs.c.fnFields[e.Field.Field]
	err := diag.Errorf(e.Pos, "'%s(...)' is ambiguous: '%s' is a function, and a field of '%s' that holds a function value", what, e.Field.Field, owner).
		Note("x.f(args) calls the field when some record declares a field 'f' of function type, else the function f(x, args); here both exist")
	if fs.c.linearFnField(owner, e.Field.Field) {
		// A linear field cannot be copied into a local.
		err.Note("call the function as %s(%s, ...), or rename one of them (the field holds a linear function value, which cannot be copied into a local)", e.Method, x)
	} else {
		err.Note("call the function as %s(%s, ...), or call the field through a local: let g = %s; g(...); or rename one of them", e.Method, x, what)
	}
	throw(err)
}

// linearFnField tells whether the field of record owner is declared
// with a linear function type ('own fn' or 'once fn').
func (c *checker) linearFnField(owner, field string) bool {
	rd, ok := c.recs.get(owner)
	if !ok || rd.Decl == nil {
		return false
	}
	for _, f := range rd.Decl.Fields {
		if t, ok := f.Ty.(*syntax.TFn); ok && f.Name == field {
			return t.Kind != ""
		}
	}
	return false
}

// argCount reports a call with the wrong number of arguments.
func argCount(e *syntax.CallE, n int) {
	err := diag.Errorf(e.Pos, "'%s' takes %d argument(s), got %d", e.Name, n, len(e.Args))
	if e.Method != "" && e.Field == nil {
		err.Note("'x.%s(...)' is the call %s(x, ...): the value before the '.' is its first argument", e.Method, e.Method)
	}
	throw(err)
}

// unknownMethodCall reports, once per name, a method call of a function
// that does not exist.
func (fs *fstate) unknownMethodCall(e *syntax.CallE) Ty {
	fs.taint++
	if fs.unknown == nil {
		fs.unknown = map[string]bool{}
	}
	if key := "function " + e.Name; !fs.unknown[key] {
		fs.unknown[key] = true
		fs.report(fs.c.unknownMethod(e))
	}
	return TyErr{}
}

// unknownMethod explains an unknown function named in a method call.
func (c *checker) unknownMethod(e *syntax.CallE) *diag.Error {
	err := diag.Errorf(e.Pos, "unknown function '%s' in the method call '.%s(...)'", e.Method, e.Method).
		Note("x.%s(args) is the call %s(x, args), and no function, field of function type or local function value is named '%s'", e.Method, e.Method, e.Method)
	if owner := c.fields[e.Method]; owner != "" {
		err.Note("'%s' is a field of '%s', but not of function type: read it as %s, without '(...)'", e.Method, owner, describe(e.Args[0])+"."+e.Method)
	}
	var qual []string
	for _, n := range c.sigNames() {
		if _, rest, ok := strings.Cut(n, "."); ok && rest == e.Method {
			qual = append(qual, n)
		}
	}
	if len(qual) > 0 {
		sort.Strings(qual)
		err.Note("a function of a file imported with 'as' cannot be called as a method: write %s(x, ...)", qual[0])
	}
	return err
}

// sigNames lists the names of the elaborated functions.
func (c *checker) sigNames() []string {
	c.mu.RLock()
	defer c.mu.RUnlock()
	out := make([]string, 0, len(c.sigs))
	for n := range c.sigs {
		out = append(out, n)
	}
	return out
}
