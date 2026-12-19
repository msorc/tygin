package check

import (
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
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

// T.m(args), where T is a bare name that is Self (in a trait or an
// impl of one) or a type parameter of the enclosing declaration (its
// own, or its generic impl's), is the call m[Self = T](args) of the
// trait method m: how a generic calls a static method ('T.zero()').
// That too is decided by syntax: no local may be named like a type
// parameter of its function, so 'T.m()' never means a method call on a
// value named T; and m must be a trait method.

// typeParamNames are the names that stand for types in d: its type
// parameters (a bare trait bound 'T: Hash' still parses as an index
// sort, so traits tells those apart), its generic impl's, and Self in a
// trait method or an impl of a trait.
func typeParamNames(d *syntax.FnDecl, traits map[string]bool) map[string]diag.Pos {
	out := map[string]diag.Pos{}
	for _, sp := range d.TypeParams {
		out[sp.Name] = sp.Pos
	}
	for _, sps := range [][]syntax.StaticParam{d.StaticParams, d.ImplParams} {
		for _, sp := range sps {
			if sp.Sort == "type" || traits[sp.Sort] {
				out[sp.Name] = sp.Pos
			}
		}
	}
	if d.Trait != "" {
		out[selfParam] = d.Pos
	}
	return out
}

// byBound picks, for a call of a method several traits share whose
// first argument is a parameter of a bounded type parameter T, the
// method of T's bound: every instance then calls that one, as the check
// at the archetype did, even at a type that implements several of them.
func byBound(e *syntax.CallE, paramTP map[string]string, bounds map[string][]string) {
	if len(e.Overloads) == 0 || e.Field != nil || len(e.Args) == 0 {
		return
	}
	v, ok := e.Args[0].(*syntax.VarE)
	if !ok || paramTP[v.Name] == "" {
		return
	}
	var fits []string
	for _, n := range e.Overloads {
		for _, b := range bounds[paramTP[v.Name]] {
			if n == b+"."+bareMethod(n) {
				fits = append(fits, n)
			}
		}
	}
	if len(fits) == 1 {
		e.Name, e.Overloads = fits[0], nil
	}
}

// typeParamBounds lists the trait bounds of d's type parameters (Self:
// the trait of a trait method or of an impl's).
func typeParamBounds(d *syntax.FnDecl, traits map[string]bool) map[string][]string {
	out := map[string][]string{}
	for _, sps := range [][]syntax.StaticParam{d.TypeParams, d.StaticParams, d.ImplParams} {
		for _, sp := range sps {
			if traits[sp.Sort] {
				out[sp.Name] = append(out[sp.Name], sp.Sort)
			}
			out[sp.Name] = append(out[sp.Name], sp.Bounds...)
		}
	}
	if d.Trait != "" {
		out[selfParam] = append(out[selfParam], d.Trait)
	}
	return out
}

// desugarMethods rewrites the method calls of every function, clause
// and invariant of prog (see above). It returns the record fields of
// function type and the errors of the static-method sugar.
func desugarMethods(prog *syntax.Program) (map[string]string, []*diag.Error) {
	fields := fieldNames(prog, true)
	traits := map[string]bool{}
	methods := map[string]bool{}
	for _, td := range prog.Traits {
		traits[td.Name] = true
		for _, m := range td.Methods {
			methods[m.Name] = true
		}
	}
	var errs []*diag.Error
	var tps map[string]diag.Pos    // of the declaration being rewritten
	var bounds map[string][]string // of its type parameters, for shared method names
	var paramTP map[string]string  // its parameters whose type is a type parameter
	var rewrite func(x syntax.Expr)
	rewrite = func(x syntax.Expr) {
		if cl, ok := x.(*syntax.ClosureE); ok { // walkExpr skips its clauses
			for _, c := range append(append([]syntax.Expr(nil), cl.Requires...), cl.Ensures...) {
				walkExpr(c, rewrite)
			}
		}
		e, ok := x.(*syntax.CallE)
		if !ok {
			return
		}
		defer byBound(e, paramTP, bounds)
		if e.Field == nil || e.Method == "" {
			return
		}
		if v, ok := e.Field.X.(*syntax.VarE); ok {
			if _, isTP := tps[v.Name]; isTP {
				if len(e.Overloads) > 0 {
					// A method several traits share: the one of T's bound.
					var fits []string
					for _, n := range e.Overloads {
						for _, b := range bounds[v.Name] {
							if n == b+"."+bareMethod(n) {
								fits = append(fits, n)
							}
						}
					}
					if len(fits) != 1 {
						errs = append(errs, diag.Errorf(e.Pos, "cannot tell which '%s' '%s.%s(...)' calls", e.Method, v.Name, e.Method).
							Note("'%s' is a method of several traits (%s); call it through the trait: Trait.%s[Self = %s](...)", e.Method, overloadOwners(e.Overloads), e.Method, v.Name))
						return
					}
					e.Overloads = nil
					e.Method = fits[0]
				}
				if !methods[e.Method] {
					errs = append(errs, diag.Errorf(e.Pos, "'%s.%s(...)' calls a trait method on the type '%s', but '%s' is not a method of a trait", v.Name, e.Method, v.Name, e.Method).
						Note("'%s' is a type parameter here, so '%s.f(...)' is the static call 'f[Self = %s](...)' of a trait method 'f'", v.Name, v.Name, v.Name))
					return
				}
				e.Name = e.Method
				e.StaticArgs = append([]syntax.StaticArg{{Name: selfParam, Val: &syntax.VarE{Node: v.Node, Name: v.Name}, Pos: v.Pos}}, e.StaticArgs...)
				e.Field, e.Method = nil, ""
				return
			}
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
		tps = typeParamNames(d, traits)
		bounds = typeParamBounds(d, traits)
		paramTP = map[string]string{}
		for _, p := range d.Params {
			t := p.Ty
			if r, ok := t.(*syntax.TRef); ok {
				t = r.Inner
			}
			if n, ok := t.(*syntax.TNamed); ok && len(bounds[n.Name]) > 0 {
				paramTP[p.Name] = n.Name
			}
		}
		if len(tps) > 0 {
			syntax.Binders(d, func(name string, pos diag.Pos) {
				if at, ok := tps[name]; ok && at != pos {
					errs = append(errs, diag.Errorf(pos, "'%s' is a type parameter of '%s', so it cannot name a value here", name, bareMethod(d.Name)).
						Note("'%s.f(...)' calls the trait method f at the type %s; pick another name for the value", name, name))
				}
			})
		}
		walkExpr(d.Body, rewrite)
		all(d.Requires)
		all(d.Ensures)
		all(d.Decreases)
	}
	tps = nil
	for _, td := range prog.Types {
		all(td.Requires)
	}
	for _, ed := range prog.Enums {
		for _, v := range ed.Variants {
			walkExpr(v.Where, rewrite)
		}
	}
	return fields, errs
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
		err := fs.c.unknownMethod(e)
		err.Ask = fs.askCall(e, false)
		if m := fs.foreignModule(e); m != "" {
			moduleNote(err, m, "f")
		}
		fs.report(err)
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
