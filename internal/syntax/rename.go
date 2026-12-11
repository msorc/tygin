package syntax

import "github.com/misha/tygin/internal/diag"

// Rename rewrites, in place, every top-level name that prog declares or
// refers to: functions, lemmas, spec fns, records, enums and variants,
// in declarations, types, calls, constructors, patterns and index
// sorts. f gets each name with the position where it appears and
// returns its new spelling. Local names (parameters, lets, match
// bindings, type parameters...) shadow top-level ones and are not
// passed to f; neither are field names nor built-in type names.
//
// The loader uses it to qualify the declarations of a file imported
// with 'import "path" as alias'.
//
// method, when not nil, renames the name f of each x.f(args)
// (CallE.Method): it may be a method call f(x, args) or a call through
// a field, which the checker decides, so it gets its own function (one
// that reports nothing).
func Rename(prog *Program, f func(name string, pos diag.Pos) string, method func(name string) string) {
	r := &renamer{f: f, method: method}
	for _, ed := range prog.Enums {
		r.locals, r.tparams = staticNames(ed.Params), staticNames(ed.TypeParams)
		ed.Name = f(ed.Name, ed.Pos)
		r.bounds(ed.TypeParams)
		r.statics(ed.Params)
		for i := range ed.Variants {
			v := &ed.Variants[i]
			v.Name = f(v.Name, v.Pos)
			for j := range v.Fields {
				v.Fields[j].Ty = r.ty(v.Fields[j].Ty)
			}
			r.expr(v.Where)
		}
	}
	for _, td := range prog.Types {
		r.locals, r.tparams = staticNames(td.Params), staticNames(td.TypeParams)
		td.Name = f(td.Name, td.Pos)
		r.bounds(td.TypeParams)
		r.statics(td.Params)
		r.exprs(td.Requires)
		for i := range td.Fields {
			td.Fields[i].Ty = r.ty(td.Fields[i].Ty)
		}
	}
	for _, xd := range prog.Externs {
		xd.Name = f(xd.Name, xd.Pos)
	}
	for _, td := range prog.Traits {
		td.Name = f(td.Name, td.Pos)
		for i, sup := range td.Supers {
			if !BoundNames[sup] {
				td.Supers[i] = f(sup, td.Pos)
			}
		}
		for _, d := range td.Methods {
			d.Trait = td.Name
			r.decl(d)
		}
	}
	for _, d := range prog.Decls {
		r.decl(d)
	}
	for _, it := range prog.Items {
		if ib := it.Impl; ib != nil {
			if ib.Type != "" {
				ib.Type = f(ib.Type, ib.Pos)
			}
			if ib.Trait != "" {
				ib.Trait = f(ib.Trait, ib.Pos)
				r.locals, r.tparams = map[string]bool{}, staticNames(ib.TypeParams)
				r.bounds(ib.TypeParams)
				ib.For = r.ty(ib.For)
			}
		}
	}
}

// VisitTypes calls visit on every type written in d (its signature
// and its body: annotations, closures, type arguments), outer types
// before the types inside them.
func VisitTypes(d *FnDecl, visit func(TypeExpr)) {
	same := func(n string, _ diag.Pos) string { return n }
	r := &renamer{f: same, method: func(n string) string { return n }, visit: visit}
	name, trait, owner := d.Name, d.Trait, d.Owner
	r.decl(d)
	d.Name, d.Trait, d.Owner = name, trait, owner
}

// decl renames inside a function declaration. A method of 'impl Tr for
// T' keeps its name: it is matched with the trait's method by name.
func (r *renamer) decl(d *FnDecl) {
	r.locals, r.tparams = declLocals(d), staticNames(d.TypeParams, d.ImplParams)
	r.bounds(d.ImplParams)
	if d.For == nil {
		d.Name = r.f(d.Name, d.Pos)
	} else {
		d.Trait = r.f(d.Trait, d.Pos)
		d.For = r.ty(d.For)
	}
	if d.Owner != "" {
		d.Owner = r.f(d.Owner, d.Pos)
	}
	r.bounds(d.TypeParams)
	r.statics(d.StaticParams)
	for i := range d.Params {
		d.Params[i].Ty = r.ty(d.Params[i].Ty)
	}
	if d.Ret != nil {
		for i := range d.Ret.Tys {
			d.Ret.Tys[i] = r.ty(d.Ret.Tys[i])
		}
	}
	r.exprs(d.Requires)
	r.exprs(d.Ensures)
	r.exprs(d.Decreases)
	r.expr(d.Body)
}

// bounds renames the traits among type parameters' bounds.
func (r *renamer) bounds(sps []StaticParam) {
	for i := range sps {
		for j, b := range sps[i].Bounds {
			if !BoundNames[b] {
				sps[i].Bounds[j] = r.f(b, sps[i].Pos)
			}
		}
	}
}

type renamer struct {
	f       func(string, diag.Pos) string
	method  func(string) string
	visit   func(TypeExpr)  // set by VisitTypes: called on every type
	locals  map[string]bool // values: parameters, lets, bindings, indices
	tparams map[string]bool // type parameters
}

func staticNames(lists ...[]StaticParam) map[string]bool {
	m := map[string]bool{}
	for _, l := range lists {
		for _, sp := range l {
			m[sp.Name] = true
		}
	}
	return m
}

// declLocals collects every value name a declaration binds anywhere
// inside it. A name bound somewhere in a body is treated as local everywhere
// in that body: top-level names are rarely reused for locals, and when
// they are, leaving them alone is the safe choice.
func declLocals(d *FnDecl) map[string]bool {
	m := staticNames(d.TypeParams, d.StaticParams)
	for _, p := range d.Params {
		m[p.Name] = true
	}
	if d.Ret != nil {
		for _, n := range d.Ret.Names {
			if n != "" {
				m[n] = true
			}
		}
	}
	var stmts func(e Expr)
	stmts = func(e Expr) {
		walk(e, func(x Expr) {
			switch x := x.(type) {
			case *BlockE:
				for _, s := range x.Stmts {
					switch s := s.(type) {
					case *LetS:
						m[s.Name] = true
					case *VarS:
						m[s.Name] = true
					case *ForS:
						m[s.Var] = true
						if s.Elem != "" {
							m[s.Elem] = true
						}
					case *LetTupS:
						for _, n := range s.AllNames() {
							m[n] = true
						}
					case *LetRecS:
						for _, fp := range s.Fields {
							m[fp.Name] = true
						}
					}
				}
			case *MatchE:
				for _, a := range x.Arms {
					for _, b := range a.Binds {
						m[b] = true
					}
				}
			case *QuantE:
				for _, v := range x.Vars {
					m[v] = true
				}
			case *ClosureE:
				for _, p := range x.Params {
					m[p.Name] = true
				}
				if x.Ret != nil {
					for _, n := range x.Ret.Names {
						if n != "" {
							m[n] = true
						}
					}
				}
			case *SelectE:
				for _, a := range x.Arms {
					if a.Bind != "" {
						m[a.Bind] = true
					}
				}
			}
		})
	}
	for _, e := range d.Requires {
		stmts(e)
	}
	for _, e := range d.Ensures {
		stmts(e)
	}
	stmts(d.Body)
	return m
}

// walk calls f on e and every expression inside it, statements included.
func walk(e Expr, f func(Expr)) {
	if e == nil {
		return
	}
	f(e)
	switch e := e.(type) {
	case *BinE:
		walk(e.L, f)
		walk(e.R, f)
	case *UnE:
		walk(e.X, f)
	case *CallE:
		for _, a := range e.StaticArgs {
			walk(a.Val, f)
		}
		for _, a := range e.Args {
			walk(a, f)
		}
		if e.Field != nil {
			walk(e.Field, f)
		}
	case *ClosureE:
		for _, x := range e.Requires {
			walk(x, f)
		}
		for _, x := range e.Ensures {
			walk(x, f)
		}
		walk(e.Body, f)
	case *IndexE:
		walk(e.Arr, f)
		walk(e.Idx, f)
	case *UpdE:
		walk(e.Arr, f)
		walk(e.Idx, f)
		walk(e.Val, f)
	case *SliceE:
		walk(e.Arr, f)
		walk(e.Lo, f)
		walk(e.Hi, f)
	case *FieldE:
		walk(e.X, f)
	case *TryE:
		walk(e.X, f)
	case *TupleE:
		for _, x := range e.Elems {
			walk(x, f)
		}
	case *RecE:
		for _, a := range e.StaticArgs {
			walk(a.Val, f)
		}
		for _, fi := range e.Fields {
			walk(fi.Val, f)
		}
	case *QuantE:
		for _, g := range e.Triggers {
			for _, x := range g {
				walk(x, f)
			}
		}
		walk(e.Body, f)
	case *MatchE:
		walk(e.Scrut, f)
		for _, a := range e.Arms {
			walk(a.Body, f)
		}
	case *SelectE:
		for _, a := range e.Arms {
			for _, x := range a.Op.Args {
				walk(x, f)
			}
			walk(a.Body, f)
		}
	case *IfE:
		walk(e.Cond, f)
		walk(e.Then, f)
		walk(e.Else, f)
	case *BlockE:
		for _, s := range e.Stmts {
			switch s := s.(type) {
			case *LetS:
				walk(s.Val, f)
			case *AssertS:
				walk(s.Cond, f)
				if s.By != nil {
					walk(s.By, f)
				}
			case *RevealS:
				walk(s.Fn, f)
			case *AssignIdxS:
				walk(s.Arr, f)
				walk(s.Idx, f)
				walk(s.Val, f)
			case *AssignFieldS:
				walk(s.Place, f)
				walk(s.Val, f)
			case *ExprS:
				walk(s.X, f)
			case *LetTupS:
				walk(s.Val, f)
			case *LetRecS:
				walk(s.Val, f)
			case *VarS:
				walk(s.Val, f)
			case *AssignS:
				walk(s.Val, f)
			case *SpawnS:
				walk(s.Call, f)
			case *ReturnS:
				walk(s.Val, f)
			case *WhileS:
				walk(s.Cond, f)
				for _, inv := range s.Invs {
					walk(inv, f)
				}
				for _, m := range s.Decreases {
					walk(m, f)
				}
				walk(s.Body, f)
			case *ForS:
				walk(s.Iter, f)
				walk(s.Lo, f)
				walk(s.Hi, f)
				walk(s.Step, f)
				for _, inv := range s.Invs {
					walk(inv, f)
				}
				walk(s.Body, f)
			}
		}
		walk(e.Result, f)
	}
}

// value renames a name used as a value (a payload-free variant, or an
// enum named as a static argument), unless a local shadows it.
func (r *renamer) value(n string, pos diag.Pos) string {
	if tr, ok := DynTrait(n); ok { // 'dyn Shape(x)' names the trait
		return DynName(r.f(tr, pos))
	}
	if r.locals[n] {
		return n
	}
	return r.f(n, pos)
}

// typeName renames a type, unless it is a type parameter.
func (r *renamer) typeName(n string, pos diag.Pos) string {
	if tr, ok := DynTrait(n); ok { // 'dyn Shape' names the trait
		return DynName(r.f(tr, pos))
	}
	if r.tparams[n] || n == "Self" {
		return n
	}
	return r.f(n, pos)
}

// statics renames the enum sorts of index parameters.
func (r *renamer) statics(sps []StaticParam) {
	for i := range sps {
		switch sps[i].Sort {
		case "int", "bool", "type":
		default:
			sps[i].Sort = r.f(sps[i].Sort, sps[i].Pos)
		}
	}
}

func (r *renamer) exprs(es []Expr) {
	for _, e := range es {
		r.expr(e)
	}
}

func (r *renamer) sargs(sa []StaticArg) {
	for i := range sa {
		sa[i].Ty = r.ty(sa[i].Ty)
	}
}

func (r *renamer) expr(e Expr) {
	walk(e, func(x Expr) {
		switch x := x.(type) {
		case *VarE:
			x.Name = r.value(x.Name, x.Pos)
		case *CallE:
			if x.Field == nil {
				x.Name = r.value(x.Name, x.Pos) // a local function value shadows a function
			}
			if x.Method != "" && r.method != nil && !r.locals[x.Method] {
				x.Method = r.method(x.Method)
			}
			r.sargs(x.StaticArgs)
		case *ClosureE:
			for _, p := range x.Params {
				r.ty(p.Ty)
			}
			if x.Ret != nil {
				for _, t := range x.Ret.Tys {
					r.ty(t)
				}
			}
		case *RecE:
			x.Type = r.typeName(x.Type, x.Pos)
			r.sargs(x.StaticArgs)
		case *MatchE:
			for _, a := range x.Arms {
				if a.Variant != "_" {
					a.Variant = r.f(a.Variant, a.Pos)
				}
			}
		case *BlockE:
			for _, s := range x.Stmts {
				switch s := s.(type) {
				case *LetS:
					s.Ty = r.ty(s.Ty)
				case *VarS:
					s.Ty = r.ty(s.Ty)
				case *LetRecS:
					s.Type = r.typeName(s.Type, s.Pos)
				}
			}
		}
	})
}

// ty renames the named types in t, in place, and returns it.
func (r *renamer) ty(t TypeExpr) TypeExpr {
	if r.visit != nil && t != nil {
		r.visit(t)
	}
	switch t := t.(type) {
	case *TInt:
		r.expr(t.Idx)
	case *TBool:
		r.expr(t.Idx)
	case *TU64:
		r.expr(t.Idx)
	case *TArr:
		r.ty(t.Elem)
		r.expr(t.Len)
	case *TRef:
		r.ty(t.Inner)
	case *TTuple:
		for _, e := range t.Elems {
			r.ty(e)
		}
	case *TNamed:
		t.Name = r.typeName(t.Name, t.Pos)
		for _, a := range t.TypeArgs {
			r.ty(a)
		}
		r.exprs(t.Args)
	case *TFn:
		for _, p := range t.Params {
			r.ty(p.Ty)
		}
		if t.Ret != nil {
			for _, rt := range t.Ret.Tys {
				r.ty(rt)
			}
		}
		// The type's own parameter and result names shadow top-level ones
		// in its contract.
		saved := r.locals
		r.locals = map[string]bool{}
		for n := range saved {
			r.locals[n] = true
		}
		for _, p := range t.Params {
			if p.Name != "" {
				r.locals[p.Name] = true
			}
		}
		if t.Ret != nil {
			for _, n := range t.Ret.Names {
				if n != "" {
					r.locals[n] = true
				}
			}
		}
		r.locals["result"] = true
		r.exprs(t.Requires)
		r.exprs(t.Ensures)
		r.locals = saved
	}
	return t
}

// DeclLocals is every value name d binds anywhere inside it (parameters,
// lets, vars, match and select bindings, ...).
func DeclLocals(d *FnDecl) map[string]bool { return declLocals(d) }
