package check

import (
	"fmt"
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
)

// Operators on extern structs: 'operator + = vec3_add' makes 'a + b' on
// two vec3s another way to write 'vec3_add(a, b)', and a function of one
// parameter gives the unary '-'. The types of the function's parameters
// say where the operator applies; nothing is converted. The checker
// types the operands once, finds the function, and then checks an
// ordinary call (fs.call), which is left on the node for the code
// generator: 'requires' is proved, 'ensures' known, as if it were
// written out.
//
// The function may be generic ('operator + = vec_add' for 'vec[T] +
// vec[T]'): the operands' types give its type arguments.
//
// An operator is declared in the file of one of its structs, once per
// operator and operand types, so what 'a + b' means does not depend on
// what a file imports.
//
// Which function an operator calls is known only when its operands have
// types, after the recursive groups were made from the syntax (scc.go).
// So the calls are recorded, and one that closes a cycle is an error
// (operatorCycles): such a call has to be written by name, where its
// 'decreases' measure is proved.

// operators holds the declared operators by operand types (opKey).
type operators struct {
	fns  map[string]*syntax.OperatorDecl
	defs map[string][]string // per operator, its operand types: "vec3 * float"
	// gens are the operators of generic functions, by operator.
	gens map[string][]genOperator
}

// genOperator is an operator whose function is generic: it applies where
// the operands' types are its parameters' for some type arguments
// (fits).
type genOperator struct {
	od      *syntax.OperatorDecl
	fn      *generic
	written string // "vec[T] * T"
}

func opKey(op string, operands []string) string { return op + " " + strings.Join(operands, " ") }

// opType names the type of an operand, "" when no operator takes it.
func (c *checker) opType(t Ty) string {
	switch t := t.(type) {
	case TyInt, TyU64, TyBool, TyI128:
		return shape(t)
	case TyFloat:
		return floatName(t.W32)
	case TyRec:
		if c.isCStruct(t.Name) {
			return t.Name
		}
	}
	return ""
}

// registerOperators checks the 'operator' lines, after signatures.
func (c *checker) registerOperators(prog *syntax.Program, guard func(func())) {
	c.ops = operators{fns: map[string]*syntax.OperatorDecl{}, defs: map[string][]string{}, gens: map[string][]genOperator{}}
	for _, od := range prog.Operators {
		guard(func() { c.registerOperator(od) })
	}
}

func (c *checker) registerOperator(od *syntax.OperatorDecl) {
	bad := func(format string, args ...any) *diag.Error {
		return diag.Errorf(od.FnPos, "operator '%s' cannot call '%s': "+format, append([]any{od.Op, od.Fn}, args...)...)
	}
	sig, g := c.sigs[od.Fn], c.generics[od.Fn]
	if g != nil && c.methodOf[od.Fn] == "" {
		c.registerGenericOperator(od, g, bad)
		return
	}
	if sig == nil {
		switch {
		case c.methodOf[od.Fn] != "":
			throw(bad("it is a method of trait '%s'", c.methodOf[od.Fn]).Note("give the operator a function for one pair of types"))
		case c.specs[od.Fn] != nil:
			throw(bad("a 'spec fn' does not run").Note("operators work in code only; contracts name the fields"))
		case builtins[od.Fn]:
			throw(bad("it is a built-in").Note("wrap it in a function"))
		}
		throw(diag.Errorf(od.FnPos, "unknown function '%s'", od.Fn).
			Note("an 'operator' line names a function of this program: 'operator %s = vec3_add'", od.Op))
	}
	checkOperatorFn(od, sig.Decl, bad)
	var operands []string
	ours, structs := false, []string{}
	for _, p := range sig.Params {
		if _, failed := p.Ty.(TyErr); failed {
			return // its type was reported
		}
		if p.Borrow {
			throw(bad("parameter '%s' is borrowed ('&')", p.Name).Note("operators take extern structs and numbers, by value"))
		}
		name := c.opType(p.Ty)
		if name == "" {
			throw(bad("parameter '%s' is %s", p.Name, aType(shape(p.Ty))).
				Note("operators take extern structs, and int, u64, float, f32 or bool beside them"))
		}
		operands = append(operands, name)
		if rec, ok := p.Ty.(TyRec); ok {
			structs = append(structs, "'"+rec.Name+"'")
			ours = ours || c.recs.at(rec.Name).Decl.Pos.File == od.Pos.File
		}
	}
	checkOperatorHome(od, structs, ours, bad)
	if _, unit := sig.RetTy.(TyUnit); unit {
		throw(bad("it returns nothing"))
	}
	if isLinear(sig.RetTy) {
		throw(bad("its result, %s, has to be freed", aType(shape(sig.RetTy))).Note("a value inside an expression has no name to free; call the function by name"))
	}
	key := opKey(od.Op, operands)
	written := opWritten(od.Op, operands)
	if prev := c.ops.fns[key]; prev != nil {
		throw(diag.Errorf(od.Pos, "'%s' is declared twice", written).
			Note("the first is '%s', at %s", prev.Fn, lineRef(od.Pos, prev.Pos)))
	}
	c.ops.fns[key] = od
	c.ops.defs[od.Op] = append(c.ops.defs[od.Op], written)
}

// checkOperatorFn checks what an operator's function must be, generic or
// not.
func checkOperatorFn(od *syntax.OperatorDecl, d *syntax.FnDecl, bad func(string, ...any) *diag.Error) {
	switch {
	case d.Kind != syntax.KFn:
		throw(bad("a lemma or axiom does not run"))
	case d.Test:
		throw(bad("it is a test"))
	case len(d.StaticParams) > 0:
		throw(bad("it has static parameters in '[..]', which an operator cannot give"))
	}
	if n := len(d.Params); n != 2 && !(n == 1 && od.Op == "-") {
		want, count := "two parameters", fmt.Sprintf("%d parameters", n)
		if n == 1 {
			count = "one parameter"
		}
		if od.Op == "-" {
			want = "two parameters ('a - b') or one ('-a')"
		}
		throw(bad("it has %s", count).Note("the function of '%s' has %s", od.Op, want))
	}
}

// checkOperatorHome checks that an operator takes an extern struct, and
// one of its own file.
func checkOperatorHome(od *syntax.OperatorDecl, structs []string, ours bool, bad func(string, ...any) *diag.Error) {
	switch {
	case len(structs) == 0:
		throw(bad("no parameter is an extern struct").Note("the operators of numbers keep their meaning"))
	case !ours:
		throw(diag.Errorf(od.Pos, "this operator must be declared in the file of %s", strings.Join(dedup(structs), " or ")).
			Note("so that 'a %s b' means the same in every file, whatever it imports; here, call '%s' by name", od.Op, od.Fn))
	}
}

// registerGenericOperator checks 'operator + = vec_add' for a generic
// vec_add. What depends on the type arguments (that the result is not
// linear) is checked where the operator is used.
func (c *checker) registerGenericOperator(od *syntax.OperatorDecl, g *generic, bad func(string, ...any) *diag.Error) {
	d := g.decl
	checkOperatorFn(od, d, bad)
	tps := map[string]bool{}
	for _, tp := range d.TypeParams {
		tps[tp.Name] = true
	}
	var operands []string
	ours, structs, mentioned := false, []string{}, map[string]bool{}
	for _, p := range d.Params {
		syntax.MapTypes(p.Ty, func(t syntax.TypeExpr) syntax.TypeExpr {
			if n, ok := t.(*syntax.TNamed); ok && tps[n.Name] {
				mentioned[n.Name] = true
			}
			return t
		})
		switch t := p.Ty.(type) {
		case *syntax.TRef:
			throw(bad("parameter '%s' is borrowed ('&')", p.Name).Note("operators take extern structs and numbers, by value"))
		case *syntax.TInt, *syntax.TNat, *syntax.TBool, *syntax.TU64, *syntax.TI128, *syntax.TFloat:
		case *syntax.TNamed:
			if tps[t.Name] {
				break
			}
			if !c.namesCStruct(t) {
				throw(bad("parameter '%s' is %s", p.Name, aType(syntax.TypeString(t))).
					Note("operators take extern structs, and int, u64, float, f32 or bool beside them"))
			}
			td := c.genRecs[t.Name]
			if td == nil {
				td = c.recs.at(t.Name).Decl
			}
			structs = append(structs, "'"+t.Name+"'")
			ours = ours || td.Pos.File == od.Pos.File
		default:
			throw(bad("parameter '%s' is %s", p.Name, aType(syntax.TypeString(t))).
				Note("operators take extern structs, and int, u64, float, f32 or bool beside them"))
		}
		operands = append(operands, syntax.TypeString(p.Ty))
	}
	checkOperatorHome(od, structs, ours, bad)
	for _, tp := range d.TypeParams {
		if !mentioned[tp.Name] {
			throw(bad("no parameter says what its type parameter '%s' is", tp.Name))
		}
	}
	if d.Ret == nil {
		throw(bad("it returns nothing"))
	}
	written := opWritten(od.Op, operands)
	c.ops.gens[od.Op] = append(c.ops.gens[od.Op], genOperator{od, g, written})
	c.ops.defs[od.Op] = append(c.ops.defs[od.Op], written)
}

// fits tells whether operands of these types (opType) can be given to
// the operator's function.
func (o genOperator) fits(c *checker, names []string) bool {
	d := o.fn.decl
	if len(d.Params) != len(names) {
		return false
	}
	bound := map[string]string{}
	for _, tp := range d.TypeParams {
		bound[tp.Name] = ""
	}
	var match func(t syntax.TypeExpr, name string) bool
	match = func(t syntax.TypeExpr, name string) bool {
		n, ok := t.(*syntax.TNamed)
		if !ok {
			return syntax.TypeString(t) == name
		}
		if prev, isTP := bound[n.Name]; isTP {
			if prev == "" {
				bound[n.Name] = name
			}
			return bound[n.Name] == name
		}
		if len(n.TypeArgs) == 0 {
			return n.Name == name
		}
		gen, args := c.typeArgsOf(name)
		if gen != n.Name || len(args) != len(n.TypeArgs) {
			return false
		}
		for i, a := range n.TypeArgs {
			if !match(a, syntax.TypeString(args[i])) {
				return false
			}
		}
		return true
	}
	// The structs first: they say what T is, and a plain number is an int
	// also where T is a u8 (its range is proved at the call).
	for i, p := range d.Params {
		if n, ok := p.Ty.(*syntax.TNamed); ok && len(n.TypeArgs) > 0 && !match(n, names[i]) {
			return false
		}
	}
	for i, p := range d.Params {
		t := p.Ty
		if n, ok := t.(*syntax.TNamed); ok && len(n.TypeArgs) > 0 {
			continue
		} else if ok && names[i] == "int" && fixedName(bound[n.Name]) {
			continue
		}
		if _, ok := t.(*syntax.TNat); ok && names[i] == "int" {
			continue
		}
		if !match(t, names[i]) {
			return false
		}
	}
	return true
}

// fixedName tells whether a type's name is nat's or a fixed width's: an
// int in a range.
func fixedName(name string) bool { return name == "nat" || syntax.IsFixed(name) }

// findOperator is the operator declared for operands of these types, nil
// when there is none. Two that fit are an error, as two declarations for
// the same types are.
func (c *checker) findOperator(op string, pos diag.Pos, names []string) *syntax.OperatorDecl {
	od := c.ops.fns[opKey(op, names)]
	for _, o := range c.ops.gens[op] {
		if !o.fits(c, names) {
			continue
		}
		if od != nil {
			throw(diag.Errorf(pos, "two operators fit '%s'", opWritten(op, names)).
				Note("'%s' at %s and '%s' at %s; call one of them by name", od.Fn, lineRef(pos, od.Pos), o.od.Fn, lineRef(pos, o.od.Pos)))
		}
		od = o.od
	}
	return od
}

// opWritten shows an operator with its operand types: 'vec3 * float'.
func opWritten(op string, operands []string) string {
	if len(operands) == 1 {
		return op + operands[0]
	}
	return operands[0] + " " + op + " " + operands[1]
}

// hasCStruct tells whether one of the operands is an extern struct, so
// that the operator is a declared one.
func (fs *fstate) hasCStruct(tys ...Ty) bool {
	for _, t := range tys {
		if rec, ok := t.(TyRec); ok && fs.c.isCStruct(rec.Name) {
			return true
		}
	}
	return false
}

// operator checks an operator with an extern struct among its operands,
// whose types are tys, as a call of the declared function. It returns
// the call (nil if an operand had an error) and its type.
func (fs *fstate) operator(op string, pos diag.Pos, operands []syntax.Expr, tys []Ty) (*syntax.CallE, Ty) {
	var names []string
	for _, t := range tys {
		if hasErr(t) {
			return nil, TyErr{}
		}
		names = append(names, fs.c.opType(t))
		if names[len(names)-1] == "" {
			names[len(names)-1] = shape(t)
		}
	}
	if fs.ghost || fs.erased > 0 {
		throw(diag.Errorf(pos, "'%s' on extern structs works in code only", opWritten(op, names)).
			Note("a proof names the fields, as in 'r.x == a.x + b.x'"))
	}
	od := fs.c.findOperator(op, pos, names)
	if od == nil {
		throw(fs.noOperator(op, pos, names))
	}
	index := -1
	if g := fs.c.generics[od.Fn]; g != nil {
		index = g.index
	} else {
		sig, _ := fs.c.sig(od.Fn)
		index = sig.Index
	}
	fs.c.recordOperator(fs.declIndex(), index, pos, op)
	call := &syntax.CallE{Node: syntax.Node{Pos: pos}, Name: od.Fn, Args: operands}
	// The call infers its arguments; they were checked already.
	defer func(call *syntax.CallE, known map[syntax.Expr]Ty) { fs.opCall, fs.known = call, known }(fs.opCall, fs.known)
	fs.opCall, fs.known = call, map[syntax.Expr]Ty{}
	for i, e := range operands {
		fs.known[e] = tys[i]
	}
	t := fs.call(call)
	if isLinear(t) { // only a generic's: the others were looked at when declared
		throw(diag.Errorf(pos, "the result of this '%s', %s, has to be freed", op, aType(shape(t))).
			Note("a value inside an expression has no name to free; call '%s' by name", od.Fn))
	}
	call.RT = rtOf(t)
	return call, t
}

// noOperator is the error for operand types without a declared operator.
func (fs *fstate) noOperator(op string, pos diag.Pos, names []string) *diag.Error {
	err := diag.Errorf(pos, "no operator '%s' is declared", opWritten(op, names))
	if !syntax.Operators[op] {
		return diag.Errorf(pos, "'%s' does not work on extern structs", op).
			Note("the operators a struct can have are + - * / %%; call a function for the rest")
	}
	var same []string
	var near [2]string                                                        // the number given, and the one an operator takes
	base := func(n string) string { n, _, _ = strings.Cut(n, "["); return n } // vec[float] and vec[T]
	for _, w := range fs.c.ops.defs[op] {
		for _, n := range names {
			if rec := strings.Split(strings.TrimPrefix(w, "-"), " "+op+" "); fs.c.isCStruct(n) && (base(rec[0]) == base(n) || base(rec[len(rec)-1]) == base(n)) {
				same = append(same, "'"+w+"'")
				break
			}
		}
		if len(names) == 2 {
			for i, n := range names {
				for _, want := range []string{"f32", "float"} {
					swapped := []string{names[0], names[1]}
					swapped[i] = want
					if (n == "int" || n == "float" || n == "f32") && w == opWritten(op, swapped) {
						near = [2]string{n, want}
					}
				}
			}
		}
	}
	switch near[1] {
	case "f32":
		err = err.Note("it takes an f32 there: write a literal like 2.0f32, or convert with to_f32(x)")
	case "float":
		err = err.Note("it takes a float there: write a literal like 2.0, or convert with to_float(x)")
	}
	if len(same) > 0 {
		return err.Note("declared: %s; nothing is converted to fit", strings.Join(same, ", "))
	}
	return err.Note("a function can be given the operator in the file that declares the struct: 'operator %s = NAME'", op)
}

// declIndex is the declaration whose body fs checks: for a closure, the
// function it is written in.
func (fs *fstate) declIndex() int {
	for fs.clo != nil {
		fs = fs.clo.outer
	}
	return fs.sig.Index
}

// opCall is an operator in the body of declaration from (Sig.Index) that
// calls declaration to.
type opCall struct {
	from, to int
	pos      diag.Pos
	op       string
}

func (c *checker) recordOperator(from, to int, pos diag.Pos, op string) {
	if from < 0 {
		return // a trait's default body: the copies that run are declarations of their impls
	}
	c.mu.Lock()
	c.opCalls = append(c.opCalls, opCall{from, to, pos, op})
	c.mu.Unlock()
}

// operatorCycles runs after bodies: it reports operators whose function
// can call the function they are written in. Their recursion was not
// seen by buildGroups, so no measure was proved for it.
func (c *checker) operatorCycles(decls []*syntax.FnDecl) []*diag.Error {
	if len(c.opCalls) == 0 {
		return nil
	}
	sort.Slice(c.opCalls, func(i, j int) bool {
		a, b := c.opCalls[i], c.opCalls[j]
		if a.from != b.from {
			return a.from < b.from
		}
		if a.pos.Line != b.pos.Line {
			return a.pos.Line < b.pos.Line
		}
		if a.pos.Col != b.pos.Col {
			return a.pos.Col < b.pos.Col
		}
		return a.to < b.to
	})
	edges := map[string][]string{}
	for n, to := range c.callEdges {
		edges[n] = to[:len(to):len(to)]
	}
	for _, oc := range c.opCalls {
		from, to := decls[oc.from].Name, decls[oc.to].Name
		edges[from] = append(edges[from], to)
	}
	comp := map[string]int{}
	for i, names := range sccs(c.callNodes, edges) {
		for _, n := range names {
			comp[n] = i + 1
		}
	}
	var errs []*diag.Error
	seen := map[diag.Pos]bool{} // instances of a generic share their positions
	for _, oc := range c.opCalls {
		from, to := decls[oc.from].Name, decls[oc.to].Name
		if seen[oc.pos] || comp[from] == 0 || comp[from] != comp[to] {
			continue
		}
		seen[oc.pos] = true
		msg := fmt.Sprintf("this '%s' calls '%s', the function it is written in", oc.op, to)
		if from != to {
			msg = fmt.Sprintf("this '%s' calls '%s', which can call '%s' again", oc.op, to, from)
		}
		errs = append(errs, diag.Errorf(oc.pos, "%s", msg).
			Note("compute the fields here, or write the recursive call by name: '%s(..)'", to))
	}
	return errs
}
