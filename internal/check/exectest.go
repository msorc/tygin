package check

import (
	"fmt"
	"math/big"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/syntax"
)

// Clauses as code. A clause (a 'requires', a 'where') is made for the
// solver: its integers have no limits, an index may be out of bounds, and a
// 'forall' is one value. execTest turns it into an expression that a program
// can run and whose 'true' proves the clause:
//
//   - Integer arithmetic that may leave int64 is done in i128. That it stays
//     in i128 is computed here from the ranges of the types; else the clause
//     has no test.
//   - Each element read is tested to be in bounds first.
//   - 'forall k :: lo <= k && k < hi ==> P' becomes a call of a function with
//     a loop, which ensures that the 'forall' holds if it gives true.
//
// So a test may be false where the clause is true (an index out of bounds),
// never the other way round. Nothing here is trusted: the checker proves the
// clause from the test like from one written by hand.

// testName is a name of a clause and what stands for it at run time.
type testName struct {
	read syntax.Expr     // nil: it has no value at run time
	ty   syntax.TypeExpr // the type of read, without indices
	why  string          // why read is nil
}

// execTest makes the tests of clauses over the same names.
type execTest struct {
	prog  *genProgram
	gen   *genText
	names map[string]testName
	// name is the start of the names of the functions with loops.
	name string
	// tparams are the type parameters that types of the names may mention.
	tparams []syntax.StaticParam

	bound map[string]boundVar // the variables of the enclosing 'forall'
	calls []string            // the spec fns being expanded
}

type boundVar struct {
	name   string // at run time and in the loop's contracts
	lo, hi *big.Int
	// below is the array whose length the variable is proved to be below,
	// as source ("" if none), and natural that it is not negative.
	below   string
	natural bool
}

// noTest is thrown (by panic) for a clause without a test.
type noTest struct {
	at  diag.Pos
	why string
}

func (t *execTest) fail(e syntax.Expr, form string, args ...any) {
	panic(noTest{e.Info().Pos, fmt.Sprintf(form, args...)})
}

// test gives the test of the clause e, or why there is none.
func (t *execTest) test(e syntax.Expr) (cond syntax.Expr, none *noTest) {
	defer func() {
		if r := recover(); r != nil {
			n, ok := r.(noTest)
			if !ok {
				panic(r)
			}
			none = &n
		}
	}()
	return t.holds(e, false), nil
}

// testVal is a value of a clause at run time.
type testVal struct {
	e  syntax.Expr
	ty syntax.TypeExpr
	// An integer has a range, and wide is set if e is an i128.
	lo, hi *big.Int
	wide   bool
	lit    bool
	// inBounds are the tests that must come before e is computed.
	inBounds []syntax.Expr
}

func (v testVal) isInt() bool { return v.lo != nil }

var (
	minInt, maxInt   = pow2(63, true), new(big.Int).Sub(pow2(63, false), big.NewInt(1))
	minI128, maxI128 = pow2(127, true), new(big.Int).Sub(pow2(127, false), big.NewInt(1))
	maxU64           = new(big.Int).Sub(pow2(64, false), big.NewInt(1))
)

func pow2(n uint, neg bool) *big.Int {
	x := new(big.Int).Lsh(big.NewInt(1), n)
	if neg {
		x.Neg(x)
	}
	return x
}

func within(lo, hi, min, max *big.Int) bool { return lo.Cmp(min) >= 0 && hi.Cmp(max) <= 0 }

// intRange is the range of an integer type.
func intRange(t syntax.TypeExpr) (lo, hi *big.Int, ok bool) {
	switch t := t.(type) {
	case *syntax.TInt:
		return minInt, maxInt, true
	case *syntax.TU64:
		return new(big.Int), maxU64, true
	case *syntax.TI128:
		return minI128, maxI128, true
	case *syntax.TNat:
		if t.Fixed == "" {
			return new(big.Int), maxInt, true
		}
		l, h, _, _ := syntax.FixedRange(t.Fixed)
		return big.NewInt(l), big.NewInt(h), true
	}
	return nil, nil, false
}

// ---- expressions of the test ----

func at(e syntax.Expr) syntax.Node { return syntax.Node{Pos: e.Info().Pos} }

func mkVar(n syntax.Node, name string) syntax.Expr { return &syntax.VarE{Node: n, Name: name} }

func mkInt(n syntax.Node, v *big.Int) syntax.Expr {
	e := &syntax.IntE{Node: n}
	switch {
	case v.IsInt64():
		e.Val = v.Int64()
	case v.IsUint64():
		e.Val, e.Wide = int64(v.Uint64()), true
	default:
		e.Big, e.Type = v.String(), "i128"
	}
	return e
}

func mkCall(n syntax.Node, f string, args ...syntax.Expr) syntax.Expr {
	return &syntax.CallE{Node: n, Name: f, Args: args}
}

func mkBin(n syntax.Node, op string, l, r syntax.Expr) syntax.Expr {
	return &syntax.BinE{Node: n, Op: op, L: l, R: r}
}

func mkNot(n syntax.Node, e syntax.Expr) syntax.Expr {
	if b, ok := e.(*syntax.BinE); ok {
		if op := map[string]string{"==": "!=", "!=": "=="}[b.Op]; op != "" {
			return mkBin(n, op, b.L, b.R)
		}
	}
	return &syntax.UnE{Node: n, Op: "!", X: e}
}

// widen gives v as an i128 (a literal takes the type of the other operand).
func widen(v testVal) syntax.Expr {
	if v.wide || v.lit {
		return v.e
	}
	return mkCall(at(v.e), "to_i128", v.e)
}

// ---- booleans ----

// holds is an expression whose 'true' proves e, or with neg the opposite of
// e.
func (t *execTest) holds(e syntax.Expr, neg bool) syntax.Expr {
	n := at(e)
	join := func(op string, l, r syntax.Expr) syntax.Expr { return mkJoin(n, op, l, r) }
	switch e := e.(type) {
	case *syntax.UnE:
		if e.Op == "!" {
			return t.holds(e.X, !neg)
		}
	case *syntax.BinE:
		and, or := "&&", "||"
		if neg {
			and, or = or, and
		}
		switch e.Op {
		case "&&":
			return join(and, t.holds(e.L, neg), t.holds(e.R, neg))
		case "||":
			return join(or, t.holds(e.L, neg), t.holds(e.R, neg))
		case "==>":
			return join(or, t.holds(e.L, !neg), t.holds(e.R, neg))
		case "==", "!=", "<", "<=", ">", ">=":
			return t.compare(e, neg)
		}
	case *syntax.IfE:
		if e.Else == nil {
			t.fail(e, "an 'if' without an 'else' is no condition")
		}
		return join("||",
			join("&&", t.holds(e.Cond, false), t.holds(e.Then, neg)),
			join("&&", t.holds(e.Cond, true), t.holds(e.Else, neg)))
	case *syntax.BlockE:
		if len(e.Stmts) == 0 && e.Result != nil {
			return t.holds(e.Result, neg)
		}
	case *syntax.QuantE:
		return t.forall(e, neg)
	case *syntax.CallE:
		if body, done := t.expand(e); body != nil {
			defer done()
			return t.holds(body, neg)
		}
	}
	v := t.val(e)
	if _, ok := v.ty.(*syntax.TBool); !ok {
		t.fail(e, "'%s' is no condition that a program can test", format.ExprString(e))
	}
	if neg {
		v.e = mkNot(n, v.e)
	}
	return inBounds(n, v.inBounds, v.e)
}

func inBounds(n syntax.Node, tests []syntax.Expr, e syntax.Expr) syntax.Expr {
	for i := len(tests) - 1; i >= 0; i-- {
		e = mkJoin(n, "&&", tests[i], e)
	}
	return e
}

// mkJoin is 'l op r' for && and ||, without brackets around an r of the
// same kind.
func mkJoin(n syntax.Node, op string, l, r syntax.Expr) syntax.Expr {
	if b, ok := r.(*syntax.BinE); ok && b.Op == op {
		return mkBin(n, op, mkJoin(n, op, l, b.L), b.R)
	}
	return mkBin(n, op, l, r)
}

func (t *execTest) compare(e *syntax.BinE, neg bool) syntax.Expr {
	n := at(e)
	l, r := t.val(e.L), t.val(e.R)
	tests := append(l.inBounds, r.inBounds...)
	le, re := l.e, r.e
	switch {
	case l.isInt() && r.isInt():
		if !sameInts(l, r) {
			le, re = widen(l), widen(r)
			if l.lit { // of two literals one must say the type
				le = mkCall(n, "to_i128", l.e)
			}
		}
	case l.isInt() != r.isInt(), !t.comparable(l.ty, r.ty, e):
		t.fail(e, "'%s' compares values that a program cannot compare", format.ExprString(e))
	}
	c := mkBin(n, e.Op, le, re)
	if neg {
		c = mkNot(n, c)
	}
	return inBounds(n, tests, c)
}

// sameInts tells whether two integers can be compared as they are.
func sameInts(l, r testVal) bool {
	fits := func(lit, v testVal) bool {
		lo, hi, _ := intRange(v.ty)
		if _, u := v.ty.(*syntax.TU64); !u {
			lo, hi = minInt, maxInt
		}
		return !v.wide && within(lit.lo, lit.hi, lo, hi)
	}
	switch {
	case l.lit && r.lit:
		return within(l.lo, l.hi, minInt, maxInt) && within(r.lo, r.hi, minInt, maxInt)
	case l.lit:
		return fits(l, r) || r.wide
	case r.lit:
		return fits(r, l) || l.wide
	}
	_, lu := l.ty.(*syntax.TU64)
	_, ru := r.ty.(*syntax.TU64)
	return l.wide == r.wide && lu == ru
}

// comparable tells whether the comparison e of two values that are no
// integers means at run time what it means in a clause.
func (t *execTest) comparable(l, r syntax.TypeExpr, e *syntax.BinE) bool {
	eq := e.Op == "==" || e.Op == "!="
	switch l := l.(type) {
	case *syntax.TBool:
		_, ok := r.(*syntax.TBool)
		return ok && eq
	case *syntax.TFloat:
		f, ok := r.(*syntax.TFloat)
		return ok && f.W32 == l.W32
	case *syntax.TNamed:
		m, ok := r.(*syntax.TNamed)
		ed := t.prog.enums[l.Name]
		if !ok || m.Name != l.Name || ed == nil || !eq {
			return false
		}
		return simpleEnum(ed) || t.isVariant(e.L) || t.isVariant(e.R)
	}
	return false
}

func simpleEnum(ed *syntax.EnumDecl) bool {
	for _, v := range ed.Variants {
		if len(v.Fields) > 0 {
			return false
		}
	}
	return true
}

func (t *execTest) isVariant(e syntax.Expr) bool {
	v, ok := e.(*syntax.VarE)
	if !ok || t.isName(v.Name) {
		return false
	}
	ed := t.prog.variants[v.Name]
	return ed != nil && len(variantOf(ed, v.Name).Fields) == 0
}

func variantOf(ed *syntax.EnumDecl, name string) *syntax.VariantDecl {
	for i := range ed.Variants {
		if ed.Variants[i].Name == name {
			return &ed.Variants[i]
		}
	}
	return nil
}

func (t *execTest) isName(n string) bool {
	_, ok := t.names[n]
	_, b := t.bound[n]
	return ok || b
}

// ---- values ----

func (t *execTest) val(e syntax.Expr) testVal {
	n := at(e)
	switch e := e.(type) {
	case *syntax.IntE:
		v := big.NewInt(e.Val)
		if e.Wide {
			v.SetUint64(uint64(e.Val))
		} else if e.Big != "" {
			v.SetString(e.Big, 10)
		}
		return testVal{e: syntax.CloneExpr(e), ty: &syntax.TInt{}, lo: v, hi: v, lit: true}
	case *syntax.BoolE:
		return testVal{e: syntax.CloneExpr(e), ty: &syntax.TBool{}}
	case *syntax.FloatE:
		return testVal{e: syntax.CloneExpr(e), ty: &syntax.TFloat{W32: e.F32}}
	case *syntax.VarE:
		return t.nameVal(e)
	case *syntax.FieldE:
		return t.fieldVal(e)
	case *syntax.IndexE:
		return t.elemVal(e)
	case *syntax.UnE:
		if e.Op == "-" {
			x := t.val(e.X)
			if x.isInt() {
				return t.arith(e, "-", testVal{e: mkInt(n, new(big.Int)), ty: &syntax.TInt{}, lo: new(big.Int), hi: new(big.Int), lit: true}, x)
			}
			if _, ok := x.ty.(*syntax.TFloat); ok {
				x.e = &syntax.UnE{Node: n, Op: "-", X: x.e}
				return x
			}
		}
	case *syntax.BinE:
		switch e.Op {
		case "+", "-", "*", "/", "%":
			l, r := t.val(e.L), t.val(e.R)
			if l.isInt() && r.isInt() {
				return t.arith(e, e.Op, l, r)
			}
			lf, ok := l.ty.(*syntax.TFloat)
			if rf, ok2 := r.ty.(*syntax.TFloat); ok && ok2 && lf.W32 == rf.W32 && e.Op != "%" {
				return testVal{e: mkBin(n, e.Op, l.e, r.e), ty: l.ty, inBounds: append(l.inBounds, r.inBounds...)}
			}
		}
	case *syntax.BlockE:
		if len(e.Stmts) == 0 && e.Result != nil {
			return t.val(e.Result)
		}
	case *syntax.IfE:
		if e.Else != nil {
			return t.ifVal(e)
		}
	case *syntax.CallE:
		return t.callVal(e)
	case *syntax.QuantE:
		t.fail(e, "a 'forall' or 'exists' is tested only where the whole clause needs it to be true")
	}
	t.fail(e, "a program cannot compute '%s'", format.ExprString(e))
	return testVal{}
}

func (t *execTest) nameVal(e *syntax.VarE) testVal {
	if b, ok := t.bound[e.Name]; ok {
		return testVal{e: mkVar(at(e), b.name), ty: &syntax.TInt{}, lo: b.lo, hi: b.hi}
	}
	if n, ok := t.names[e.Name]; ok {
		if n.read == nil {
			t.fail(e, "%s", n.why)
		}
		return t.typed(syntax.CloneExpr(n.read), n.ty)
	}
	if t.isVariant(e) {
		return testVal{e: mkVar(at(e), e.Name), ty: &syntax.TNamed{Name: t.prog.variants[e.Name].Name}}
	}
	t.fail(e, "'%s' has no value at run time", e.Name)
	return testVal{}
}

// typed is the value e of a place of type ty.
func (t *execTest) typed(e syntax.Expr, ty syntax.TypeExpr) testVal {
	v := testVal{e: e, ty: ty}
	if lo, hi, ok := intRange(ty); ok {
		v.lo, v.hi = lo, hi
		_, v.wide = ty.(*syntax.TI128)
	}
	return v
}

func (t *execTest) fieldVal(e *syntax.FieldE) testVal {
	x := t.val(e.X)
	field := func(ty syntax.TypeExpr) testVal {
		v := t.typed(&syntax.FieldE{Node: at(e), X: x.e, Field: e.Field}, bareType(ty))
		v.inBounds = x.inBounds
		return v
	}
	switch ty := x.ty.(type) {
	case *syntax.TTuple:
		for i, el := range ty.Elems {
			if fmt.Sprint(i) == e.Field {
				return field(el)
			}
		}
	case *syntax.TNamed:
		td := t.prog.types[ty.Name]
		if td == nil {
			break
		}
		for _, f := range td.Fields {
			if f.Name == e.Field {
				return field(syntax.SubstType(f.Ty, typeArgs(td.TypeParams, ty), nil))
			}
		}
		for i, p := range td.Params {
			if p.Name != e.Field {
				continue
			}
			if data := t.prog.lengthField(td, i); data != "" {
				v := testVal{e: mkCall(at(e), "len", &syntax.FieldE{Node: at(e), X: x.e, Field: data}), ty: &syntax.TInt{}, inBounds: x.inBounds}
				v.lo, v.hi = new(big.Int), maxInt
				return v
			}
			t.fail(e, "'%s' is an index of '%s', which exists only in proofs", format.ExprString(e), ty.Name)
		}
	}
	t.fail(e, "a program cannot read '%s'", format.ExprString(e))
	return testVal{}
}

// typeArgs maps the type parameters of a declaration to the arguments in t.
func typeArgs(ps []syntax.StaticParam, t *syntax.TNamed) map[string]syntax.TypeExpr {
	m := map[string]syntax.TypeExpr{}
	for i, p := range ps {
		if i < len(t.TypeArgs) {
			m[p.Name] = t.TypeArgs[i]
		}
	}
	return m
}

func (t *execTest) elemVal(e *syntax.IndexE) testVal {
	n := at(e)
	a, i := t.val(e.Arr), t.val(e.Idx)
	var elem syntax.TypeExpr
	switch ty := a.ty.(type) {
	case *syntax.TArr:
		elem = bareType(ty.Elem)
	case *syntax.TNamed:
		if ty.Name == "text" {
			elem = &syntax.TNat{Fixed: "u8"}
		}
	}
	if elem == nil || !i.isInt() {
		t.fail(e, "a program cannot read '%s'", format.ExprString(e))
	}
	length := mkCall(n, "len", a.e)
	v := t.typed(nil, elem)
	v.inBounds = append(append(v.inBounds, a.inBounds...), i.inBounds...)
	if b, ok := e.Idx.(*syntax.VarE); !ok || !t.boundBelow(b.Name, length) {
		idx, size := i.e, length
		if i.wide {
			size = mkCall(n, "to_i128", length)
		}
		if i.lo.Sign() < 0 {
			v.inBounds = append(v.inBounds, mkBin(n, "<=", mkInt(n, new(big.Int)), idx))
		}
		v.inBounds = append(v.inBounds, mkBin(n, "<", idx, size))
	}
	idx := i.e
	if _, u := i.ty.(*syntax.TU64); u || i.wide {
		if u {
			t.fail(e, "the index of '%s' is a u64", format.ExprString(e))
		}
		idx = mkCall(n, "to_int", idx)
	}
	v.e = &syntax.IndexE{Node: n, Arr: a.e, Idx: idx}
	return v
}

func (t *execTest) boundBelow(name string, length syntax.Expr) bool {
	b, ok := t.bound[name]
	return ok && b.natural && b.below != "" && b.below == format.ExprString(length)
}

func (t *execTest) arith(e syntax.Expr, op string, l, r testVal) testVal {
	n := at(e)
	var ends []*big.Int
	switch op {
	case "/", "%":
		if !r.lit || r.lo.Sign() <= 0 {
			t.fail(e, "'%s' divides by something else than a positive constant", format.ExprString(e))
		}
		for _, x := range []*big.Int{l.lo, l.hi} {
			ends = append(ends, new(big.Int).Quo(x, r.lo))
		}
		if op == "%" {
			most := new(big.Int).Sub(r.lo, big.NewInt(1))
			ends = []*big.Int{new(big.Int).Neg(most), most}
			if l.lo.Sign() >= 0 {
				ends[0] = new(big.Int)
			}
		}
	default:
		for _, x := range []*big.Int{l.lo, l.hi} {
			for _, y := range []*big.Int{r.lo, r.hi} {
				z := new(big.Int)
				switch op {
				case "+":
					z.Add(x, y)
				case "-":
					z.Sub(x, y)
				case "*":
					z.Mul(x, y)
				}
				ends = append(ends, z)
			}
		}
	}
	v := testVal{ty: &syntax.TInt{}, lo: ends[0], hi: ends[0], inBounds: append(l.inBounds, r.inBounds...)}
	for _, x := range ends[1:] {
		if x.Cmp(v.lo) < 0 {
			v.lo = x
		}
		if x.Cmp(v.hi) > 0 {
			v.hi = x
		}
	}
	if op != "/" && op != "%" && l.lit && r.lit {
		v.e, v.lit = mkInt(n, v.lo), true
		return v
	}
	if !within(v.lo, v.hi, minI128, maxI128) {
		t.fail(e, "'%s' may need more than 128 bits", format.ExprString(e))
	}
	small := func(x testVal) bool {
		_, u := x.ty.(*syntax.TU64)
		return !x.wide && !u && within(x.lo, x.hi, minInt, maxInt)
	}
	if small(l) && small(r) && within(v.lo, v.hi, minInt, maxInt) {
		v.e = mkBin(n, op, l.e, r.e)
		return v
	}
	v.ty, v.wide = &syntax.TI128{}, true
	v.e = mkBin(n, op, widen(l), widen(r))
	return v
}

func (t *execTest) ifVal(e *syntax.IfE) testVal {
	a, b := t.val(e.Then), t.val(e.Else)
	c := t.exact(e.Cond)
	if len(a.inBounds)+len(b.inBounds) > 0 || a.isInt() != b.isInt() || !a.isInt() && syntax.TypeString(a.ty) != syntax.TypeString(b.ty) {
		t.fail(e, "a program cannot compute '%s'", format.ExprString(e))
	}
	v := a
	v.lit = false
	if a.isInt() {
		if b.lo.Cmp(v.lo) < 0 {
			v.lo = b.lo
		}
		if b.hi.Cmp(v.hi) > 0 {
			v.hi = b.hi
		}
		v.ty = &syntax.TI128{}
		v.wide = true
		a.e, b.e = mkCall(at(e), "to_i128", a.e), mkCall(at(e), "to_i128", b.e)
		if a.wide {
			a.e = widen(a)
		}
		if b.wide {
			b.e = widen(b)
		}
	}
	block := func(x syntax.Expr) syntax.Expr { return &syntax.BlockE{Node: at(x), Result: x} }
	v.e = &syntax.IfE{Node: at(e), Cond: c, Then: block(a.e), Else: block(b.e)}
	return v
}

// exact is a test that is true exactly if e is: e without an element read or
// a 'forall', whose tests may be false otherwise.
func (t *execTest) exact(e syntax.Expr) syntax.Expr {
	syntax.Walk(e, func(x syntax.Expr) {
		switch x.(type) {
		case *syntax.IndexE, *syntax.QuantE:
			t.fail(e, "the condition '%s' of an 'if' reads an element", format.ExprString(e))
		}
	})
	return t.holds(e, false)
}

// floatFns are the built-ins on floats that mean the same in a clause.
var floatFns = map[string]bool{"is_nan": true, "is_finite": true, "fabs": true, "floor": true, "ceil": true, "sqrt": true}

func (t *execTest) callVal(e *syntax.CallE) testVal {
	if body, done := t.expand(e); body != nil {
		defer done()
		return t.val(body)
	}
	if len(e.Args) == 1 && e.Field == nil && len(e.StaticArgs) == 0 {
		x := e.Args[0]
		switch {
		case e.Name == "len":
			v := t.val(x)
			n, named := v.ty.(*syntax.TNamed)
			if _, arr := v.ty.(*syntax.TArr); arr || named && n.Name == "text" {
				return testVal{e: mkCall(at(e), "len", v.e), ty: &syntax.TInt{}, lo: new(big.Int), hi: maxInt, inBounds: v.inBounds}
			}
		case e.Name == "to_int" || e.Name == "to_u64" || e.Name == "to_i128":
			if v := t.val(x); v.isInt() {
				return v
			}
		case floatFns[e.Name]:
			v := t.val(x)
			if _, ok := v.ty.(*syntax.TFloat); ok {
				v.e = mkCall(at(e), e.Name, v.e)
				if strings.HasPrefix(e.Name, "is_") {
					v.ty = &syntax.TBool{}
				}
				return v
			}
		}
	}
	t.fail(e, "a program cannot compute '%s'", format.ExprString(e))
	return testVal{}
}

// expand gives the body of the spec fn that e calls, with its arguments in
// place, and what to do after it (nil: e calls no spec fn).
func (t *execTest) expand(e *syntax.CallE) (syntax.Expr, func()) {
	d := t.prog.specs[e.Name]
	if d == nil || e.Field != nil {
		return nil, nil
	}
	switch {
	case d.Body == nil:
		t.fail(e, "the spec fn '%s' has no body", d.Name)
	case d.Opaque:
		t.fail(e, "the spec fn '%s' is opaque", d.Name)
	case len(d.Params) != len(e.Args):
		t.fail(e, "'%s' takes %d arguments", d.Name, len(d.Params))
	}
	for _, f := range t.calls {
		if f == d.Name {
			t.fail(e, "the spec fn '%s' is recursive", d.Name)
		}
	}
	args := map[string]syntax.Expr{}
	for i, p := range d.Params {
		args[p.Name] = e.Args[i]
	}
	t.calls = append(t.calls, d.Name)
	return t.subst(d.Body, func(n string) syntax.Expr { return args[n] }), func() { t.calls = t.calls[:len(t.calls)-1] }
}

// subst replaces names in e, where e does not bind them itself; what e binds
// gets new names first, so it captures nothing.
func (t *execTest) subst(e syntax.Expr, look func(string) syntax.Expr) syntax.Expr {
	e = syntax.CloneExpr(e)
	var walk func(e syntax.Expr, own map[string]string) syntax.Expr
	walk = func(e syntax.Expr, own map[string]string) syntax.Expr {
		return syntax.SubstNames(e, func(v *syntax.VarE) syntax.Expr {
			if n, ok := own[v.Name]; ok {
				return &syntax.VarE{Node: v.Node, Name: n}
			}
			if x := look(v.Name); x != nil {
				return syntax.CloneExpr(x)
			}
			return nil
		})
	}
	own := map[string]string{}
	syntax.Walk(e, func(x syntax.Expr) {
		switch x := x.(type) {
		case *syntax.QuantE:
			for i, n := range x.Vars {
				if own[n] == "" {
					own[n] = t.gen.global(n)
				}
				x.Vars[i] = own[n]
			}
		case *syntax.MatchE, *syntax.ClosureE:
			t.fail(x, "a program cannot compute '%s'", format.ExprString(x))
		}
	})
	return walk(e, own)
}

// ---- forall ----

func (t *execTest) forall(q *syntax.QuantE, neg bool) syntax.Expr {
	what := "exists"
	if q.All {
		what = "forall"
	}
	switch {
	case q.All == neg: // an 'exists', or a 'forall' that must be false
		t.fail(q, "a test that something exists is not derived: only a 'forall' that must be true is")
	case len(q.Vars) > 1 || len(t.bound) > 0:
		t.fail(q, "the '%s' has two bound variables, and the test is a single loop", what)
	}
	if ty := format.TypeString(q.Tys[0]); ty != "int" && ty != "nat" {
		t.fail(q, "the '%s' is over a variable of type %s: only an int is counted", what, ty)
	}
	k := q.Vars[0]
	// The conditions before the last '==>', some of which bound k.
	var conds []syntax.Expr
	body := q.Body
	if !q.All { // !(exists k :: C && P) is forall k :: C ==> !P
		cs := conjuncts(body)
		conds, body = cs[:len(cs)-1], &syntax.UnE{Node: at(body), Op: "!", X: cs[len(cs)-1]}
	}
	for {
		b, ok := body.(*syntax.BinE)
		if !ok || b.Op != "==>" {
			break
		}
		conds, body = append(conds, conjuncts(b.L)...), b.R
	}
	var lo, hi syntax.Expr
	one := func(n syntax.Node) syntax.Expr { return mkInt(n, big.NewInt(1)) }
	var rest []syntax.Expr
	for _, c := range conds {
		from, to, strict := boundOf(c, k)
		switch {
		case from != nil && lo == nil:
			if lo = from; strict {
				lo = mkBin(at(c), "+", from, one(at(c)))
			}
		case to != nil && hi == nil:
			if hi = to; !strict {
				hi = mkBin(at(c), "+", to, one(at(c)))
			}
		default:
			rest = append(rest, c)
		}
	}
	if lo == nil && format.TypeString(q.Tys[0]) == "nat" {
		lo = mkInt(at(q), new(big.Int))
	}
	if lo == nil || hi == nil {
		t.fail(q, "the loop needs both bounds of '%s': 'forall %s :: 0 <= %s && %s < n ==> ..'", k, k, k, k)
	}
	for i := len(rest) - 1; i >= 0; i-- {
		body = mkBin(at(rest[i]), "==>", rest[i], body)
	}
	from, to := t.val(lo), t.val(hi)
	for _, b := range []testVal{from, to} {
		_, u := b.ty.(*syntax.TU64)
		if !b.isInt() || b.wide || u || len(b.inBounds) > 0 {
			t.fail(q, "a bound of '%s' may not fit in an int", k)
		}
	}

	// The loop's variable has a name of its own, in the code and in the proofs.
	loop, every := t.gen.fresh(k), t.gen.fresh(k+"_before")
	spec := func(name string) syntax.Expr { // body, for the loop's contracts
		return t.subst(body, func(n string) syntax.Expr {
			if n == k {
				return mkVar(at(q), name)
			}
			if x, ok := t.names[n]; ok {
				if x.read == nil {
					t.fail(q, "%s", x.why)
				}
				return x.read
			}
			return nil
		})
	}
	b := boundVar{name: loop, lo: from.lo, hi: new(big.Int).Sub(to.hi, big.NewInt(1)), natural: from.lo.Sign() >= 0}
	if c, ok := to.e.(*syntax.CallE); ok && c.Name == "len" {
		b.below = format.ExprString(c)
	}
	t.bound = map[string]boundVar{k: b}
	cond := t.holds(body, false)
	t.bound = nil

	params, args := t.params(append([]syntax.Expr{from.e, to.e, cond}, spec(loop)), loop)
	name := t.gen.global(t.name)
	pos := q.Pos
	f := t.gen.newFn()
	quant := func(v string, to string) string {
		return fmt.Sprintf("(forall %s :: %s <= %s && %s < %s ==> (%s))", v, t.gen.ex(from.e), v, v, to, t.gen.ex(spec(v)))
	}
	ok := t.gen.fresh("ok")
	f.line(pos, "fn %s%s(%s) -> (%s: bool)", name, t.gen.tparams(t.usedParams(params)), strings.Join(params, ", "), ok)
	f.line(pos, "  ensures %s ==> %s", ok, quant(loop, t.gen.ex(to.e)))
	f.line(pos, "{")
	all := t.gen.fresh("all")
	f.line(pos, "  var %s = true;", all)
	f.line(pos, "  for %s in %s..%s", loop, t.gen.ex(from.e), t.gen.ex(to.e))
	f.line(pos, "    invariant %s ==> %s", all, quant(every, loop))
	f.line(pos, "  {")
	f.line(pos, "    if !(%s) {", t.gen.ex(cond))
	f.line(pos, "      %s = false;", all)
	f.line(pos, "      break;")
	f.line(pos, "    }")
	f.line(pos, "  }")
	f.line(pos, "  %s", all)
	f.line(pos, "}")
	return mkCall(at(q), name, args...)
}

// boundOf reads c as a bound of k from below or above ('lo <= k', 'k < hi').
func boundOf(c syntax.Expr, k string) (lo, hi syntax.Expr, strict bool) {
	b, ok := c.(*syntax.BinE)
	if !ok {
		return nil, nil, false
	}
	is := func(e syntax.Expr) bool { v, ok := e.(*syntax.VarE); return ok && v.Name == k }
	free := func(e syntax.Expr) bool {
		ok := true
		syntax.Walk(e, func(x syntax.Expr) { ok = ok && !is(x) })
		return ok
	}
	l, r, op := b.L, b.R, b.Op
	if op == ">" || op == ">=" {
		l, r, op = r, l, map[string]string{">": "<", ">=": "<="}[op]
	}
	if op != "<" && op != "<=" {
		return nil, nil, false
	}
	l, r = moveConst(l, r, k)
	r, l = moveConst(r, l, k)
	switch {
	case is(r) && free(l):
		return l, nil, op == "<"
	case is(l) && free(r):
		return nil, r, op == "<"
	}
	return nil, nil, false
}

// moveConst brings 'k + 1' on one side of a comparison to 'k', taking the
// constant to the other side.
func moveConst(with, other syntax.Expr, k string) (syntax.Expr, syntax.Expr) {
	b, ok := with.(*syntax.BinE)
	if !ok || b.Op != "+" && b.Op != "-" {
		return with, other
	}
	v, ok := b.L.(*syntax.VarE)
	c, isInt := b.R.(*syntax.IntE)
	if !ok || !isInt || v.Name != k {
		return with, other
	}
	op := "-"
	if b.Op == "-" {
		op = "+"
	}
	return v, mkBin(at(b), op, other, syntax.CloneExpr(c))
}

// params are the locals that the expressions read, as parameters of the
// function with the loop, and as its arguments.
func (t *execTest) params(es []syntax.Expr, loop string) (params []string, args []syntax.Expr) {
	tys := map[string]syntax.TypeExpr{}
	for _, n := range t.names {
		if v, ok := n.read.(*syntax.VarE); ok {
			tys[v.Name] = n.ty
		}
	}
	seen := map[string]bool{loop: true}
	for _, e := range es {
		syntax.Walk(e, func(x syntax.Expr) {
			v, ok := x.(*syntax.VarE)
			if !ok || seen[v.Name] || tys[v.Name] == nil {
				return
			}
			seen[v.Name] = true
			ty := tys[v.Name]
			if !t.prog.copied(ty) {
				ty = &syntax.TRef{Inner: t.lengths(ty)}
			}
			params = append(params, v.Name+": "+t.gen.ty(ty))
			args = append(args, mkVar(at(v), v.Name))
		})
	}
	return params, args
}

// lengths gives the array type ty a length of its own, which a parameter's
// type needs.
func (t *execTest) lengths(ty syntax.TypeExpr) syntax.TypeExpr {
	if a, ok := ty.(*syntax.TArr); ok {
		return &syntax.TArr{Elem: a.Elem, Len: mkVar(syntax.Node{}, t.gen.global("n"))}
	}
	return ty
}

// usedParams are the type parameters that the types of params mention.
func (t *execTest) usedParams(params []string) []syntax.StaticParam {
	var out []syntax.StaticParam
	for _, p := range t.tparams {
		used := false
		for _, s := range params {
			h := s[strings.LastIndex(s, " ")+1:]
			syntax.MapTypes(t.gen.types[h], func(x syntax.TypeExpr) syntax.TypeExpr {
				n, ok := x.(*syntax.TNamed)
				used = used || ok && n.Name == p.Name
				return x
			})
		}
		if used {
			out = append(out, p)
		}
	}
	return out
}

// tparams prints type parameters: "[T: Json]", or "" for none.
func (g *genText) tparams(ps []syntax.StaticParam) string {
	var out []string
	for _, p := range ps {
		bounds := []string{"type"}
		if len(p.Bounds) > 0 {
			bounds = nil
		}
		for _, b := range p.Bounds {
			if !syntax.BoundNames[b] {
				b = g.name(b)
			}
			bounds = append(bounds, b)
		}
		out = append(out, p.Name+": "+strings.Join(bounds, " + "))
	}
	if len(out) == 0 {
		return ""
	}
	return "[" + strings.Join(out, ", ") + "]"
}
