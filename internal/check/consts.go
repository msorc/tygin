package check

import (
	"math"
	"math/big"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Constants: 'const MAX = 64'.
//
// Before anything else is checked, expandConsts computes every constant
// and puts a literal in place of each use of its name
// (syntax.SubstConsts). The literal remembers the name for messages
// (IntE.Const). So a constant is exactly as good as its value written
// out: in code, contracts, index arguments and array lengths.
//
// Names that mean something else would make that substitution a trap:
// the n of 'arr(int, n)' is an implicit index unless a constant is
// called n. Hence a constant starts with a capital letter, is seen only
// in its file and the files that import it (Program.ConstScope), and
// its name cannot be bound again there.

// constVal is the value of a constant expression.
type constVal struct {
	kind string // "int", "bool", "float", "f32", "str"
	i    *big.Int
	wide string  // "u64" or "i128": an int that is one
	f    float64 // a binary32 value when kind is "f32"
	b    bool
	s    string
}

func (v constVal) name() string {
	if v.wide != "" {
		return v.wide
	}
	return v.kind
}

type constDef struct {
	decl *syntax.ConstDecl
	val  constVal
	ty   string // IntE.Type of its uses
	// state: 0 not computed, 1 being computed, 2 done, 3 wrong
	state int
}

type constEnv struct {
	defs  map[string]*constDef
	scope map[string]map[string]bool
	chain []string            // the constants being computed
	taken map[string]diag.Pos // other top-level names
}

// visible finds the constant that name means in file.
func (c *constEnv) visible(name, file string) *constDef {
	d := c.defs[name]
	if d == nil || c.scope != nil && !c.scope[file][name] && !strings.Contains(name, ".") {
		return nil // 'm.MAX' is resolved by the loader
	}
	return d
}

// badConst marks a use of a constant whose own error is reported.
type badConst struct{}

// expandConsts computes the constants of prog and substitutes them.
func expandConsts(prog *syntax.Program, report func(func())) {
	if len(prog.Consts) == 0 {
		return
	}
	ok := true
	guard := func(f func()) {
		done := false
		report(func() { f(); done = true })
		ok = ok && done
	}
	c := &constEnv{defs: map[string]*constDef{}, scope: prog.ConstScope}
	c.taken = topLevelNames(prog)
	for _, cd := range prog.Consts {
		guard(func() {
			if prev := c.defs[cd.Name]; prev != nil {
				throw(diag.Errorf(cd.Pos, "'%s' is defined twice", cd.Name).
					Note("first definition at %s", lineRef(cd.Pos, prev.decl.Pos)))
			}
			c.defs[cd.Name] = &constDef{decl: cd}
			checkConstName(cd)
			if at, dup := c.taken[cd.Name]; dup {
				err := diag.Errorf(cd.Pos, "'%s' is already defined", cd.Name)
				if at.Line > 0 && at.File != PreludeFile {
					err.Note("the other definition is at %s", lineRef(cd.Pos, at))
				} else {
					err.Note("it is a built-in name; pick another")
				}
				throw(err)
			}
		})
	}
	for _, cd := range prog.Consts {
		if d := c.defs[cd.Name]; d != nil && d.decl == cd {
			guard(func() {
				defer func() {
					if r := recover(); r != nil {
						if _, ok := r.(badConst); !ok {
							panic(r)
						}
					}
				}()
				c.compute(d, cd.Pos)
			})
		}
	}
	if !ok {
		return
	}
	c.misuses(prog, guard)
	syntax.SubstConsts(prog, func(v *syntax.VarE) syntax.Expr {
		d := c.visible(v.Name, v.Pos.File)
		if d == nil {
			return nil
		}
		return d.literal(v.Pos)
	})
}

// checkConstName wants a capital letter first, after an import's prefix.
func checkConstName(cd *syntax.ConstDecl) {
	n := cd.Name[strings.LastIndexByte(cd.Name, '.')+1:]
	if n[0] < 'A' || n[0] > 'Z' {
		throw(diag.Errorf(cd.Pos, "a constant's name starts with a capital letter: '%s'", strings.ToUpper(n)).
			Note("so 'arr(int, MAX)' has a fixed length, while the n of 'arr(int, n)' is any length"))
	}
	noBoundName(n, cd.Pos)
}

// topLevelNames gives where each other top-level name is declared.
func topLevelNames(prog *syntax.Program) map[string]diag.Pos {
	m := map[string]diag.Pos{}
	for n := range preludeVariants {
		m[n] = diag.Pos{}
	}
	for _, ed := range prog.Enums {
		m[ed.Name] = ed.Pos
		for _, v := range ed.Variants {
			m[v.Name] = v.Pos
		}
	}
	for _, td := range prog.Types {
		m[td.Name] = td.Pos
	}
	for _, xd := range prog.Externs {
		m[xd.Name] = xd.Pos
	}
	for _, td := range prog.Traits {
		m[td.Name] = td.Pos
	}
	for _, d := range withTraitMethods(prog) {
		if d.For == nil {
			m[d.Name] = d.Pos
		}
	}
	return m
}

// literal is d's value as a literal at pos.
func (d *constDef) literal(pos diag.Pos) syntax.Expr {
	node := syntax.Node{Pos: pos}
	n, v := d.decl.Name, d.val
	switch v.kind {
	case "bool":
		return &syntax.BoolE{Node: node, Val: v.b, Const: n}
	case "str":
		return &syntax.StrE{Node: node, Val: v.s, Const: n}
	case "float":
		return &syntax.FloatE{Node: node, Val: v.f, Text: static.Float(v.f, "").String(), Const: n}
	case "f32":
		return &syntax.FloatE{Node: node, Val: v.f, Text: static.F32(float32(v.f), "").String(), F32: true, Const: n}
	case "int":
		if v.i.IsInt64() {
			return &syntax.IntE{Node: node, Val: v.i.Int64(), Const: n, Type: d.ty}
		}
		if d.ty == "i128" {
			return &syntax.IntE{Node: node, Big: v.i.String(), Const: n, Type: d.ty}
		}
		return &syntax.IntE{Node: node, Val: int64(v.i.Uint64()), Wide: true, Const: n, Type: d.ty}
	}
	return &syntax.IntE{Node: node, Const: n}
}

// compute evaluates d (once) and fits it to its declared type; at is
// where it is needed.
func (c *constEnv) compute(d *constDef, at diag.Pos) constVal {
	name := d.decl.Name
	switch d.state {
	case 1:
		i := 0
		for c.chain[i] != name {
			i++
		}
		throw(diag.Errorf(at, "the constant '%s' is defined by itself", name).
			Note("%s", strings.Join(append(append([]string(nil), c.chain[i:]...), name), " needs ")))
	case 2:
		return d.val
	case 3:
		panic(badConst{})
	}
	d.state = 1
	c.chain = append(c.chain, name)
	defer func() {
		c.chain = c.chain[:len(c.chain)-1]
		if d.state == 1 {
			d.state = 3
		}
	}()
	e := d.decl.Val
	_, wantU64 := d.decl.Ty.(*syntax.TU64)
	v := c.eval(e, wantU64)
	c.fit(d, v)
	d.state = 2
	return d.val
}

// fit checks v against d's type and the range of that type.
func (c *constEnv) fit(d *constDef, v constVal) {
	e, name := d.decl.Val, d.decl.Name
	mismatch := func(want string) {
		err := diag.Errorf(e.Info().Pos, "the constant '%s' is declared %s, but its value is %s", name, want, aType(v.name()))
		switch {
		case want == "a float" && v.kind == "int":
			err.Note("write a float, like 2.0, or convert with to_float(...)")
		case want == "an f32" && (v.kind == "int" || v.kind == "float"):
			err.Note("write an f32, like 2.0f32, or convert with to_f32(...)")
		case want != "a u64" && want != "an i128" && v.wide != "":
			err.Note("convert with to_int(...)")
		}
		throw(err)
	}
	lo, hi := big.NewInt(math.MinInt64), big.NewInt(math.MaxInt64)
	what := "an int"
	isInt := func() {
		if v.kind != "int" || v.wide != "" {
			mismatch(what)
		}
	}
	indexed := func(idx syntax.Expr) {
		if idx != nil {
			throw(diag.Errorf(idx.Info().Pos, "a constant's type has no index").
				Note("the checker knows the value of '%s' everywhere", name))
		}
	}
	switch t := d.decl.Ty.(type) {
	case nil:
		if v.wide != "" {
			what = aType(v.wide)
		}
	case *syntax.TInt:
		indexed(t.Idx)
		isInt()
	case *syntax.TNat:
		what = aType(t.Name())
		isInt()
		lo = big.NewInt(0)
		if t.Fixed != "" {
			l, h, _, _ := syntax.FixedRange(t.Fixed)
			lo, hi, d.ty = big.NewInt(l), big.NewInt(h), t.Fixed
		}
	case *syntax.TU64:
		indexed(t.Idx)
		what = "a u64"
		if v.kind != "int" || v.wide == "i128" {
			mismatch(what)
		}
		v.wide = "u64"
	case *syntax.TI128:
		indexed(t.Idx)
		what = "an i128"
		if v.kind != "int" || v.wide == "u64" {
			mismatch(what)
		}
		v.wide = "i128"
	case *syntax.TBool:
		indexed(t.Idx)
		if v.kind != "bool" {
			mismatch("a bool")
		}
	case *syntax.TStr:
		if v.kind != "str" {
			mismatch("a str")
		}
	case *syntax.TFloat:
		if v.kind != floatName(t.W32) {
			mismatch(aType(floatName(t.W32)))
		}
	default:
		throw(diag.Errorf(t.TPos(), "a constant cannot be %s", aType(syntax.TypeString(t))).
			Note("a constant is an int, a fixed-width int, a u64, an i128, a bool, a float, an f32 or a str; for other values write a function without parameters"))
	}
	if v.kind == "int" {
		switch v.wide {
		case "u64":
			d.ty, lo, hi = "u64", big.NewInt(0), new(big.Int).SetUint64(math.MaxUint64)
		case "i128":
			d.ty = "i128"
			lo, _ = static.ConstBig(static.I128Min)
			hi, _ = static.ConstBig(static.I128Max)
		}
		if v.i.Cmp(lo) < 0 || v.i.Cmp(hi) > 0 {
			err := diag.Errorf(e.Info().Pos, "the constant '%s' is %s, which is not %s: the range is %s..%s", name, v.i, what, lo, hi)
			if d.decl.Ty == nil && v.wide == "" {
				if v.i.IsUint64() {
					err.Note("declare it as a u64: 'const %s: u64 = ...'", name)
				} else if v.i.BitLen() < 128 {
					err.Note("declare it as an i128: 'const %s: i128 = ...'", name)
				}
			}
			throw(err)
		}
	}
	d.val = v
}

// aType is a type's name with its article: "an int", "a u64".
func aType(ty string) string {
	switch {
	case strings.HasPrefix(ty, "u"): // "a you"
		return "a " + ty
	case ty == "f32": // "an eff"
		return "an " + ty
	}
	return article(ty) + " " + ty
}

// eval computes a constant expression. Ints are exact: only the
// constant's own value must fit its type. wantU64 is set where the
// result is a u64, for '~' ('~0' is then 2^64 - 1).
func (c *constEnv) eval(e syntax.Expr, wantU64 bool) constVal {
	switch e := e.(type) {
	case *syntax.IntE:
		if e.Big != "" { // another constant, already in place
			i, _ := new(big.Int).SetString(e.Big, 10)
			return constVal{kind: "int", i: i, wide: e.Type}
		}
		if e.Wide {
			return constVal{kind: "int", i: new(big.Int).SetUint64(uint64(e.Val))}
		}
		return constVal{kind: "int", i: big.NewInt(e.Val)}
	case *syntax.BoolE:
		return constVal{kind: "bool", b: e.Val}
	case *syntax.StrE:
		return constVal{kind: "str", s: e.Val}
	case *syntax.FloatE:
		return constVal{kind: floatName(e.F32), f: e.Val}
	case *syntax.VarE:
		if d := c.visible(e.Name, e.Pos.File); d != nil {
			return c.compute(d, e.Pos)
		}
	case *syntax.UnE:
		x := c.eval(e.X, wantU64)
		switch {
		case e.Op == "-" && (x.kind == "float" || x.kind == "f32"):
			x.f = -x.f
			return x
		case e.Op == "-" && x.kind == "int":
			x.i = new(big.Int).Neg(x.i)
			return x
		case e.Op == "~" && x.kind == "int":
			if x.wide == "i128" {
				errf(e.Pos, "'~' does not apply to an i128")
			}
			if x.i = new(big.Int).Not(x.i); wantU64 || x.wide != "" {
				x.i.And(x.i, new(big.Int).SetUint64(math.MaxUint64))
			}
			return x
		case e.Op == "!" && x.kind == "bool":
			x.b = !x.b
			return x
		}
		errf(e.Pos, "'%s' does not apply to %s", e.Op, aType(x.name()))
	case *syntax.BinE:
		shift := e.Op == "<<" || e.Op == ">>" || e.Op == ">>>"
		return c.binary(e, c.eval(e.L, wantU64), c.eval(e.R, wantU64 && !shift))
	case *syntax.CallE:
		if v, ok := c.call(e); ok {
			return v
		}
	}
	if v, ok := e.(*syntax.VarE); ok {
		if _, other := c.taken[v.Name]; other {
			errf(v.Pos, "'%s' is not a constant, so it cannot define one", v.Name)
		}
		throw(diag.Errorf(e.Info().Pos, "unknown constant '%s'", v.Name).
			Note("a constant may use constants of its file and of the files it imports, in any order"))
	}
	throw(diag.Errorf(e.Info().Pos, "'%s' is not known at compile time, so it cannot define a constant", srcText(e)).
		Note("a constant is made of literals, other constants, operators, pi(), to_float, to_f32, to_int, to_u64 and to_i128").
		Note("for a value computed at run time write a function: 'fn size() -> int = ...'"))
	return constVal{}
}

// call computes pi() and the conversions.
func (c *constEnv) call(e *syntax.CallE) (constVal, bool) {
	if len(e.StaticArgs) > 0 || e.Field != nil || e.Bare {
		return constVal{}, false
	}
	if e.Name == "pi" && len(e.Args) == 0 {
		return constVal{kind: "float", f: math.Pi}, true
	}
	switch e.Name {
	case "inf", "nan", "inf_f32", "nan_f32":
		throw(diag.Errorf(e.Pos, "'%s()' is not a finite number, so it cannot define a constant", e.Name).
			Note("a constant float is a finite number: write %s() where the value is needed", e.Name))
	}
	switch e.Name {
	case "to_float", "to_f32", "to_int", "to_u64", "to_i128":
	default:
		return constVal{}, false
	}
	if len(e.Args) != 1 {
		argCount(e, 1)
	}
	x := c.eval(e.Args[0], e.Name == "to_u64")
	isFloat := x.kind == "float" || x.kind == "f32"
	if x.kind != "int" && !isFloat {
		errf(e.Pos, "'%s' takes a number, not %s", e.Name, aType(x.name()))
	}
	switch e.Name {
	case "to_i128":
		if isFloat {
			throw(diag.Errorf(e.Pos, "to_i128 takes an int or a u64, found %s", x.kind).
				Note("use to_int first to truncate toward zero"))
		}
		if x.wide == "i128" {
			errf(e.Pos, "to_i128 takes an int or a u64, and this is already an i128")
		}
		if x.wide == "" && !x.i.IsInt64() && !x.i.IsUint64() {
			errf(e.Pos, "%s is too large for an int, and to_i128 takes one; convert the parts instead", x.i)
		}
		x.wide = "i128"
		return x, true
	case "to_float", "to_f32":
		w32 := e.Name == "to_f32"
		if !isFloat {
			if w32 {
				f, _ := new(big.Float).SetInt(x.i).Float32()
				x.f = float64(f)
			} else {
				x.f, _ = new(big.Float).SetInt(x.i).Float64()
			}
		}
		return finite(e, constVal{kind: floatName(w32), f: x.f}), true
	}
	if isFloat { // truncated, as at run time, where it saturates
		i, _ := big.NewFloat(x.f).Int(nil)
		if !i.IsInt64() {
			errf(e.Pos, "%s is too large for an int", static.FormatFloat(x.f))
		}
		x = constVal{kind: "int", i: i}
	}
	if e.Name == "to_u64" {
		x.wide = "u64"
		if !x.i.IsUint64() {
			errf(e.Pos, "%s is not a u64: the range is 0..%d", x.i, uint64(math.MaxUint64))
		}
	} else {
		x.wide = ""
	}
	return x, true
}

// finite rounds v to its width and rejects an infinity or a NaN.
func finite(e syntax.Expr, v constVal) constVal {
	if v.kind == "f32" {
		v.f = float64(float32(v.f))
	}
	if math.IsInf(v.f, 0) || math.IsNaN(v.f) {
		throw(diag.Errorf(e.Info().Pos, "'%s' is %s, not a finite %s", srcText(e), static.FormatFloat(v.f), v.kind).
			Note("a constant float is a finite number"))
	}
	return v
}

func (c *constEnv) binary(e *syntax.BinE, l, r constVal) constVal {
	if l.kind != r.kind {
		err := diag.Errorf(e.Pos, "'%s' on %s and %s", e.Sym(), l.name(), r.name())
		switch {
		case l.kind == "int" && r.kind == "float", l.kind == "float" && r.kind == "int":
			err.Note("ints and floats do not mix: write the int as a float, like 2.0, or convert it with to_float(...)")
		case l.kind == "int" && r.kind == "f32", l.kind == "f32" && r.kind == "int":
			err.Note("ints and floats do not mix: write the int as an f32, like 2.0f32, or convert it with to_f32(...)")
		case l.kind == "float" && r.kind == "f32", l.kind == "f32" && r.kind == "float":
			err.Note("f32 and float do not mix: write the literal with the suffix f32, or convert with to_f32(...) or to_float(...)")
		}
		throw(err)
	}
	if l.kind == "int" && l.wide != r.wide && (l.wide == "i128" || r.wide == "i128") && l.wide != "" && r.wide != "" {
		throw(diag.Errorf(e.Pos, "'%s' on %s and %s", e.Op, l.name(), r.name()).Note("convert the u64 with to_i128(...)"))
	}
	bad := func() constVal {
		errf(e.Pos, "'%s' does not apply to %s in a constant", e.Sym(), aType(l.kind))
		return constVal{}
	}
	if e.Iff && l.kind != "bool" {
		return bad()
	}
	compare := func(cmp int) constVal {
		v := constVal{kind: "bool"}
		switch e.Op {
		case "==":
			v.b = cmp == 0
		case "!=":
			v.b = cmp != 0
		case "<":
			v.b = cmp < 0
		case "<=":
			v.b = cmp <= 0
		case ">":
			v.b = cmp > 0
		case ">=":
			v.b = cmp >= 0
		default:
			return bad()
		}
		return v
	}
	switch l.kind {
	case "bool":
		switch e.Op {
		case "&&":
			return constVal{kind: "bool", b: l.b && r.b}
		case "||":
			return constVal{kind: "bool", b: l.b || r.b}
		case "==":
			return constVal{kind: "bool", b: l.b == r.b}
		case "!=":
			return constVal{kind: "bool", b: l.b != r.b}
		}
		return bad()
	case "float", "f32":
		v := constVal{kind: l.kind}
		switch e.Op {
		case "+":
			v.f = l.f + r.f
		case "-":
			v.f = l.f - r.f
		case "*":
			v.f = l.f * r.f
		case "/":
			v.f = l.f / r.f
		case "%":
			v.f = math.Mod(l.f, r.f) // C's fmod: exact
		default:
			switch {
			case l.f < r.f:
				return compare(-1)
			case l.f > r.f:
				return compare(1)
			}
			return compare(0)
		}
		return finite(e, v) // an f32 is rounded twice, which + - * / survive
	case "int":
		v := constVal{kind: "int", i: new(big.Int), wide: l.wide}
		if v.wide == "" {
			v.wide = r.wide
		}
		if v.wide == "i128" && static.BitOps[e.Op] {
			errf(e.Pos, "'%s' does not take i128 values: an i128 has no bit operators", e.Op)
		}
		switch e.Op {
		case "+":
			v.i.Add(l.i, r.i)
		case "-":
			v.i.Sub(l.i, r.i)
		case "*":
			v.i.Mul(l.i, r.i)
		case "/", "%":
			if r.i.Sign() == 0 {
				errf(e.Pos, "division by zero in a constant")
			}
			if e.Op == "/" {
				v.i.Quo(l.i, r.i)
			} else {
				v.i.Rem(l.i, r.i)
			}
		case "&":
			v.i.And(l.i, r.i)
		case "|":
			v.i.Or(l.i, r.i)
		case "^":
			v.i.Xor(l.i, r.i)
		case "<<", ">>", ">>>":
			if !r.i.IsInt64() || r.i.Int64() < 0 || r.i.Int64() > 63 {
				errf(e.R.Info().Pos, "the shift amount %s is out of range (0..63)", r.i)
			}
			k := uint(r.i.Int64())
			switch v.wide = l.wide; {
			case e.Op == "<<":
				v.i.Lsh(l.i, k)
			case e.Op == ">>" || k == 0:
				v.i.Rsh(l.i, k)
			default: // the low 64 bits, shifted as unsigned
				v.i.Rsh(v.i.Mod(l.i, new(big.Int).Lsh(big.NewInt(1), 64)), k)
			}
		default:
			return compare(l.i.Cmp(r.i))
		}
		return v
	}
	return bad()
}

// misuses reports constants that are bound again, assigned, called or
// used as patterns: substitution would not see those places.
func (c *constEnv) misuses(prog *syntax.Program, guard func(func())) {
	bind := func(name string, pos diag.Pos) {
		d := c.visible(name, pos.File)
		if d == nil {
			return
		}
		guard(func() {
			throw(diag.Errorf(pos, "'%s' is a constant, so it cannot name anything else here", name).
				Note("it is declared at %s; pick another name", lineRef(pos, d.decl.Pos)))
		})
	}
	statics := func(sps []syntax.StaticParam) {
		for _, sp := range sps {
			bind(sp.Name, sp.Pos)
		}
	}
	fields := func(fds []syntax.FieldDecl) {
		for _, fd := range fds {
			bind(fd.Name, fd.Pos)
		}
	}
	use := func(name string, pos diag.Pos, format string, note string) {
		if c.visible(name, pos.File) != nil {
			guard(func() { throw(diag.Errorf(pos, format, name).Note("%s", note)) })
		}
	}
	exprs := func(x syntax.Expr) {
		switch x := x.(type) {
		case *syntax.CallE:
			use(x.Name, x.Pos, "'%s' is a constant, not a function", "write it without parentheses")
		case *syntax.MatchE:
			for _, a := range x.Arms {
				use(a.Variant, a.Pos, "'%s' is a constant, not a variant", "a 'match' arm names a variant; to compare with a constant, use 'if' and '=='")
			}
		case *syntax.BlockE:
			for _, s := range x.Stmts {
				switch s := s.(type) {
				case *syntax.AssignS:
					use(s.Name, s.Pos, "'%s' is a constant: it cannot be assigned", "declare a 'var' for a value that changes")
				case *syntax.RevealS:
					use(s.Fn.Name, s.Fn.Pos, "'%s' is a constant, not an opaque spec fn", "its value is always known")
				}
			}
		}
	}
	for _, ed := range prog.Enums {
		statics(ed.TypeParams)
		statics(ed.Params)
		for _, v := range ed.Variants {
			fields(v.Fields)
		}
	}
	for _, td := range prog.Types {
		statics(td.TypeParams)
		statics(td.Params)
		fields(td.Fields)
	}
	for _, it := range prog.Items {
		if it.Impl != nil {
			statics(it.Impl.TypeParams)
		}
	}
	for _, d := range withTraitMethods(prog) {
		syntax.Binders(d, bind)
		syntax.VisitTypes(d, func(t syntax.TypeExpr) {
			if f, ok := t.(*syntax.TFn); ok {
				for _, p := range f.Params {
					bind(p.Name, p.Pos)
				}
				if f.Ret != nil {
					for _, n := range f.Ret.Names {
						bind(n, f.Pos)
					}
				}
			}
		})
		for _, es := range [][]syntax.Expr{d.Requires, d.Ensures, d.Decreases, {d.Body}} {
			for _, e := range es {
				syntax.Walk(e, exprs)
			}
		}
	}
}
