package check

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// fail is a structural error in flight. opaque marks an error that
// only says a static expression names something with no static
// meaning at this instance of a generic (opaque.go).
type fail struct {
	err    *diag.Error
	isText bool // set with opaque: a text, whose bytes have no static value here
	opaque bool
}

func throw(e *diag.Error) { panic(fail{err: e}) }
func errf(p diag.Pos, format string, args ...any) {
	throw(diag.Errorf(p, format, args...))
}

// sym is what a name means inside a static expression.
type sym struct {
	c       *checker    // the answer to checkerKey (spec.go)
	spec    *SpecDef    // set if the name is a spec fn
	extern  bool        // set if the name is an extern fn (never static)
	term    static.Term // int/bool value
	arrLen  static.Term // set if the name is an array
	arrData static.Term // its contents, for int/bool elements
	other   string      // non-nil description if unusable statically
	// chanLeft is the count of a counted channel endpoint, len(tx).
	chanLeft static.Term
	// idx maps the declared index names of an indexed enum value to
	// their terms: 'cur.n' for a 'cur: list(n)'.
	idx map[string]static.Term
	// payload maps the scalar payloads of a generic enum instance to
	// their promoted indices ('o.value' of an option[int]); opaqueIdx
	// names the payloads typed by a type parameter that have none there
	// (enum.go: payloadIdx).
	payload   map[string]static.Term
	opaqueIdx map[string]bool
	// fields maps the fields of a record value that hold int/bool arrays
	// (or records with such arrays) to what they mean: 'p.items' is the
	// contents of the array, 'b.book.limits' a nested one (see recSlots).
	fields map[string]sym
	// opaque: an array whose contents are not tracked (its elements
	// are not int or bool); opaqueVal: a value of an archetype type, a whole record or a str.
	// In an instance of a generic, a clause that needs either is
	// dropped (opaque.go).
	opaque, opaqueVal bool
	// isText is set with opaque on a text held by a record.
	isText bool
	// call converts a call of a runtime function that has a static
	// meaning: the standard hash (hashspec.go).
	call func(e *syntax.CallE, look lookupFn, implicit implicitFn) static.Term
	// rows: an array of arrays or texts (rows.go). Its arrData is the
	// rows' lengths, reachable only as len(a[i]), unless grid is set:
	// then it is the rows' contents (two-dimensional), usable as such.
	// cells: the rows' contents say all of them (rowSym).
	rows, grid, cells bool
	// tup: the parts of a tuple, named t.0, t.1 (tuples.go).
	tup []sym
	// whole: the value of an extern struct, as arrays store it
	// (structarr.go: only where a whole struct may stand).
	whole static.Term
	// structOf: an extern struct in a record's field or a payload is of
	// this sort (0: not one); wholeAt puts its value together from fields.
	structOf static.Sort
	// variants: a payload field name that several variants of an enum
	// declare, so 'c.f' must name one: 'c.V.f' (payloadSyms).
	variants []string
	// why explains, for a record or enum value, why the path of fields
	// and payloads below it has no static meaning (untracked.go).
	why func(e syntax.Expr, parts []string) *diag.Error
	// val: the whole value of a record or payload enum, for '==', '<'
	// and same_value between two of them (valueeq.go).
	val Ty
}

// someField names a part of a record or struct that has a static value,
// for messages ("" if there is none).
func someField(s sym) string {
	var names []string
	for n, t := range s.idx {
		if t != nil {
			names = append(names, n)
		}
	}
	for n, f := range s.fields {
		if f.term != nil {
			names = append(names, n)
		}
	}
	sort.Strings(names)
	if len(names) == 0 {
		return ""
	}
	return names[0]
}

type lookupFn func(name string) (sym, bool)

// implicitFn introduces an unbound name of the given sort.
type implicitFn func(name string, pos diag.Pos, s static.Sort) static.Term

// convElem converts a[i], which may be a whole struct (structarr.go).
func convElem(e *syntax.IndexE, look lookupFn, implicit implicitFn) static.Term {
	arr := conv(e.Arr, look, implicit)
	if !arr.Sort().IsArray() && !arr.Sort().Is2D() {
		errf(e.Arr.Info().Pos, "only arrays of int, bool, float, an extern struct or a simple enum can be indexed in a static expression")
	}
	i := coerceTo(conv(e.Idx, look, implicit), static.SInt, look)
	wantSort(e.Idx, i, static.SInt)
	if arr.Sort().Is2D() {
		return static.RowCells(static.Select(arr, i)) // rows.go
	}
	return static.Select(arr, i)
}

// convAt is conv for a position that expects sort s, so that an
// unbound name there is introduced with that sort.
func convAt(e syntax.Expr, look lookupFn, implicit implicitFn, s static.Sort) static.Term {
	if v, ok := e.(*syntax.VarE); ok && implicit != nil {
		if _, known := look(v.Name); !known {
			return implicit(v.Name, v.Pos, s)
		}
	}
	t := coerceTo(conv(e, look, implicit), s, look) // boolint.go
	if s == static.SReal {
		t, _ = asReal(e, t)
	}
	wantSort(e, t, s)
	return t
}

// intLit is the value of an integer literal.
func intLit(e *syntax.IntE) static.Term {
	if e.Big != "" {
		v, _ := new(big.Int).SetString(e.Big, 10)
		return static.BigInt(v)
	}
	if e.Wide { // 2^63 .. 2^64 - 1 (u64.go)
		return static.Big(uint64(e.Val))
	}
	return static.Int(e.Val)
}

// conv translates a surface expression into a static term.
func conv(e syntax.Expr, look lookupFn, implicit implicitFn) static.Term {
	switch e := e.(type) {
	case *syntax.IntE:
		return intLit(e)
	case *syntax.BoolE:
		return static.Bool(e.Val)
	case *syntax.FloatE:
		if e.F32 {
			return static.F32(float32(e.Val), e.Text)
		}
		return static.Float(e.Val, e.Text)
	case *syntax.TryE:
		if e.Bad != nil {
			throw(e.Bad)
		}
		errf(e.Pos, "'?' cannot be used in a static (compile-time) position")
	case *syntax.VarE:
		if s, ok := look(e.Name); ok {
			switch {
			case s.term != nil:
				return s.term
			case s.rows && !s.grid:
				throwIf(true, rowsStatic(e.Pos, e.Name)) // opaque: dropped in an instance
			case s.arrData != nil:
				return s.arrData // the contents, e.g. for sorted(a) or a == old(a)
			case s.isText:
				throwIf(true, fieldBytes(e.Pos, e.Name, "len("+e.Name+")"))
			case s.arrLen != nil || s.opaque:
				throwIf(s.opaque, diag.Errorf(e.Pos, "'%s' is an array; in a static expression write len(%s) for its length", e.Name, e.Name))
			case s.chanLeft != nil:
				errf(e.Pos, "'%s' is a counted channel endpoint; in a static expression write len(%s) for the messages it has left", e.Name, e.Name)
			case s.other == "float" || s.other == "f32":
				throwIf(true, diag.Errorf(e.Pos, "'%s' is a float without a static value here", e.Name))
			default:
				err := diag.Errorf(e.Pos, "'%s' (%s) cannot appear in a static expression", e.Name, s.other)
				if f := someField(s); f != "" {
					err.Note("name the parts, as in '%s.%s': in contracts a whole record or struct is only compared with another named value ('==', '!=', '<', same_value)", e.Name, f)
				}
				throwIf(s.opaqueVal, err)
			}
		}
		if implicit != nil {
			return implicit(e.Name, e.Pos, static.SInt)
		}
		errf(e.Pos, "unknown name '%s' in static expression", e.Name)
	case *syntax.UnE:
		x := conv(e.X, look, implicit)
		if e.Op == "~" {
			wantSort(e.X, x, static.SInt)
			return static.BitNot(x)
		}
		if e.Op == "-" && static.IsFloatSort(x.Sort()) {
			return static.FCall("fneg", x)
		}
		if e.Op == "-" && x.Sort() == static.SReal {
			return static.Neg(x)
		}
		if e.Op == "-" {
			wantSort(e.X, x, static.SInt)
			return static.Neg(x)
		}
		wantSort(e.X, x, static.SBool)
		return static.Not(x)
	case *syntax.BinE:
		if e.Iff {
			side := func(x syntax.Expr) static.Term {
				t := conv(x, look, implicit)
				if t.Sort() != static.SBool {
					throw(noCond(x, "'"+srcText(x)+"' is not one"))
				}
				return t
			}
			l := side(e.L)
			return static.Eq(l, side(e.R))
		}
		if t, ok := convValueOp(e, look); ok {
			return t // two whole records or enums (valueeq.go)
		}
		if e.Op == "==" || e.Op == "!=" {
			if t := sameRow(e, e.L, e.R, e.Known, look, implicit); t != nil { // rows.go
				if e.Op == "!=" {
					t = static.Not(t)
				}
				return t
			}
		}
		l := conv(e.L, look, implicit)
		r := conv(e.R, look, implicit)
		if l.Sort() == static.SReal || r.Sort() == static.SReal {
			switch e.Op {
			case "&&", "||", "==>":
			default:
				return realOp(e, l, r) // real.go
			}
		}
		if static.IsFloatSort(l.Sort()) || static.IsFloatSort(r.Sort()) {
			switch e.Op {
			case "&&", "||", "==>":
			default:
				return convFloat(e, l, r) // float.go
			}
		}
		switch e.Op {
		case "+", "-", "*":
			wantSort(e.L, l, static.SInt)
			wantSort(e.R, r, static.SInt)
			return static.Bin(e.Op, l, r)
		case "/", "%":
			wantSort(e.L, l, static.SInt)
			wantSort(e.R, r, static.SInt)
			if e.Op == "/" {
				return TruncDiv(l, r)
			}
			return TruncMod(l, r)
		case "<", "<=", ">", ">=":
			wantSort(e.L, l, static.SInt)
			wantSort(e.R, r, static.SInt)
			return static.Bin(e.Op, l, r)
		case "&", "|", "^", "<<", ">>", ">>>":
			wantSort(e.L, l, static.SInt)
			wantSort(e.R, r, static.SInt)
			return static.BitBin(e.Op, l, r) // a shift amount outside 0..63 has no meaning here
		case "==", "!=":
			l, r = coerceTo(l, r.Sort(), look), coerceTo(r, l.Sort(), look) // boolint.go
			if l.Sort() != r.Sort() {
				errf(e.Pos, "cannot compare %s with %s", l.Sort(), r.Sort())
			}
			if k, _ := look(checkerKey); k.c != nil && !e.Known && writtenInside(l.Sort()) {
				wholeRows(e, e.L, l.Sort(), look, implicit) // rows.go
			}
			if e.Op == "==" {
				return static.Eq(l, r)
			}
			return static.Bin("distinct", l, r)
		case "&&", "||", "==>":
			wantSort(e.L, l, static.SBool)
			wantSort(e.R, r, static.SBool)
			switch e.Op {
			case "&&":
				return static.And(l, r)
			case "==>":
				return static.Implies(l, r)
			}
			return static.Bin("or", l, r)
		}
	case *syntax.QuantE:
		return quant(e, look, implicit)
	case *syntax.FieldE:
		if t, ok := tupPartStatic(e, look); ok {
			return t // t.0: a part of a tuple (tuples.go)
		}
		if t, ok := convElemField(e, look, implicit); ok {
			return t // p[k].x: a field of an array's element (structarr.go)
		}
		// p.items: the contents of an array inside a record.
		if f, ok := convField(e, look, false); ok {
			if f.term != nil {
				return f.term // p.x: the value of a float field (floatslot.go)
			}
			noRows(f, e.Pos, describe(e))
			return contentsOf(f, e, describe(e))
		}
		// v.n: the index n of an enum value, e.g. the length of a list
		// var in a loop invariant.
		if v, ok := e.X.(*syntax.VarE); ok {
			if s, ok := look(v.Name); ok && (s.idx != nil || s.payload != nil || s.opaqueIdx != nil || s.why != nil) {
				if t, ok := s.idx[e.Field]; ok {
					return t
				}
				if t, ok := s.payload[e.Field]; ok {
					return t
				}
				if s.opaqueIdx[e.Field] {
					throwIf(true, diag.Errorf(e.Pos, "'%s.%s' is a payload with no static value here: only int, bool, float and simple-enum payloads can be named in a static expression", v.Name, e.Field))
				}
				if s.why != nil {
					throw(s.why(e, []string{e.Field}))
				}
				names := make([]string, 0, len(s.idx))
				for n := range s.idx {
					names = append(names, n)
				}
				for n := range s.payload {
					names = append(names, n)
				}
				sort.Strings(names)
				errf(e.Pos, "'%s' has no index '%s' (its indices: %s)", v.Name, e.Field, strings.Join(names, ", "))
			}
		}
		errf(e.Pos, "in a static expression, '.%s' names an index of an enum or record variable, like 'cur.n' for 'cur: list(n)'", e.Field)
	case *syntax.IndexE:
		t := convElem(e, look, implicit)
		if t.Sort().IsStruct() {
			wholeStruct(e, t.Sort()) // structarr.go
		}
		return t
	case *syntax.UpdE:
		arr := conv(e.Arr, look, implicit)
		if arr.Sort().Is2D() {
			i := coerceTo(conv(e.Idx, look, implicit), static.SInt, look)
			wantSort(e.Idx, i, static.SInt)
			v, _ := rowTerm(e.Val, look, implicit)
			if v == nil || v.Sort() != static.ElemOf(arr.Sort()) {
				throwIf(true, diag.Errorf(e.Val.Info().Pos, "the elements of '%s' are arrays: this value must be one of the same kind, whose length is known", srcText(e.Arr)))
			}
			return static.Store(arr, i, v)
		}
		if !arr.Sort().IsArray() {
			errf(e.Arr.Info().Pos, "only the contents of an int, bool, float, struct or simple-enum array can be updated with [i := v]")
		}
		i := coerceTo(conv(e.Idx, look, implicit), static.SInt, look)
		wantSort(e.Idx, i, static.SInt)
		v := coerceTo(convWhole(e.Val, look, implicit), static.ElemOf(arr.Sort()), look)
		if el := static.ElemOf(arr.Sort()); v.Sort() != el && (el.IsStruct() || v.Sort().IsStruct() || static.IsFloatSort(el) || static.IsFloatSort(v.Sort())) {
			errf(e.Val.Info().Pos, "the elements of '%s' are of type %s, and this value is of type %s", srcText(e.Arr), el, v.Sort())
		} else {
			wantSort(e.Val, v, el)
		}
		return static.Store(arr, i, v)
	case *syntax.SliceE:
		arr := conv(e.Arr, look, implicit)
		if !arr.Sort().IsArray() {
			errf(e.Arr.Info().Pos, "only the contents of an int, bool, float or simple-enum array can be sliced with [i..j]")
		}
		lo := conv(e.Lo, look, implicit)
		wantSort(e.Lo, lo, static.SInt)
		hi := conv(e.Hi, look, implicit)
		wantSort(e.Hi, hi, static.SInt)
		return static.Seg(arr, lo, hi)
	case *syntax.CallE:
		if e.Name == "old" && len(e.Args) == 1 {
			if v, ok := e.Args[0].(*syntax.VarE); ok {
				if s, ok := look("old " + v.Name); ok {
					noRows(s, e.Pos, "old("+v.Name+")")
					if s.arrData == nil {
						throwIf(s.opaque, diag.Errorf(e.Pos, "old(%s): the contents of '%s' are not tracked (only int, bool, float and simple-enum arrays have contents)", v.Name, v.Name))
					}
					return s.arrData
				}
			}
			if fe, ok := e.Args[0].(*syntax.FieldE); ok {
				if s, ok := tupPartAs(fe, look, "old "); ok {
					// old(p.1): a part of a borrowed tuple on entry (tuples.go)
					if s.term != nil {
						return s.term
					}
					if s.arrData != nil {
						return s.arrData
					}
				}
			}
			if f, ok := convField(e.Args[0], look, true); ok {
				if f.term != nil {
					return f.term // old(p.x): a float field on entry
				}
				noRows(f, e.Pos, "old("+describe(e.Args[0])+")")
				return contentsOf(f, e.Args[0], "old("+describe(e.Args[0])+")") // old(p.items), for a borrowed record p
			}
			errf(e.Pos, "old(...) is only allowed in 'ensures', on a borrowed array parameter")
		}
		if e.Name == "len" && len(e.Args) == 1 {
			if t, ok := rowLenStatic(e.Args[0], look, implicit); ok {
				return t // len(a[i]) of an array of arrays (rows.go)
			}
			if fe, ok := e.Args[0].(*syntax.FieldE); ok {
				if s, ok := tupPart(fe, look); ok && s.arrLen != nil {
					return s.arrLen // len(t.1): an array part of a tuple (tuples.go)
				}
			}
			if v, ok := e.Args[0].(*syntax.VarE); ok {
				if s, ok := look(v.Name); ok && s.arrLen != nil {
					return s.arrLen
				}
				if s, ok := look(v.Name); ok && s.chanLeft != nil {
					return s.chanLeft // the messages a counted endpoint has left
				}
			}
			f, ok := elemField(e.Args[0], look, implicit) // len(a[k].name) (structarr.go)
			if !ok || f.term != nil {
				f, ok = convField(e.Args[0], look, false)
			}
			if ok {
				if f.arrLen == nil {
					throwIf(true, diag.Errorf(e.Pos, "the length of '%s' is not known here: no index holds it", describe(e.Args[0])).
						Note("write the length as an index of the type that holds the array, like 'enum held(n) { Boxed(b: box(n)) }' or 'items: arr(int, n)'"))
				}
				return f.arrLen
			}
			// Opaque: in an instance of a generic, len(x) of a value that
			// is an array or a text at some T (len(o.value), len(a[i])) and
			// a scalar at this one drops the clause (opaque.go).
			throwIf(true, diag.Errorf(e.Pos, "len(...) in a static expression needs an array or a counted channel endpoint"))
		}
		if e.Name == "arg_count" && len(e.Args) == 0 {
			if _, user := look(e.Name); !user {
				return argcVar // the same value as at runtime
			}
		}
		if t, ok := fixedStatic(e, look, implicit); ok { // fixed.go
			return t
		}
		if t, ok := u64Static(e, look, implicit); ok { // u64.go
			return t
		}
		if e.Name == "same_value" {
			return convSameValue(e, look, implicit) // samevalue.go
		}
		if e.Name == "real" {
			return convReal(e, look, implicit) // real.go
		}
		if static.FloatCalls[e.Name] || isFloatConst(e.Name) {
			if _, user := look(e.Name); !user {
				return convFloatCall(e, look, implicit) // float.go
			}
		}
		if s, ok := look(e.Name); ok && s.spec != nil {
			return specCall(e, s.spec, look, implicit)
		}
		if s, ok := look(e.Name); ok && s.call != nil {
			return s.call(e, look, implicit)
		}
		if s, ok := look(e.Name); ok && s.extern {
			throw(diag.Errorf(e.Pos, "the extern fn '%s' cannot be called in a static expression", e.Name).
				Note("C code runs only at run time; specifications use 'spec fn's (declare an uninterpreted 'spec fn' and relate it to the extern fn's result in its 'ensures')"))
		}
		errf(e.Pos, "'%s' cannot be called in a static expression (only len(a) and 'spec fn's)", e.Name)
	case *syntax.IfE:
		c := conv(e.Cond, look, implicit)
		wantSort(e.Cond, c, static.SBool)
		th := blockValue(e.Then)
		el := blockValue(e.Else)
		if th == nil || el == nil {
			errf(e.Pos, "a static 'if' needs a value in both branches")
		}
		a := conv(th, look, implicit)
		b := conv(el, look, implicit)
		if a.Sort() == static.SReal {
			b, _ = asReal(el, b) // a literal beside a real
		} else if b.Sort() == static.SReal {
			a, _ = asReal(th, a)
		}
		if a.Sort() != b.Sort() {
			errf(e.Pos, "branches of static 'if' have different sorts")
		}
		return static.Ite(c, a, b)
	}
	errf(e.Info().Pos, "this expression is not allowed in a static (compile-time) position")
	return nil
}

// fieldBytes is the error for the bytes of a text that the type holding it
// does not record: one in a variant's payload. length is how to write its
// length, if that is known.
func fieldBytes(pos diag.Pos, name, length string) *diag.Error {
	err := diag.Errorf(pos, "the text '%s' cannot be named here: the type that holds it records neither its bytes nor its length", name)
	if length != "" {
		err = diag.Errorf(pos, "the bytes of the text '%s' cannot be named here: the type that holds it does not record them", name).
			Note("its length is known: %s", length)
	}
	return err.Note("proofs know a text that a variable or a record's field holds, not one that a variant of an enum holds ('Named(t: text)')").
		Note("take the value apart with 'match' and speak of the text that the arm names, or let the variant hold a record with the text in a field")
}

// contentsOf is the contents of the array f, the field place e shown as
// name; an array known by its length only is an error.
func contentsOf(f sym, e syntax.Expr, name string) static.Term {
	if f.arrData == nil && f.isText {
		throwIf(true, fieldBytes(e.Info().Pos, name, "len("+describe(e)+")"))
	}
	if f.arrData == nil {
		throwIf(true, diag.Errorf(e.Info().Pos, "the contents of '%s' are not tracked (only int, bool, float and simple-enum arrays have contents)", name).
			Note("its length is known: len(%s)", describe(e)))
	}
	return f.arrData
}

func blockValue(e syntax.Expr) syntax.Expr {
	switch b := e.(type) {
	case *syntax.BlockE:
		if len(b.Stmts) == 0 {
			return b.Result
		}
		return nil
	case nil:
		return nil
	}
	return e
}

func wantSort(e syntax.Expr, t static.Term, s static.Sort) {
	if t.Sort() != s {
		if s == static.SReal {
			throw(wantReal(e, "expected a real here", t.Sort().String()))
		}
		if t.Sort() == static.SReal {
			errf(e.Info().Pos, "expected a static %s here, found the real '%s'", s, srcText(e))
		}
		if static.IsFloatSort(t.Sort()) {
			throw(floatStatic(e.Info().Pos, "'"+srcText(e)+"' is a float"))
		}
		errf(e.Info().Pos, "expected a static %s here, found %s", s, t.Sort())
	}
}

// elemOf elaborates an array element type: plain int, bool, str or
// an enum, without indices.
func (c *checker) elemOf(t syntax.TypeExpr) Elem {
	switch t := t.(type) {
	case *syntax.TInt:
		if t.Idx == nil {
			return Elem{Kind: syntax.RInt}
		}
	case *syntax.TNat:
		if t.Fixed != "" { // stored in that width
			return Elem{Kind: syntax.RInt, Name: t.Fixed}
		}
	case *syntax.TBool:
		if t.Idx == nil {
			return Elem{Kind: syntax.RBool}
		}
	case *syntax.TStr:
		return Elem{Kind: syntax.RStr}
	case *syntax.TFloat:
		return floatElem(t.W32)
	case *syntax.TU64:
		return u64Elem
	case *syntax.TI128:
		return i128Elem
	case *syntax.TFn:
		ft := c.fnType(t)
		if ft.lin() {
			errf(t.Pos, "a channel message cannot be an array of linear function values (send each one)")
		}
		return Elem{Kind: syntax.RFn, Name: ft.key}
	case *syntax.TNamed:
		if ed, ok := c.enums.get(t.Name); ok && len(t.Args) == 0 {
			if ed.Linear {
				errf(t.Pos, "a channel message cannot be an array of the linear enum '%s' in this version (send each element, or a record holding them)", t.Name)
			}
			return Elem{Kind: syntax.REnum, Name: t.Name}
		}
		if _, ok := c.recs.get(t.Name); ok {
			errf(t.Pos, "a channel message cannot be an array of records in this version (send each record)")
		}
		if t.Name == "text" {
			errf(t.Pos, "a channel message cannot be an array of texts in this version (send each text)")
		}
	case *syntax.TArr: // arrElemOf takes arrays of arrays; only channels get here
		errf(t.Pos, "a channel message cannot be an array of arrays in this version (send each row)")
	}
	throw(diag.Errorf(t.TPos(), "array elements are int, bool, float, str, a fixed-width int (u8, ..., i32), an enum, a record, text, an array or a function type, written without indices").
		Note("an array cannot hold channels or files; it holds arrays without a length (arr(arr(int), n)) and records"))
	return Elem{}
}

// arrElemOf elaborates the element type of an array: what elemOf
// allows, and also linear enums, records and texts (without indices).
// Such arrays never copy an element (see Elem): they start empty
// (arr_empty) and grow with arr_push, or, for a linear enum, start
// from arr_new(n, V) with a variant V without fields.
func (c *checker) arrElemOf(t syntax.TypeExpr) Elem {
	if tt, ok := t.(*syntax.TTuple); ok {
		return c.tupElemOf(tt) // tuparr.go
	}
	if f, ok := t.(*syntax.TFn); ok {
		// A function value: copyable ones are like ints, linear ones like
		// records (arr_empty, arr_push, read in place).
		return Elem{Kind: syntax.RFn, Name: c.fnType(f).key}
	}
	if a, ok := t.(*syntax.TArr); ok {
		// An array of arrays (rows.go): rows of any array element, linear
		// ones (texts, records, linear enums, trait objects, rows) too.
		if a.Len != nil {
			throw(diag.Errorf(a.Pos, "array elements are written without indices: arr(arr(%s), n)", syntax.TypeString(a.Elem)).
				Note("each row has a length of its own; len(a[i]) reads it"))
		}
		in := c.arrElemOf(a.Elem)
		if in.Kind == syntax.RFn {
			throw(diag.Errorf(a.Pos, "an array of arrays cannot hold rows of function values").
				Note("put the inner arrays in records, and hold an array of records"))
		}
		return rowItem(in)
	}
	if n, ok := t.(*syntax.TNamed); ok && syntax.IsDyn(n.Name) {
		// A trait object is a linear element, like a linear enum: arrays of
		// them are built with arr_empty and arr_push.
		return Elem{Kind: syntax.REnum, Name: c.dynType(c.resolveType(n).(*syntax.TNamed))}
	}
	if n, ok := t.(*syntax.TNamed); ok {
		ed, isEnum := c.enums.get(n.Name)
		_, isRec := c.recs.get(n.Name)
		if (isEnum && ed != nil && ed.Linear) || isRec || n.Name == "text" {
			if len(n.Args) > 0 {
				throw(diag.Errorf(n.Pos, "array elements are written without indices: arr(%s, n)", n.Name).
					Note("each element has some indices of its own; a read or a 'match' learns them, with the type's invariant"))
			}
			switch {
			case n.Name == "text":
				return textItem
			case isRec:
				return Elem{Kind: syntax.RRec, Name: n.Name}
			}
			return Elem{Kind: syntax.REnum, Name: n.Name}
		}
	}
	return c.elemOf(t)
}

func (c *checker) freshVar(display string, s static.Sort) *static.Var {
	n := c.counter.Add(1)
	base := display
	clean := []byte{}
	for i := 0; i < len(base); i++ {
		ch := base[i]
		if ch == '_' || (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9') {
			clean = append(clean, ch)
		}
	}
	if len(clean) == 0 || (clean[0] >= '0' && clean[0] <= '9') {
		clean = append([]byte("t"), clean...)
	}
	return &static.Var{ID: fmt.Sprintf("%s_%d", clean, n), Display: display, S: s}
}

// elabSig elaborates d's signature; any error is thrown.
func (c *checker) elabSig(d *syntax.FnDecl, index int) *Sig {
	s := c.elabSigPartial(d, index)
	if s.Partial != nil {
		panic(fail{err: s.Partial.errs[0]})
	}
	return s
}

// clause runs f on one 'requires', 'ensures' or 'decreases' clause. An
// error in it is recorded in s.Partial instead of thrown, so the rest of
// the signature, the body and the callers are still checked; it reports
// whether f succeeded.
func (s *Sig) clause(f func()) (ok bool) {
	defer func() {
		if r := recover(); r != nil {
			fl, isFail := r.(fail)
			if !isFail {
				panic(r)
			}
			if s.Partial == nil {
				s.Partial = &partialSig{}
			}
			// After an error in a parameter or result type the clauses
			// may fail only because of it: drop them without a message.
			if !s.Partial.types {
				s.Partial.errs = append(s.Partial.errs, fl.err)
			}
			ok = false
		}
	}()
	f()
	return true
}

// badType records the error of a parameter or result type that did not
// resolve; later clause errors are then dropped as cascades.
func (s *Sig) badType(err *diag.Error) {
	if s.Partial == nil {
		s.Partial = &partialSig{}
	}
	s.Partial.errs = append(s.Partial.errs, err)
	s.Partial.types = true
}

// tryFail runs f and returns the error it throws, if any.
func (c *checker) tryFail(f func()) (err *diag.Error) {
	defer func() {
		if r := recover(); r != nil {
			fl, ok := r.(fail)
			if !ok {
				panic(r)
			}
			err = fl.err
		}
	}()
	f()
	return nil
}

// poisonClause records, for a dropped 'requires', the statics it may
// speak about: those of the names it mentions (a parameter's own index,
// or the indices of its type).
func (s *Sig) poisonClause(e syntax.Expr) {
	vars := map[string]*static.Var{}
	walkExpr(e, func(x syntax.Expr) {
		v, ok := x.(*syntax.VarE)
		if !ok {
			return
		}
		if sv := s.Names[v.Name]; sv != nil {
			vars[sv.ID] = sv
		}
		for _, p := range s.Params {
			if p.Name != v.Name {
				continue
			}
			ts := indexTerms(p.Ty)
			if a, ok := p.Ty.(TyArr); ok && a.Data != nil {
				ts = append(ts, a.Data)
			}
			for _, t := range ts {
				if t != nil {
					static.FreeVars(t, vars)
				}
			}
		}
	})
	for _, v := range vars {
		s.Partial.req = append(s.Partial.req, v)
	}
	sort.Slice(s.Partial.req, func(i, j int) bool { return static.IDLess(s.Partial.req[i].ID, s.Partial.req[j].ID) })
}

// resultNamedNote explains an unknown 'result' in the 'ensures' of a
// function whose results have names: they are what 'ensures' uses.
func resultNamedNote(err *diag.Error, d *syntax.FnDecl) {
	if d.Ret == nil {
		return
	}
	var names []string
	for _, n := range d.Ret.Names {
		if n != "" {
			names = append(names, "'"+n+"'")
		}
	}
	switch {
	case len(names) == 1 && len(d.Ret.Tys) == 1:
		err.Note("the result is named %s here: write %s for it ('result' names only an unnamed result)", names[0], names[0])
	case len(names) > 0:
		err.Note("the results are named %s: write those ('result' names only a single unnamed result)", strings.Join(names, ", "))
	case len(d.Ret.Tys) > 1:
		err.Note("a function with several results has no 'result': name them, as in '-> (q: int, r: int)', and use the names")
	}
}

// elabSigPartial is elabSig that keeps going past errors in the
// 'requires', 'ensures' and 'decreases' clauses: it drops such a clause
// and records the error in Sig.Partial (top-level declarations; see
// checkProgram). Any other error is thrown.
func (c *checker) elabSigPartial(d *syntax.FnDecl, index int) *Sig {
	// Generic type uses become instance names, in place, since the C
	// generator reads these types too.
	resolveBad := map[int]*diag.Error{} // parameters whose type did not resolve
	for i := range d.Params {
		if err := c.tryFail(func() { d.Params[i].Ty = c.resolveType(d.Params[i].Ty) }); err != nil && d.CName == "" && d.Trait == "" && d.Kind == syntax.KFn {
			resolveBad[i] = err
			continue
		} else if err != nil {
			panic(fail{err: err})
		}
		// In an instance ('&T' with T = int), and in a trait's method or
		// its impl, '&' on a copied type is a copy.
		if r, ok := d.Params[i].Ty.(*syntax.TRef); ok && (d.CName != "" || d.Trait != "") && c.copied(r.Inner) {
			d.Params[i].Ty = r.Inner
		}
	}
	var retBad *diag.Error // the result type did not resolve
	if d.Ret != nil {
		for i := range d.Ret.Tys {
			if err := c.tryFail(func() { d.Ret.Tys[i] = c.resolveType(d.Ret.Tys[i]) }); err != nil {
				if d.CName != "" || d.Trait != "" || d.Kind != syntax.KFn {
					panic(fail{err: err})
				}
				if retBad == nil {
					retBad = err
				}
			}
		}
	}
	s := &Sig{Decl: d, Index: index, Names: map[string]*static.Var{}}
	names := map[string]sym{}
	look := c.scoped(names)
	if inInstanceOf(d) {
		look = withBoolInt(look) // boolint.go
	}
	addStatic := func(name string, sort static.Sort) *static.Var {
		v := c.freshVar(name, sort)
		s.Statics = append(s.Statics, v)
		s.Names[name] = v
		names[name] = sym{term: v}
		return v
	}
	implicit := func(name string, pos diag.Pos, sort static.Sort) static.Term {
		if name == "result" {
			errf(pos, "'result' is only available in 'ensures'")
		}
		return addStatic(name, sort)
	}

	// In an instance of a generic function, a type parameter that stood
	// for arr(int) leaves an array type without a length: any length.
	lenless := isInstance(d)
	for _, sp := range d.StaticParams {
		if _, dup := names[sp.Name]; dup {
			errf(sp.Pos, "duplicate static parameter '%s'", sp.Name)
		}
		sort, ed := c.staticSort(sp)
		v := addStatic(sp.Name, sort)
		if ed != nil {
			markTag(v, ed)
			s.Hyps = append(s.Hyps, rangeOf(ed, v))
		}
	}
	// Pre-create indices for plain int/nat/bool params so that any
	// parameter type may refer to any of them (e.g. a: arr(int, n), n: nat).
	seen := map[string]bool{}
	tagOf := map[string]*static.Var{}
	for _, p := range d.Params {
		if seen[p.Name] {
			errf(p.Pos, "duplicate parameter '%s'", p.Name)
		}
		seen[p.Name] = true
		if _, clash := names[p.Name]; clash {
			errf(p.Pos, "parameter '%s' shadows a static parameter of the same name", p.Name)
		}
		switch t := p.Ty.(type) {
		case *syntax.TInt:
			if t.Idx == nil {
				addStatic(p.Name, static.SInt)
			}
		case *syntax.TNat:
			v := addStatic(p.Name, static.SInt)
			s.Hyps = append(s.Hyps, natRange(t, v))
			if s.HypWhy == nil {
				s.HypWhy = map[int]string{}
			}
			ty := "nat"
			if t.Fixed != "" {
				ty = t.Fixed
			}
			s.HypWhy[len(s.Hyps)-1] = fmt.Sprintf("'%s: %s' must be %s", p.Name, ty, rangePhrase(t.Fixed))
		case *syntax.TBool:
			if t.Idx == nil {
				addStatic(p.Name, static.SBool)
			}
		case *syntax.TFloat:
			addStatic(p.Name, floatSort(t.W32))
		case *syntax.TU64:
			if t.Idx == nil {
				v := addStatic(p.Name, static.SInt)
				s.Hyps = append(s.Hyps, u64Range(v))
				if s.HypWhy == nil {
					s.HypWhy = map[int]string{}
				}
				s.HypWhy[len(s.Hyps)-1] = fmt.Sprintf("'%s: u64' must be in %s", p.Name, u64RangeText)
			}
		case *syntax.TI128:
			if t.Idx == nil {
				v := addStatic(p.Name, static.SInt)
				s.Hyps = append(s.Hyps, i128Range(v))
				if s.HypWhy == nil {
					s.HypWhy = map[int]string{}
				}
				s.HypWhy[len(s.Hyps)-1] = fmt.Sprintf("'%s: i128' must be in %s", p.Name, i128RangeText)
			}
		case *syntax.TNamed:
			// 's: State' names the variant of s, as 'x: int' names x.
			if ed, ok := c.enums.get(t.Name); ok && ed.Tagged && len(t.Args) == 0 {
				tagOf[p.Name] = addStatic(p.Name, static.SInt)
				markTag(tagOf[p.Name], ed)
			}
		}
	}
	for pi, p := range d.Params {
		stMark, hypMark := len(s.Statics), len(s.Hyps)
		if err := resolveBad[pi]; err != nil {
			s.badType(err)
			_, isRef := p.Ty.(*syntax.TRef)
			s.Params = append(s.Params, ParamSig{Name: p.Name, Ty: TyErr{}, Borrow: isRef})
			names[p.Name] = sym{other: "a parameter whose type has an error"}
			continue
		}
		if !s.clause(func() { c.elabParam(s, d, p, names, tagOf, look, implicit, lenless) }) {
			s.Partial.types = true
			// Roll back what the failed type added: its statics, hypotheses and name.
			gone := map[*static.Var]bool{}
			for _, v := range s.Statics[stMark:] {
				gone[v] = true
			}
			s.Statics = s.Statics[:stMark]
			s.Hyps = s.Hyps[:hypMark]
			for n, v := range s.Names {
				if gone[v] {
					delete(s.Names, n)
				}
			}
			for n, y := range names {
				if v, ok := y.term.(*static.Var); ok && gone[v] {
					delete(names, n)
				}
			}
			_, isRef := p.Ty.(*syntax.TRef)
			s.Params = append(s.Params[:pi], ParamSig{Name: p.Name, Ty: TyErr{}, Borrow: isRef})
			names[p.Name] = sym{other: "a parameter whose type has an error"}
		}
	}
	// Array lengths are non-negative.
	for _, p := range s.Params {
		if a, ok := p.Ty.(TyArr); ok {
			s.Hyps = append(s.Hyps, static.Bin(">=", a.Len, static.Int(0)))
		}
	}
	inst := d.InstPos != (diag.Pos{})
	s.reqAt = len(s.Hyps)
	for _, r := range d.Requires {
		if !s.clause(func() {
			s.ReqDropped = append(s.ReqDropped, keepTracked(inst, r, func(r syntax.Expr) {
				t := conv(r, look, nil)
				wantSort(r, t, static.SBool)
				s.Hyps = append(s.Hyps, t)
				s.Req = append(s.Req, reqParts(r, t)...)
				s.Slices = append(s.Slices, sliceGoals(r, look)...)
			})...)
		}) {
			s.poisonClause(r)
		}
	}
	for _, m := range d.Decreases {
		if !s.clause(func() {
			t := conv(m, look, nil)
			wantSort(m, t, static.SInt)
			s.Dec = append(s.Dec, t)
		}) {
			s.Partial.dec = true
		}
	}
	if s.Partial != nil && s.Partial.dec {
		s.Dec = nil // a tuple with a part left out would compare the wrong parts
	}

	// Results: unknown names become existentials.
	existential := func(name string, pos diag.Pos, sort static.Sort) static.Term {
		if x, ok := names[name]; ok && x.term != nil {
			return x.term
		}
		v := c.freshVar(name, sort)
		s.RetVars = append(s.RetVars, v)
		names[name] = sym{term: v}
		return v
	}
	if d.Ret == nil {
		s.RetTy = TyUnit{}
	} else {
		if d.Kind != syntax.KFn {
			errf(d.Pos, "lemmas and axioms return nothing; state facts with 'ensures'")
		}
		var comps []Ty
		single := len(d.Ret.Tys) == 1
		if retBad != nil {
			s.badType(retBad)
		}
		stMark, hypMark, ensMark, rvMark := len(s.Statics), len(s.Hyps), len(s.Ens), len(s.RetVars)
		ensPosMark := len(s.EnsPos)
		failed := retBad != nil
		for i, rty := range d.Ret.Tys {
			if failed {
				break
			}
			name := d.Ret.Names[i]
			if name != "" {
				if _, clash := names[name]; clash {
					errf(rty.TPos(), "result name '%s' clashes with a parameter or index", name)
				}
			}
			var comp Ty
			if !s.clause(func() { comp = c.retComp(s, d, name, single, rty, names, look, existential) }) {
				s.Partial.types = true
				failed = true
				break
			}
			comps = append(comps, comp)
		}
		if failed {
			// A result of unknown type: callers get a poisoned value.
			s.Statics, s.Hyps, s.Ens, s.RetVars, s.EnsPos = s.Statics[:stMark], s.Hyps[:hypMark], s.Ens[:ensMark], s.RetVars[:rvMark], s.EnsPos[:ensPosMark]
			s.RetTy = TyErr{}
			for _, n := range d.Ret.Names {
				if n != "" {
					names[n] = sym{other: "a result whose type has an error"}
				}
			}
		} else if single {
			s.RetTy = comps[0]
		} else {
			s.RetTy = TyTup{comps}
		}
	}
	// In 'ensures', a borrowed array the function may write names its
	// contents afterwards, and old(a) its contents on entry.
	for _, p := range s.Params {
		if a, ok := p.Ty.(TyArr); ok && a.Data != nil && p.Borrow {
			names["old "+p.Name] = c.rowSym(a.Elem, sym{arrData: a.Data})
			if p.Post != nil {
				names[p.Name] = c.rowSym(a.Elem, sym{arrLen: a.Len, arrData: p.Post})
			}
		} else if ok && p.Borrow {
			names["old "+p.Name] = sym{opaque: true}
		}
		// The parts of a borrowed tuple (tuples.go).
		if t, ok := p.Ty.(TyTup); ok && p.Borrow {
			names["old "+p.Name] = c.tupSym(t)
			if p.PostIdx != nil {
				post := c.postTup(p)
				names[p.Name] = c.tupSym(post)
				s.Ens = append(s.Ens, c.partInvariants(post)...)
			}
		}
		// The same for the arrays inside a borrowed record, which the
		// function leaves satisfying the record's invariant.
		if r, ok := p.Ty.(TyRec); ok && p.Borrow {
			names["old "+p.Name] = c.recParamSym(r)
			if p.PostIdx != nil {
				post := postRec(p)
				names[p.Name] = c.recParamSym(post)
				s.Ens = append(s.Ens, c.tyInvariants(post)...)
			}
		}
	}
	for _, e := range d.Ensures {
		if !s.clause(func() {
			s.Dropped = append(s.Dropped, keepTracked(inst, e, func(e syntax.Expr) {
				t := conv(e, look, nil)
				wantSort(e, t, static.SBool)
				s.Ens = append(s.Ens, t)
				s.EnsPos = append(s.EnsPos, e.Info().Pos)
				for _, g := range sliceGoals(e, look) {
					g.ens = true
					s.Slices = append(s.Slices, g)
				}
			})...)
		}) {
			s.Partial.ens = true
			if n := len(s.Partial.errs); n > 0 && !s.Partial.types && s.Partial.errs[n-1].Msg == "unknown name 'result' in static expression" {
				resultNamedNote(s.Partial.errs[n-1], d)
			}
		}
	}
	return s
}

// elabParam elaborates the type of parameter p into s.Params (and the
// names its contract can use). Errors are thrown; elabSigPartial turns
// them into a TyErr parameter.
func (c *checker) elabParam(s *Sig, d *syntax.FnDecl, p syntax.Param, names map[string]sym, tagOf map[string]*static.Var,
	look lookupFn, implicit implicitFn, lenless bool) {
	ty := p.Ty
	borrow := false
	if r, ok := ty.(*syntax.TRef); ok {
		ok := false
		switch in := r.Inner.(type) {
		case *syntax.TArr:
			ok = true
		case *syntax.TFn:
			if in.Kind == "" {
				throw(diag.Errorf(r.Pos, "a 'fn' value is copied, not borrowed: write the type without '&'").
					Note("only linear function values ('own fn', 'once fn') are borrowed with '&'"))
			}
			ok = true
		case *syntax.TNamed:
			ed, isEnum := c.enums.get(in.Name)
			ok = !isEnum || ed.Linear
			if in.Name == "task" {
				throw(diag.Errorf(r.Pos, "a task handle cannot be borrowed: join uses it up").
					Note("take it by value (t: task[int]) and join it, or return it"))
			}
			if (in.Name == "sender" || in.Name == "receiver") && len(in.Args) > 0 {
				throw(diag.Errorf(r.Pos, "a counted endpoint cannot be borrowed: every send or recv changes its count").
					Note("take it by value and return it with its new count, e.g. fn f(tx: sender[int](k)) -> sender[int](k - 1)"))
			}
		case *syntax.TTuple:
			ok = true // a place: parts are read in place and written (tuples.go)
		}
		if !ok {
			errf(r.Pos, "only arrays, records and linear enums can be borrowed with '&'; ints, bools and other enums are copied")
		}
		borrow, ty = true, r.Inner
	}
	if sq, ok := ty.(*syntax.TNamed); ok && sq.Name == "seq" {
		// A lemma's sequence: contents and their length, both
		// universals, so len(s) and s[i..j] work in its contract.
		if d.Kind == syntax.KFn || borrow {
			throw(seqMisplaced(sq.Pos))
		}
		sort, _ := c.seqSort(sq, "a lemma or axiom parameter")
		v := c.freshVar(p.Name, sort)
		n := c.freshVar("len("+p.Name+")", static.SInt)
		s.Statics = append(s.Statics, v, n)
		s.Names[p.Name] = v
		names[p.Name] = sym{arrData: v, arrLen: n}
		s.Hyps = append(s.Hyps, static.Bin(">=", n, static.Int(0)))
		s.Params = append(s.Params, ParamSig{Name: p.Name, Ty: TyData{Idx: v, Len: n}})
		return
	}
	var et Ty
	switch t := ty.(type) {
	case *syntax.TInt:
		if t.Idx == nil {
			et = TyInt{Idx: s.Names[p.Name]}
		} else {
			idx := conv(t.Idx, look, implicit)
			wantSort(t.Idx, idx, static.SInt)
			et = TyInt{Idx: idx}
			names[p.Name] = sym{term: idx}
		}
	case *syntax.TNat:
		et = TyInt{Idx: s.Names[p.Name], Fixed: t.Fixed}
	case *syntax.TBool:
		if t.Idx == nil {
			et = TyBool{s.Names[p.Name]}
		} else {
			idx := conv(t.Idx, look, implicit)
			wantSort(t.Idx, idx, static.SBool)
			et = TyBool{idx}
			names[p.Name] = sym{term: idx}
		}
	case *syntax.TReal: // in lemmas and axioms only (the parser)
		v := c.freshVar(p.Name, static.SReal)
		s.Statics = append(s.Statics, v)
		s.Names[p.Name] = v
		names[p.Name] = dataSym(v)
		et = TyData{Idx: v}
	case *syntax.TArr:
		if d.Kind != syntax.KFn {
			// Lemmas and axioms are erased: an array parameter is
			// just contents, a universal static of an array sort.
			if borrow || t.Len != nil {
				throw(diag.Errorf(t.Pos, "lemmas and axioms take array contents, written 'arr(int)' or 'arr(bool)' without '&' or a length").
					Note("a lemma is erased, so it never owns or borrows an array; pass the length as a separate int parameter"))
			}
			sort := c.specSort(t, "a lemma or axiom parameter")
			v := c.freshVar(p.Name, sort)
			s.Statics = append(s.Statics, v)
			s.Names[p.Name] = v
			names[p.Name] = dataSym(v)
			s.Params = append(s.Params, ParamSig{Name: p.Name, Ty: TyData{Idx: v}})
			return
		}
		k := c.arrElemOf(t.Elem)
		var n static.Term
		if t.Len == nil && lenless {
			// A type parameter stood for arr(int): any length.
			v := c.freshVar("len("+p.Name+")", static.SInt)
			s.Statics = append(s.Statics, v)
			n = v
		} else {
			if t.Len == nil {
				throw(lenNeeded(t, d, false)) // howto.go
			}
			n = conv(t.Len, look, implicit)
			wantSort(t.Len, n, static.SInt)
		}
		var data static.Term
		if sort, ok := c.dataSort(k); ok {
			v := c.freshVar(p.Name, sort) // the contents on entry: a universal
			c.markElems(v, k)
			s.Statics = append(s.Statics, v)
			data = v
		}
		et = TyArr{k, n, data}
		names[p.Name] = c.rowSym(k, sym{arrLen: n, arrData: data, opaque: data == nil})
	case *syntax.TNamed:
		name := p.Name
		var bares []*static.Var
		nt := c.namedType(t, look, implicit, func(display string, sort static.Sort) *static.Var {
			if v := tagOf[name]; v != nil {
				delete(tagOf, name) // the tag; payload indices come after it
				return v
			}
			if t.Name == "text" {
				// A text's contents and unwritten length (textType)
				// are shown as the parameter's, not as "text".
				switch display {
				case "text":
					display = name
				case "len":
					display = "len(" + name + ")"
				}
			} else if sort.IsArray() || static.IsFloatSort(sort) || strings.HasPrefix(display, "len(") || c.isCStruct(t.Name) || strings.Contains(display, ".") && c.isRec(t.Name) {
				display = subDisplay(name, display) // a slot: b.items, len(b.items), b.x, b.at.x
			}
			v := c.freshVar(display, sort) // an unnamed universal index
			s.Statics = append(s.Statics, v)
			bares = append(bares, v)
			return v
		})
		if _, ok := nt.(TyRec); ok {
			// A record's unwritten indices are shown through the
			// parameter (a.x, b.x), not as the bare index name, which
			// every parameter of the type shares.
			for _, v := range bares {
				if !strings.Contains(v.Display, ".") && !strings.HasPrefix(v.Display, "len(") {
					v.Display = subDisplay(name, v.Display)
				}
			}
		}
		c.namePayloads(nt, name, nil)
		switch nt := nt.(type) {
		case TyRec:
			if _, ok := c.structSort(nt.Name); (!ok || !c.isCStruct(nt.Name)) && d.Kind != syntax.KFn {
				throw(diag.Errorf(t.Pos, "lemmas and axioms take only int, bool and enum parameters").
					Note("and extern structs without a str field; a record is not one value: pass the fields the lemma speaks about"))
			}
			names[p.Name] = c.recParamSym(nt)
		case TyEnum:
			if tr, ok := dynOf(nt); ok && d.Kind != syntax.KFn {
				errf(t.Pos, "lemmas and axioms cannot take the trait object 'dyn %s': it is a runtime value with no indices", tr)
			}
			if nt.Lin && d.Kind != syntax.KFn {
				errf(t.Pos, "lemmas and axioms cannot take the linear enum '%s'; state facts about its indices instead", nt.Name)
			}
			names[p.Name] = c.enumSym(nt)
		case TyChan:
			if d.Kind != syntax.KFn {
				errf(t.Pos, "lemmas and axioms take only int, bool and enum parameters")
			}
			names[p.Name] = sym{other: "a channel endpoint", chanLeft: nt.Count}
		case TyArr, TyFile: // text(n) or file (text.go)
			if d.Kind != syntax.KFn {
				errf(t.Pos, "lemmas and axioms take only int, bool and enum parameters")
			}
			names[p.Name] = textSym(nt)
		case TyHandle:
			if d.Kind != syntax.KFn {
				errf(t.Pos, "lemmas and axioms take only int, bool and enum parameters")
			}
			names[p.Name] = sym{other: "an extern handle"}
		}
		et = nt
		s.Hyps = append(s.Hyps, c.tyInvariants(nt)...)
	case *syntax.TTuple:
		if d.Kind != syntax.KFn {
			errf(t.Pos, "lemmas and axioms cannot take tuples; pass the parts separately")
		}
		et = c.tupleType(t, p.Name, lenless, look, implicit, func(display string, sort static.Sort) *static.Var {
			v := c.freshVar(display, sort) // an unnamed universal index
			s.Statics = append(s.Statics, v)
			return v
		}, func(f static.Term) { s.Hyps = append(s.Hyps, f) })
		names[p.Name] = c.tupSym(et.(TyTup)) // r.0, len(r.1) in contracts (tuples.go)
	case *syntax.TUnit:
		et = TyUnit{}
		names[p.Name] = sym{other: "unit"}
	case *syntax.TStr:
		et = TyStr{}
		names[p.Name] = strSym
	case *syntax.TFloat:
		et = TyFloat{s.Names[p.Name], t.W32}
	case *syntax.TU64:
		if t.Idx == nil {
			et = TyU64{s.Names[p.Name]}
		} else {
			idx := conv(t.Idx, look, implicit)
			wantSort(t.Idx, idx, static.SInt)
			s.Hyps = append(s.Hyps, u64Range(idx))
			et = TyU64{idx}
			names[p.Name] = sym{term: idx}
		}
	case *syntax.TI128:
		if t.Idx == nil {
			et = TyI128{s.Names[p.Name]}
		} else {
			idx := conv(t.Idx, look, implicit)
			wantSort(t.Idx, idx, static.SInt)
			s.Hyps = append(s.Hyps, i128Range(idx))
			et = TyI128{idx}
			names[p.Name] = sym{term: idx}
		}
	case *syntax.TRef:
		errf(t.Pos, "'&&' types are not allowed")
	case *syntax.TFn:
		if d.Kind != syntax.KFn {
			throw(diag.Errorf(t.Pos, "lemmas and axioms cannot take function values").
				Note("a lemma is erased, so there is nothing to call; state the fact about a specific function instead"))
		}
		et = c.fnType(t) // fnval.go
		names[p.Name] = sym{other: "a function value", opaqueVal: true}
	}
	ps := ParamSig{Name: p.Name, Ty: et, Borrow: borrow}
	// A two-dimensional array (rows.go) changes by writes into its rows
	// too, which keep its rows' lengths (the caller assumes keepLens), and
	// an array of structs by writes into its elements (structarr.go).
	if a, ok := et.(TyArr); ok && borrow && a.Data != nil && (c.writesData(d, len(s.Params)) || writtenInside(a.Data.Sort()) && c.writes(d, len(s.Params))) {
		ps.Post = c.freshVar(p.Name, a.Data.Sort())
		if v, ok := a.Data.(*static.Var); ok {
			v.Display = "old(" + p.Name + ")" // so messages tell it from the final contents
		}
	}
	if t, ok := et.(TyTup); ok && borrow && c.writes(d, len(s.Params)) {
		c.tupPost(&ps, t, ty.(*syntax.TTuple), d, len(s.Params)) // tuples.go
	}
	if r, ok := et.(TyRec); ok && borrow {
		if c.writesData(d, len(s.Params)) {
			c.recPost(&ps, r, false, d, len(s.Params))
		} else if c.writes(d, len(s.Params)) {
			c.recPost(&ps, r, true, d, len(s.Params)) // writes into rows only (rows.go)
		}
	}
	s.Params = append(s.Params, ps)
}

// tupleType elaborates a tuple type in a parameter or a result: each
// part is a type of its own, with written indices converted through
// implicit (universals in parameters, existentials in results) and
// unwritten ones made by fresh. Facts about the parts (nat ranges, array
// lengths, invariants) go to fact: hypotheses of a parameter, ensures of
// a result. name is the parameter's (or result's) display name.
func (c *checker) tupleType(t *syntax.TTuple, name string, lenless bool, look lookupFn, implicit implicitFn,
	fresh func(display string, sort static.Sort) *static.Var, fact func(static.Term)) Ty {
	es := make([]Ty, len(t.Elems))
	for i, et := range t.Elems {
		part := fmt.Sprintf("%s.%d", name, i)
		switch et := et.(type) {
		case *syntax.TInt:
			if et.Idx == nil {
				es[i] = TyInt{Idx: fresh(part, static.SInt)}
			} else {
				idx := conv(et.Idx, look, implicit)
				wantSort(et.Idx, idx, static.SInt)
				es[i] = TyInt{Idx: idx}
			}
		case *syntax.TNat:
			v := fresh(part, static.SInt)
			fact(natRange(et, v))
			es[i] = TyInt{Idx: v, Fixed: et.Fixed}
		case *syntax.TBool:
			if et.Idx == nil {
				es[i] = TyBool{fresh(part, static.SBool)}
			} else {
				idx := conv(et.Idx, look, implicit)
				wantSort(et.Idx, idx, static.SBool)
				es[i] = TyBool{idx}
			}
		case *syntax.TArr:
			k := c.arrElemOf(et.Elem)
			var n static.Term
			if et.Len == nil && lenless {
				n = fresh("len("+part+")", static.SInt)
			} else {
				if et.Len == nil {
					throw(lenNeeded(et, nil, false))
				}
				n = conv(et.Len, look, implicit)
				wantSort(et.Len, n, static.SInt)
			}
			var data static.Term
			if sort, ok := c.dataSort(k); ok {
				data = fresh(part, sort)
			}
			fact(static.Bin(">=", n, static.Int(0)))
			es[i] = TyArr{k, n, data}
		case *syntax.TNamed:
			nt := c.namedType(et, look, implicit, func(_ string, sort static.Sort) *static.Var { return fresh(part, sort) })
			for _, f := range c.tyInvariants(nt) {
				fact(f)
			}
			es[i] = nt
		case *syntax.TUnit:
			es[i] = TyUnit{}
		case *syntax.TStr:
			es[i] = TyStr{}
		case *syntax.TFloat:
			es[i] = TyFloat{fresh(part, floatSort(et.W32)), et.W32}
		case *syntax.TU64:
			v := static.Term(fresh(part, static.SInt))
			if et.Idx != nil {
				v = conv(et.Idx, look, implicit)
				wantSort(et.Idx, v, static.SInt)
			}
			fact(u64Range(v))
			es[i] = TyU64{v}
		case *syntax.TI128:
			v := static.Term(fresh(part, static.SInt))
			if et.Idx != nil {
				v = conv(et.Idx, look, implicit)
				wantSort(et.Idx, v, static.SInt)
			}
			fact(i128Range(v))
			es[i] = TyI128{v}
		case *syntax.TTuple:
			es[i] = c.tupleType(et, part, lenless, look, implicit, fresh, fact)
		case *syntax.TFn:
			es[i] = c.fnType(et)
		case *syntax.TRef:
			errf(et.Pos, "a part of a tuple cannot be borrowed; pass the borrowed value as a parameter of its own")
		default:
			errf(et.TPos(), "this type cannot be a part of a tuple")
		}
	}
	return TyTup{es}
}

// isInstance reports whether d is an instance of a generic function.
func isInstance(d *syntax.FnDecl) bool { return d.InstPos != (diag.Pos{}) }

// strSym is the static meaning of a str: it has none, so a clause of a
// generic that names one is dropped in the instance at T = str
// (opaque.go).
var strSym = sym{other: "str", opaqueVal: true}

// retComp elaborates one result component and binds its name (or
// 'result' for a single unnamed result) for use in 'ensures'.
func (c *checker) retComp(s *Sig, d *syntax.FnDecl, name string, single bool, rty syntax.TypeExpr,
	names map[string]sym, look lookupFn, existential implicitFn) Ty {
	bindName := name
	if bindName == "" && single {
		bindName = "result"
		if _, taken := names["result"]; taken {
			bindName = ""
		}
	}
	display := bindName
	if display == "" {
		display = "result"
	}
	bind := func(sy sym) {
		if bindName != "" {
			names[bindName] = sy
		}
	}
	addExist := func(sort static.Sort) *static.Var {
		v := c.freshVar(display, sort)
		s.RetVars = append(s.RetVars, v)
		return v
	}
	switch t := rty.(type) {
	case *syntax.TInt:
		if t.Idx == nil {
			v := addExist(static.SInt)
			bind(sym{term: v})
			return TyInt{Idx: v}
		}
		idx := conv(t.Idx, look, existential)
		wantSort(t.Idx, idx, static.SInt)
		bind(sym{term: idx})
		return TyInt{Idx: idx}
	case *syntax.TNat:
		v := addExist(static.SInt)
		s.Ens = append(s.Ens, natRange(t, v))
		if s.EnsWhy == nil {
			s.EnsWhy = map[string]string{}
		}
		ty := "nat"
		if t.Fixed != "" {
			ty = t.Fixed
		}
		s.EnsWhy[s.Ens[len(s.Ens)-1].String()] = fmt.Sprintf("the result is declared '%s', so it must be %s", ty, rangePhrase(t.Fixed))
		bind(sym{term: v})
		return TyInt{Idx: v, Fixed: t.Fixed}
	case *syntax.TBool:
		if t.Idx == nil {
			v := addExist(static.SBool)
			bind(sym{term: v})
			return TyBool{v}
		}
		idx := conv(t.Idx, look, existential)
		wantSort(t.Idx, idx, static.SBool)
		bind(sym{term: idx})
		return TyBool{idx}
	case *syntax.TArr:
		k := c.arrElemOf(t.Elem)
		var n static.Term
		if t.Len == nil && isInstance(d) {
			n = addExist(static.SInt) // a type parameter stood for arr(int): some length
		} else {
			if t.Len == nil {
				throw(lenNeeded(t, d, true))
			}
			n = conv(t.Len, look, existential)
			wantSort(t.Len, n, static.SInt)
		}
		var data static.Term
		if sort, ok := c.dataSort(k); ok {
			data = addExist(sort)
		}
		bind(c.rowSym(k, sym{arrLen: n, arrData: data, opaque: data == nil}))
		return TyArr{k, n, data}
	case *syntax.TNamed:
		nt := c.namedType(t, look, existential, func(d string, sort static.Sort) *static.Var {
			if c.isRec(t.Name) { // a field or index of a record: r.x, not r
				v := c.freshVar(subDisplay(display, d), sort)
				s.RetVars = append(s.RetVars, v)
				return v
			}
			return addExist(sort)
		})
		c.namePayloads(nt, display, nil)
		s.Ens = append(s.Ens, c.tyInvariants(nt)...)
		switch nt := nt.(type) {
		case TyEnum:
			bind(c.enumSym(nt))
		case TyChan:
			bind(sym{other: "a channel endpoint", chanLeft: nt.Count})
		case TyRec:
			bind(c.recParamSym(nt))
		default:
			if t.Name == "text" || isHandleName(t.Name) {
				bind(textSym(nt))
				break
			}
			bind(sym{other: "a " + t.Name})
		}
		return nt
	case *syntax.TUnit:
		return TyUnit{}
	case *syntax.TStr:
		bind(strSym)
		return TyStr{}
	case *syntax.TFloat:
		v := addExist(floatSort(t.W32))
		bind(sym{term: v})
		return TyFloat{v, t.W32}
	case *syntax.TU64:
		var v static.Term
		if t.Idx != nil {
			v = conv(t.Idx, look, existential)
			wantSort(t.Idx, v, static.SInt)
		} else {
			v = addExist(static.SInt)
		}
		s.Ens = append(s.Ens, u64Range(v))
		if s.EnsWhy == nil {
			s.EnsWhy = map[string]string{}
		}
		s.EnsWhy[s.Ens[len(s.Ens)-1].String()] = "the result is declared 'u64', so it must be in " + u64RangeText
		bind(sym{term: v})
		return TyU64{v}
	case *syntax.TI128:
		var v static.Term
		if t.Idx != nil {
			v = conv(t.Idx, look, existential)
			wantSort(t.Idx, v, static.SInt)
		} else {
			v = addExist(static.SInt)
		}
		s.Ens = append(s.Ens, i128Range(v))
		if s.EnsWhy == nil {
			s.EnsWhy = map[string]string{}
		}
		s.EnsWhy[s.Ens[len(s.Ens)-1].String()] = "the result is declared 'i128', so it must be in " + i128RangeText
		bind(sym{term: v})
		return TyI128{v}
	case *syntax.TTuple:
		bind(sym{other: "a tuple", opaqueVal: true}) // a whole tuple result: dropped in an instance (opaque.go)
		return c.tupleType(t, display, isInstance(d), look, existential, func(_ string, sort static.Sort) *static.Var { return addExist(sort) },
			func(f static.Term) { s.Ens = append(s.Ens, f) })
	case *syntax.TRef:
		errf(t.Pos, "functions cannot return borrowed values; return the owned value instead")
	case *syntax.TFn:
		bind(sym{other: "a function value", opaqueVal: true})
		return c.fnType(t)
	}
	return nil
}

// seqOf gives the contents and the length of e passed as a 'seq(T)'
// (spec.go): a slice a[i..j] (length j - i), an array variable or
// field, old(a), an update a[k := v] of one of these, or a seq (a
// lemma's seq parameter, a ghost snapshot). ok is false for contents
// without a known length (a lemma's 'arr(int)' parameter, a spec fn's
// result).
func seqOf(e syntax.Expr, look lookupFn, implicit implicitFn) (data, n static.Term, ok bool) {
	n = lenOf(e, look, implicit)
	if n == nil {
		return nil, nil, false
	}
	return conv(e, look, implicit), n, true
}

// lenOf is the length of the contents e (see seqOf), or nil.
func lenOf(e syntax.Expr, look lookupFn, implicit implicitFn) static.Term {
	switch e := e.(type) {
	case *syntax.SliceE:
		lo := conv(e.Lo, look, implicit)
		hi := conv(e.Hi, look, implicit)
		return static.Bin("-", hi, lo)
	case *syntax.VarE:
		if s, ok := look(e.Name); ok && s.term == nil && s.arrData != nil {
			return s.arrLen
		}
	case *syntax.UpdE:
		return lenOf(e.Arr, look, implicit)
	case *syntax.FieldE:
		if f, ok := convField(e, look, false); ok {
			return f.arrLen
		}
	case *syntax.CallE:
		if e.Name == "old" && len(e.Args) == 1 {
			switch a := e.Args[0].(type) {
			case *syntax.VarE:
				if s, ok := look(a.Name); ok && s.arrData != nil {
					return s.arrLen // a borrowed array keeps its length
				}
			case *syntax.FieldE:
				if f, ok := convField(a, look, true); ok {
					return f.arrLen
				}
			}
		}
	}
	return nil
}

// seqMisplaced is the error for 'seq(T)' outside the parameters of
// spec fns, lemmas and axioms.
func seqMisplaced(pos diag.Pos) *diag.Error {
	return diag.Errorf(pos, "'seq(T)' is a specification type: only spec fns, lemmas and axioms take one, as a parameter").
		Note("a seq is array contents with their length (pass a[i..j], an array or old(a)); a runtime function takes '&arr(int, n)'")
}
