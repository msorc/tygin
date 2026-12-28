// Package static holds the index (static) term language and the SMT bridge.
package static

import (
	"fmt"
	"maps"
	"math"
	"strings"
)

type Sort int

const (
	SInt Sort = iota
	SBool
	SArrInt  // the contents of an array of ints (or enum tags)
	SArrBool // the contents of an array of bools
	// SArr2Int is the contents of an array of int rows (an array of
	// arrays): row i is entry i, an int array whose entry -1 holds the
	// row's length. Other rows have sorts of their own (rowsort.go).
	SArr2Int
	SArrFloat // the contents of an array of floats (float.go)
	SArrF32   // and of f32s: the same solver sort, read with f32's facts
)

func (s Sort) String() string {
	switch s {
	case SBool:
		return "bool"
	case SArrInt:
		return "arr(int)"
	case SArrBool:
		return "arr(bool)"
	case SArr2Int:
		return "arr(arr(int))"
	case SFloat:
		return "float"
	case SF32:
		return "f32"
	case SReal:
		return "real"
	case SArrFloat:
		return "arr(float)"
	case SArrF32:
		return "arr(f32)"
	}
	if s >= rowSorts { // rowsort.go
		if s.isRow() {
			return CellsOf(s).String()
		}
		return "arr(" + CellsOf(s).String() + ")"
	}
	if s.IsStruct() {
		return s.StructName()
	}
	if s.IsStructArray() {
		return "arr(" + s.StructName() + ")"
	}
	return "int"
}

func (s Sort) smt() string {
	switch s {
	case SBool:
		return "Bool"
	case SArrInt:
		return "(Array Int Int)"
	case SArrBool:
		return "(Array Int Bool)"
	case SArr2Int:
		return "(Array Int (Array Int Int))"
	case SFloat, SF32:
		return "TgF"
	case SReal:
		return "Real"
	case SArrFloat, SArrF32:
		return "(Array Int TgF)"
	}
	if s >= rowSorts { // rowsort.go
		row := "TgR_" + rowID(CellsOf(s))
		if s.isRow() {
			return row
		}
		return "(Array Int " + row + ")"
	}
	if s.IsStruct() {
		return "TgS_" + s.info().hash
	}
	if s.IsStructArray() {
		return "(Array Int TgS_" + s.info().hash + ")"
	}
	return "Int"
}

// ArrayOf is the contents sort of an array with elements of sort s; for
// the contents s of an array, that of an array of such arrays.
func ArrayOf(s Sort) Sort {
	switch s {
	case SBool:
		return SArrBool
	case SArrInt:
		return SArr2Int
	case SFloat:
		return SArrFloat
	case SF32:
		return SArrF32
	}
	if s.IsStruct() || s.isRow() {
		return s + 1
	}
	if s.isContents() {
		return rowSorts + 2*s + 1 // rowsort.go
	}
	return SArrInt
}

// ElemOf is the element sort of a contents sort.
func ElemOf(s Sort) Sort {
	switch s {
	case SArrBool:
		return SBool
	case SArr2Int:
		return SArrInt
	case SArrFloat:
		return SFloat
	case SArrF32:
		return SF32
	}
	if s.IsStructArray() || s.Is2D() {
		return s - 1 // a struct, or a row (rowsort.go)
	}
	return SInt
}

// IsArray reports whether s is a contents sort (of a one-dimensional
// array; Is2D for an array of rows).
func (s Sort) IsArray() bool {
	return s == SArrInt || s == SArrBool || s.IsFloatArray() || s.IsStructArray()
}

// IsFloatArray reports whether s is the contents sort of an array of
// floats or f32s.
func (s Sort) IsFloatArray() bool { return s == SArrFloat || s == SArrF32 }

// Term is a static (compile-time) term. Static terms index runtime
// types: a value of type int(t) is known to equal t.
type Term interface {
	SMT() string
	String() string
	Sort() Sort
}

// Var is a static variable. ID is unique within a function check;
// Display is what users see in messages ("" for internal temporaries).
type Var struct {
	ID      string
	Display string
	S       Sort
	// Names, when set, are the variant names of the enum this variable
	// is a tag of; counterexamples print Names[value] instead of a number.
	Names []string
	// Any marks a variable that stands for a bound one (skolem): it is any
	// value of its sort, and a float one need not be a double (float.go).
	Any bool
}

type IntC struct{ V int64 }

// EnumC is the tag of an enum variant. The solver sees the integer V;
// messages show the variant's name.
type EnumC struct {
	V    int64
	Name string
}
type BoolC struct{ V bool }

// App is an operator application. Ops: + - * div mod neg
// = distinct < <= > >= and or not => ite
type App struct {
	Op   string
	Args []Term
	Call *Called // the spec fn call this is the meaning of, if any (called.go)
}

func (v *Var) Sort() Sort { return v.S }
func (IntC) Sort() Sort   { return SInt }
func (EnumC) Sort() Sort  { return SInt }
func (BoolC) Sort() Sort  { return SBool }
func (a *App) Sort() Sort {
	if _, ok := floatOps[a.Op]; ok {
		return floatSort(a) // float.go
	}
	switch a.Op {
	case "+", "-", "*", "neg":
		if a.Args[0].Sort() == SReal {
			return SReal // real.go
		}
		return SInt
	case "real":
		return SReal
	case "div", "mod", "/", "%", "&", "|", "^", "~", "<<", ">>", ">>>":
		return SInt
	case "ite":
		return a.Args[1].Sort()
	case "select":
		return ElemOf(a.Args[0].Sort())
	case "store", "seg":
		return a.Args[0].Sort()
	case "const":
		return ArrayOf(a.Args[0].Sort())
	case "b2i":
		if a.Args[0].Sort() == SBool {
			return SInt
		}
		return SArrInt
	}
	if IsWrapOp(a.Op) {
		return SInt
	}
	if isStructOp(a.Op) {
		return a.structOpSort() // struct.go
	}
	if isRowOp(a.Op) {
		return a.rowOpSort() // rowsort.go
	}
	return SBool
}

// Select reads an array's contents; Store updates them; Const is an
// array whose every element is v.
func Select(arr, i Term) Term { return &App{Op: "select", Args: []Term{arr, i}} }
func Store(arr, i, v Term) Term {
	return &App{Op: "store", Args: []Term{arr, i, v}}
}
func Const(v Term) Term { return &App{Op: "const", Args: []Term{v}} }

// Seg is the slice arr[lo..hi] of contents: element k is arr[lo + k]
// for 0 <= k < hi - lo, and 0 elsewhere (seg.go has the encoding).
func Seg(arr, lo, hi Term) Term { return &App{Op: "seg", Args: []Term{arr, lo, hi}} }

// TruncDiv is C's truncating division a / b. Messages show "a / b"; the
// solver sees its expansion over SMT's Euclidean div (see expand).
func TruncDiv(a, b Term) Term {
	if l, ok := a.(IntC); ok {
		if r, ok := b.(IntC); ok && r.V != 0 && (l.V != -1<<63 || r.V != -1) {
			return IntC{l.V / r.V}
		}
	}
	return &App{Op: "/", Args: []Term{a, b}}
}

// TruncMod is C's a % b (a - b*trunc(a/b)); messages show "a % b".
func TruncMod(a, b Term) Term {
	if l, ok := a.(IntC); ok {
		if r, ok := b.(IntC); ok && r.V != 0 && (l.V != -1<<63 || r.V != -1) {
			return IntC{l.V % r.V}
		}
	}
	return &App{Op: "%", Args: []Term{a, b}}
}

// expand rewrites a source-level "/" or "%" into SMT-LIB operators:
// trunc(a/b) = if a >= 0 then a div b else -((-a) div b).
func (a *App) expand() Term {
	x, y := a.Args[0], a.Args[1]
	q := Ite(Bin(">=", x, Int(0)), Bin("div", x, y), Neg(Bin("div", Neg(x), y)))
	if a.Op == "/" {
		return q
	}
	return Bin("-", x, Bin("*", y, q))
}

// Quant is forall (All) or exists over Vars.
type Quant struct {
	All  bool
	Vars []*Var
	Body Term
	// Triggers are the user's instantiation patterns ('forall i {a[i]}
	// :: ...', trigger.go): each group is one multi-pattern, sent to the
	// solver as ':pattern'. A group that is no longer a valid pattern
	// after rewriting (TriggerOK) is left out, which only lets the
	// solver choose its own.
	Triggers [][]Term
	Call     *Called // as in App
}

func (*Quant) Sort() Sort { return SBool }
func (q *Quant) SMT() string {
	parts := make([]string, len(q.Vars))
	for i, v := range q.Vars {
		parts[i] = fmt.Sprintf("(%s %s)", v.ID, v.S.smt())
	}
	k := "exists"
	if q.All {
		k = "forall"
	}
	return fmt.Sprintf("(%s (%s) %s)", k, strings.Join(parts, " "), q.patterned(q.Body.SMT()))
}
func (q *Quant) String() string {
	if q.Call != nil {
		return q.Call.String()
	}
	vars, body := q.renamed()
	parts := make([]string, len(vars))
	for i, v := range vars {
		parts[i] = v.String()
	}
	k := "exists"
	if q.All {
		k = "forall"
	}
	return fmt.Sprintf("%s %s%s :: %s", k, strings.Join(parts, ", "), q.triggerText(vars), body) // in parentheses as an operand (wrap)
}

// renamed gives the bound variables and body for printing. A bound
// variable must not print like a free variable of the body (a loop
// counter 'i' next to a spec fn's 'forall i, j'): such a variable is
// renamed ('i2'); printing only, the solver sees the unique IDs.
func (q *Quant) renamed() ([]*Var, Term) {
	free := map[string]*Var{}
	FreeVars(q.Body, free)
	for _, v := range q.Vars {
		delete(free, v.ID)
	}
	taken := map[string]bool{}
	for _, v := range free {
		taken[v.String()] = true
	}
	for _, v := range q.Vars {
		taken[v.String()] = true
	}
	vars := append([]*Var(nil), q.Vars...)
	var ren map[string]Term
	for i, v := range vars {
		if !clashes(free, v.String()) {
			continue
		}
		for k := 2; ; k++ {
			n := fmt.Sprintf("%s%d", v.String(), k)
			if taken[n] {
				continue
			}
			taken[n] = true
			nv := &Var{ID: v.ID, Display: n, S: v.S}
			if ren == nil {
				ren = map[string]Term{}
			}
			ren[v.ID] = nv
			vars[i] = nv
			break
		}
	}
	if ren == nil {
		return q.Vars, q.Body
	}
	return vars, Subst(q.Body, ren)
}

func clashes(free map[string]*Var, name string) bool {
	for _, f := range free {
		if f.String() == name {
			return true
		}
	}
	return false
}

// UF applies an uninterpreted static function (a 'spec fn' without a body).
type UF struct {
	Name     string // as declared to the solver
	Display  string
	ArgSorts []Sort
	Ret      Sort
	Args     []Term
}

func (u *UF) Sort() Sort { return u.Ret }
func (u *UF) SMT() string {
	if len(u.Args) == 0 {
		return u.Name
	}
	parts := make([]string, len(u.Args))
	for i, a := range u.Args {
		parts[i] = a.SMT()
	}
	return "(" + u.Name + " " + strings.Join(parts, " ") + ")"
}
func (u *UF) String() string {
	parts := make([]string, len(u.Args))
	for i, a := range u.Args {
		parts[i] = a.String()
	}
	return u.Display + "(" + strings.Join(parts, ", ") + ")"
}

func (u *UF) decl() string {
	parts := make([]string, len(u.ArgSorts))
	for i, s := range u.ArgSorts {
		parts[i] = s.smt()
	}
	return fmt.Sprintf("(declare-fun %s (%s) %s)", u.Name, strings.Join(parts, " "), u.Ret.smt())
}

func (v *Var) SMT() string { return v.ID }
func (c IntC) SMT() string {
	if c.V == -1<<63 {
		return "(- 9223372036854775808)"
	}
	if c.V < 0 {
		return fmt.Sprintf("(- %d)", -c.V)
	}
	return fmt.Sprintf("%d", c.V)
}
func (c EnumC) SMT() string { return IntC{c.V}.SMT() }
func (c BoolC) SMT() string {
	if c.V {
		return "true"
	}
	return "false"
}
func (a *App) SMT() string {
	op := a.Op
	if op == "neg" {
		op = "-"
	}
	if op == "const" {
		return fmt.Sprintf("((as const %s) %s)", a.Sort().smt(), a.Args[0].SMT())
	}
	if op == "/" || op == "%" {
		return a.expand().SMT()
	}
	if op == "seg" {
		op = segFun(a.Args[0].Sort())
	}
	if op == "b2i" {
		return a.b2iSMT() // b2i.go
	}
	if op == "~" || BitOps[op] || IsWrapOp(op) {
		return a.bitSMT() // bits.go
	}
	if IsFloatOp(op) {
		return a.floatSMT() // float.go
	}
	if op == "real" {
		return a.realSMTApp() // real.go
	}
	if isStructOp(op) {
		op = a.structOpSMT() // struct.go
	}
	if isRowOp(op) {
		op = a.rowOpSMT() // rowsort.go
	}
	parts := make([]string, len(a.Args))
	for i, x := range a.Args {
		parts[i] = x.SMT()
	}
	return "(" + op + " " + strings.Join(parts, " ") + ")"
}

func (v *Var) String() string {
	if v.Display != "" {
		return v.Display
	}
	return "?" + v.ID
}
func (c IntC) String() string  { return fmt.Sprintf("%d", c.V) }
func (c EnumC) String() string { return c.Name }
func (c BoolC) String() string {
	if c.V {
		return "true"
	}
	return "false"
}

var surface = map[string]string{
	"div": "/", "mod": "%", "=": "==", "distinct": "!=", "and": "&&", "or": "||", "=>": "==>",
}

// Terms print like Tygin source, with parentheses only where its
// precedence needs them (as in the parser: <==> < ==> < || < && < comparisons <
// | < ^ < & < << >> < + - < * / % < unary). 'if' and quantifiers reach as far right as they
// can, so they are wrapped wherever they are an operand.
const (
	precOpen = iota - 1
	precIff
	precImplies
	precOr
	precAnd
	precCmp
	precBor
	precBxor
	precBand
	precShift
	precAdd
	precMul
	precUnary
	precAtom
)

func prec(t Term) int {
	if callOf(t) != nil {
		return precAtom
	}
	if _, ok := t.(*Quant); ok {
		return precOpen
	}
	a, ok := t.(*App)
	if !ok {
		if c, ok := t.(FloatC); ok && (math.Signbit(c.V) || c.Text != "" && c.Text[0] == '-') {
			return precUnary
		}
		if c, ok := t.(IntC); ok && c.V < 0 {
			return precUnary // -1 prints like a negation
		}
		if c, ok := t.(BigC); ok && c.neg() {
			return precUnary
		}
		if c, ok := t.(RealC); ok && c.R[0] == '-' {
			return precUnary
		}
		return precAtom
	}
	switch a.Op {
	case "=>":
		return precImplies
	case "or":
		return precOr
	case "and":
		return precAnd
	case "=":
		if a.iff() {
			return precIff
		}
		return precCmp
	case "distinct", "<", "<=", ">", ">=", "f<", "f<=", "f>", "f>=", "f==":
		return precCmp
	case "|":
		return precBor
	case "^":
		return precBxor
	case "&":
		return precBand
	case "<<", ">>", ">>>":
		return precShift
	case "+", "-", "f+", "f-":
		return precAdd
	case "*", "/", "%", "div", "mod", "f*", "f/", "f%":
		return precMul
	case "neg", "not", "~", "fneg":
		return precUnary
	case "ite":
		return precOpen
	case "b2i":
		return prec(a.Args[0]) // printed as its argument
	}
	return precAtom // select, store, const
}

// iff tells whether a, a '=', prints as '<==>': one of two conditions that
// are more than a name.
func (a *App) iff() bool {
	return a.Args[0].Sort() == SBool && (prec(a.Args[0]) <= precCmp || prec(a.Args[1]) <= precCmp)
}

func (a *App) String() string {
	if a.Call != nil {
		return a.Call.String()
	}
	switch a.Op {
	case "neg":
		if s := a.Args[0].String(); strings.HasPrefix(s, "-") {
			return "-(" + s + ")" // not "--x"
		}
		return "-" + wrap(a.Args[0], precUnary)
	case "not":
		return "!" + wrap(a.Args[0], precUnary)
	case "~":
		return "~" + wrap(a.Args[0], precUnary)
	case "ite":
		return fmt.Sprintf("if %s { %s } else { %s }", a.Args[0], a.Args[1], a.Args[2])
	case "select":
		if c, ok := a.Args[1].(IntC); ok && c.V == -1 {
			if row, ok := a.Args[0].(*App); ok && row.Op == "select" && row.Args[0].Sort().Is2D() {
				return "len(" + row.String() + ")" // a row's length (check/rows.go)
			}
		}
		return wrap(a.Args[0], precAtom) + "[" + a.Args[1].String() + "]"
	case "store":
		v := a.Args[2].String()
		if a.Args[0].Sort() == SArr2Int {
			v = rowCellsOf(a.Args[2]).String()
		}
		return wrap(a.Args[0], precAtom) + "[" + a.Args[1].String() + " := " + v + "]"
	case "seg":
		return wrap(a.Args[0], precAtom) + "[" + a.Args[1].String() + ".." + a.Args[2].String() + "]"
	case "const":
		return "[" + a.Args[0].String() + ", ...]"
	case "b2i":
		return a.Args[0].String() // the same value, read as an int (b2i.go)
	case "=":
		if s := a.Args[0].Sort(); IsFloatSort(s) || s.IsStruct() {
			return "same_value(" + a.Args[0].String() + ", " + a.Args[1].String() + ")" // '==' of floats is f==
		}
		if x, y := rowCellsOf(a.Args[0]), rowCellsOf(a.Args[1]); a.Args[0].Sort() == SArrInt && (isRowRead(x) || isRowRead(y)) {
			if x != a.Args[0] || y != a.Args[1] {
				return (&App{Op: "=", Args: []Term{x, y}}).String() // whole rows
			}
		}
	}
	if IsWrapOp(a.Op) {
		return a.Op + "(" + a.Args[0].String() + ")"
	}
	if IsFloatOp(a.Op) {
		return a.floatString() // float.go
	}
	if a.Op == "real" {
		return "real(" + a.Args[0].String() + ")"
	}
	if isStructOp(a.Op) {
		return a.structOpString() // struct.go
	}
	if isRowOp(a.Op) {
		return a.rowOpString() // rowsort.go
	}
	op := a.Op
	if s, ok := surface[op]; ok {
		op = s
	}
	p := prec(a)
	if p == precIff {
		op = "<==>"
	}
	parts := make([]string, len(a.Args))
	for i, x := range a.Args {
		// Operands bind tighter than the operator; same-level operands
		// are fine on the left of a left-associative operator, on the
		// right of ==>, and anywhere in an n-ary && or ||.
		min := p + 1
		switch {
		case p == precCmp, p == precIff:
		case a.Op == "=>" && i == len(a.Args)-1:
			min = p
		case a.Op == "and" || a.Op == "or":
			if xa, ok := x.(*App); ok && xa.Op == a.Op {
				min = p
			}
		case a.Op != "=>" && i == 0:
			min = p
		}
		parts[i] = wrap(x, min)
	}
	return strings.Join(parts, " "+op+" ")
}

// wrap prints t, in parentheses if it binds less tightly than min.
func wrap(t Term, min int) string {
	if prec(t) < min {
		return "(" + t.String() + ")"
	}
	return t.String()
}

// Constructors with light simplification so messages stay readable.

func Int(v int64) Term { return IntC{v} }
func Bool(v bool) Term { return BoolC{v} }

func Bin(op string, l, r Term) Term {
	if t := realFold(op, l, r); t != nil {
		return t // real.go
	}
	li, lok := l.(IntC)
	ri, rok := r.(IntC)
	if lok && rok {
		switch op {
		case "+", "-", "*":
			// Folded only when the result is an int64: terms are
			// mathematical, so an overflowing sum stays a sum.
			if v, ok := fold64(op, li.V, ri.V); ok {
				return IntC{v}
			}
		case "<":
			return BoolC{li.V < ri.V}
		case "<=":
			return BoolC{li.V <= ri.V}
		case ">":
			return BoolC{li.V > ri.V}
		case ">=":
			return BoolC{li.V >= ri.V}
		case "=":
			return BoolC{li.V == ri.V}
		case "distinct":
			return BoolC{li.V != ri.V}
		}
	}
	if lv, ok := constInt(l); ok {
		if rv, ok := constInt(r); ok {
			switch op {
			case "=":
				return BoolC{lv == rv}
			case "distinct":
				return BoolC{lv != rv}
			}
		}
	}
	if op == "+" && rok && ri.V == 0 {
		return l
	}
	if op == "-" && rok && ri.V == 0 {
		return l
	}
	if op == "+" && lok && li.V == 0 {
		return r
	}
	if op == "and" {
		return And(l, r)
	}
	if op == "or" {
		lb, lok := l.(BoolC)
		rb, rok := r.(BoolC)
		if lok {
			if lb.V {
				return l
			}
			return r
		}
		if rok {
			if rb.V {
				return r
			}
			return l
		}
	}
	if (op == "=") && l.SMT() == r.SMT() {
		return BoolC{true}
	}
	if op == "=" || op == "distinct" {
		// x == true is x, x == false is !x (and != the other way).
		if _, ok := r.(BoolC); ok {
			l, r = r, l
		}
		if b, ok := l.(BoolC); ok && r.Sort() == SBool {
			if b.V == (op == "=") {
				return r
			}
			return Not(r)
		}
	}
	return &App{Op: op, Args: []Term{l, r}}
}

// constInt reads an integer or enum-tag constant.
func constInt(t Term) (int64, bool) {
	switch c := t.(type) {
	case IntC:
		return c.V, true
	case EnumC:
		return c.V, true
	}
	return 0, false
}

// Or is n-ary disjunction; Or() is false.
func Or(ts ...Term) Term {
	var keep []Term
	for _, t := range ts {
		if b, ok := t.(BoolC); ok {
			if b.V {
				return b
			}
			continue
		}
		keep = append(keep, t)
	}
	switch len(keep) {
	case 0:
		return BoolC{false}
	case 1:
		return keep[0]
	}
	return &App{Op: "or", Args: keep}
}

func And(ts ...Term) Term {
	var keep []Term
	for _, t := range ts {
		if b, ok := t.(BoolC); ok {
			if !b.V {
				return b
			}
			continue
		}
		keep = append(keep, t)
	}
	switch len(keep) {
	case 0:
		return BoolC{true}
	case 1:
		return keep[0]
	}
	return &App{Op: "and", Args: keep}
}

func Not(t Term) Term {
	if b, ok := t.(BoolC); ok {
		return BoolC{!b.V}
	}
	if a, ok := t.(*App); ok && a.Op == "not" {
		return a.Args[0]
	}
	return &App{Op: "not", Args: []Term{t}}
}

func Neg(t Term) Term {
	if c, ok := ConstBig(t); ok {
		return BigInt(c.Neg(c)) // terms are mathematical: -(-2^63) is 2^63
	}
	if c, ok := t.(RealC); ok {
		r := c.rat()
		return realOf(r.Neg(r))
	}
	return &App{Op: "neg", Args: []Term{t}}
}

func Implies(a, b Term) Term {
	if ab, ok := a.(BoolC); ok {
		if ab.V {
			return b
		}
		return BoolC{true}
	}
	if bb, ok := b.(BoolC); ok && bb.V {
		return b
	}
	return &App{Op: "=>", Args: []Term{a, b}}
}

func Ite(c, a, b Term) Term {
	if cb, ok := c.(BoolC); ok {
		if cb.V {
			return a
		}
		return b
	}
	if a.SMT() == b.SMT() {
		return a
	}
	return &App{Op: "ite", Args: []Term{c, a, b}}
}

func Eq(a, b Term) Term { return Bin("=", a, b) }

// Subst replaces variables by ID.
func Subst(t Term, m map[string]Term) Term {
	s := subst{m: m}
	return s.term(t)
}

type subst struct {
	m    map[string]Term
	kept map[string]Term // a copy of m for printed calls: the caller may add to m later
}

func (s *subst) term(t Term) Term {
	switch t := t.(type) {
	case *Var:
		if r, ok := s.m[t.ID]; ok {
			return r
		}
		return t
	case *App:
		args := make([]Term, len(t.Args))
		for i, a := range t.Args {
			args[i] = s.term(a)
		}
		return s.called(rebuild(t.Op, args), t.Call)
	case *Quant:
		return s.called(&Quant{All: t.All, Vars: t.Vars, Body: s.term(t.Body),
			Triggers: mapTriggers(t.Triggers, s.term)}, t.Call)
	case *UF:
		args := make([]Term, len(t.Args))
		for i, a := range t.Args {
			args[i] = s.term(a)
		}
		n := *t
		n.Args = args
		return &n
	}
	return t
}

// called marks t, the substituted meaning of the call c (or nil).
func (s *subst) called(t Term, c *Called) Term {
	if c == nil {
		return t
	}
	if s.kept == nil {
		s.kept = maps.Clone(s.m)
	}
	return withCall(t, &Called{of: c, name: c.name, sub: s.kept})
}

func rebuild(op string, args []Term) Term {
	switch op {
	case "neg":
		return Neg(args[0])
	case "not":
		return Not(args[0])
	case "ite":
		return Ite(args[0], args[1], args[2])
	case "and":
		return And(args...)
	case "or":
		return Or(args...)
	case "=>":
		return Implies(args[0], args[1])
	case "/":
		return TruncDiv(args[0], args[1])
	case "%":
		return TruncMod(args[0], args[1])
	case "~":
		return BitNot(args[0])
	case "f%":
		return FMod(args[0], args[1])
	}
	if BitOps[op] {
		return BitBin(op, args[0], args[1])
	}
	if IsWrapOp(op) {
		return Wrap(op, args[0])
	}
	if op == "real" {
		return Real(args[0])
	}
	if strings.HasPrefix(op, getStruct) {
		return Field(args[0], fieldNum(op)) // struct.go
	}
	if strings.HasPrefix(op, mkStruct) {
		return &App{Op: op, Args: args}
	}
	if isRowOp(op) {
		return rebuildRow(op, args) // rowsort.go
	}
	if len(args) == 2 {
		return Bin(op, args[0], args[1])
	}
	return &App{Op: op, Args: args}
}

// FreeVars collects the variables in t.
func FreeVars(t Term, out map[string]*Var) {
	switch t := t.(type) {
	case *Var:
		out[t.ID] = t
	case *App:
		for _, a := range t.Args {
			FreeVars(a, out)
		}
	case *UF:
		for _, a := range t.Args {
			FreeVars(a, out)
		}
	case *Quant:
		inner := map[string]*Var{}
		FreeVars(t.Body, inner)
		for _, g := range t.Triggers {
			for _, x := range g {
				FreeVars(x, inner)
			}
		}
		for _, v := range t.Vars {
			delete(inner, v.ID)
		}
		for id, v := range inner {
			out[id] = v
		}
	}
}

// HasQuant reports whether t contains a quantifier.
func HasQuant(t Term) bool {
	has := false
	walk(t, func(x Term) {
		if _, ok := x.(*Quant); ok {
			has = true
		}
	})
	return has
}

// walk visits t and its subterms.
func walk(t Term, f func(Term)) {
	f(t)
	switch t := t.(type) {
	case *App:
		for _, a := range t.Args {
			walk(a, f)
		}
	case *UF:
		for _, a := range t.Args {
			walk(a, f)
		}
	case *Quant:
		walk(t.Body, f)
		for _, g := range t.Triggers {
			for _, x := range g {
				walk(x, f)
			}
		}
	}
}

// GroundReads gives the indices at which ts read the array arr, without
// those that mention a bound variable.
func GroundReads(ts []Term, arr Term) []Term {
	name := arr.SMT()
	bound := map[string]bool{}
	seen := map[string]bool{}
	var out []Term
	for _, t := range ts {
		walk(t, func(t Term) {
			if q, ok := t.(*Quant); ok {
				for _, v := range q.Vars {
					bound[v.ID] = true
				}
			}
			a, ok := t.(*App)
			if !ok || a.Op != "select" || a.Args[0].SMT() != name {
				return
			}
			vs := map[string]*Var{}
			FreeVars(a.Args[1], vs)
			for id := range vs {
				if bound[id] {
					return
				}
			}
			if key := a.Args[1].SMT(); !seen[key] {
				seen[key] = true
				out = append(out, a.Args[1])
			}
		})
	}
	return out
}
