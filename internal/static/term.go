// Package static holds the index (static) term language and the SMT bridge.
package static

import (
	"fmt"
	"strings"
)

type Sort int

const (
	SInt Sort = iota
	SBool
	SArrInt  // the contents of an array of ints (or enum tags)
	SArrBool // the contents of an array of bools
)

func (s Sort) String() string {
	switch s {
	case SBool:
		return "bool"
	case SArrInt:
		return "arr(int)"
	case SArrBool:
		return "arr(bool)"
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
	}
	return "Int"
}

// ArrayOf is the contents sort of an array with elements of sort s.
func ArrayOf(s Sort) Sort {
	if s == SBool {
		return SArrBool
	}
	return SArrInt
}

// ElemOf is the element sort of a contents sort.
func ElemOf(s Sort) Sort {
	if s == SArrBool {
		return SBool
	}
	return SInt
}

// IsArray reports whether s is a contents sort.
func (s Sort) IsArray() bool { return s == SArrInt || s == SArrBool }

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
}

func (v *Var) Sort() Sort { return v.S }
func (IntC) Sort() Sort   { return SInt }
func (EnumC) Sort() Sort  { return SInt }
func (BoolC) Sort() Sort  { return SBool }
func (a *App) Sort() Sort {
	switch a.Op {
	case "+", "-", "*", "div", "mod", "neg":
		return SInt
	case "ite":
		return a.Args[1].Sort()
	case "select":
		return ElemOf(a.Args[0].Sort())
	case "store":
		return a.Args[0].Sort()
	case "const":
		return ArrayOf(a.Args[0].Sort())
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

// Quant is forall (All) or exists over Vars.
type Quant struct {
	All  bool
	Vars []*Var
	Body Term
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
	return fmt.Sprintf("(%s (%s) %s)", k, strings.Join(parts, " "), q.Body.SMT())
}
func (q *Quant) String() string {
	parts := make([]string, len(q.Vars))
	for i, v := range q.Vars {
		parts[i] = v.String()
	}
	k := "exists"
	if q.All {
		k = "forall"
	}
	return fmt.Sprintf("(%s %s :: %s)", k, strings.Join(parts, ", "), q.Body)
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

func (a *App) String() string {
	switch a.Op {
	case "neg":
		return "-" + paren(a.Args[0])
	case "not":
		return "!" + paren(a.Args[0])
	case "ite":
		return fmt.Sprintf("(if %s then %s else %s)", a.Args[0], a.Args[1], a.Args[2])
	case "select":
		return paren(a.Args[0]) + "[" + a.Args[1].String() + "]"
	case "store":
		return paren(a.Args[0]) + "[" + a.Args[1].String() + " := " + a.Args[2].String() + "]"
	case "const":
		return "[" + a.Args[0].String() + ", ...]"
	}
	op := a.Op
	if s, ok := surface[op]; ok {
		op = s
	}
	parts := make([]string, len(a.Args))
	for i, x := range a.Args {
		parts[i] = paren(x)
	}
	return strings.Join(parts, " "+op+" ")
}

func paren(t Term) string {
	if a, ok := t.(*App); ok && a.Op != "ite" && a.Op != "select" && a.Op != "store" && a.Op != "const" {
		return "(" + a.String() + ")"
	}
	return t.String()
}

// Constructors with light simplification so messages stay readable.

func Int(v int64) Term { return IntC{v} }
func Bool(v bool) Term { return BoolC{v} }

func Bin(op string, l, r Term) Term {
	li, lok := l.(IntC)
	ri, rok := r.(IntC)
	if lok && rok {
		switch op {
		case "+":
			return IntC{li.V + ri.V}
		case "-":
			return IntC{li.V - ri.V}
		case "*":
			return IntC{li.V * ri.V}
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
	if c, ok := t.(IntC); ok {
		return IntC{-c.V}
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
	switch t := t.(type) {
	case *Var:
		if r, ok := m[t.ID]; ok {
			return r
		}
		return t
	case *App:
		args := make([]Term, len(t.Args))
		for i, a := range t.Args {
			args[i] = Subst(a, m)
		}
		return rebuild(t.Op, args)
	case *Quant:
		return &Quant{All: t.All, Vars: t.Vars, Body: Subst(t.Body, m)}
	case *UF:
		args := make([]Term, len(t.Args))
		for i, a := range t.Args {
			args[i] = Subst(a, m)
		}
		n := *t
		n.Args = args
		return &n
	}
	return t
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
		for _, v := range t.Vars {
			delete(inner, v.ID)
		}
		for id, v := range inner {
			out[id] = v
		}
	}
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
	}
}
