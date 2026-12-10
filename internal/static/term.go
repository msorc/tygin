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
)

func (s Sort) String() string {
	if s == SBool {
		return "bool"
	}
	return "int"
}

func (s Sort) smt() string {
	if s == SBool {
		return "Bool"
	}
	return "Int"
}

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
	}
	return SBool
}

func (v *Var) SMT() string { return v.ID }
func (c IntC) SMT() string {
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
	if a, ok := t.(*App); ok && a.Op != "ite" {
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
	}
}
