package static

import "strconv"

// Eval computes an int or bool term in a counterexample model (values
// by variable ID, as Solver.Check returns them). It reports false when
// the term needs something the model does not give: a variable it
// leaves out, array contents, a spec function or a quantifier.
// Ints are returned as is, bools as 0 or 1.
func Eval(t Term, model map[string]string) (int64, bool) {
	switch t := t.(type) {
	case IntC:
		return t.V, true
	case EnumC:
		return t.V, true
	case BoolC:
		return b2i(t.V), true
	case *Var:
		s, ok := model[t.ID]
		if !ok || t.S == SReal {
			return 0, false
		}
		switch s {
		case "true":
			return 1, true
		case "false":
			return 0, true
		}
		v, err := strconv.ParseInt(s, 10, 64)
		return v, err == nil
	case *App:
		args := make([]int64, len(t.Args))
		if t.Op == "ite" {
			c, ok := Eval(t.Args[0], model)
			if !ok {
				return 0, false
			}
			if c != 0 {
				return Eval(t.Args[1], model)
			}
			return Eval(t.Args[2], model)
		}
		for i, a := range t.Args {
			v, ok := Eval(a, model)
			if !ok {
				return 0, false
			}
			args[i] = v
		}
		return evalOp(t.Op, args)
	}
	return 0, false
}

func evalOp(op string, a []int64) (int64, bool) {
	if op == "~" || BitOps[op] || IsWrapOp(op) {
		return evalBit(op, a) // bits.go
	}
	switch op {
	case "neg":
		return -a[0], true
	case "not":
		return 1 - a[0], true
	case "b2i":
		return a[0], true // bools evaluate to 0 or 1 (b2i.go)
	case "and", "or":
		r := a[0]
		for _, x := range a[1:] {
			if op == "and" {
				r &= x
			} else {
				r |= x
			}
		}
		return r, true
	}
	if len(a) != 2 {
		return 0, false
	}
	x, y := a[0], a[1]
	switch op {
	case "+", "-", "*":
		return fold64(op, x, y) // false past int64: the model's value is not one
	case "/":
		if y == 0 {
			return 0, false
		}
		return x / y, true
	case "%":
		if y == 0 {
			return 0, false
		}
		return x % y, true
	case "div", "mod":
		if y == 0 {
			return 0, false
		}
		q, r := x/y, x%y // Euclidean: 0 <= r < |y|
		if r < 0 {
			if y > 0 {
				q--
			} else {
				q++
			}
			r = x - q*y
		}
		if op == "div" {
			return q, true
		}
		return r, true
	case "=":
		return b2i(x == y), true
	case "distinct":
		return b2i(x != y), true
	case "<":
		return b2i(x < y), true
	case "<=":
		return b2i(x <= y), true
	case ">":
		return b2i(x > y), true
	case ">=":
		return b2i(x >= y), true
	case "=>":
		return b2i(x == 0 || y != 0), true
	}
	return 0, false
}

func b2i(b bool) int64 {
	if b {
		return 1
	}
	return 0
}
