package check

import (
	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
)

// An operand that names a place ('a' in a[i], f(a, i) and a[i] = v) is
// only looked at when all the operands have run, but what is known of it is
// known from before. A later operand that writes the place, or uses its
// variable up, is found by other rules (fs.wrote, notUsedUpBy, 'both moved
// and borrowed'). Those do not see one that uses the variable up and gives
// it a new value: 'a[{ free(a); a = arr_new(1, 0); 5 }]' would read the
// freed array, or the new one out of its bounds. held finds that from the
// syntax.

// held rejects an operand that assigns the owning 'var' an earlier one
// names a place of.
func (fs *fstate) held(operands ...syntax.Expr) {
	if len(operands) < 2 || fs.ghost || fs.erased > 0 || !fs.assignsInside() {
		return
	}
	for i, x := range operands[:len(operands)-1] {
		v := rootVar(x)
		if v == nil {
			continue
		}
		b := fs.lookupBinding(v.Name)
		if b == nil || !b.mutable || !b.linear() {
			continue
		}
		for _, y := range operands[i+1:] {
			set := map[string]bool{}
			if reassignedIn(y, set); set[v.Name] {
				throw(diag.Errorf(y.Info().Pos, "this assigns '%s' while '%s' is being used", v.Name, srcText(x)).
					Note("compute the value with 'let' before"))
			}
		}
	}
}

// heldElem rejects operands that may swap out the element which the array at
// the place arr is in or is ('g[r]', 'a[i].items', where C has loaded the
// array before they run): 'g[0][5] = { free(replace(g, 0, x)); 1 }' would
// write into the freed row, past the end of the new one. An array inside two
// elements (c[i][j]) may also go by a write into the outer one.
func (fs *fstate) heldElem(arr syntax.Expr, operands ...syntax.Expr) {
	v := rootVar(arr)
	if v == nil || fs.ghost || fs.erased > 0 {
		return
	}
	in := 0
	for x := arr; ; {
		ie, ok := x.(*syntax.IndexE)
		if !ok {
			fe, isField := x.(*syntax.FieldE)
			if !isField {
				break
			}
			x = fe.X
			continue
		}
		in++
		x = ie.Arr
	}
	if in == 0 {
		return
	}
	for _, y := range operands {
		set := map[string]bool{}
		fs.c.assignedIn(y, set)
		fs.fnValueWritesIn(y, set, map[string]bool{})
		if !set[v.Name] && (in == 1 || !fs.mayChange(y, v.Name)) {
			continue
		}
		throw(diag.Errorf(y.Info().Pos, "this may replace elements of '%s' while '%s' is being used", v.Name, srcText(arr)).
			Note("compute the value with 'let' before"))
	}
}

// heldLeft is the same for 't == u', which reads a text, a record or an enum
// on the left in place, after the right side has run. The right side may not
// write it either: the checker compares what it was before.
func (fs *fstate) heldLeft(e *syntax.BinE, lt Ty) {
	if fs.ghost || fs.erased > 0 || hasErr(lt) || !isLinear(lt) {
		return
	}
	v := rootVar(e.L)
	if v == nil || !fs.mayChange(e.R, v.Name) {
		return
	}
	throw(diag.Errorf(e.R.Info().Pos, "this changes '%s' while '%s' is being compared", v.Name, srcText(e.L)).
		Note("compute the value with 'let' before"))
}

// assignsInside reports whether some operand in the function's body assigns
// a 'var'. Few do, so held looks at the others only once.
func (fs *fstate) assignsInside() bool {
	if fs.operandAssigns == 0 {
		fs.operandAssigns = 1
		note := func(x syntax.Expr) {
			if x == nil || fs.operandAssigns == 2 {
				return
			}
			set := map[string]bool{}
			if reassignedIn(x, set); len(set) > 0 {
				fs.operandAssigns = 2
			}
		}
		if body := fs.sig.Decl.Body; body != nil {
			walkExpr(body, func(x syntax.Expr) {
				switch x := x.(type) {
				case *syntax.CallE:
					for _, a := range x.Args {
						note(a)
					}
				case *syntax.IndexE:
					note(x.Idx)
				case *syntax.BlockE:
					for _, s := range x.Stmts {
						switch s := s.(type) {
						case *syntax.AssignIdxS:
							note(s.Idx)
							note(s.Val)
						case *syntax.AssignFieldS:
							note(s.Val)
						}
					}
				}
			})
		}
	}
	return fs.operandAssigns == 2
}
