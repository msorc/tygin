package syntax

import "github.com/misha/tygin/internal/diag"

// OperatorDecl is 'operator + = vec3_add': 'a + b' on the types of the
// function's parameters is another way to write 'vec3_add(a, b)'. A
// function of one parameter gives the unary operator. The checker finds
// the function by the operands' types (check/operators.go).
type OperatorDecl struct {
	Pos   diag.Pos // of 'operator'
	Op    string
	Fn    string
	FnPos diag.Pos
}

// Operators are the operators an 'operator' line may declare.
var Operators = map[string]bool{"+": true, "-": true, "*": true, "/": true, "%": true}

// isOperator tells whether 'operator' starts here: a keyword only at the
// top level, where no declaration starts with another name.
func (p *parser) isOperator() bool {
	t := p.peek()
	return t.Kind == Ident && t.Text == "operator"
}

func (p *parser) operatorDecl() *OperatorDecl {
	od := &OperatorDecl{Pos: p.next().Pos}
	t := p.next()
	if !Operators[t.Text] || t.Kind != Punct {
		err := diag.Errorf(t.Pos, "'operator' declares one of + - * / %%, found %s", t).
			Note("write 'operator + = vec3_add' with the name of the function it calls")
		switch t.Text {
		case "==", "!=":
			err = err.Note("'==' and '!=' compare structs field by field without a declaration")
		case "<", "<=", ">", ">=":
			err = err.Note("'<' compares structs field by field, in declaration order, without a declaration")
		}
		panic(bail{err})
	}
	od.Op = t.Text
	p.expect("=")
	fn := p.qident("the name of the function that '" + od.Op + "' calls")
	od.Fn, od.FnPos = fn.Text, fn.Pos
	p.accept(";")
	return od
}
