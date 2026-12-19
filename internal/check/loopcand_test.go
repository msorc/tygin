package check

import (
	"fmt"
	"testing"

	"github.com/msorc/tygin/internal/syntax"
)

// SetInference turns the inference of loop invariants on or off, for tests
// that compare with the plain check.
func SetInference(on bool) { inferLoops = on }

// TestStepOf reads off what one iteration adds to c.
func TestStepOf(t *testing.T) {
	for _, c := range []struct{ body, want string }{
		{"c = c + 1;", "1..1"},
		{"c = 2 + c; c = c - 5;", "-3..-3"},
		{"if p { c = c + 1; }", "0..1"},
		{"if p { c = c + 1; } else { c = c - 2; }", "-2..1"},
		{"c = if p { c + 4 } else { c };", "0..4"},
		{"match e { None => { c = c + 1; } Some(x) => { c = c + 3; } }", "1..3"},
		{"match e { None => {} Some(c) => { c = c + 3; } }", "0..0"}, // another c
		{"if p { c = c + 5; continue; } c = c + 1;", "1..5"},
		{"if p { c = 100; } c = c + 1;", "none"},
		{"if p { c = c + 9; break; } c = c + 1;", "1..1"}, // the loop ends there
		{"c = c + 1; break;", "none"},                     // there is no next iteration
		{"c = c + k;", "none"},
		{"c = c * 2;", "none"},
		{"for j in 0..3 { c = c + 1; }", "none"},
		{"for j in 0..3 { d = d + 1; } c = c + 1;", "1..1"},
		{"while p { if q { continue; } d = d + 1; } c = c + 1;", "1..1"}, // that loop's 'continue'
		{"var c = 0; c = c + 7;", "0..0"},
		{"c = c + 1; let c = 4; if p { continue; } c = c + 7;", "1..1"},
		{"{ c = c + 1; } let x = { c = c + 1; 3 };", "2..2"},
		{"let x = f({ c = c + 1; 3 });", "none"},
		{"let f = |y: int| { c = c + 1; c };", "none"},
		{"d = c;", "0..0"},
		{"c = c + 4000000000;", "none"},
	} {
		prog, err := syntax.Parse("fn f() { while p { " + c.body + " } }")
		if err != nil {
			t.Fatalf("%s: %v", c.body, err)
		}
		loop := prog.Decls[0].Body.(*syntax.BlockE).Stmts[0].(*syntax.WhileS)
		got := "none"
		if s := stepOf("c", loop.Body); s != nil {
			got = fmt.Sprintf("%d..%d", s.lo, s.hi)
		}
		if got != c.want {
			t.Errorf("%s: %s, want %s", c.body, got, c.want)
		}
	}
}
