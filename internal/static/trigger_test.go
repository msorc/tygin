package static

import (
	"strings"
	"testing"
)

func TestTriggers(t *testing.T) {
	i := &Var{ID: "i", Display: "i", S: SInt}
	j := &Var{ID: "j", Display: "j", S: SInt}
	a := &Var{ID: "a", Display: "a", S: SArrInt}
	b := &Var{ID: "b", Display: "b", S: SBool}
	read := Select(a, i)
	q := &Quant{All: true, Vars: []*Var{i}, Body: Bin(">", read, Int(0)), Triggers: [][]Term{{read}}}
	if got := q.SMT(); !strings.Contains(got, ":pattern ((select a i))") {
		t.Errorf("SMT: %s", got)
	}
	if got := q.String(); got != "forall i {a[i]} :: a[i] > 0" {
		t.Errorf("String: %s", got)
	}
	// Substitution keeps the trigger in step with the body.
	s := Subst(q, map[string]Term{"a": Store(a, Int(1), Int(2))}).(*Quant)
	if got := s.SMT(); !strings.Contains(got, ":pattern ((select (store a 1 2) i))") {
		t.Errorf("after Subst: %s", got)
	}
	for _, c := range []struct {
		vars  []*Var
		group []Term
		want  string
	}{
		{[]*Var{i}, []Term{Select(a, Bin("+", i, Int(1)))}, ""},
		{[]*Var{i, j}, []Term{Select(a, i), Select(a, j)}, ""},
		{[]*Var{i, j}, []Term{Select(a, i)}, "does not mention the bound variable 'j'"},
		{[]*Var{i}, []Term{Bin("+", i, Int(1))}, "is an array read"},
		{[]*Var{i}, []Term{Select(a, Ite(b, i, Int(0)))}, "may contain only"},
		{[]*Var{i}, []Term{Select(a, Int(0)), Select(a, i)}, "names no bound variable"},
	} {
		got := TriggerOK(c.vars, c.group)
		if (c.want == "") != (got == "") || !strings.Contains(got, c.want) {
			t.Errorf("TriggerOK(%v) = %q, want %q", c.group, got, c.want)
		}
	}
	// An invalid group is left out of the query, not sent to the solver.
	bad := &Quant{All: true, Vars: []*Var{i}, Body: Bin(">", read, Int(0)), Triggers: [][]Term{{Select(a, Ite(b, i, Int(0)))}}}
	if strings.Contains(bad.SMT(), ":pattern") {
		t.Errorf("invalid trigger sent: %s", bad.SMT())
	}
}
