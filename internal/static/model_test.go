package static

import "testing"

// A model value that is raw SMT (a lambda for an array) is left out, so
// a counterexample never prints it.
func TestParseModelSkipsRawSMT(t *testing.T) {
	m := parseModel("(\n  (define-fun x () Int 5)\n  (define-fun a () (Array Int Int)\n    (lambda ((x!1 Int)) (ite (= x!1 1) 3 0)))\n  (define-fun y () Int (- 2))\n)")
	if m["x"] != "5" || m["y"] != "-2" {
		t.Errorf("model %v", m)
	}
	if v, ok := m["a"]; ok {
		t.Errorf("a = %q should be omitted", v)
	}
}
