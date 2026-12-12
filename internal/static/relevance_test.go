package static

import (
	"fmt"
	"reflect"
	"strings"
	"testing"
)

// roundFacts are facts about n rounded sums over the floats x_name.
func roundFacts(name string, n int) []Term {
	x := &Var{ID: "x_" + name, Display: "x_" + name, S: SFloat}
	out := make([]Term, n)
	for i := range out {
		r := &Var{ID: fmt.Sprintf("r%d_%s", i, name), S: SFloat}
		out[i] = FBin("==", r, FBin("+", x, Float(float64(i), ""), nil), nil)
	}
	return out
}

func intVar(id string) *Var { return &Var{ID: id, Display: id, S: SInt} }

func TestRelevantHyps(t *testing.T) {
	i, j, k, n := intVar("i"), intVar("j"), intVar("k"), intVar("n")
	ij := Bin("<", i, j)
	jn := Bin("<", j, n) // connected to i only through j
	other := Bin(">", k, Int(0))
	ground := Bool(false)
	uf := func(arg Term) Term {
		return Bin(">=", &UF{Name: "f", Display: "f", ArgSorts: []Sort{SInt}, Ret: SInt, Args: []Term{arg}}, Int(0))
	}
	floats := roundFacts("a", minDroppedRounds)
	hyps := append([]Term{other, jn, ij, ground, uf(k)}, floats...)
	goal := Bin(">=", i, Int(0))

	got, ok := relevantHyps(hyps, goal)
	if want := []Term{jn, ij, ground}; !ok || !reflect.DeepEqual(got, want) {
		t.Errorf("got %v, %v, want %v", got, ok, want)
	}
	// An uninterpreted function is a shared symbol.
	got, ok = relevantHyps(hyps, uf(i))
	if want := []Term{other, jn, ij, ground, uf(k)}; !ok || !reflect.DeepEqual(got, want) {
		t.Errorf("uf: got %v, %v, want %v", got, ok, want)
	}
	// Few roundings to drop: the whole query is cheap.
	if _, ok := relevantHyps(append([]Term{ij}, roundFacts("a", minDroppedRounds-1)...), goal); ok {
		t.Error("filtered although little float work would be dropped")
	}
	// The roundings are about the goal: nothing to drop.
	x := &Var{ID: "x_a", S: SFloat}
	if _, ok := relevantHyps(floats, FBin("<", x, Float(1, ""), nil)); ok {
		t.Error("filtered although the float facts are connected to the goal")
	}
	// "false" asks about all of the facts.
	if _, ok := relevantHyps(hyps, Bool(false)); ok {
		t.Error("filtered a goal without symbols")
	}
}

// askLogged runs one Check on a new solver: its answer, the queries it
// asked and the obligations it counted.
func askLogged(t *testing.T, hyps []Term, goal Term) (Result, map[string]string, []string, int) {
	t.Helper()
	s, err := NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer s.Close()
	s.DisableDiskCache()
	var scripts []string
	s.OnQuery = func(q string) { scripts = append(scripts, q) }
	r, m, err := s.Check(nil, hyps, goal)
	if err != nil {
		t.Fatal(err)
	}
	return r, m, scripts, s.Queries()
}

func isAttempt(script string) bool { return strings.HasPrefix(script, "(set-option :timeout ") }

func TestFilteredQuery(t *testing.T) {
	i := intVar("i")
	hyps := append([]Term{Bin(">", i, Int(0))}, roundFacts("a", 20)...)
	r, _, scripts, n := askLogged(t, hyps, Bin(">=", i, Int(0)))
	if r != Valid || n != 1 || len(scripts) != 1 || !isAttempt(scripts[0]) {
		t.Fatalf("result %v, %d obligations, queries %q", r, n, scripts)
	}
	if strings.Contains(scripts[0], "tgf_") {
		t.Errorf("the filtered query still speaks of floats:\n%s", scripts[0])
	}
	if _, _, again, _ := askLogged(t, hyps, Bin(">=", i, Int(0))); !reflect.DeepEqual(again, scripts) {
		t.Errorf("the queries differ between runs:\n%q\n%q", scripts, again)
	}
}

// A goal that holds only because facts sharing nothing with it
// contradict each other needs the whole query.
func TestFilteredQueryFallback(t *testing.T) {
	i, p := intVar("i"), intVar("p")
	hyps := append([]Term{Bin(">", p, Int(0)), Bin("<", p, Int(0))}, roundFacts("a", 20)...)
	r, m, scripts, n := askLogged(t, hyps, Bin(">=", i, Int(0)))
	if r != Valid || m != nil || n != 1 {
		t.Fatalf("result %v %v, %d obligations", r, m, n)
	}
	if len(scripts) != 2 || !isAttempt(scripts[0]) || isAttempt(scripts[1]) {
		t.Fatalf("want a filtered query, then the whole one: %q", scripts)
	}
}

// A refuted goal's counterexample is that of the whole query.
func TestFilteredQueryCounterexample(t *testing.T) {
	i, p := intVar("i"), intVar("p")
	hyps := append([]Term{Bin("=", p, Int(7))}, roundFacts("a", 20)...)
	r, m, scripts, n := askLogged(t, hyps, Bin(">=", i, Int(0)))
	if r != Invalid || n != 1 || len(scripts) != 2 {
		t.Fatalf("result %v, %d obligations, %d queries", r, n, len(scripts))
	}
	if m["p"] != "7" || !strings.HasPrefix(m["i"], "-") {
		t.Errorf("counterexample %v", m)
	}
}
