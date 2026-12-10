package static

import (
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"sort"
	"strings"
)

// Result of a validity query.
type Result int

const (
	Valid Result = iota
	Invalid
	Unknown
)

// Solver discharges proof obligations by calling an external SMT
// solver (Z3 by default) over SMT-LIB 2.
type Solver struct {
	Path      string
	TimeoutMs int
	Queries   int
	cache     map[string]cached
}

type cached struct {
	r Result
	m map[string]string
}

func NewSolver() (*Solver, error) {
	path := os.Getenv("TYGIN_SMT")
	if path == "" {
		path = "z3"
	}
	full, err := exec.LookPath(path)
	if err != nil {
		return nil, fmt.Errorf("SMT solver %q not found on PATH (install Z3, or set TYGIN_SMT)", path)
	}
	return &Solver{Path: full, TimeoutMs: 5000, cache: map[string]cached{}}, nil
}

// Check asks whether hyps ⊢ goal for all values of vars. If not, it
// returns a counterexample model keyed by variable ID.
func (s *Solver) Check(vars []*Var, hyps []Term, goal Term) (Result, map[string]string, error) {
	if b, ok := goal.(BoolC); ok && b.V {
		return Valid, nil, nil
	}
	used := map[string]*Var{}
	for _, h := range hyps {
		FreeVars(h, used)
	}
	FreeVars(goal, used)
	for _, v := range vars {
		if _, ok := used[v.ID]; ok {
			used[v.ID] = v
		}
	}
	ids := make([]string, 0, len(used))
	for id := range used {
		ids = append(ids, id)
	}
	sort.Strings(ids)

	var b strings.Builder
	fmt.Fprintf(&b, "(set-option :produce-models true)\n(set-option :timeout %d)\n", s.TimeoutMs)
	for _, id := range ids {
		fmt.Fprintf(&b, "(declare-const %s %s)\n", id, used[id].S.smt())
	}
	for _, h := range hyps {
		if c, ok := h.(BoolC); ok && c.V {
			continue
		}
		fmt.Fprintf(&b, "(assert %s)\n", h.SMT())
	}
	fmt.Fprintf(&b, "(assert (not %s))\n(check-sat)\n(get-model)\n", goal.SMT())
	script := b.String()
	if c, ok := s.cache[script]; ok {
		return c.r, c.m, nil
	}
	s.Queries++

	cmd := exec.Command(s.Path, "-in", "-smt2")
	cmd.Stdin = strings.NewReader(script)
	var out bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &out
	_ = cmd.Run() // z3 exits non-zero when (get-model) follows unsat
	text := strings.TrimSpace(out.String())
	first, rest, _ := strings.Cut(text, "\n")
	var res cached
	switch strings.TrimSpace(first) {
	case "unsat":
		res = cached{Valid, nil}
	case "sat":
		res = cached{Invalid, parseModel(rest)}
	case "unknown", "timeout":
		res = cached{Unknown, nil}
	default:
		return Unknown, nil, fmt.Errorf("unexpected solver output: %s\n--- query ---\n%s", text, script)
	}
	s.cache[script] = res
	return res.r, res.m, nil
}

// parseModel reads (define-fun x () Int 5) entries from a Z3 model.
func parseModel(s string) map[string]string {
	m := map[string]string{}
	toks := tokenizeSexp(s)
	for i := 0; i+1 < len(toks); i++ {
		if toks[i] == "(" && toks[i+1] == "define-fun" && i+5 < len(toks) {
			name := toks[i+2]
			// skip "(" ")" sort
			j := i + 3
			if toks[j] == "(" && toks[j+1] == ")" {
				j += 2
			}
			j++ // sort
			val, _ := readSexp(toks, j)
			m[name] = prettyValue(val)
		}
	}
	return m
}

func tokenizeSexp(s string) []string {
	var toks []string
	cur := ""
	flush := func() {
		if cur != "" {
			toks = append(toks, cur)
			cur = ""
		}
	}
	for _, c := range s {
		switch c {
		case '(', ')':
			flush()
			toks = append(toks, string(c))
		case ' ', '\n', '\t', '\r':
			flush()
		default:
			cur += string(c)
		}
	}
	flush()
	return toks
}

func readSexp(toks []string, i int) (string, int) {
	if i >= len(toks) {
		return "", i
	}
	if toks[i] != "(" {
		return toks[i], i + 1
	}
	depth := 0
	var parts []string
	for ; i < len(toks); i++ {
		parts = append(parts, toks[i])
		if toks[i] == "(" {
			depth++
		} else if toks[i] == ")" {
			depth--
			if depth == 0 {
				return strings.Join(parts, " "), i + 1
			}
		}
	}
	return strings.Join(parts, " "), i
}

func prettyValue(v string) string {
	v = strings.ReplaceAll(v, "( ", "(")
	v = strings.ReplaceAll(v, " )", ")")
	if strings.HasPrefix(v, "(- ") && strings.HasSuffix(v, ")") {
		return "-" + strings.TrimSuffix(strings.TrimPrefix(v, "(- "), ")")
	}
	return v
}
