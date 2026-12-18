package static

// Relevance filtering of float facts.
//
// floatFacts grows with the square of the roundings a query mentions
// (each against every value, and pairs of them), so a few float
// equations among the path facts cost every later obligation, about
// floats or not: after one mat4_mul, 'assert i >= 0' was a query of 10
// MB and 2 s. When the facts that share nothing with the goal hold many
// roundings, the goal is first asked from the connected facts alone.
// Fewer facts prove less, never more, so "valid" stands; any other
// answer is discarded and the whole query asked, which is the same
// query as without the filter (its result and counterexample too).

// minDroppedRounds is how many rounding operations the unconnected
// facts must hold for the first, filtered query to be worth asking:
// below it the whole query is cheap (milliseconds) and is asked alone.
const minDroppedRounds = 16

// attemptShare divides Solver.TimeoutMs for the filtered query, which
// bounds what it adds to a goal that does not prove.
const attemptShare = 5

// contradictionShare is the same for Solver.Contradictory.
const contradictionShare = 20

// relevantHyps returns the facts connected to goal by a chain of shared
// symbols (free variables and uninterpreted functions), in their order,
// and whether asking them alone is worthwhile. Facts without symbols
// are kept. A goal without symbols ("false": is this point reachable?)
// is about all of the facts.
func relevantHyps(hyps []Term, goal Term) ([]Term, bool) {
	if !hasRounds(hyps, minDroppedRounds) {
		return nil, false
	}
	queue := symbols(goal)
	if len(queue) == 0 {
		return nil, false
	}
	syms := make([][]string, len(hyps))
	users := map[string][]int{}
	keep := make([]bool, len(hyps))
	for i, h := range hyps {
		syms[i] = symbols(h)
		keep[i] = len(syms[i]) == 0
		for _, s := range syms[i] {
			users[s] = append(users[s], i)
		}
	}
	seen := map[string]bool{}
	for len(queue) > 0 {
		s := queue[len(queue)-1]
		queue = queue[:len(queue)-1]
		if seen[s] {
			continue
		}
		seen[s] = true
		for _, i := range users[s] {
			if !keep[i] {
				keep[i] = true
				queue = append(queue, syms[i]...)
			}
		}
	}
	var kept, dropped []Term
	for i, h := range hyps {
		if keep[i] {
			kept = append(kept, h)
		} else {
			dropped = append(dropped, h)
		}
	}
	if !hasRounds(dropped, minDroppedRounds) {
		return nil, false
	}
	return kept, true
}

// symbols lists the free variables and uninterpreted functions of t
// (in no particular order: only the set matters).
func symbols(t Term) []string {
	vars := map[string]*Var{}
	FreeVars(t, vars)
	out := make([]string, 0, len(vars))
	for id := range vars {
		out = append(out, id)
	}
	walk(t, func(x Term) {
		if u, ok := x.(*UF); ok {
			out = append(out, "uf "+u.Name)
		}
	})
	return out
}

// hasRounds reports whether ts apply at least n rounding float
// operations (and square roots), counted where they occur.
func hasRounds(ts []Term, n int) bool {
	for _, t := range ts {
		walk(t, func(x Term) {
			if a, ok := x.(*App); ok {
				switch a.Op {
				case "f+", "f-", "f*", "f/", "to_float", "to_f32", "sqrt":
					n--
				}
			}
		})
		if n <= 0 {
			return true
		}
	}
	return false
}
