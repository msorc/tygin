package main

import (
	"encoding/json"
	"errors"
	"slices"
	"strings"
)

// auditResult is what a solution relies on beyond proofs.
type auditResult struct {
	Escapes []string `json:"escapes"`        // the denied kinds it uses, each with its detail
	Runtime int      `json:"runtime_checks"` // left in checked fns
}

// denied are the kinds of 'tygin audit' entries that fail a solution unless
// its task allows them ('assume' is of kind trusted).
var denied = []string{"trusted", "axiom", "extern", "overflow", "todo"}

// audit runs 'tygin audit' on a solution. What std relies on is not counted.
func (g *grader) audit(dir, file string) (auditResult, error) {
	var r auditResult
	out := g.run(dir, nil, "", g.tygin, "audit", "-json", "--no-color", file)
	if out.code != 0 {
		return r, errors.New(out.failure())
	}
	var rep struct {
		Entries []struct{ Kind, Detail string }
	}
	if err := json.Unmarshal([]byte(out.stdout), &rep); err != nil {
		return r, err
	}
	for _, e := range rep.Entries {
		switch {
		case e.Kind == "runtime":
			r.Runtime++
		case slices.Contains(denied, e.Kind):
			r.Escapes = append(r.Escapes, e.Kind+": "+e.Detail)
		}
	}
	return r, nil
}

func firstLine(s string) string {
	s, _, _ = strings.Cut(strings.TrimSpace(s), "\n")
	return s
}
