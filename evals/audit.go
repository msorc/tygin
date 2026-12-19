package main

import (
	"encoding/json"
	"errors"
	"maps"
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

// audit runs 'tygin audit' on the files of a solution, and counts once what
// a file and one that imports it have in common. What std relies on is not
// counted.
func (g *grader) audit(dir string, files ...string) (auditResult, error) {
	type entry struct {
		Kind, File, Detail string
		Line, Col          int
	}
	var r auditResult
	seen := map[entry]bool{}
	for _, f := range files {
		out := g.run(dir, nil, "", g.tygin, "audit", "-json", "--no-color", f)
		if out.code != 0 {
			return r, errors.New(out.failure())
		}
		var rep struct{ Entries []entry }
		if err := json.Unmarshal([]byte(out.stdout), &rep); err != nil {
			return r, err
		}
		earlier := maps.Clone(seen)
		for _, e := range rep.Entries {
			if earlier[e] {
				continue
			}
			seen[e] = true
			switch {
			case e.Kind == "runtime":
				r.Runtime++
			case slices.Contains(denied, e.Kind):
				r.Escapes = append(r.Escapes, e.Kind+": "+e.Detail)
			}
		}
	}
	return r, nil
}

func firstLine(s string) string {
	s, _, _ = strings.Cut(strings.TrimSpace(s), "\n")
	return s
}
