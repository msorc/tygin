package check

import (
	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// BodyFacts is what 'tygin mutate' (cmd/tygin/mutate.go) asks about a
// program that verifies.
type BodyFacts struct {
	// Checked has the functions whose bodies were checked, by position: a
	// generic that nothing instantiates is not among them.
	Checked map[diag.Pos]bool
	// Writes has the functions that write what a & parameter borrows.
	Writes map[diag.Pos]bool
	// Runtime counts the places tested at run time, in checked and
	// trusted fns, because a proof failed there.
	Runtime int
}

// CheckMutant is Check for a program that only has to be told apart from
// one that verifies: a declaration's first error ends its check. The
// facts are nil if there are errors other than about 'main'.
func CheckMutant(prog *syntax.Program, solver *static.Solver) ([]*diag.Error, *BodyFacts) {
	var facts *BodyFacts
	info := &Info{at: map[diag.Pos][]*Entry{}, first: true}
	info.audit = func(c *checker, declared []*syntax.FnDecl) {
		facts = &BodyFacts{Checked: map[diag.Pos]bool{}, Writes: map[diag.Pos]bool{}}
		for _, s := range c.sigs {
			facts.Checked[s.Decl.Pos] = true
		}
		for _, d := range declared {
			for _, w := range c.writeSets[baseName(d.Name)] {
				if w {
					facts.Writes[d.Pos] = true
				}
			}
		}
		a := newAuditor(c, func(string) bool { return false })
		a.run(declared)
		for _, e := range a.out {
			if e.Kind == AuditRuntime {
				facts.Runtime++
			}
		}
	}
	errs, _ := diag.Split(checkProgram(prog, solver, info, Options{}))
	return errs, facts
}
