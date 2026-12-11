package check

import (
	"time"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
)

// Obligation is one proof obligation as the solver answered it, for
// 'tygin check -stability' (cmd/tygin/stability.go).
type Obligation struct {
	Pos    diag.Pos
	Msg    string
	Goal   string // as printed in messages
	Result static.Result
	Time   time.Duration
}

// Observe, when set, is called with every proof obligation (from the
// goroutines that check bodies: it must be safe for concurrent use).
var Observe func(Obligation)

// solve asks the solver whether the facts prove goal, the obligation
// at pos (msg is its message), and tells Observe.
func (fs *fstate) solve(goal static.Term, pos diag.Pos, msg string) (static.Result, map[string]string, error) {
	if Observe == nil {
		return fs.c.solver.Check(fs.vars, fs.hyps, goal)
	}
	start := time.Now()
	r, m, err := fs.c.solver.Check(fs.vars, fs.hyps, goal)
	if err == nil {
		Observe(Obligation{Pos: pos, Msg: msg, Goal: goal.String(), Result: r, Time: time.Since(start)})
	}
	return r, m, err
}
