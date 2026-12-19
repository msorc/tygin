package check

import (
	"time"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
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
// goroutines that check bodies: it must be safe for concurrent use),
// once the body it is in has been checked.
var Observe func(Obligation)

// solve asks the solver whether the facts prove goal, the obligation
// at pos (msg is its message), and tells Observe.
func (fs *fstate) solve(goal static.Term, pos diag.Pos, msg string) (static.Result, map[string]string, error) {
	start := time.Now()
	r, m, err := fs.c.solver.Check(fs.vars, fs.hyps, goal)
	if err == nil {
		r, m, err = fs.withBytes(goal, r, m) // textbytes.go
	}
	fs.observe(goal, pos, msg, r, err, start)
	return r, m, err
}

// cheaplyValid is solve for a goal that something else can stand for (a
// runtime test) or that may just as well fail: whether the solver proves
// it with a small, fixed amount of work (static.Solver.Cheap).
func (fs *fstate) cheaplyValid(goal static.Term, pos diag.Pos, msg string) bool {
	start := time.Now()
	r, err := fs.c.solver.Cheap(fs.vars, fs.hyps, goal)
	fs.observe(goal, pos, msg, r, err, start)
	if err != nil {
		throw(diag.Errorf(pos, "SMT solver error: %v", err))
	}
	return r == static.Valid
}

func (fs *fstate) observe(goal static.Term, pos diag.Pos, msg string, r static.Result, err error, start time.Time) {
	if Observe != nil && err == nil {
		fs.pass.obs = append(fs.pass.obs, Obligation{Pos: pos, Msg: msg, Goal: goal.String(), Result: r, Time: time.Since(start)})
	}
}
