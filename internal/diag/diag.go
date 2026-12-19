// Package diag formats compiler diagnostics with source excerpts.
package diag

import (
	"fmt"
	"strings"
)

// Pos is a position in a source file (1-based line and column, in
// bytes). File is empty for the root file of a program and holds the
// path of an imported file otherwise (see internal/load).
type Pos struct {
	Line, Col int
	File      string
}

func (p Pos) String() string {
	if p.File != "" {
		return fmt.Sprintf("%s:%d:%d", p.File, p.Line, p.Col)
	}
	return fmt.Sprintf("%d:%d", p.Line, p.Col)
}

// Before reports whether p comes before q in the same file.
func (p Pos) Before(q Pos) bool {
	return p.Line < q.Line || (p.Line == q.Line && p.Col < q.Col)
}

// Error is a single diagnostic.
type Error struct {
	Pos   Pos
	Msg   string
	Notes []string
	// Warning marks a diagnostic that does not fail the check (rendered
	// "warning:"; the language server gives it severity Warning).
	Warning bool
	// Overflow marks a warning that is one only because of 'overflow
	// warn' (or --warn-overflow): by default it is an error.
	Overflow bool

	// Ask, for an error about a name that does not exist (or does not fit
	// its argument), is what its use tells about the meant one;
	// internal/load answers with a note.
	Ask *Ask
	// Sig marks an error whose notes show the signature of the call it is about.
	Sig bool

	// What the solver said about a failed proof (empty for other errors).
	// The text shows the goal and the counterexample among the notes
	// (AllNotes); set them with SetGoal and SetCounterexample.
	Verdict        Verdict
	Goal           string  // what could not be proved, as source
	Counterexample []Value // in display order, by the program's names
	// Partial marks a counterexample found without the facts that apply
	// spec fns to slices.
	Partial bool

	goalAt, cexAt int // how many notes come before each
}

// Ask describes the use of a wrong name.
type Ask struct {
	Name   string   // as the source writes it
	Kind   string   // "function", "type", "variable", "trait" or "bound"
	Recv   string   // the type of the first argument, "" if not known
	Method bool     // written x.Name(..)
	Args   int      // the number of arguments, x included
	Wrong  bool     // the name exists, but does not take its first argument
	Locals []string // the local variables in scope
}

// Verdict is the solver's answer about a failed proof.
type Verdict string

const (
	Refuted Verdict = "refuted" // the facts allow the goal to be false
	Timeout Verdict = "timeout"
	Unknown Verdict = "unknown" // the solver gave up
)

// Value is one name of a counterexample with its value.
type Value struct{ Name, Value string }

// SetGoal records the goal of a failed proof, shown after the notes so far.
func (e *Error) SetGoal(goal string) { e.Goal, e.goalAt = goal, len(e.Notes) }

// SetCounterexample records a counterexample, shown after the notes so far.
func (e *Error) SetCounterexample(vs []Value, partial bool) {
	e.Counterexample, e.Partial, e.cexAt = vs, partial, len(e.Notes)
}

// AllNotes is the notes as people read them, with the goal and the
// counterexample in their places.
func (e *Error) AllNotes() []string {
	out := make([]string, 0, len(e.Notes)+2)
	for i := 0; i <= len(e.Notes); i++ {
		if e.Goal != "" && e.goalAt == i {
			out = append(out, "cannot prove: "+e.Goal)
		}
		if len(e.Counterexample) > 0 && e.cexAt == i {
			parts := make([]string, len(e.Counterexample))
			for k, v := range e.Counterexample {
				parts[k] = v.Name + " = " + v.Value
			}
			what := "counterexample: "
			if e.Partial {
				what = "counterexample, ignoring the facts that apply spec fns to slices a[i..j]: "
			}
			out = append(out, what+strings.Join(parts, ", "))
		}
		if i < len(e.Notes) {
			out = append(out, e.Notes[i])
		}
	}
	return out
}

func (e *Error) Error() string { return e.Pos.String() + ": " + e.Msg }

// Errorf builds a diagnostic.
func Errorf(p Pos, format string, args ...any) *Error {
	return &Error{Pos: p, Msg: fmt.Sprintf(format, args...)}
}

// Note appends an explanatory note and returns the error.
func (e *Error) Note(format string, args ...any) *Error {
	e.Notes = append(e.Notes, fmt.Sprintf(format, args...))
	return e
}

// Render formats the error against the source text, Rust/Elm style.
func Render(file, src string, e *Error, color bool) string {
	red, blue, bold, reset := "", "", "", ""
	if color {
		red, blue, bold, reset = "\x1b[31;1m", "\x1b[34;1m", "\x1b[1m", "\x1b[0m"
	}
	var b strings.Builder
	kind := "error"
	if e.Warning {
		kind = "warning"
		if color {
			red = "\x1b[33;1m"
		}
	}
	fmt.Fprintf(&b, "%s%s%s%s: %s%s\n", red, kind, reset, bold, e.Msg, reset)
	fmt.Fprintf(&b, "  %s-->%s %s:%d:%d\n", blue, reset, file, e.Pos.Line, e.Pos.Col)
	lines := strings.Split(src, "\n")
	if src != "" && e.Pos.Line >= 1 && e.Pos.Line <= len(lines) {
		line := strings.ReplaceAll(lines[e.Pos.Line-1], "\t", "    ")
		num := fmt.Sprintf("%d", e.Pos.Line)
		pad := strings.Repeat(" ", len(num))
		fmt.Fprintf(&b, "%s %s|%s\n", pad, blue, reset)
		fmt.Fprintf(&b, "%s%s %s|%s %s\n", blue, num, blue, reset, line)
		col := e.Pos.Col - 1
		if col < 0 {
			col = 0
		}
		fmt.Fprintf(&b, "%s %s|%s %s%s^%s\n", pad, blue, reset, strings.Repeat(" ", col), red, reset)
	}
	for _, n := range e.AllNotes() {
		for i, l := range strings.Split(n, "\n") {
			if i == 0 {
				fmt.Fprintf(&b, "  %s=%s %s\n", blue, reset, l)
			} else {
				fmt.Fprintf(&b, "    %s\n", l)
			}
		}
	}
	return b.String()
}

// Split separates warnings from errors, dropping warnings that repeat
// (the same position and text, as in several instances of a generic).
func Split(all []*Error) (errs, warns []*Error) {
	seen := map[string]bool{}
	for _, e := range all {
		if !e.Warning {
			errs = append(errs, e)
			continue
		}
		k := e.Pos.String() + "\x00" + e.Msg
		if !seen[k] {
			seen[k] = true
			warns = append(warns, e)
		}
	}
	return errs, warns
}
