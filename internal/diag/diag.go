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
	for _, n := range e.Notes {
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
