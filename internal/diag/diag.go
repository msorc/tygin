// Package diag formats compiler diagnostics with source excerpts.
package diag

import (
	"fmt"
	"strings"
)

// Pos is a position in a source file (1-based line and column).
type Pos struct {
	Line, Col int
}

func (p Pos) String() string { return fmt.Sprintf("%d:%d", p.Line, p.Col) }

// Error is a single diagnostic.
type Error struct {
	Pos   Pos
	Msg   string
	Notes []string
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
	fmt.Fprintf(&b, "%serror%s%s: %s%s\n", red, reset, bold, e.Msg, reset)
	fmt.Fprintf(&b, "  %s-->%s %s:%d:%d\n", blue, reset, file, e.Pos.Line, e.Pos.Col)
	lines := strings.Split(src, "\n")
	if e.Pos.Line >= 1 && e.Pos.Line <= len(lines) {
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
