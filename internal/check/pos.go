package check

import (
	"fmt"

	"github.com/misha/tygin/internal/diag"
)

// lineRef cites the line of ref in a message about a place at: "line 3"
// in the same file, "lib/ints.tygin:3" in another one.
func lineRef(at, ref diag.Pos) string {
	switch {
	case at.File == ref.File:
		return fmt.Sprintf("line %d", ref.Line)
	case ref.File == "":
		return fmt.Sprintf("line %d of the main file", ref.Line)
	}
	return fmt.Sprintf("%s:%d", ref.File, ref.Line)
}

// posRef is lineRef with the column: "line 3:7" or "lib/ints.tygin:3:7".
func posRef(at, ref diag.Pos) string {
	switch {
	case at.File == ref.File:
		return fmt.Sprintf("line %d:%d", ref.Line, ref.Col)
	case ref.File == "":
		return fmt.Sprintf("line %d:%d of the main file", ref.Line, ref.Col)
	}
	return ref.String()
}
