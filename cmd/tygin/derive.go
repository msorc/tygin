package main

import (
	"fmt"
	"io"
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/load"
)

// runEmitDerive implements 'tygin emit-derive FILE': it prints the functions
// that the 'derive' items of the file stand for, as the file could write them
// itself. They are printed unchecked, so they can also be read when an error
// is in them.
func runEmitDerive(args []string, out, errw io.Writer) int {
	color := isTerminal()
	var files []string
	for _, a := range args {
		switch {
		case a == "--no-color" || a == "-no-color":
			color = false
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(errw, "tygin emit-derive: unknown flag %s\n", a)
			return 2
		default:
			files = append(files, a)
		}
	}
	if len(files) != 1 {
		fmt.Fprintln(errw, "usage: tygin emit-derive FILE.tgn")
		return 2
	}
	res, lerr := load.Load(files[0], load.Options{})
	if lerr != nil {
		fmt.Fprint(errw, res.Render(lerr, color))
		return 1
	}
	if len(res.Root.Prog.Derives) == 0 {
		fmt.Fprintf(errw, "tygin: %s has no 'derive'\n", files[0])
		return 1
	}
	srcs, errs := check.DeriveSource(res.Prog, "", res.Root.Seen)
	if len(errs) > 0 {
		printErrors(errw, res, errs, color)
		return 1
	}
	// The formatter reads 'j.name' as a name of an import only if the file
	// has that import.
	var head strings.Builder
	var aliases []string
	for a := range res.Root.Aliases {
		aliases = append(aliases, a)
	}
	sort.Strings(aliases)
	for _, a := range aliases {
		fmt.Fprintf(&head, "import \"%s\" as %s\n", a, a)
	}
	for i, d := range srcs {
		src, err := format.Source("", head.String()+"\n"+d.Src)
		if err != nil {
			fmt.Fprintf(errw, "tygin: the code for '%s' does not parse: %s\n", format.DeriveHead(d.Decl), err.Msg)
			return 1
		}
		src = strings.TrimLeft(strings.TrimPrefix(src, head.String()), "\n")
		if i > 0 {
			fmt.Fprintln(out)
		}
		fmt.Fprintf(out, "// %s\n%s", format.DeriveHead(d.Decl), src)
	}
	return 0
}
