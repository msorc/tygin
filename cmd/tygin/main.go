// Command tygin is the Tygin compiler.
package main

import (
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"

	"github.com/misha/tygin/internal/cgen"
	"github.com/misha/tygin/internal/check"
	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

const usage = `tygin — the Tygin compiler

usage:
  tygin check  FILE.tygin          type-check and prove (no output)
  tygin emit-c FILE.tygin          print generated C
  tygin build  FILE.tygin [-o OUT] compile to a native binary
  tygin run    FILE.tygin          build and run

environment:
  TYGIN_SMT   SMT solver binary (default: z3)
  CC         C compiler (default: cc)

flags:
  -j N              check N declarations in parallel (default: one per CPU)
  --check-overflow  prove that int arithmetic never overflows int64
  -o OUT      output binary for build
  --cflags F  C compiler flags (default: -O2)
  --no-color  plain diagnostics
`

func main() {
	if len(os.Args) < 3 {
		fmt.Fprint(os.Stderr, usage)
		os.Exit(2)
	}
	cmd, file := os.Args[1], os.Args[2]
	fset := flag.NewFlagSet(cmd, flag.ExitOnError)
	out := fset.String("o", "", "output binary")
	noColor := fset.Bool("no-color", false, "disable colored diagnostics")
	cflags := fset.String("cflags", "-O2", "extra C compiler flags")
	jobs := fset.Int("j", 0, "declarations to check in parallel (0: one per CPU)")
	overflow := fset.Bool("check-overflow", false, "prove that int arithmetic never overflows int64")
	_ = fset.Parse(os.Args[3:])

	src, err := os.ReadFile(file)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	color := !*noColor && isTerminal()
	prog, perr := syntax.Parse(string(src))
	if perr != nil {
		fmt.Fprint(os.Stderr, diag.Render(file, string(src), perr, color))
		os.Exit(1)
	}
	check.Jobs = *jobs
	check.CheckOverflow = *overflow
	solver, err := static.NewSolver()
	if err != nil {
		fmt.Fprintln(os.Stderr, "tygin:", err)
		os.Exit(1)
	}
	if errs := check.Check(prog, solver); len(errs) > 0 {
		for _, e := range errs {
			fmt.Fprint(os.Stderr, diag.Render(file, string(src), e, color))
			fmt.Fprintln(os.Stderr)
		}
		fmt.Fprintf(os.Stderr, "%d error(s)\n", len(errs))
		os.Exit(1)
	}
	switch cmd {
	case "check":
		fmt.Printf("ok: %s verified (%d proof obligations sent to the solver)\n", file, solver.Queries())
	case "emit-c":
		fmt.Print(cgen.Generate(prog))
	case "build", "run":
		bin := *out
		if bin == "" {
			bin = strings.TrimSuffix(file, filepath.Ext(file))
			if cmd == "run" {
				tmp, _ := os.MkdirTemp("", "tygin")
				defer os.RemoveAll(tmp)
				bin = filepath.Join(tmp, "prog")
			}
		}
		if err := compileC(cgen.Generate(prog), bin, *cflags); err != nil {
			fmt.Fprintln(os.Stderr, "tygin:", err)
			os.Exit(1)
		}
		if cmd == "run" {
			c := exec.Command(bin)
			c.Stdin, c.Stdout, c.Stderr = os.Stdin, os.Stdout, os.Stderr
			if err := c.Run(); err != nil {
				if ee, ok := err.(*exec.ExitError); ok {
					os.Exit(ee.ExitCode())
				}
				fmt.Fprintln(os.Stderr, err)
				os.Exit(1)
			}
		}
	default:
		fmt.Fprint(os.Stderr, usage)
		os.Exit(2)
	}
}

func compileC(csrc, bin, cflags string) error {
	cc := os.Getenv("CC")
	if cc == "" {
		cc = "cc"
	}
	tmp, err := os.CreateTemp("", "tygin-*.c")
	if err != nil {
		return err
	}
	defer os.Remove(tmp.Name())
	if _, err := tmp.WriteString(csrc); err != nil {
		return err
	}
	tmp.Close()
	args := append([]string{"-std=gnu11", "-w"}, strings.Fields(cflags)...)
	if strings.Contains(csrc, "TYGIN_RUNTIME") {
		args = append(args, "-pthread") // green threads
	}
	args = append(args, "-o", bin, tmp.Name())
	c := exec.Command(cc, args...)
	c.Stdout, c.Stderr = os.Stderr, os.Stderr
	if err := c.Run(); err != nil {
		return fmt.Errorf("C compiler failed: %v", err)
	}
	return nil
}

func isTerminal() bool {
	fi, err := os.Stderr.Stat()
	return err == nil && fi.Mode()&os.ModeCharDevice != 0
}
