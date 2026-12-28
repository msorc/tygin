package main

import (
	"bytes"
	"cmp"
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"time"

	"github.com/msorc/tygin/internal/cgen"
	"github.com/msorc/tygin/internal/syntax"
)

// runBench implements 'tygin bench': the program is already verified. It
// builds one binary with the root file's benchmarks (cgen.GenerateBench)
// and starts it once per benchmark; the C harness calibrates the number
// of iterations to fill benchTime and reports "TYGIN-BENCH name n ns" on
// stderr. Output is a table in the style of Go's testing package.
// Returns the exit status: 1 if a benchmark failed, or none was found.
func runBench(prog *syntax.Program, file, pattern string, verbose bool, timeout, benchTime time.Duration, debug bool, cflags, ldflags string) int {
	var re *regexp.Regexp
	if pattern != "" {
		var err error
		if re, err = regexp.Compile(pattern); err != nil {
			fmt.Fprintf(os.Stderr, "tygin bench: bad -run pattern: %v\n", err)
			return 2
		}
	}
	var names []string
	total, width := 0, 0
	for _, d := range prog.Decls {
		if d.Bench && d.Pos.File == "" {
			total++
			if re == nil || re.MatchString(d.Name) {
				names = append(names, d.Name)
				width = max(width, len(d.Name))
			}
		}
	}
	if total == 0 {
		fmt.Fprintf(os.Stderr, "tygin bench: %s has no 'bench fn'\n", file)
		return 1
	}
	if len(names) == 0 {
		fmt.Fprintf(os.Stderr, "tygin bench: no benchmark matches -run %q\n", pattern)
		return 1
	}
	if errs := cgen.Unsupported(prog, hostTarget.os, names...); len(errs) > 0 {
		fmt.Fprintf(os.Stderr, "tygin bench: %s:%d: %s\n", cmp.Or(errs[0].Pos.File, file), errs[0].Pos.Line, errs[0].Msg)
		return 1
	}
	tmp, err := os.MkdirTemp("", "tygin-bench")
	if err != nil {
		fmt.Fprintln(os.Stderr, "tygin:", err)
		return 1
	}
	defer os.RemoveAll(tmp)
	bin := hostTarget.exe(filepath.Join(tmp, "bench"))
	if err := compileC(cgen.GenerateBench(prog, file, linesFor(debug, cgen.NoLines)), bin, cflags, prog.Links, ldflags); err != nil {
		fmt.Fprintln(os.Stderr, "tygin:", err)
		return 1
	}
	ms := max(benchTime.Milliseconds(), 1)
	failed := 0
	for _, name := range names {
		// Calibration runs batches until one fills the budget, so the
		// limit is the per-process timeout on top of the budget.
		ctx, cancel := context.WithTimeout(context.Background(), timeout+benchTime)
		c := exec.CommandContext(ctx, bin, name, strconv.FormatInt(ms, 10))
		var stdout, stderr bytes.Buffer
		c.Stdout, c.Stderr = &stdout, &stderr
		err := c.Run()
		timedOut := ctx.Err() != nil
		cancel()
		var report, rest []string
		for _, l := range strings.Split(strings.TrimRight(stderr.String(), "\n"), "\n") {
			if strings.HasPrefix(l, "TYGIN-BENCH ") {
				report = append(report, l)
			} else if l != "" {
				rest = append(rest, l)
			}
		}
		var iters, ns int64
		if len(report) == 1 {
			f := strings.Fields(report[0])
			if len(f) == 4 {
				iters, _ = strconv.ParseInt(f[2], 10, 64)
				ns, _ = strconv.ParseInt(f[3], 10, 64)
			}
		}
		if err != nil || iters == 0 {
			failed++
			why := ""
			if timedOut {
				why = fmt.Sprintf(" (timed out after %s)", timeout)
			} else if err != nil {
				why = " (" + err.Error() + ")"
			}
			fmt.Println("FAIL", name+why)
			printIndented(os.Stdout, append(stdout.Bytes(), []byte(strings.Join(rest, "\n"))...))
			continue
		}
		fmt.Printf("%-*s  %10d  %s\n", width, name, iters, perOp(ns, iters))
		if verbose {
			printIndented(os.Stdout, stdout.Bytes())
			printIndented(os.Stdout, []byte(strings.Join(rest, "\n")))
		}
	}
	if failed > 0 {
		return 1
	}
	return 0
}

// perOp formats the time per iteration like Go: three significant
// digits for small values.
func perOp(ns, iters int64) string {
	v := float64(ns) / float64(iters)
	switch {
	case v < 10:
		return fmt.Sprintf("%.3f ns/op", v)
	case v < 100:
		return fmt.Sprintf("%.2f ns/op", v)
	case v < 1000:
		return fmt.Sprintf("%.1f ns/op", v)
	}
	return fmt.Sprintf("%.0f ns/op", v)
}
