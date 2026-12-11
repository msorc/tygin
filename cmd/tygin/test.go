package main

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"time"

	"github.com/misha/tygin/internal/cgen"
	"github.com/misha/tygin/internal/syntax"
)

// runTests implements 'tygin test': the program is already verified. It
// builds one binary with the root file's tests (cgen.GenerateTests) and
// starts it once per test, so a failed expectation, a crash or a
// deadlock ends only that test. Returns the exit status: 1 if a test
// failed, or none was found.
func runTests(prog *syntax.Program, file, pattern string, verbose bool, timeout time.Duration, debug bool, cflags, ldflags string) int {
	var re *regexp.Regexp
	if pattern != "" {
		var err error
		if re, err = regexp.Compile(pattern); err != nil {
			fmt.Fprintf(os.Stderr, "tygin test: bad -run pattern: %v\n", err)
			return 2
		}
	}
	var names []string
	total := 0
	for _, d := range prog.Decls {
		if d.Test && !d.Bench && d.Pos.File == "" {
			total++
			if re == nil || re.MatchString(d.Name) {
				names = append(names, d.Name)
			}
		}
	}
	if total == 0 {
		fmt.Fprintf(os.Stderr, "tygin test: %s has no 'test fn'\n", file)
		return 1
	}
	if len(names) == 0 {
		fmt.Fprintf(os.Stderr, "tygin test: no test matches -run %q\n", pattern)
		return 1
	}
	tmp, err := os.MkdirTemp("", "tygin-test")
	if err != nil {
		fmt.Fprintln(os.Stderr, "tygin:", err)
		return 1
	}
	defer os.RemoveAll(tmp)
	bin := filepath.Join(tmp, "tests")
	if err := compileC(cgen.GenerateTests(prog, file, debug), bin, cflagsFor(cflags, debug), prog.Links, ldflags); err != nil {
		fmt.Fprintln(os.Stderr, "tygin:", err)
		return 1
	}
	passed, failed := 0, 0
	for _, name := range names {
		ctx, cancel := context.WithTimeout(context.Background(), timeout)
		out, err := exec.CommandContext(ctx, bin, name).CombinedOutput()
		timedOut := ctx.Err() != nil
		cancel()
		if err == nil {
			passed++
			fmt.Println("ok", name)
			if verbose {
				printIndented(out)
			}
			continue
		}
		failed++
		why := ""
		var ee *exec.ExitError
		switch {
		case timedOut:
			why = fmt.Sprintf(" (timed out after %s)", timeout)
		case errors.As(err, &ee) && ee.ExitCode() > 1:
			why = fmt.Sprintf(" (exit status %d)", ee.ExitCode())
		case errors.As(err, &ee) && ee.ExitCode() < 0:
			why = " (" + ee.String() + ")"
		case !errors.As(err, &ee):
			why = " (" + err.Error() + ")"
		}
		fmt.Println("FAIL", name+why)
		printIndented(out)
	}
	if failed > 0 {
		fmt.Printf("%d passed, %d failed\n", passed, failed)
		return 1
	}
	fmt.Printf("%d passed\n", passed)
	return 0
}

func printIndented(out []byte) {
	s := strings.TrimRight(string(out), "\n")
	if s == "" {
		return
	}
	for _, l := range strings.Split(s, "\n") {
		fmt.Println("    " + l)
	}
}
