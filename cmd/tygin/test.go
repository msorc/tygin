package main

import (
	"cmp"
	"context"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"time"

	"github.com/msorc/tygin/internal/cgen"
	"github.com/msorc/tygin/internal/syntax"
)

// testOptions are the flags of 'tygin test'.
type testOptions struct {
	pattern         string
	re              *regexp.Regexp // of pattern, nil when it is ""
	verbose         bool
	timeout         time.Duration
	debug           bool
	cflags, ldflags string
}

// isTest tells whether d is a 'test fn'.
func isTest(d *syntax.FnDecl) bool { return d.Test && !d.Bench }

// runTests implements 'tygin test' for one file: the program is already
// verified. It builds one binary with the root file's tests
// (cgen.GenerateTests) and starts it once per test, so a failed
// expectation, a crash or a deadlock ends only that test. It counts the
// tests in r and reports whether all is well: every test passed, and,
// when the file is the only one, there was one.
func (c *checkCmd) runTests(prog *syntax.Program, file string, r *jsonFile) bool {
	opt := c.test
	var names []string
	total := 0
	for _, d := range prog.Decls {
		if isTest(d) && d.Pos.File == "" {
			total++
			if opt.re == nil || opt.re.MatchString(d.Name) {
				names = append(names, d.Name)
			}
		}
	}
	if len(names) == 0 {
		switch {
		case c.many && total == 0 && !c.json:
			fmt.Fprintf(c.out, "%s: no tests\n", file)
		case c.many: // run says when no file has one
		case total == 0:
			return c.testError(r, "%s has no 'test fn'", file)
		default:
			return c.testError(r, "no test matches -run %q", opt.pattern)
		}
		return c.many
	}
	if errs := cgen.Unsupported(prog, hostTarget.os, names...); len(errs) > 0 {
		return c.testError(r, "%s:%d: %s", cmp.Or(errs[0].Pos.File, file), errs[0].Pos.Line, errs[0].Msg)
	}
	if c.many && !c.json {
		fmt.Fprintf(c.out, "%s:\n", file)
	}
	tmp, err := os.MkdirTemp("", "tygin-test")
	if err != nil {
		return c.testError(r, "%v", err)
	}
	defer os.RemoveAll(tmp)
	bin := hostTarget.exe(filepath.Join(tmp, "tests"))
	if err := compileC(cgen.GenerateTests(prog, file, linesFor(opt.debug, cgen.TraceLines)), bin, opt.cflags, prog.Links, opt.ldflags); err != nil {
		return c.testError(r, "%v", err)
	}
	for _, name := range names {
		ctx, cancel := context.WithTimeout(context.Background(), opt.timeout)
		c1 := exec.CommandContext(ctx, bin, name)
		told := traceTo(c1, tmp)
		// A process that the test started and left may hold the output open.
		c1.WaitDelay = time.Second
		out, err := c1.CombinedOutput()
		timedOut := ctx.Err() != nil
		cancel()
		if errors.Is(err, exec.ErrWaitDelay) {
			err = nil // the test itself ended well
		}
		if err == nil {
			*r.Passed++
			if c.json {
				c.emit(jsonTest{Type: "test", File: file, Name: name, OK: true, Output: string(out)})
				continue
			}
			fmt.Fprintln(c.out, "ok", name)
			if opt.verbose {
				printIndented(c.out, out)
			}
			continue
		}
		*r.Failed++
		out = append(out, told(bin)...)
		why := ""
		var ee *exec.ExitError
		switch {
		case timedOut:
			why = fmt.Sprintf("timed out after %s", opt.timeout)
		case errors.As(err, &ee) && ee.ExitCode() > 255:
			why = ee.String() // a crash on Windows, in hexadecimal
		case errors.As(err, &ee) && ee.ExitCode() > 1:
			why = fmt.Sprintf("exit status %d", ee.ExitCode())
		case errors.As(err, &ee) && ee.ExitCode() < 0:
			why = ee.String()
		case !errors.As(err, &ee):
			why = err.Error()
		}
		if c.json {
			c.emit(jsonTest{Type: "test", File: file, Name: name, Reason: why, Output: string(out)})
			continue
		}
		if why != "" {
			why = " (" + why + ")"
		}
		fmt.Fprintln(c.out, "FAIL", name+why)
		printIndented(c.out, out)
	}
	if !c.json {
		if *r.Failed > 0 {
			fmt.Fprintf(c.out, "%d passed, %d failed\n", *r.Passed, *r.Failed)
		} else {
			fmt.Fprintf(c.out, "%d passed\n", *r.Passed)
		}
	}
	return *r.Failed == 0
}

// testError reports why a verified file's tests could not run.
func (c *checkCmd) testError(r *jsonFile, format string, args ...any) bool {
	msg := fmt.Sprintf(format, args...)
	r.Errors++
	c.sum.Errors++
	if c.json {
		c.emit(jsonDiag{Type: "diagnostic", Severity: "error", Message: msg, Notes: []string{}})
	} else {
		fmt.Fprintf(c.errw, "tygin test: %s\n", msg)
	}
	return false
}

func printIndented(w io.Writer, out []byte) {
	s := strings.TrimRight(string(out), "\n")
	if s == "" {
		return
	}
	for _, l := range strings.Split(s, "\n") {
		fmt.Fprintln(w, "    "+l)
	}
}
