package main

import (
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/pkg"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// 'tygin check' and 'tygin test' over one file, several, or the package
// of the working directory, with text or JSON output (docs/tooling.md,
// "Checking"). One solver serves all files, so what they share (std, a
// common import) is proved once.

type checkCmd struct {
	cmd       string // "check" or "test"
	files     []string
	json      bool
	color     bool
	verbose   bool
	stability int
	hardened  bool // test: check.Options.Hardened
	test      testOptions
	out, errw io.Writer

	whole bool // the files are those of the package, not named by the user
	many  bool // text output says which file it is about
	seen  map[string]bool
	sum   jsonSummary
}

// The JSON lines. Every object has a "type"; the summary is always last.

type jsonDiag struct {
	Type     string   `json:"type"` // "diagnostic"
	File     string   `json:"file"`
	Line     int      `json:"line"`
	Column   int      `json:"column"` // in bytes, from 1
	Severity string   `json:"severity"`
	Message  string   `json:"message"`
	Notes    []string `json:"notes"`
	// Of a failed proof:
	Verdict        diag.Verdict      `json:"verdict,omitempty"`
	Goal           string            `json:"goal,omitempty"`
	Counterexample map[string]string `json:"counterexample,omitempty"`
	// Partial: the counterexample leaves out the facts about slices.
	Partial bool `json:"counterexample_partial,omitempty"`
}

type jsonTest struct {
	Type   string `json:"type"` // "test"
	File   string `json:"file"`
	Name   string `json:"name"`
	OK     bool   `json:"ok"`
	Reason string `json:"reason,omitempty"`
	Output string `json:"output"`
}

type jsonCounts struct {
	OK          bool `json:"ok"`
	Errors      int  `json:"errors"`
	Warnings    int  `json:"warnings"`
	Obligations int  `json:"obligations"` // sent to the solver: not those in the proof cache
	Todos       int  `json:"todos"`
	Passed      *int `json:"passed,omitempty"` // of 'tygin test'
	Failed      *int `json:"failed,omitempty"`
}

type jsonFile struct {
	File string `json:"file"`
	jsonCounts
}

type jsonSummary struct {
	Type string `json:"type"` // "summary"
	jsonCounts
	Files []jsonFile `json:"files"`
}

func (c *checkCmd) emit(v any) {
	enc := json.NewEncoder(c.out)
	enc.SetEscapeHTML(false)
	_ = enc.Encode(v)
}

// fail reports what is wrong with the command or its surroundings.
func (c *checkCmd) fail(code int, format string, args ...any) int {
	msg := fmt.Sprintf(format, args...)
	if !c.json {
		fmt.Fprintf(c.errw, "tygin %s: %s\n", c.cmd, msg)
		return code
	}
	c.emit(jsonDiag{Type: "diagnostic", Severity: "error", Message: msg, Notes: []string{}})
	c.sum.OK = false
	c.sum.Errors++
	c.emit(c.sum)
	return code
}

func (c *checkCmd) run() int {
	c.seen = map[string]bool{}
	c.sum = jsonSummary{Type: "summary", Files: []jsonFile{}}
	c.sum.OK = true
	if c.cmd == "test" {
		c.sum.Passed, c.sum.Failed = new(int), new(int)
		if c.test.pattern != "" {
			re, err := regexp.Compile(c.test.pattern)
			if err != nil {
				return c.fail(2, "bad -run pattern: %v", err)
			}
			c.test.re = re
		}
	}
	if len(c.files) == 0 {
		if code := c.packageFiles(); code != 0 {
			return code
		}
	}
	c.many = c.whole || len(c.files) > 1
	if c.stability > 0 {
		code := 0
		for _, f := range c.files {
			if c.many {
				fmt.Fprintf(c.out, "%s:\n", f)
			}
			code = max(code, runStability(f, c.stability, c.color, c.out, c.errw)) // stability.go
		}
		return code
	}
	solver, err := static.NewSolver()
	if err != nil {
		return c.fail(1, "%v", err)
	}
	defer solver.Close()
	if c.cmd == "check" && c.verbose {
		fmt.Fprintf(c.errw, "solver: %s (%s); tested with %s\n", solverVersion(solver), solver.Path, TestedSolver)
	}
	bad, found := 0, 0 // files that failed, tests that ran
	for _, f := range c.files {
		r := c.file(f, solver)
		if !r.OK {
			bad++
			c.sum.OK = false
		}
		c.sum.Obligations += r.Obligations
		c.sum.Todos += r.Todos
		if r.Passed != nil {
			*c.sum.Passed += *r.Passed
			*c.sum.Failed += *r.Failed
			found += *r.Passed + *r.Failed
		}
		c.sum.Files = append(c.sum.Files, r)
	}
	if c.cmd == "test" && c.many && found == 0 && bad == 0 {
		if c.test.re != nil {
			return c.fail(1, "no test matches -run %q", c.test.pattern)
		}
		return c.fail(1, "none of the files has a 'test fn'")
	}
	if c.json {
		c.emit(c.sum)
	} else if c.many {
		if c.cmd == "test" {
			fmt.Fprintf(c.out, "total: %d passed, %d failed\n", *c.sum.Passed, *c.sum.Failed)
		}
		if bad > 0 {
			fmt.Fprintf(c.errw, "%d of %d file(s) failed\n", bad, len(c.files))
		}
	}
	if bad > 0 {
		return 1
	}
	return 0
}

// packageFiles sets the files to those of the package the working
// directory is in. 'check' leaves out a file that another one imports,
// because it is checked with that one; 'test' takes the files with tests,
// and those that do not parse.
func (c *checkCmd) packageFiles() int {
	wd, err := os.Getwd()
	if err != nil {
		return c.fail(1, "%v", err)
	}
	m := pkg.FindManifest(wd, nil)
	if m == "" {
		return c.fail(2, "no FILE given, and no %s in %s or a directory above it: name the files, or make the directory a package with 'tygin init'", pkg.ManifestName, wd)
	}
	files, err := pkg.ProjectFiles(filepath.Dir(m))
	if err != nil {
		return c.fail(1, "%v", err)
	}
	if len(files) == 0 {
		return c.fail(1, "the package %s has no .tgn files", m)
	}
	c.whole = true
	imported := map[string]bool{}
	for i, f := range files {
		if r, err := filepath.Rel(wd, f); err == nil {
			files[i] = r
		}
		if c.cmd == "check" {
			if res, lerr := load.Load(files[i], load.Options{}); lerr == nil {
				for _, x := range res.Files {
					if x != res.Root {
						imported[x.Abs] = true
					}
				}
			}
		}
	}
	for _, f := range files {
		if c.cmd == "check" {
			if abs, err := filepath.Abs(f); err == nil && imported[abs] {
				continue
			}
		} else if src, err := os.ReadFile(f); err == nil {
			if prog, perr := syntax.ParseFile("", string(src)); perr == nil && !slices.ContainsFunc(prog.Decls, isTest) {
				continue
			}
		}
		c.files = append(c.files, f)
	}
	if len(c.files) == 0 { // of 'test': some file is not imported, as cycles are errors
		return c.fail(1, "the package %s has no 'test fn'", m)
	}
	return 0
}

// file checks one file, runs its tests for 'tygin test', and prints what
// it found.
func (c *checkCmd) file(file string, solver *static.Solver) (r jsonFile) {
	r.File = file
	if c.cmd == "test" {
		r.Passed, r.Failed = new(int), new(int)
	}
	res, lerr := load.Load(file, load.Options{})
	if lerr != nil {
		r.Errors = 1
		c.diagnostics(res, []*diag.Error{lerr}, nil)
		return r
	}
	setLineFix(res)
	before := solver.Queries()
	var errs, warns []*diag.Error
	var loops []*check.LoopFacts
	if c.cmd == "check" && c.verbose {
		var info *check.Info
		errs, info = check.CheckWithInfo(res.Prog, solver)
		warns, loops = info.Warnings, info.Loops()
	} else {
		errs, warns = check.CheckWith(res.Prog, solver, check.Options{Hardened: c.hardened})
	}
	lib := !hasMain(res.Root)
	if lib { // check its declarations, there is nothing to run
		errs = withoutMainError(errs)     // audit.go
		for _, e := range res.Interface { // in their places
			i := slices.IndexFunc(errs, func(x *diag.Error) bool { return x.Pos.File == e.Pos.File && e.Pos.Before(x.Pos) })
			if i < 0 {
				i = len(errs)
			}
			errs = slices.Insert(errs, i, e)
		}
	}
	r.OK, r.Errors, r.Warnings = len(errs) == 0, len(errs), len(warns)
	r.Obligations, r.Todos = solver.Queries()-before, len(check.Todos(res.Prog))
	for _, l := range loops { // with -v: the loop invariants the checker found itself
		fmt.Fprintf(c.errw, "%s:%s: inferred: %s\n", res.File(l.Pos.File).Path, l.Pos, strings.Join(l.Inferred, ", "))
	}
	c.diagnostics(res, errs, warns)
	switch {
	case !r.OK:
	case c.cmd == "test":
		r.OK = c.runTests(res.Prog, file, &r) // test.go
	case !c.json:
		files := ""
		if n := len(res.Files); n > 1 {
			files = fmt.Sprintf(" with %d imported file(s)", n-1)
		}
		if lib {
			files += " as a library (no 'fn main')"
		}
		todos := ""
		if r.Todos > 0 {
			todos = fmt.Sprintf("; %d todo(s) left ('tygin audit' lists them)", r.Todos)
		}
		fmt.Fprintf(c.out, "ok: %s verified%s (%d proof obligations sent to the solver)%s\n", file, files, r.Obligations, todos)
	}
	return r
}

// diagnostics prints the errors and warnings of one file, without those
// an earlier file had already: both import the file they are in.
func (c *checkCmd) diagnostics(res *load.Result, errs, warns []*diag.Error) {
	var now []string
	fresh := func(es []*diag.Error) (out []*diag.Error) {
		for _, e := range es {
			f := res.File(e.Pos.File)
			at := f.Abs
			if at == "" {
				at = f.Path
			}
			k := fmt.Sprintf("%s:%d:%d:%s", at, e.Pos.Line, e.Pos.Col, e.Msg)
			if !c.seen[k] {
				out = append(out, e)
				now = append(now, k)
			}
		}
		return out
	}
	all := len(errs)
	errs, warns = fresh(errs), fresh(warns)
	for _, k := range now {
		c.seen[k] = true
	}
	c.sum.Errors += len(errs)
	c.sum.Warnings += len(warns)
	if c.json {
		for _, e := range append(slices.Clone(warns), errs...) {
			c.emit(toJSON(res, e))
		}
		return
	}
	printWarnings(c.errw, res, warns, c.color)
	if all == 0 {
		return
	}
	showErrors(c.errw, res, errs, c.color)
	switch {
	case c.many && len(errs) < all:
		fmt.Fprintf(c.errw, "%s: %d error(s), %d shown above\n", res.Root.Path, all, all-len(errs))
	case c.many:
		fmt.Fprintf(c.errw, "%s: %d error(s)\n", res.Root.Path, all)
	default:
		fmt.Fprintf(c.errw, "%d error(s)\n", all)
	}
}

// toJSON is e as a JSON line. The goal and the counterexample are fields,
// not notes.
func toJSON(res *load.Result, e *diag.Error) jsonDiag {
	e = res.Hinted(e)
	d := jsonDiag{Type: "diagnostic", File: res.File(e.Pos.File).Path, Line: e.Pos.Line, Column: e.Pos.Col, Severity: "error", Message: e.Msg,
		Notes: append([]string{}, e.Notes...), Verdict: e.Verdict, Goal: e.Goal, Partial: e.Partial}
	if e.Warning {
		d.Severity = "warning"
	}
	for _, v := range e.Counterexample {
		if d.Counterexample == nil {
			d.Counterexample = map[string]string{}
		}
		d.Counterexample[v.Name] = v.Value
	}
	return d
}
