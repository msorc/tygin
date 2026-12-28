package main

import (
	"cmp"
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/msorc/tygin/internal/cgen"
	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/mutate"
	"github.com/msorc/tygin/internal/pkg"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// 'tygin mutate' (docs/tooling.md, "What contracts leave open"): makes small
// changes to function bodies, one at a time, and lists those after which
// the program still verifies and its tests still pass. internal/mutate
// finds the changes, as edits of the source text. Each changed program is
// loaded and checked as a whole: all proofs but those of the changed body
// are in the solver's cache, so that costs little, and generics, 'derive'
// and tests need nothing special.

const mutateUsage = `usage: tygin mutate [flags] [FILE...]
Changes the functions of the files (or of the package) in small ways and lists
the changes that neither a contract nor a 'test fn' of these files notices, and
the results that a contract allows although none of its cases is about them.
  -run PATTERN     only functions whose name matches this regular expression
  -proofs          contracts only: do not run tests
  -deny            exit 1 if there is anything to list
  -json            print JSON
  -j N             try N changes at once (default: one per CPU)
  --no-color, --check-overflow, --warn-overflow, --no-check-overflow  as for check
`

// The kinds of entries.
const (
	mutateChange = "change"      // a change that nothing notices
	mutateSilent = "no-ensures"  // a pub fn that says nothing about its result
	mutateGap    = "open-result" // a result that no case of the contract is about
)

// mutateVersion is the version of the -json format.
const mutateVersion = 1

type mutateEntry struct {
	Kind     string `json:"kind"`
	File     string `json:"file"`
	Line     int    `json:"line"`
	Col      int    `json:"col"`
	Function string `json:"function"`
	// Of a change: the source line, or the statement that is left out
	// (new is then ""), or "" for the whole body.
	Old  string `json:"old,omitempty"`
	New  string `json:"new,omitempty"`
	What string `json:"what,omitempty"` // "line", "statement" or "body"
	// Of an open result: its name and the value.
	Result string `json:"result,omitempty"`
	Value  *int64 `json:"value,omitempty"`
}

type mutateReport struct {
	Version   int           `json:"version"`
	Entries   []mutateEntry `json:"entries"`
	Functions int           `json:"functions"`
	Changes   int           `json:"changes"` // tried
	Unnoticed int           `json:"unnoticed"`
	Silent    int           `json:"no_ensures"`
	Gaps      int           `json:"open_results"`
	Skipped   []string      `json:"skipped"` // generic functions that nothing instantiates
}

type mutateCmd struct {
	re          *regexp.Regexp
	proofs      bool
	jobs        int
	color       bool
	solver      *static.Solver
	stdout, err io.Writer
	tests       []*testFile
	report      mutateReport
	lines       []string // the report as text
}

// testFile is one of the files that has tests.
type testFile struct {
	path  string
	files map[string]bool // what it is made of, by absolute path
	names []string
	limit map[string]time.Duration // how long each test may take
}

// runMutate implements 'tygin mutate': exit status 1 for a program that
// does not verify or pass its tests, or with -deny if there are entries, 2
// for bad usage.
func runMutate(args []string, stdout, stderr io.Writer) int {
	fset := flag.NewFlagSet("mutate", flag.ContinueOnError)
	fset.SetOutput(stderr)
	fset.Usage = func() { fmt.Fprint(stderr, mutateUsage) }
	pattern := fset.String("run", "", "")
	proofs := fset.Bool("proofs", false, "")
	deny := fset.Bool("deny", false, "")
	asJSON := fset.Bool("json", false, "")
	jobs := fset.Int("j", 0, "")
	noColor := fset.Bool("no-color", false, "")
	overflow := fset.Bool("check-overflow", false, "")
	warnOverflow := fset.Bool("warn-overflow", false, "")
	noOverflow := fset.Bool("no-check-overflow", false, "")
	var files []string
	for { // flags may come after files, as for the other commands
		if fset.Parse(args) != nil {
			return 2
		}
		if fset.NArg() == 0 {
			break
		}
		files, args = append(files, fset.Arg(0)), fset.Args()[1:]
	}
	m := &mutateCmd{proofs: *proofs, jobs: *jobs, color: !*noColor && isTerminal(), stdout: stdout, err: stderr,
		report: mutateReport{Version: mutateVersion, Entries: []mutateEntry{}, Skipped: []string{}}}
	if m.jobs <= 0 {
		m.jobs = runtime.NumCPU()
	}
	if *pattern != "" {
		re, err := regexp.Compile(*pattern)
		if err != nil {
			return m.fail(2, "bad -run pattern: %v", err)
		}
		m.re = re
	}
	if overflowFlagsClash(*overflow, *warnOverflow, *noOverflow) {
		return 2
	}
	check.CheckOverflow, check.WarnOverflow, check.NoCheckOverflow = *overflow, *warnOverflow, *noOverflow
	if len(files) == 0 {
		var err error
		if files, err = wholePackage(); err != nil {
			return m.fail(2, "%v", err)
		}
	}
	solver, err := static.NewSolver()
	if err != nil {
		return m.fail(1, "%v", err)
	}
	defer solver.Close()
	m.solver = solver
	bases := make([]*mutateBase, len(files))
	for i, f := range files { // before the first change: errors are cheap to find
		if bases[i] = m.base(f); bases[i] == nil {
			return 1
		}
	}
	check.Jobs = 1 // the changes run side by side instead
	for _, b := range bases {
		if err := m.file(b); err != nil {
			return m.fail(1, "%v", err)
		}
	}
	r := &m.report
	if m.re != nil && r.Functions+len(r.Skipped) == 0 {
		return m.fail(1, "no function matches -run %q", *pattern)
	}
	if *asJSON {
		enc := json.NewEncoder(stdout)
		enc.SetEscapeHTML(false)
		enc.SetIndent("", "  ")
		if err := enc.Encode(r); err != nil {
			return m.fail(1, "%v", err)
		}
	} else {
		for _, l := range m.lines {
			fmt.Fprintln(stdout, l)
		}
		if len(r.Skipped) > 0 {
			fmt.Fprintf(stdout, "not tried, since nothing here uses these generic functions: %s\n", strings.Join(r.Skipped, ", "))
		}
		silent := ""
		if r.Silent > 0 {
			silent = fmt.Sprintf("; %s without an 'ensures'", count(r.Silent, "pub function"))
		}
		gaps := ""
		if r.Gaps > 0 {
			gaps = fmt.Sprintf("; %s that no case is about", count(r.Gaps, "result"))
		}
		fmt.Fprintf(stdout, "%d of %s to %s unnoticed%s%s\n", r.Unnoticed, count(r.Changes, "change"), count(r.Functions, "function"), silent, gaps)
	}
	if *deny && len(r.Entries) > 0 {
		return 1
	}
	return 0
}

func (m *mutateCmd) fail(code int, format string, args ...any) int {
	fmt.Fprintf(m.err, "tygin mutate: %s\n", fmt.Sprintf(format, args...))
	return code
}

func count(n int, what string) string {
	if n == 1 {
		return "1 " + what
	}
	return fmt.Sprintf("%d %ss", n, what)
}

// wholePackage lists the files of the package the working directory is in.
func wholePackage() ([]string, error) {
	wd, err := os.Getwd()
	if err != nil {
		return nil, err
	}
	man := pkg.FindManifest(wd, nil)
	if man == "" {
		return nil, fmt.Errorf("no FILE given, and no %s in %s or a directory above it: name the files, or make the directory a package with 'tygin init'", pkg.ManifestName, wd)
	}
	files, err := pkg.ProjectFiles(filepath.Dir(man))
	for i, f := range files {
		if r, err := filepath.Rel(wd, f); err == nil {
			files[i] = r
		}
	}
	return files, err
}

// mutateBase is a file as it is, which verifies.
type mutateBase struct {
	file  string
	res   *load.Result
	facts *check.BodyFacts
}

// base checks the file and runs its tests. It returns nil, having said
// why, if there is anything wrong with it.
func (m *mutateCmd) base(file string) *mutateBase {
	res, lerr := load.Load(file, load.Options{})
	if lerr != nil {
		fmt.Fprint(m.err, res.Render(lerr, m.color))
		return nil
	}
	errs, _ := check.CheckWarn(res.Prog, m.solver)
	if !hasMain(res.Root) {
		errs = withoutMainError(errs)
	}
	if len(errs) > 0 {
		printErrors(m.err, res, errs, m.color)
		m.fail(1, "only a program that verifies can be changed in ways that nothing notices")
		return nil
	}
	if !m.proofs {
		t := &testFile{path: file, files: map[string]bool{}, limit: map[string]time.Duration{}}
		for _, f := range res.Files {
			t.files[f.Abs] = true
			if f.Std && f.Disk != "" { // from TYGIN_STD: perhaps a file to change
				if abs, err := filepath.Abs(f.Disk); err == nil {
					t.files[abs] = true
				}
			}
		}
		for _, d := range res.Prog.Decls {
			if isTest(d) && d.Pos.File == "" {
				t.names = append(t.names, d.Name)
			}
		}
		if len(t.names) > 0 && len(cgen.Unsupported(res.Prog, hostTarget.os, t.names...)) == 0 {
			failed, err := m.runTests(res.Prog, t, func(name string, took time.Duration) {
				t.limit[name] = max(2*time.Second, 10*took)
			})
			if err != nil || failed != "" {
				if err == nil {
					err = fmt.Errorf("the test '%s' fails without any change ('tygin test %s'); -proofs leaves tests out", failed, file)
				}
				m.fail(1, "%s: %v", file, err)
				return nil
			}
			m.tests = append(m.tests, t)
		}
	}
	res, lerr = load.Load(file, load.Options{}) // checking has changed the first
	if lerr != nil {
		fmt.Fprint(m.err, res.Render(lerr, m.color))
		return nil
	}
	_, facts := check.CheckMutant(res.Prog, m.solver)
	if facts == nil {
		m.fail(1, "%s: the second check differs from the first", file) // a file changed meanwhile
		return nil
	}
	return &mutateBase{file: file, res: res, facts: facts}
}

// runTests builds the tests of a verified program and runs them until one
// fails, whose name it returns.
func (m *mutateCmd) runTests(prog *syntax.Program, t *testFile, passed func(string, time.Duration)) (failed string, err error) {
	tmp, err := os.MkdirTemp("", "tygin-mutate")
	if err != nil {
		return "", err
	}
	defer os.RemoveAll(tmp)
	bin := hostTarget.exe(filepath.Join(tmp, "tests"))
	if err := compileC(cgen.GenerateTests(prog, t.path, cgen.NoLines), bin, "-O0", prog.Links, ""); err != nil {
		return "", err
	}
	for _, name := range t.names {
		ctx, cancel := context.WithTimeout(context.Background(), cmp.Or(t.limit[name], time.Minute))
		start := time.Now()
		err := exec.CommandContext(ctx, bin, name).Run()
		cancel()
		var ee *exec.ExitError
		if err != nil && ctx.Err() == nil && !errors.As(err, &ee) {
			return "", err
		}
		if err != nil {
			return name, nil
		}
		if passed != nil {
			passed(name, time.Since(start))
		}
	}
	return "", nil
}

// file tries the changes to the functions of one file.
func (m *mutateCmd) file(b *mutateBase) error {
	root := b.res.Root
	parsed, perr := syntax.ParseFile("", root.Src) // as written: loading and checking rewrite it
	if perr != nil {
		return errors.New(perr.Msg) // not reached: it was loaded
	}
	all := []*syntax.Program{parsed}
	for _, f := range b.res.Files {
		if f != root {
			all = append(all, f.Prog)
		}
	}
	type trial struct {
		fn        *mutate.Fn
		c         mutate.Change
		unnoticed bool
	}
	var fns []*mutate.Fn
	var trials []*trial
	for _, f := range mutate.Fns(root.Src, parsed, all) {
		if m.re != nil && !m.re.MatchString(f.Name) {
			continue
		}
		if !b.facts.Checked[f.Decl.Pos] {
			m.report.Skipped = append(m.report.Skipped, f.Name)
			continue
		}
		fns = append(fns, f)
		for _, c := range f.Bodies {
			trials = append(trials, &trial{fn: f, c: c})
		}
	}
	try := func(ts []*trial) error {
		var mu sync.Mutex
		var first error
		each(len(ts), m.jobs, func(i int) {
			un, err := m.unnoticed(b, ts[i].c)
			mu.Lock()
			defer mu.Unlock()
			ts[i].unnoticed = un
			if first == nil {
				first = err
			}
		})
		m.report.Changes += len(ts)
		return first
	}
	// Whole bodies first: where one of them passes, the others would only
	// say the same again.
	if err := try(trials); err != nil {
		return err
	}
	open := map[*mutate.Fn]bool{}
	for _, t := range trials {
		open[t.fn] = open[t.fn] || t.unnoticed
	}
	var inside []*trial
	for _, f := range fns {
		if !open[f] {
			for _, c := range f.Changes {
				inside = append(inside, &trial{fn: f, c: c})
			}
		}
	}
	if err := try(inside); err != nil {
		return err
	}
	gaps := m.gaps(b, slices.DeleteFunc(slices.Clone(fns), func(f *mutate.Fn) bool { return open[f] }))
	m.report.Functions += len(fns)
	trials = append(trials, inside...)
	for _, f := range fns {
		var un []mutate.Change
		tried := 0
		for _, t := range trials {
			if t.fn == f {
				tried++
				if t.unnoticed {
					un = append(un, t.c)
				}
			}
		}
		slices.SortStableFunc(un, func(a, b mutate.Change) int { return cmp.Compare(a.From, b.From) })
		m.add(b, f, tried, un)
		m.addGaps(b, f, gaps[f])
	}
	return nil
}

// gaps finds the results that the contracts of fns allow although no case
// is about them, one for each result. Tests do not count: a caller sees
// the contract, and a test only shows that this body does not do it.
func (m *mutateCmd) gaps(b *mutateBase, fns []*mutate.Fn) map[*mutate.Fn][]mutate.Gap {
	type trial struct {
		fn  *mutate.Fn
		gap mutate.Gap
		c   mutate.Change
		ok  bool
	}
	var ts []*trial
	for _, f := range fns {
		for _, g := range f.Gaps {
			for _, c := range g.Changes {
				ts = append(ts, &trial{fn: f, gap: g, c: c})
			}
		}
	}
	each(len(ts), m.jobs, func(i int) { ts[i].ok = m.verifies(b, ts[i].c.Apply(b.res.Root.Src)) })
	out := map[*mutate.Fn][]mutate.Gap{}
	for _, t := range ts {
		if t.ok && !slices.ContainsFunc(out[t.fn], func(g mutate.Gap) bool { return g.Result == t.gap.Result }) {
			out[t.fn] = append(out[t.fn], t.gap)
		}
	}
	return out
}

// addGaps puts the open results of f into the report.
func (m *mutateCmd) addGaps(b *mutateBase, f *mutate.Fn, gaps []mutate.Gap) {
	path, p := auditPath(b.res.Root), f.Decl.Pos
	m.report.Gaps += len(gaps)
	for _, g := range gaps {
		m.report.Entries = append(m.report.Entries, mutateEntry{Kind: mutateGap, File: path, Line: p.Line, Col: p.Col, Function: f.Name, Result: g.Result, Value: &g.Value})
		m.lines = append(m.lines, fmt.Sprintf("%s:%d:%d: %s: the 'ensures' allow '%s' to be %d, and none of their cases is about it: split the cases on the parameters, or bound '%s'", path, p.Line, p.Col, f.Name, g.Result, g.Value, g.Result))
	}
}

// each calls f(0), ..., f(n-1), jobs at a time.
func each(n, jobs int, f func(i int)) {
	next := make(chan int)
	var wg sync.WaitGroup
	for range min(n, jobs) {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := range next {
				f(i)
			}
		}()
	}
	for i := range n {
		next <- i
	}
	close(next)
	wg.Wait()
}

// verifies tells whether the file does with the text src.
func (m *mutateCmd) verifies(b *mutateBase, src string) bool {
	res, lerr := load.LoadSource(b.file, src, load.Options{})
	if lerr != nil {
		return false
	}
	errs, facts := check.CheckMutant(res.Prog, m.solver)
	// Not with one more test at run time, in a checked fn.
	return len(withoutMainError(errs)) == 0 && facts != nil && facts.Runtime <= b.facts.Runtime
}

// unnoticed tells whether the program with the change verifies and passes
// the tests.
func (m *mutateCmd) unnoticed(b *mutateBase, c mutate.Change) (bool, error) {
	root := b.res.Root
	src := c.Apply(root.Src)
	if !m.verifies(b, src) {
		return false, nil
	}
	opt := load.Options{ReadFile: func(path string) ([]byte, error) {
		if abs, err := filepath.Abs(path); err == nil && abs == root.Abs {
			return []byte(src), nil
		}
		return os.ReadFile(path)
	}}
	own := func(t *testFile) int { // the file's own tests first: they are the likely ones
		if t.path == b.file {
			return 0
		}
		return 1
	}
	tests := slices.Clone(m.tests)
	slices.SortStableFunc(tests, func(a, b *testFile) int { return own(a) - own(b) })
	for _, t := range tests {
		if !t.files[root.Abs] {
			continue
		}
		res, lerr := load.Load(t.path, opt)
		if lerr != nil {
			return false, nil
		}
		// A generic that the file itself does not use is checked here.
		if errs, _ := check.CheckWarn(res.Prog, m.solver); len(withoutMainError(errs)) > 0 {
			return false, nil
		}
		if failed, err := m.runTests(res.Prog, t, nil); err != nil || failed != "" {
			return false, err
		}
	}
	return true, nil
}

// add puts what was found out about f into the report. A function that
// claims nothing gets one line: each change would say the same.
func (m *mutateCmd) add(b *mutateBase, f *mutate.Fn, tried int, un []mutate.Change) {
	path := auditPath(b.res.Root)
	line := func(p diag.Pos, format string, args ...any) {
		m.lines = append(m.lines, fmt.Sprintf("%s:%d:%d: %s: %s", path, p.Line, p.Col, f.Name, fmt.Sprintf(format, args...)))
	}
	m.report.Unnoticed += len(un)
	d := f.Decl
	silent := !f.Says && d.Pub && (d.Ret != nil || b.facts.Writes[d.Pos])
	if silent {
		m.report.Silent++
		m.report.Entries = append(m.report.Entries, mutateEntry{Kind: mutateSilent, File: path, Line: d.Pos.Line, Col: d.Pos.Col, Function: f.Name})
	}
	var bodies []string // that nothing notices, in one line
	for _, c := range un {
		if f.Says && c.Body {
			bodies = append(bodies, bodyText(c))
		}
	}
	if len(bodies) > 0 {
		line(d.Pos, "nothing notices %s as the whole body", orList(bodies))
	}
	for _, c := range un {
		e := mutateEntry{Kind: mutateChange, File: path, Line: c.Pos.Line, Col: c.Pos.Col, Function: f.Name, Old: c.Before, New: c.After, What: "line"}
		switch {
		case c.Body:
			e.What = "body"
		case c.New == "":
			e.What = "statement"
		}
		m.report.Entries = append(m.report.Entries, e)
		if f.Says && !c.Body {
			line(c.Pos, "nothing notices %s", describe(c))
		}
	}
	switch {
	case f.Says || !silent && len(un) == 0:
	case len(un) == 0:
		line(d.Pos, "pub, but has no 'ensures'")
	default:
		pub := ""
		if silent {
			pub = "pub, but "
		}
		if len(un) == 1 {
			line(d.Pos, "%shas no 'ensures', and nothing notices %s", pub, describe(un[0]))
			return
		}
		line(d.Pos, "%shas no 'ensures', and nothing notices %d of %s, such as %s", pub, len(un), count(tried, "change"), describe(un[0]))
	}
}

// describe says what a change does.
func describe(c mutate.Change) string {
	switch {
	case c.Body:
		return bodyText(c) + " as the whole body"
	case c.New == "":
		return fmt.Sprintf("that '%s' is left out", shortLine(c.Before))
	}
	return fmt.Sprintf("'%s' for '%s'", shortLine(c.After), shortLine(c.Before))
}

func bodyText(c mutate.Change) string {
	if c.After == "" {
		return "'{}'"
	}
	return "'" + c.After + "'"
}

// orList is "a, b or c".
func orList(s []string) string {
	last := len(s) - 1
	if last == 0 {
		return s[0]
	}
	return strings.Join(s[:last], ", ") + " or " + s[last]
}

func shortLine(s string) string {
	if r := []rune(s); len(r) > 100 {
		return string(r[:97]) + "..."
	}
	return s
}
