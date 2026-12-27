package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// 'tygin audit' (docs/tooling.md, "Audit"): what verified files rely on
// beyond proofs, by source line. internal/check/audit.go finds most of it.

const auditOverflow = "overflow" // a file, or the command line, turns overflow errors off

// auditKinds are the kinds of entries, in the order of the summary.
var auditKinds = []string{check.AuditRuntime, check.AuditAbort, check.AuditTrusted, check.AuditAxiom, check.AuditExtern, auditOverflow, check.AuditPartial, check.AuditDropped, check.AuditTodo}

// auditVersion is the version of the -json format, which is also the
// format of a baseline.
const auditVersion = 1

type auditReport struct {
	Version int          `json:"version"`
	Entries []auditEntry `json:"entries"`
	// Std counts the entries in the standard library, by kind.
	Std map[string]int `json:"std"`
}

type auditEntry struct {
	Kind     string `json:"kind"`
	File     string `json:"file"` // "" for the command line
	Line     int    `json:"line"`
	Col      int    `json:"col"`
	Function string `json:"function"` // or the type, for an invariant; "" for a whole file
	Detail   string `json:"detail"`
	Note     string `json:"note,omitempty"`
	New      bool   `json:"new,omitempty"` // not in the baseline

	std   bool
	whole bool // Detail is the declaration of Function
}

// auditKey is what makes two entries the same for a baseline: not the
// position, so that edits elsewhere in the file do not matter.
type auditKey struct{ file, function, kind, detail string }

func (e auditEntry) key() auditKey { return auditKey{e.File, e.Function, e.Kind, e.Detail} }

const auditUsage = `usage: tygin audit [flags] FILE...
  -deny KINDS      exit 1 if there are entries of these kinds (comma-separated:
                   runtime, abort, trusted, axiom, extern, overflow, partial,
                   dropped, todo)
  -json            print JSON, which is also what -baseline reads
  -baseline FILE   show only entries that are not in FILE, and exit 1 if there are any
                   (with -deny: any of those kinds)
  -j N, --no-color, --check-overflow, --warn-overflow, --no-check-overflow  as for check
`

// runAudit implements 'tygin audit': exit status 1 for a program that
// does not verify or an entry that is not allowed, 2 for bad usage.
func runAudit(args []string, stdout, stderr io.Writer) int {
	fset := flag.NewFlagSet("audit", flag.ContinueOnError)
	fset.SetOutput(stderr)
	fset.Usage = func() { fmt.Fprint(stderr, auditUsage) }
	deny := fset.String("deny", "", "")
	asJSON := fset.Bool("json", false, "")
	baseline := fset.String("baseline", "", "")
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
	if len(files) == 0 {
		fset.Usage()
		return 2
	}
	denied, err := auditDeny(*deny)
	if err != nil {
		fmt.Fprintln(stderr, "tygin audit:", err)
		return 2
	}
	var base map[auditKey]int
	if *baseline != "" {
		if base, err = readBaseline(*baseline); err != nil {
			fmt.Fprintln(stderr, "tygin audit:", err)
			return 2
		}
	}
	if overflowFlagsClash(*overflow, *warnOverflow, *noOverflow) {
		return 2
	}
	check.Jobs = *jobs
	check.CheckOverflow, check.WarnOverflow, check.NoCheckOverflow = *overflow, *warnOverflow, *noOverflow

	var all []auditEntry
	switch {
	case *noOverflow:
		all = append(all, auditEntry{Kind: auditOverflow, Detail: "--no-check-overflow", Note: "no file is checked for overflow"})
	case *warnOverflow:
		all = append(all, auditEntry{Kind: auditOverflow, Detail: "--warn-overflow", Note: "a possible overflow is a warning in every file"})
	}
	solver, err := static.NewSolver()
	if err != nil {
		fmt.Fprintln(stderr, "tygin:", err)
		return 1
	}
	defer solver.Close()
	failed := 0
	for _, f := range files {
		es, n := auditFile(f, solver, stderr, !*noColor && isTerminal())
		all = append(all, es...)
		failed += n
	}
	if failed > 0 {
		fmt.Fprintf(stderr, "%d error(s): only a program that verifies has an audit\n", failed)
		return 1
	}
	rep := newAuditReport(all)
	gone := 0
	if base != nil {
		gone = rep.markNew(base)
	}
	bad := 0
	for _, e := range rep.Entries {
		if (base == nil || e.New) && (denied[e.Kind] || base != nil && *deny == "") {
			bad++
		}
	}
	if *asJSON {
		enc := json.NewEncoder(stdout)
		enc.SetEscapeHTML(false)
		enc.SetIndent("", "  ")
		if err := enc.Encode(rep); err != nil {
			fmt.Fprintln(stderr, "tygin audit:", err)
			return 1
		}
	} else {
		rep.print(stdout, base != nil, gone)
	}
	if bad == 0 {
		return 0
	}
	what := "denied"
	switch {
	case base != nil && *deny != "":
		what = "denied and not in the baseline"
	case base != nil:
		what = "not in the baseline"
	}
	fmt.Fprintf(stderr, "tygin audit: %s %s\n", entries(bad), what)
	return 1
}

// auditDeny reads the KINDS of -deny.
func auditDeny(s string) (map[string]bool, error) {
	out := map[string]bool{}
	if s == "" {
		return out, nil
	}
	for _, k := range strings.Split(s, ",") {
		k = strings.TrimSpace(k)
		if !slices.Contains(auditKinds, k) {
			return nil, fmt.Errorf("-deny: unknown kind '%s' (the kinds are %s)", k, strings.Join(auditKinds, ", "))
		}
		out[k] = true
	}
	return out, nil
}

// readBaseline counts the entries of an earlier 'audit -json' by key.
func readBaseline(path string) (map[auditKey]int, error) {
	src, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("%v (write a baseline with 'tygin audit -json FILE... > %s')", err, path)
	}
	var rep auditReport
	if err := json.Unmarshal(src, &rep); err != nil {
		return nil, fmt.Errorf("%s is not the output of 'tygin audit -json': %v", path, err)
	}
	if rep.Version != auditVersion {
		return nil, fmt.Errorf("%s has format version %d, not %d: write it again with 'tygin audit -json'", path, rep.Version, auditVersion)
	}
	base := map[auditKey]int{}
	for _, e := range rep.Entries {
		base[e.key()]++
	}
	return base, nil
}

// auditFile audits one program. The errors of one that does not load or
// verify go to stderr, and their number is returned.
func auditFile(file string, solver *static.Solver, stderr io.Writer, color bool) ([]auditEntry, int) {
	res, lerr := load.Load(file, load.Options{})
	if lerr != nil {
		fmt.Fprintln(stderr, res.Render(lerr, color))
		return nil, 1
	}
	errs, _, found := check.CheckAudit(res.Prog, solver, func(f string) bool { return res.File(f).Std })
	if !hasMain(res.Root) {
		errs = withoutMainError(errs)
	}
	if len(errs) > 0 {
		for _, e := range errs {
			fmt.Fprintln(stderr, res.Render(e, color))
		}
		return nil, len(errs)
	}
	names := map[*load.File]map[diag.Pos]auditDecl{}
	var out []auditEntry
	for _, e := range found {
		f := res.File(e.Pos.File)
		if names[f] == nil {
			names[f] = auditDecls(f)
		}
		d := names[f][diag.Pos{Line: e.Decl.Line, Col: e.Decl.Col}]
		en := auditEntry{Kind: e.Kind, File: auditPath(f), Line: e.Pos.Line, Col: e.Pos.Col, Function: d.name, Detail: e.Detail, Note: e.Note, std: f.Std}
		if en.Detail == "" {
			en.Detail, en.whole = d.sig, true
		}
		out = append(out, en)
	}
	if check.CheckOverflow || check.WarnOverflow || check.NoCheckOverflow {
		return out, 0 // the files' own lines mean nothing
	}
	for _, f := range res.Files {
		if m := f.Prog.Overflow; m == "off" || m == "warn" {
			p := f.Prog.OverflowPos
			out = append(out, auditEntry{Kind: auditOverflow, File: auditPath(f), Line: p.Line, Col: p.Col, Detail: "overflow " + m, std: f.Std})
		}
	}
	return out, 0
}

// withoutMainError drops the error that a library file has no 'fn main'.
func withoutMainError(errs []*diag.Error) []*diag.Error {
	return slices.DeleteFunc(errs, func(e *diag.Error) bool { return strings.Contains(e.Msg, "program has no 'fn main()'") })
}

// auditPath names a file in the report: relative to the working
// directory where it is below it, however the command line or an import
// spells it.
func auditPath(f *load.File) string {
	if f.ReadOnly() {
		return f.Path
	}
	if wd, err := os.Getwd(); err == nil {
		if r, err := filepath.Rel(wd, f.Abs); err == nil && filepath.IsLocal(r) {
			return filepath.ToSlash(r)
		}
	}
	return f.Path
}

// auditDecl is a declaration as its file writes it: the name a report
// gives it ("point.show" for a method) and, for a function, its contract.
type auditDecl struct{ name, sig string }

// auditDecls lists the declarations of f by position. It parses the file
// again, because the loader and the checker rename what they merge.
func auditDecls(f *load.File) map[diag.Pos]auditDecl {
	out := map[diag.Pos]auditDecl{}
	prog, err := syntax.Parse(f.Src)
	if err != nil {
		return out // not reached: it was loaded
	}
	at := func(p diag.Pos) diag.Pos { return diag.Pos{Line: p.Line, Col: p.Col} }
	fns := func(owner string, ds []*syntax.FnDecl) {
		for _, d := range ds {
			sig := format.Signature(d)
			if d.Extern && d.CSym != d.Name {
				sig += fmt.Sprintf(" = %q", d.CSym) // the C function it trusts
			}
			out[at(d.Pos)] = auditDecl{owner + d.Name, sig}
		}
	}
	for _, it := range prog.Items {
		switch {
		case it.Fn != nil:
			fns("", []*syntax.FnDecl{it.Fn})
		case it.Impl != nil && it.Impl.For != nil:
			fns(format.TypeString(it.Impl.For)+".", it.Impl.Fns)
		case it.Impl != nil:
			fns(it.Impl.Type+".", it.Impl.Fns)
		case it.Trait != nil:
			fns(it.Trait.Name+".", it.Trait.Methods)
		case it.Type != nil:
			out[at(it.Type.Pos)] = auditDecl{name: it.Type.Name}
		}
	}
	return out
}

// newAuditReport sorts the entries by source line, drops those that
// several of the files share (a common import), and counts std's.
func newAuditReport(all []auditEntry) *auditReport {
	rep := &auditReport{Version: auditVersion, Entries: []auditEntry{}, Std: map[string]int{}}
	seen := map[auditEntry]bool{}
	for _, e := range all {
		k := e
		k.Note = ""
		if seen[k] {
			continue
		}
		seen[k] = true
		if e.std {
			rep.Std[e.Kind]++
		} else {
			rep.Entries = append(rep.Entries, e)
		}
	}
	sort.SliceStable(rep.Entries, func(i, j int) bool {
		a, b := rep.Entries[i], rep.Entries[j]
		switch {
		case a.File != b.File:
			return a.File < b.File
		case a.Line != b.Line:
			return a.Line < b.Line
		case a.Col != b.Col:
			return a.Col < b.Col
		case a.Kind != b.Kind:
			return a.Kind < b.Kind
		}
		return a.Detail < b.Detail
	})
	return rep
}

// markNew marks the entries beyond those base counts, the later ones
// where a function has several that are the same, and returns how many
// entries of base are gone.
func (r *auditReport) markNew(base map[auditKey]int) (gone int) {
	left := map[auditKey]int{}
	for k, n := range base {
		left[k] = n
		gone += n
	}
	for i := range r.Entries {
		e := &r.Entries[i]
		if k := e.key(); left[k] > 0 {
			left[k]--
			gone--
		} else {
			e.New = true
		}
	}
	return gone
}

// print writes the report as text: with onlyNew, the entries that are
// not in the baseline, which has gone entries that no longer exist.
func (r *auditReport) print(w io.Writer, onlyNew bool, gone int) {
	count := map[string]int{}
	shown := 0
	for _, e := range r.Entries {
		if onlyNew && !e.New {
			continue
		}
		shown++
		count[e.Kind]++
		at := "command line"
		if e.File != "" {
			at = fmt.Sprintf("%s:%d:%d", e.File, e.Line, e.Col)
		}
		in := ""
		if e.Function != "" && !e.whole {
			in = e.Function + ": "
		}
		note := ""
		if e.Note != "" {
			note = " (" + e.Note + ")"
		}
		fmt.Fprintf(w, "%s: %s: %s%s%s\n", at, e.Kind, in, e.Detail, note)
	}
	if s := kindCounts(r.Std); s != "" {
		fmt.Fprintf(w, "std: %s\n", s)
	}
	switch {
	case onlyNew:
		fmt.Fprintf(w, "%d new, %d in the baseline", shown, len(r.Entries)-shown)
		if gone > 0 {
			fmt.Fprintf(w, ", %d of the baseline gone", gone)
		}
		fmt.Fprintln(w)
	case shown == 0:
		fmt.Fprintln(w, "no entries")
	default:
		fmt.Fprintf(w, "%s: %s\n", entries(shown), kindCounts(count))
	}
}

func entries(n int) string {
	if n == 1 {
		return "1 entry"
	}
	return fmt.Sprintf("%d entries", n)
}

// kindCounts prints "2 runtime, 1 trusted".
func kindCounts(m map[string]int) string {
	var out []string
	for _, k := range auditKinds {
		if m[k] > 0 {
			out = append(out, fmt.Sprintf("%d %s", m[k], k))
		}
	}
	return strings.Join(out, ", ")
}
