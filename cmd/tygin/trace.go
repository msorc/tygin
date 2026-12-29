package main

// 'tygin trace' names the functions and lines of the traces that programs
// print when they stop on an error (internal/cgen/trace.go), from the line
// table that 'tygin build' has the C compiler put into them.

import (
	"bufio"
	"bytes"
	"cmp"
	"crypto/sha256"
	"debug/dwarf"
	"debug/elf"
	"debug/macho"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"

	"github.com/msorc/tygin/internal/cgen"
	"github.com/msorc/tygin/internal/syntax"
)

const traceUsage = `usage: tygin trace PROGRAM [LOG]
  Names the functions and lines of each 'tygin: trace' line in LOG (default:
  standard input). PROGRAM is the binary that printed it, or the one that it was
  stripped from.
`

// runTrace implements 'tygin trace': exit status 1 if there is no trace, or
// one of another build, 2 for bad usage.
func runTrace(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	fset := flag.NewFlagSet("trace", flag.ContinueOnError)
	fset.SetOutput(stderr)
	fset.Usage = func() { fmt.Fprint(stderr, traceUsage) }
	if fset.Parse(args) != nil {
		return 2
	}
	if fset.NArg() != 1 && fset.NArg() != 2 {
		fset.Usage()
		return 2
	}
	bin := fset.Arg(0)
	if fset.NArg() == 2 && fset.Arg(1) != "-" {
		f, err := os.Open(fset.Arg(1))
		if err != nil {
			fmt.Fprintln(stderr, "tygin trace:", err)
			return 1
		}
		defer f.Close()
		stdin = f
	}
	tr, err := openTracer(bin)
	if err != nil {
		fmt.Fprintf(stderr, "tygin trace: %s: %v\n", bin, err)
		return 1
	}
	status, found, last := 0, false, ""
	in := bufio.NewReader(stdin)
	for {
		line, err := in.ReadString('\n')
		line = strings.TrimRight(line, "\r\n")
		if m := traceLine.FindStringSubmatch(line); m != nil {
			if found {
				fmt.Fprintln(stdout)
			}
			found = true
			if last != "" {
				fmt.Fprintln(stdout, last)
			}
			last = ""
			if text, err := tr.text(m); err != nil {
				fmt.Fprintln(stderr, "tygin trace:", err)
				status = 1
			} else {
				fmt.Fprint(stdout, text)
			}
		} else if i := strings.Index(line, "tygin: "); i >= 0 && !(last != "" && strings.HasPrefix(line[i:], provedLine)) {
			last = line[i:] // what it stopped for comes before its trace
		}
		if err == io.EOF {
			break
		}
		if err != nil {
			fmt.Fprintln(stderr, "tygin trace:", err)
			return 1
		}
	}
	if !found {
		fmt.Fprintln(stderr, "tygin trace: no line 'tygin: trace ...' in the input")
		return 1
	}
	return status
}

// provedLine begins the second line of the message of a hardened build.
const provedLine = "tygin: the checker had proved this"

// traceLine: the build, the addresses, and "..." if there were more.
var traceLine = regexp.MustCompile(`tygin: trace ([0-9a-f]+|-)((?: [0-9a-f]+)*)( \.\.\.)?(?: |$)`)

// traceFrame is a function that was running, or had been inlined into one.
type traceFrame struct{ fn, at string }

type tracer struct {
	build string
	data  *dwarf.Data // nil without a line table
	syms  []traceSym  // the functions, by address
}

type traceSym struct {
	addr uint64
	name string
}

var buildMark = regexp.MustCompile(`tygin build ([0-9a-f]{8})\x00`)

func openTracer(bin string) (*tracer, error) {
	raw, err := os.ReadFile(bin)
	if err != nil {
		return nil, errors.Unwrap(err)
	}
	t := &tracer{build: "-"}
	if m := buildMark.FindSubmatch(raw); m != nil {
		t.build = string(m[1])
	}
	r := bytes.NewReader(raw)
	if f, err := elf.NewFile(r); err == nil {
		syms, _ := f.Symbols()
		for _, s := range syms {
			if elf.ST_TYPE(s.Info) == elf.STT_FUNC && s.Section != elf.SHN_UNDEF {
				t.syms = append(t.syms, traceSym{s.Value, s.Name})
			}
		}
		if f.Section(".debug_info") != nil || f.Section(".zdebug_info") != nil {
			t.data, err = f.DWARF()
			if err != nil {
				return nil, err
			}
		}
	} else if f, err := macho.NewFile(r); err == nil {
		if f.Symtab != nil {
			for _, s := range f.Symtab.Syms {
				if s.Type&0xe0 == 0 && s.Type&0x0e == 0x0e { // no debug entry, and in a section
					t.syms = append(t.syms, traceSym{s.Value, strings.TrimPrefix(s.Name, "_")})
				}
			}
		}
		// The line table is beside the program, where dsymutil puts it.
		if d, err := macho.Open(filepath.Join(bin+".dSYM", "Contents", "Resources", "DWARF", filepath.Base(bin))); err == nil {
			defer d.Close()
			t.data, _ = d.DWARF()
		}
	} else {
		return nil, errors.New("not a program for Linux or macOS")
	}
	sort.SliceStable(t.syms, func(i, j int) bool { return t.syms[i].addr < t.syms[j].addr })
	if t.data == nil && len(t.syms) == 0 {
		return nil, errors.New("it has no line table and no names of functions: was it stripped? Give the program as 'tygin build' made it")
	}
	return t, nil
}

// text is what a trace says, one line for each function, the innermost
// first. m is a match of traceLine.
func (t *tracer) text(m []string) (string, error) {
	if m[1] != t.build {
		return "", fmt.Errorf("the trace is of the build %s, and this program is the build %s", m[1], t.build)
	}
	var frames []traceFrame
	from := "" // the function whose cold part was the last address
	for _, a := range strings.Fields(m[2]) {
		pc, err := strconv.ParseUint(a, 16, 64)
		if err != nil {
			return "", err
		}
		sym := t.symbol(pc)
		if from == "" || sym != from {
			frames = append(frames, t.frames(pc)...)
		}
		from = ""
		if i := coldPart.FindStringIndex(sym); i != nil {
			from = sym[:i[0]]
		}
	}
	width := 0
	for _, f := range frames {
		width = max(width, len(f.fn))
	}
	var b strings.Builder
	for i := 0; i < len(frames); {
		n := 1
		for i+n < len(frames) && frames[i+n] == frames[i] {
			n++
		}
		line := fmt.Sprintf("  %-*s  %s", width, frames[i].fn, frames[i].at)
		if n > 1 {
			line += fmt.Sprintf(" (%d times)", n)
		}
		b.WriteString(strings.TrimRight(line, " ") + "\n")
		i += n
	}
	if len(frames) == 0 {
		b.WriteString("  (in the runtime, not in a function of the program)\n")
	}
	if m[3] != "" {
		b.WriteString("  ...\n")
	}
	return b.String(), nil
}

// coldPart ends the name of a function that clang made of code that seldom
// runs (Apple's does by default). The function it is from calls it, so the
// next address says again what this one did.
var coldPart = regexp.MustCompile(`\.cold\.[0-9]+$`)

// frames are the functions at pc: more than one where calls were inlined.
// Those of the C runtime are left out.
func (t *tracer) frames(pc uint64) []traceFrame {
	if t.data != nil {
		if fs, ok := t.lines(pc); ok {
			return fs
		}
	}
	if fn := fnName(t.symbol(pc)); fn != "" {
		return []traceFrame{{fn: fn}}
	}
	return nil
}

func (t *tracer) symbol(pc uint64) string {
	i := sort.Search(len(t.syms), func(i int) bool { return t.syms[i].addr > pc })
	if i == 0 {
		return ""
	}
	return t.syms[i-1].name
}

// lines are the frames at pc by the line table; false if it does not know.
func (t *tracer) lines(pc uint64) ([]traceFrame, bool) {
	r := t.data.Reader()
	cu, err := r.SeekPC(pc)
	if err != nil {
		return nil, false
	}
	lr, err := t.data.LineReader(cu)
	if err != nil || lr == nil {
		return nil, false
	}
	le, ok := lineAt(lr, pc)
	if !ok {
		return nil, false
	}
	// The functions around pc, the outermost first.
	var chain []*dwarf.Entry
	for depth := 0; ; {
		e, err := r.Next()
		if err != nil || e == nil {
			break
		}
		if e.Tag == 0 {
			if depth--; depth < 0 {
				break
			}
			continue
		}
		code := e.Tag == dwarf.TagSubprogram || e.Tag == dwarf.TagInlinedSubroutine || e.Tag == dwarf.TagLexDwarfBlock
		if code && t.has(e, pc) {
			if e.Tag != dwarf.TagLexDwarfBlock {
				chain = append(chain, e)
			}
			if !e.Children {
				break
			}
			depth = 0 // what is behind this one is of no interest
			continue
		}
		if e.Children {
			r.SkipChildren()
		}
	}
	files := lr.Files()
	file, line := le.File.Name, le.Line
	var fs []traceFrame
	add := func(name string) {
		if at := sourceAt(file, line); at != "" {
			fs = append(fs, traceFrame{cmp.Or(fnName(name), "?"), at})
		}
	}
	for i := len(chain) - 1; i >= 0; i-- {
		add(t.name(cu, chain[i]))
		if chain[i].Tag == dwarf.TagSubprogram {
			return fs, true
		}
		k, _ := chain[i].Val(dwarf.AttrCallFile).(int64)
		l, _ := chain[i].Val(dwarf.AttrCallLine).(int64)
		if file, line = "", int(l); k >= 0 && int(k) < len(files) && files[k] != nil {
			file = files[k].Name
		}
	}
	add(t.symbol(pc)) // clang leaves out functions with nothing inlined into them
	return fs, true
}

// lineAt finds the line of pc. LineReader.SeekPC wants the whole table in the
// order of the addresses, but it is in pieces: the C compiler puts code that
// seldom runs elsewhere, and that is where programs stop.
func lineAt(lr *dwarf.LineReader, pc uint64) (dwarf.LineEntry, bool) {
	var at, next dwarf.LineEntry
	at.EndSequence = true
	for lr.Next(&next) == nil {
		if !at.EndSequence && at.Address <= pc && pc < next.Address {
			return at, at.File != nil
		}
		at = next
	}
	return at, false
}

func (t *tracer) has(e *dwarf.Entry, pc uint64) bool {
	rs, err := t.data.Ranges(e)
	if err != nil {
		return false
	}
	for _, r := range rs {
		if r[0] <= pc && pc < r[1] {
			return true
		}
	}
	return false
}

// name is the C name of a function, which an inlined copy has from the
// original. Both are in the unit cu.
func (t *tracer) name(cu, e *dwarf.Entry) string {
	for range 4 {
		if s, ok := e.Val(dwarf.AttrName).(string); ok {
			return s
		}
		off, ok := e.Val(dwarf.AttrAbstractOrigin).(dwarf.Offset)
		if !ok {
			if off, ok = e.Val(dwarf.AttrSpecification).(dwarf.Offset); !ok {
				break
			}
		}
		// Before Go 1.25 a reader that has not read the unit's own entry
		// takes the wrong names out of DWARF 5, without an error.
		r := t.data.Reader()
		r.Seek(cu.Offset)
		r.Next()
		r.Seek(off)
		next, err := r.Next()
		if err != nil || next == nil {
			break
		}
		e = next
	}
	return ""
}

// sourceAt is "FILE:LINE", or "" in the C that no line of the program stands
// for. A debug build has absolute paths: they are shown as messages do.
func sourceAt(file string, line int) string {
	if filepath.Base(file) == "generated.c" || !strings.HasSuffix(file, ".tgn") && !strings.HasSuffix(file, ".c") {
		return ""
	}
	file = strings.TrimPrefix(file, "./")
	if wd, err := os.Getwd(); err == nil && filepath.IsAbs(file) {
		if r, err := filepath.Rel(wd, file); err == nil && !strings.HasPrefix(r, "..") {
			file = r
		}
	}
	return fmt.Sprintf("%s:%d", filepath.ToSlash(file), line)
}

var instanceHash = regexp.MustCompile(`_?[0-9a-f]{8}([0-9a-f]{8})?$`)

// fnName is the name in Tygin for one in C, as near as it can be told: ""
// for the runtime.
func fnName(c string) string {
	if i := strings.IndexByte(c, '.'); i >= 0 {
		c = c[:i] // a copy that the C compiler made: tf_f.constprop.0
	}
	for _, copy := range []string{"tlb_", "tlq_", "tlv_"} { // flat.go, leaf.go, view.go
		c = strings.TrimPrefix(c, copy)
	}
	switch {
	case strings.HasPrefix(c, "tl_clo_"):
		return "(closure)"
	case strings.HasPrefix(c, "tl_par_") && strings.Trim(c[len("tl_par_"):], "0123456789") == "":
		return "(parallel loop)"
	}
	if s, ok := strings.CutPrefix(c, "tf_"); ok {
		c = s
	}
	for _, p := range []string{"ti_", "tm_"} { // an instance of a generic, an impl's method
		if s, ok := strings.CutPrefix(c, p); ok {
			return instanceHash.ReplaceAllString(s, "")
		}
	}
	if strings.HasPrefix(c, "tl_") || strings.HasPrefix(c, "tlrt_") || strings.HasPrefix(c, "_") || strings.HasPrefix(c, "tlfv_") {
		return ""
	}
	return c
}

// ---- Building programs that have traces ----

func linesFor(debug bool, otherwise cgen.Lines) cgen.Lines {
	if debug {
		return cgen.DebugLines
	}
	return otherwise
}

// traceCFlags adds a line table to a program for t: the code stays the same.
// Flags of the user come later, and win. On macOS the table is a directory
// beside the program, so 'build' leaves it out: the trace then has the names
// of the functions only.
func traceCFlags(t target, flags string) string {
	if t.os == "windows" {
		return flags
	}
	return "-g1 " + flags
}

// traceBuild are the arguments for a program that prints traces: the number
// of the build, by which 'tygin trace' knows that a trace and a program belong
// together, and the unwinder in the program itself.
func traceBuild(t target, cc []string, csrc string, args []string, links []syntax.Link, ldflags string) []string {
	h := sha256.New()
	fmt.Fprintln(h, tyginVersion(), t, cc, args, ldflags)
	io.WriteString(h, csrc)
	for _, ln := range links {
		if ln.IsFile() && ln.Src == "" {
			b, _ := os.ReadFile(ln.Path)
			h.Write(b)
		}
	}
	out := []string{fmt.Sprintf(`-DTL_BUILD_ID="%x"`, h.Sum(nil)[:4])}
	switch {
	case filepath.Base(cc[0]) == "zig":
		out = append(out, "-DTL_NO_TRACE") // it links no unwinder
	case t.os == "linux":
		out = append(out, "-static-libgcc")
	}
	return out
}

// traceTo has the program c write its trace to a file in dir, unless the user
// said where. What it returns gives the trace of the program bin as text.
func traceTo(c *exec.Cmd, dir string) func(bin string) string {
	if os.Getenv("TYGIN_TRACE") != "" {
		return func(string) string { return "" }
	}
	to := filepath.Join(dir, "trace")
	c.Env = append(c.Environ(), "TYGIN_TRACE="+to)
	return func(bin string) string {
		raw, err := os.ReadFile(to)
		if err != nil {
			return ""
		}
		os.Remove(to)
		tr, err := openTracer(bin)
		var b strings.Builder
		for line := range strings.Lines(string(raw)) {
			if m := traceLine.FindStringSubmatch(strings.TrimSpace(line)); m != nil && err == nil {
				if text, err := tr.text(m); err == nil {
					b.WriteString(text)
					continue
				}
			}
			b.WriteString(line) // of another program, which this one started
		}
		return b.String()
	}
}
