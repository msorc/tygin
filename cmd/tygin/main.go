// Command tygin is the Tygin compiler.
package main

import (
	"bytes"
	"flag"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"

	"github.com/msorc/tygin/internal/cgen"
	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/lsp"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

const usageText = `tygin %s — the Tygin compiler

usage:
  tygin init   [-name NAME] [-service] [DIR]  start a project: tygin.pkg, main.tgn with a
                                   test (-service: a REST service over SQLite), .gitignore,
                                   and the skill for coding agents (-skill: only that)
  tygin check  [-json] [FILE...]  type-check and prove (no output); without
                                   FILE, the whole package (tygin.pkg)
  tygin emit-c FILE.tgn          print generated C
  tygin emit-derive FILE.tgn     print the impls that the 'derive' items stand for
  tygin build  FILE.tgn [-o OUT] compile to a native binary
  tygin run    FILE.tgn [-- ARGS...]  build and run (ARGS go to the program)
  tygin test   [-json] [FILE...] [-run PATTERN] [-v]  run the 'test fn's of the files (or
                                   of the package), each in its own process; exit 1 if any fails
  tygin bench  FILE.tgn [-run PATTERN] [-time 1s] [-v]  time the file's 'bench fn's (ns/op),
                                   each in its own process
  tygin audit  [-deny KINDS] [-json] [-baseline FILE] FILE...  list by source line what
                                   the files rely on beyond proofs
  tygin trace PROGRAM [LOG]        name the functions and lines of the traces that PROGRAM
                                   printed when it stopped ('tygin trace -h')
  tygin mutate [-run PATTERN] [-proofs] [-deny] [-json] [FILE...]  change the functions in
                                   small ways and list what no contract or test notices
  tygin fmt    [-check] FILE...    format files in place (-check: list files
                                   that would change and exit 1)
  tygin doc    [MODULE] [NAME]     std and package APIs: signatures, contracts, docs
                                   ('tygin doc -search WORDS' searches all std)
  tygin lsp                        language server on stdin/stdout
  tygin pkg    get|tidy|verify    versioned packages (tygin.pkg, tygin.lock;
                                   'tygin pkg' for details)
  tygin version | -v | --version   tygin's version, the solver's, and the solver version tested

environment:
  TYGIN_SMT   SMT solver binary (default: z3 next to tygin, else on PATH)
  CC         C compiler (default: cc)
  TYGIN_PKG  module cache of packages (default: ~/.cache/tygin/pkg)

flags (before or after FILE):
  -j N              check N declarations in parallel (default: one per CPU)
  -stability N      check: prove every obligation under N solver seeds (no disk
                    cache) and report those whose answer (brittle) or time varies
  -json             check, test: one JSON object per line on stdout, a summary last
  -v                check: print the solver's version; test/bench: show all output
  --check-overflow  overflow is an error in every file, whatever its 'overflow'
                    header says (without a header it is an error already)
  --warn-overflow   overflow is a warning in every file (does not fail the check)
  --no-check-overflow  do not check int arithmetic for overflow at all
  -o OUT      output binary for build
  -target T   build for another platform: linux/amd64, linux/arm64,
              darwin/arm64 or windows/amd64 (needs a C compiler for it: zig, a cross gcc or CC)
  --cflags F  C compiler flags (default: -O2, with gcc also
              -fvect-cost-model=dynamic)
  --ldflags F extra linker arguments, after the sources (e.g. "-L/opt/lib -lfoo")
  --hardened  build, run, test, bench, emit-c: also test at run time what keeps
              memory safe and is proved: indices, views, divisors, 'match'es
  -g          debug build: #line directives to the .tgn source, -g -O0
              (for emit-c, build and run)
  --no-color  plain diagnostics
`

func printUsage(w io.Writer) { fmt.Fprintf(w, usageText, tyginVersion()) }

func main() {
	if len(os.Args) >= 2 {
		switch os.Args[1] {
		case "fmt":
			os.Exit(runFmt(os.Args[2:]))
		case "audit":
			os.Exit(runAudit(os.Args[2:], os.Stdout, os.Stderr)) // audit.go
		case "trace":
			os.Exit(runTrace(os.Args[2:], os.Stdin, os.Stdout, os.Stderr)) // trace.go
		case "mutate":
			os.Exit(runMutate(os.Args[2:], os.Stdout, os.Stderr)) // mutate.go
		case "init":
			os.Exit(runInit(os.Args[2:], os.Stdout, os.Stderr)) // init.go
		case "emit-derive":
			os.Exit(runEmitDerive(os.Args[2:], os.Stdout, os.Stderr)) // derive.go
		case "pkg":
			os.Exit(runPkg(os.Args[2:]))
		case "doc":
			os.Exit(runDoc(os.Args[2:], os.Stdout, os.Stderr)) // doc.go
		case "-v":
			if len(os.Args) > 2 {
				break // the flag of check, test and bench needs its command
			}
			os.Exit(runVersion(os.Stdout))
		case "version", "-version", "--version":
			os.Exit(runVersion(os.Stdout)) // stability.go
		case "lsp":
			fset := flag.NewFlagSet("lsp", flag.ExitOnError)
			overflow := fset.Bool("check-overflow", false, "overflow is an error in every file")
			warnOverflow := fset.Bool("warn-overflow", false, "overflow is a warning in every file")
			noOverflow := fset.Bool("no-check-overflow", false, "no overflow checks")
			_ = fset.Parse(os.Args[2:])
			if overflowFlagsClash(*overflow, *warnOverflow, *noOverflow) {
				os.Exit(2)
			}
			check.CheckOverflow, check.WarnOverflow, check.NoCheckOverflow = *overflow, *warnOverflow, *noOverflow
			os.Exit(lsp.Run(os.Stdin, os.Stdout, os.Stderr))
		}
	}
	if len(os.Args) < 2 || len(os.Args) < 3 && os.Args[1] != "check" && os.Args[1] != "test" {
		printUsage(os.Stderr)
		os.Exit(2)
	}
	cmd := os.Args[1]
	switch cmd {
	case "check", "emit-c", "build", "run", "test", "bench":
	default:
		printUsage(os.Stderr)
		os.Exit(2)
	}
	fset := flag.NewFlagSet(cmd, flag.ExitOnError)
	out := fset.String("o", "", "output binary")
	noColor := fset.Bool("no-color", false, "disable colored diagnostics")
	cflags := fset.String("cflags", "-O2", "C compiler flags instead of the default -O2")
	ldflags := fset.String("ldflags", "", "extra linker arguments, after the sources")
	targetName := fset.String("target", "", "build: the platform to build for, e.g. linux/arm64")
	debug := fset.Bool("g", false, "debug info: #line directives to the Tygin source, and -g -O0")
	hardened := fset.Bool("hardened", false, "test indices, views, divisors and matches at run time although they are proved")
	jobs := fset.Int("j", 0, "declarations to check in parallel (0: one per CPU)")
	overflow := fset.Bool("check-overflow", false, "int arithmetic overflowing int64 is an error in every file, whatever its header says")
	warnOverflow := fset.Bool("warn-overflow", false, "int arithmetic overflowing int64 is a warning in every file")
	noOverflow := fset.Bool("no-check-overflow", false, "do not check int arithmetic for overflow")
	runPat := fset.String("run", "", "test: run only the tests whose name matches this regular expression")
	verbose := fset.Bool("v", false, "test: show the output of passing tests too")
	timeout := fset.Duration("timeout", time.Minute, "test: time limit of each test")
	benchTime := fset.Duration("time", time.Second, "bench: time to spend on each benchmark")
	stability := fset.Int("stability", 0, "check: prove every obligation under N solver seeds and report the brittle and slow ones")
	asJSON := fset.Bool("json", false, "check, test: print JSON lines")
	// Flags may come before or after the file: the flag package stops at
	// the first non-flag, so parse again after each file name.
	// Arguments after "--" belong to the program ('tygin run f.tgn -- a b').
	cliArgs, progArgs := os.Args[2:], []string(nil)
	for i, a := range cliArgs {
		if a == "--" {
			cliArgs, progArgs = cliArgs[:i], cliArgs[i+1:]
			break
		}
	}
	var files []string
	for args := cliArgs; ; {
		_ = fset.Parse(args)
		if fset.NArg() == 0 {
			break
		}
		files = append(files, fset.Arg(0))
		args = fset.Args()[1:]
	}
	several := cmd == "check" || cmd == "test" // check.go
	if *asJSON && !several {
		fmt.Fprintln(os.Stderr, "tygin: -json works with 'tygin check' and 'tygin test' only")
		os.Exit(2)
	}
	if len(files) != 1 && !several {
		fmt.Fprintf(os.Stderr, "tygin %s: expected one FILE.tgn, got %d: %s\n\n", cmd, len(files), strings.Join(files, " "))
		printUsage(os.Stderr)
		os.Exit(2)
	}
	color := !*noColor && isTerminal()
	check.Jobs = *jobs
	if overflowFlagsClash(*overflow, *warnOverflow, *noOverflow) {
		os.Exit(2)
	}
	check.CheckOverflow, check.WarnOverflow, check.NoCheckOverflow = *overflow, *warnOverflow, *noOverflow
	if *stability > 0 && (cmd != "check" || *asJSON) {
		fmt.Fprintln(os.Stderr, "tygin: -stability works with 'tygin check' only, and without -json")
		os.Exit(2)
	}
	if *hardened && cmd == "check" {
		fmt.Fprintln(os.Stderr, "tygin: --hardened changes the program that is built, not what 'tygin check' proves: give it to build, run, test, bench or emit-c")
		os.Exit(2)
	}
	cc, builtFor := cCompiler(), hostTarget
	if *targetName != "" {
		if cmd != "build" {
			fmt.Fprintf(os.Stderr, "tygin: -target works with 'tygin build' only: %s\n", map[bool]string{
				true:  "the C of 'tygin emit-c' is the same for every target",
				false: fmt.Sprintf("'tygin %s' is for this machine", cmd)}[cmd == "emit-c"])
			os.Exit(2)
		}
		var err error
		if builtFor, err = parseTarget(*targetName); err == nil {
			cc, err = compilerFor(builtFor)
		}
		if err != nil {
			fmt.Fprintln(os.Stderr, "tygin:", err)
			os.Exit(2)
		}
	}
	flags := *cflags // for the commands that run the C compiler
	if cmd != "check" && cmd != "emit-c" {
		given := false
		fset.Visit(func(f *flag.Flag) { given = given || f.Name == "cflags" })
		if !given {
			flags = defaultCFlags(cc, *debug)
		}
		if cmd == "run" || cmd == "test" || cmd == "build" && builtFor.os != "darwin" {
			flags = traceCFlags(builtFor, flags)
		}
	}
	if several {
		c := &checkCmd{cmd: cmd, files: files, json: *asJSON, color: color, verbose: *verbose, stability: *stability, hardened: *hardened,
			test: testOptions{pattern: *runPat, verbose: *verbose, timeout: *timeout, debug: *debug, cflags: flags, ldflags: *ldflags},
			out:  os.Stdout, errw: os.Stderr}
		os.Exit(c.run())
	}
	file := files[0]

	res, lerr := load.Load(file, load.Options{})
	if lerr != nil {
		fmt.Fprint(os.Stderr, res.Render(lerr, color))
		os.Exit(1)
	}
	prog := res.Prog
	setLineFix(res)
	solver, err := static.NewSolver()
	if err != nil {
		fmt.Fprintln(os.Stderr, "tygin:", err)
		os.Exit(1)
	}
	errs, warns := check.CheckWith(prog, solver, check.Options{Hardened: *hardened})
	if cmd == "bench" && !hasMain(res.Root) {
		// A library file: check its declarations, there is nothing to run.
		errs = withoutMainError(errs) // audit.go
	}
	printWarnings(os.Stderr, res, warns, color)
	if len(errs) > 0 {
		printErrors(os.Stderr, res, errs, color)
		os.Exit(1)
	}
	if errs := cgen.Unsupported(prog, builtFor.os); len(errs) > 0 && (cmd == "build" || cmd == "run") {
		printErrors(os.Stderr, res, errs, color)
		os.Exit(1)
	}
	switch cmd {
	case "bench":
		os.Exit(runBench(prog, file, *runPat, *verbose, *timeout, *benchTime, *debug, flags, *ldflags))
	case "emit-c":
		fmt.Print(generate(prog, file, *debug))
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
		bin = builtFor.exe(bin)
		if err := compileFor(builtFor, cc, traceable(prog, file, *debug), bin, flags, prog.Links, *ldflags); err != nil {
			fmt.Fprintln(os.Stderr, "tygin:", err)
			os.Exit(1)
		}
		if cmd == "run" {
			c := exec.Command(bin, progArgs...)
			c.Stdin, c.Stdout, c.Stderr = os.Stdin, os.Stdout, os.Stderr
			told := traceTo(c, filepath.Dir(bin))
			if err := c.Run(); err != nil {
				os.Stderr.WriteString(told(bin))
				if ee, ok := err.(*exec.ExitError); ok {
					os.Exit(ee.ExitCode())
				}
				fmt.Fprintln(os.Stderr, err)
				os.Exit(1)
			}
		}
	}
}

// maxShownWarnings is how many overflow warnings are printed in full;
// the rest are counted, so a program with hundreds of possible overflows
// does not drown its output (or its other warnings, all printed).
const maxShownWarnings = 3

func showErrors(w io.Writer, res *load.Result, errs []*diag.Error, color bool) {
	for _, e := range errs {
		fmt.Fprint(w, res.Render(e, color))
		fmt.Fprintln(w)
	}
}

// printErrors prints the errors and how many there are.
func printErrors(w io.Writer, res *load.Result, errs []*diag.Error, color bool) {
	showErrors(w, res, errs, color)
	if len(errs) > 0 {
		fmt.Fprintf(w, "%d error(s)\n", len(errs))
	}
}

// printWarnings prints the warnings and a summary line.
func printWarnings(w io.Writer, res *load.Result, warns []*diag.Error, color bool) {
	overflows := 0
	for _, e := range warns {
		if e.Overflow {
			if overflows++; overflows > maxShownWarnings {
				continue
			}
		}
		fmt.Fprint(w, res.Render(e, color))
		fmt.Fprintln(w)
	}
	if len(warns) == 0 {
		return
	}
	more := ""
	if overflows > 0 {
		more = fmt.Sprintf("; %d possible overflow(s)", overflows)
		if overflows > maxShownWarnings {
			more += fmt.Sprintf(" (%d shown)", maxShownWarnings)
		}
		more += ", errors without 'overflow warn' (or '--warn-overflow')"
	}
	fmt.Fprintf(w, "%d warning(s)%s\n", len(warns), more)
}

// overflowFlagsClash reports (on stderr) when more than one of
// --check-overflow, --warn-overflow and --no-check-overflow is given.
func overflowFlagsClash(check, warn, off bool) bool {
	var given []string
	if check {
		given = append(given, "--check-overflow")
	}
	if warn {
		given = append(given, "--warn-overflow")
	}
	if off {
		given = append(given, "--no-check-overflow")
	}
	if len(given) > 1 {
		fmt.Fprintf(os.Stderr, "tygin: %s contradict each other: give one overflow mode\n", strings.Join(given, " and "))
		return true
	}
	return false
}

// runFmt implements 'tygin fmt [-check] [--no-color] FILE...'.
func runFmt(args []string) int {
	checkOnly, color := false, isTerminal()
	var files []string
	for _, a := range args {
		switch a {
		case "-check", "--check":
			checkOnly = true
		case "-no-color", "--no-color":
			color = false
		default:
			if strings.HasPrefix(a, "-") {
				fmt.Fprintf(os.Stderr, "tygin fmt: unknown flag %s\n", a)
				return 2
			}
			files = append(files, a)
		}
	}
	if len(files) == 0 {
		fmt.Fprint(os.Stderr, "usage: tygin fmt [-check] FILE...\n")
		return 2
	}
	status := 0
	for _, f := range files {
		src, err := os.ReadFile(f)
		if err != nil {
			fmt.Fprintln(os.Stderr, "tygin fmt:", err)
			status = 2
			continue
		}
		out, ferr := format.Source("", string(src))
		if ferr != nil {
			fmt.Fprint(os.Stderr, diag.Render(f, string(src), ferr, color))
			status = 2
			continue
		}
		if out == string(src) {
			continue
		}
		if checkOnly {
			fmt.Println(f)
			if status == 0 {
				status = 1
			}
			continue
		}
		if err := writeFile(f, out); err != nil {
			fmt.Fprintln(os.Stderr, "tygin fmt:", err)
			status = 2
		}
	}
	return status
}

func writeFile(path, content string) error {
	fi, err := os.Stat(path)
	if err != nil {
		return err
	}
	tmp, err := os.CreateTemp(filepath.Dir(path), ".tgn-fmt-*")
	if err != nil {
		return err
	}
	if _, err := tmp.WriteString(content); err != nil {
		tmp.Close()
		os.Remove(tmp.Name())
		return err
	}
	tmp.Close()
	os.Chmod(tmp.Name(), fi.Mode().Perm())
	return os.Rename(tmp.Name(), path)
}

func hasMain(f *load.File) bool {
	for _, d := range f.Prog.Decls {
		if d.Name == "main" {
			return true
		}
	}
	return false
}

// compileC compiles the generated C with the program's 'link' files
// (C sources, objects, archives) and libraries (-lname).
func compileC(csrc, bin, cflags string, links []syntax.Link, ldflags string) error {
	return compileFor(hostTarget, cCompiler(), csrc, bin, cflags, links, ldflags)
}

// compileFor is compileC with the C compiler cc, which builds for t.
func compileFor(t target, cc []string, csrc, bin, cflags string, links []syntax.Link, ldflags string) error {
	tmp, err := os.CreateTemp("", "tygin-*.c")
	if err != nil {
		return err
	}
	defer os.Remove(tmp.Name())
	if _, err := tmp.WriteString(fixLines(csrc)); err != nil {
		return err
	}
	tmp.Close()
	// -ffp-contract=off: no fused multiply-add, so every float operation
	// rounds once, as the checker's model of floats says (static/float.go).
	args := append([]string{"-std=gnu11", "-w", "-ffp-contract=off"}, strings.Fields(cflags)...)
	if t.os == "windows" {
		// One file: the compiler's own libraries go into it. Without -g no
		// .pdb file beside it either.
		args = append(args, "-pthread", "-static")
		if !strings.Contains(cflags, "-g") {
			args = append(args, "-s")
		}
	} else if strings.Contains(csrc, "TYGIN_RUNTIME") || strings.Contains(csrc, "TYGIN_PARALLEL") {
		args = append(args, "-pthread") // green threads, parallel loops
	}
	tls := t.os != "windows" && strings.Contains(csrc, "TYGIN_TLS") // there only dead code has it
	brew := ""
	if tls && t == hostTarget {
		brew = brewOpenSSL(t.os, t.arch, os.Getenv("HOMEBREW_PREFIX"))
	}
	if brew != "" {
		args = append(args, "-I"+filepath.Join(brew, "include"))
	}
	if strings.Contains(csrc, "#define TL_TRACE 1\n") {
		args = append(args, traceBuild(t, cc, csrc, args, links, ldflags)...)
		if wd, err := os.Getwd(); err == nil && !strings.Contains(csrc, "#line 1 \""+wd) {
			args = append(args, "-fdebug-prefix-map="+tmp.Name()+"=generated.c", "-fdebug-prefix-map="+wd+"=.")
		}
	}
	args = append(args, "-o", bin, tmp.Name())
	for _, ln := range links {
		if ln.IsFile() && ln.Src == "" { // a Src is in csrc already
			args = append(args, ln.Path)
		}
	}
	for _, ln := range links {
		if !ln.IsFile() {
			args = append(args, "-l"+ln.Path)
		}
	}
	if strings.Contains(csrc, "TYGIN_LIBM") {
		args = append(args, "-lm") // float math built-ins
	}
	if tls {
		args = append(args, "-lssl", "-lcrypto") // TLS through the system's OpenSSL (cgen/tls.go)
	}
	args = append(args, strings.Fields(ldflags)...)
	if brew != "" { // after the user's flags: their -I and -L come first
		args = append(args, "-L"+filepath.Join(brew, "lib"))
	}
	if _, err := exec.LookPath(cc[0]); err != nil && hostTarget.os == "windows" {
		return fmt.Errorf("no C compiler found: %s, or set CC to one", installHint(t))
	} else if err != nil {
		return fmt.Errorf("C compiler %q not found: install gcc or clang (Linux: apt install build-essential, dnf install gcc, pacman -S gcc; macOS: xcode-select --install) or set CC", cc[0])
	}
	c := ccCommand(cc, args...)
	var out bytes.Buffer
	c.Stdout, c.Stderr = os.Stderr, io.MultiWriter(os.Stderr, &out)
	if err := c.Run(); err != nil {
		if t != hostTarget && (tls && missingOpenSSL(out.String()) || missingSQLite(out.String())) {
			lib := "std/sqlite needs SQLite's"
			if tls && missingOpenSSL(out.String()) {
				lib = "TLS needs OpenSSL's"
			}
			return fmt.Errorf("%s headers and libraries for %s: name their directories with --cflags \"-O2 -I...\" and --ldflags \"-L...\": %v", lib, t, err)
		}
		if tls && missingOpenSSL(out.String()) {
			return fmt.Errorf("TLS needs the OpenSSL development files (libssl-dev on Debian/Ubuntu, openssl-devel on Fedora/RHEL, openssl on Arch; macOS: brew install openssl@3): %v", err)
		}
		if missingSQLite(out.String()) {
			return fmt.Errorf("std/sqlite needs the SQLite development files (libsqlite3-dev on Debian/Ubuntu, sqlite-devel on Fedora/RHEL, sqlite on Arch; macOS has them): %v", err)
		}
		return fmt.Errorf("C compiler failed: %v", err)
	}
	return nil
}

// brewOpenSSL is the directory of Homebrew's OpenSSL on macOS, or "".
// macOS has no OpenSSL headers, and Homebrew does not link its own into a
// directory that the C compiler searches. Without $HOMEBREW_PREFIX only
// the default prefix for the CPU counts: the other one may hold libraries
// for the other CPU.
func brewOpenSSL(goos, goarch, prefix string) string {
	if goos != "darwin" {
		return ""
	}
	if prefix == "" {
		prefix = "/usr/local"
		if goarch == "arm64" {
			prefix = "/opt/homebrew"
		}
	}
	for _, name := range []string{"openssl@3", "openssl"} {
		dir := filepath.Join(prefix, "opt", name)
		if _, err := os.Stat(filepath.Join(dir, "include", "openssl", "ssl.h")); err == nil {
			return dir
		}
	}
	return ""
}

// missingOpenSSL tells whether the C compiler's output says that
// OpenSSL's headers or libraries were not found.
func missingOpenSSL(msg string) bool {
	return strings.Contains(msg, "openssl/ssl.h") || strings.Contains(msg, "openssl/err.h") ||
		strings.Contains(msg, "-lssl") || strings.Contains(msg, "-lcrypto") ||
		strings.Contains(msg, "library \"ssl\"") || strings.Contains(msg, "library \"crypto\"") || // zig
		strings.Contains(msg, "library 'ssl' not found") || strings.Contains(msg, "library 'crypto' not found")
}

// missingSQLite is missingOpenSSL for std/sqlite.
func missingSQLite(msg string) bool {
	return strings.Contains(msg, "error: sqlite3.h") || strings.Contains(msg, "'sqlite3.h' file not found") ||
		strings.Contains(msg, "library \"sqlite3\"") || // zig
		strings.Contains(msg, "-lsqlite3") || strings.Contains(msg, "library 'sqlite3' not found")
}

func isTerminal() bool {
	fi, err := os.Stderr.Stat()
	return err == nil && fi.Mode()&os.ModeCharDevice != 0 && showsColors(os.Stderr)
}

// generate emits C for the program; with debug it carries #line
// directives that point at the .tgn files.
func generate(prog *syntax.Program, file string, debug bool) string {
	if debug {
		return fixLines(cgen.GenerateFile(prog, file, cgen.DebugLines))
	}
	return cgen.GenerateFile(prog, file, cgen.NoLines)
}

// traceable is generate for a program that says where it stops.
func traceable(prog *syntax.Program, file string, debug bool) string {
	if debug {
		return generate(prog, file, true)
	}
	return cgen.GenerateFile(prog, file, cgen.TraceLines)
}

// lineFix maps the #line paths of package files (their display names
// "github.com/u/lib@v1.0.0/f.tgn", made absolute) to their files in the
// module cache, so a debugger opens the real source.
var lineFix *strings.Replacer

func setLineFix(res *load.Result) {
	var pairs []string
	lineFix = nil
	for _, f := range res.Files {
		if f.Package == "" || f.Disk == "" {
			continue
		}
		if a, err := filepath.Abs(f.Path); err == nil {
			esc := strings.NewReplacer(`\`, `\\`)
			pairs = append(pairs, "\""+esc.Replace(a)+"\"\n", "\""+esc.Replace(f.Disk)+"\"\n")
		}
	}
	if len(pairs) > 0 {
		lineFix = strings.NewReplacer(pairs...)
	}
}

func fixLines(csrc string) string {
	if lineFix == nil {
		return csrc
	}
	return lineFix.Replace(csrc)
}
