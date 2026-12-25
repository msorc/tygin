package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
)

// A target is the platform a program is built for, named as Go does.
// The generated C is the same for all of them: it asks the C compiler's
// macros where it is. So a cross build takes only a C compiler for the
// target, and the target's libraries for programs that link any.
type target struct{ os, arch string }

func (t target) String() string { return t.os + "/" + t.arch }

var hostTarget = target{runtime.GOOS, runtime.GOARCH}

// targets are the values of -target, the platforms the runtime supports.
var targets = []target{{"linux", "amd64"}, {"linux", "arm64"}, {"darwin", "arm64"}, {"windows", "amd64"}}

func parseTarget(s string) (target, error) {
	var names []string
	for _, t := range targets {
		if t.String() == s {
			return t, nil
		}
		names = append(names, t.String())
	}
	return target{}, fmt.Errorf("unknown target %q: the targets are %s", s, strings.Join(names, ", "))
}

// exe is the name of the program bin on t: on Windows with .exe, unless
// bin has an extension.
func (t target) exe(bin string) string {
	if t.os == "windows" && filepath.Ext(bin) == "" {
		return bin + ".exe"
	}
	return bin
}

// macros are the predefined macros of a C compiler for t.
func (t target) macros() []string {
	return []string{
		map[string]string{"linux": "__linux__", "darwin": "__APPLE__", "windows": "__MINGW32__"}[t.os],
		map[string]string{"amd64": "__x86_64__", "arm64": "__aarch64__"}[t.arch],
	}
}

// gnuCPU is t's CPU in the names of cross compilers.
func (t target) gnuCPU() string {
	return map[string]string{"amd64": "x86_64", "arm64": "aarch64"}[t.arch]
}

// targetOf is the target that a compiler's predefined macros show, or
// the zero target if it is none of ours.
func targetOf(macros string) target {
	lines := strings.Split(macros, "\n")
	for _, t := range targets {
		if !slices.ContainsFunc(t.macros(), func(m string) bool {
			return !slices.ContainsFunc(lines, func(l string) bool { return strings.HasPrefix(l, "#define "+m+" ") })
		}) {
			return t
		}
	}
	return target{}
}

// cCompiler is the command of the C compiler to run: $CC, or cc. Windows
// has no cc: there it is what crossCompiler finds on PATH. Like
// make's, $CC may have arguments ("zig cc -target aarch64-linux-gnu"),
// unless all of it is the name of a program.
func cCompiler() []string {
	cc := os.Getenv("CC")
	if words := strings.Fields(cc); len(words) > 1 {
		if _, err := exec.LookPath(cc); err != nil {
			return words
		}
	}
	if strings.TrimSpace(cc) == "" {
		if hostTarget.os == "windows" {
			if cross := crossCompiler(hostTarget); cross != nil {
				return cross
			}
		}
		return []string{"cc"}
	}
	return []string{cc}
}

// compilerFor is the command of a C compiler that builds for t: $CC if
// it is set, cc for this machine, otherwise a cross compiler on PATH.
func compilerFor(t target) ([]string, error) {
	cc := cCompiler()
	if os.Getenv("CC") == "" && t != hostTarget {
		if cc = crossCompiler(t); cc == nil {
			return nil, fmt.Errorf("no C compiler for %s found: %s, or set CC to one", t, installHint(t))
		}
	}
	macros, err := predefinedMacros(cc)
	if err != nil {
		return cc, nil // compileC says what is wrong with it
	}
	if got := targetOf(macros); got != t {
		if t.os == "windows" && strings.Contains(macros, "#define _MSC_VER ") {
			return nil, fmt.Errorf("the C compiler %q uses Microsoft's headers and libraries, and Tygin programs need those of mingw-w64: %s, or set CC to one", strings.Join(cc, " "), installHint(t))
		}
		builds := "for another platform"
		if got != (target{}) {
			builds = "for " + got.String()
		}
		return nil, fmt.Errorf("the C compiler %q builds %s, not for %s: set CC to a compiler for %s, or unset it to search PATH for one", strings.Join(cc, " "), builds, t, t)
	}
	return cc, nil
}

// crossCompiler searches PATH: the gcc of Linux distributions for the
// target or llvm-mingw's clang for Windows, then zig, whose 'zig cc' is a
// clang with the C library of every target. Its debug builds would stop at C's undefined behaviour, which
// cc does not (a program would behave differently), so that is off.
func crossCompiler(t target) []string {
	if t.os == "linux" {
		if gcc := t.gnuCPU() + "-linux-gnu-gcc"; onPath(gcc) {
			return []string{gcc}
		}
	}
	mingw := t.gnuCPU() + "-w64-mingw32-"
	if t.os == "windows" && onPath(mingw+"clang") {
		return []string{mingw + "clang"}
	}
	if onPath("zig") {
		triple := map[string]string{"linux": "-linux-gnu", "darwin": "-macos", "windows": "-windows-gnu"}[t.os]
		return []string{"zig", "cc", "-target", t.gnuCPU() + triple, "-fno-sanitize=undefined"}
	}
	if t.os == "windows" && onPath(mingw+"gcc") {
		return []string{mingw + "gcc"}
	}
	return nil
}

func onPath(name string) bool {
	_, err := exec.LookPath(name)
	return err == nil
}

func installHint(t target) string {
	if t.os == "linux" {
		return fmt.Sprintf("install zig (ziglang.org) or %s-linux-gnu-gcc (Debian/Ubuntu: apt install gcc-%s-linux-gnu)",
			t.gnuCPU(), strings.ReplaceAll(t.gnuCPU(), "_", "-"))
	}
	if t.os == "windows" {
		return "install zig (ziglang.org) or llvm-mingw"
	}
	return "install zig (ziglang.org)"
}

// defaultCFlags is what the C compiler cc gets without --cflags: no
// optimization and debug info for a debug build, otherwise -O2 with
// loops vectorized. gcc's -O2 vectorizes only loops that need no test at
// run time, and a loop over two arrays needs one (do they overlap?), so
// it gets the cost model of -O3; clang's -O2 does this by itself and
// rejects the flag. Not -O3: its loop interchange makes some loops
// slower (DESIGN.md, "Code generation").
func defaultCFlags(cc []string, debug bool) string {
	switch {
	case debug:
		return "-g -O0"
	case isGCC(cc):
		return "-O2 -fvect-cost-model=dynamic"
	}
	return "-O2"
}

// isGCC asks the compiler for its predefined macros: the name does not
// tell (cc is either one, and gcc is clang on macOS). When in doubt, no.
func isGCC(cc []string) bool {
	macros, err := predefinedMacros(cc)
	return err == nil && gccMacros(macros)
}

func predefinedMacros(cc []string) (string, error) {
	out, err := ccCommand(cc, "-dM", "-E", "-x", "c", "-").Output()
	return string(out), err
}

// ccCommand runs the compiler cc, a command with its own first arguments.
func ccCommand(cc []string, args ...string) *exec.Cmd {
	return exec.Command(cc[0], append(slices.Clone(cc[1:]), args...)...)
}

// gccMacros tells whether the predefined macros are gcc's own: clang and
// Intel's compilers define __GNUC__ too.
func gccMacros(macros string) bool {
	return strings.Contains(macros, "#define __GNUC__ ") &&
		!strings.Contains(macros, "#define __clang__ ") && !strings.Contains(macros, "#define __INTEL_COMPILER ")
}
