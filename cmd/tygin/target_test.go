package main

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func TestParseTarget(t *testing.T) {
	for _, want := range targets {
		if got, err := parseTarget(want.String()); err != nil || got != want {
			t.Errorf("parseTarget(%q) = %v, %v", want, got, err)
		}
	}
	for _, s := range []string{"windows/amd64", "linux-arm64", "arm64", ""} {
		if _, err := parseTarget(s); err == nil || !strings.Contains(err.Error(), "linux/amd64, linux/arm64, darwin/arm64") {
			t.Errorf("parseTarget(%q): error %v, want one that lists the targets", s, err)
		}
	}
}

func TestTargetOf(t *testing.T) {
	for macros, want := range map[string]target{
		"#define __linux__ 1\n#define __aarch64__ 1\n":  {"linux", "arm64"},
		"#define __x86_64__ 1\n#define __linux__ 1\n":   {"linux", "amd64"},
		"#define __APPLE__ 1\n#define __aarch64__ 1\n":  {"darwin", "arm64"},
		"#define __APPLE__ 1\n#define __x86_64__ 1\n":   {},
		"#define __linux__x 1\n#define __aarch64__ 1\n": {},
		"#define _WIN32 1\n#define __x86_64__ 1\n":      {},
		"": {},
	} {
		if got := targetOf(macros); got != want {
			t.Errorf("targetOf(%q) = %v, want %v", macros, got, want)
		}
	}
}

// fakeCompiler writes a program that prints the macros of a compiler for tg.
func fakeCompiler(t *testing.T, dir, name string, tg target) {
	t.Helper()
	script := "#!/bin/sh\n"
	for _, m := range tg.macros() {
		script += "echo '#define " + m + " 1'\n"
	}
	if err := os.WriteFile(filepath.Join(dir, name), []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
}

// $CC comes first, then the cross gcc, then zig; a compiler for another
// platform is refused, not run.
func TestCompilerFor(t *testing.T) {
	arm, mac := target{"linux", "arm64"}, target{"darwin", "arm64"}
	if hostTarget == arm {
		arm = target{"linux", "amd64"}
	}
	if hostTarget == mac {
		mac = target{"linux", "amd64"}
	}
	dir := t.TempDir()
	t.Setenv("PATH", dir)
	t.Setenv("CC", "")
	expect := func(tg target, want ...string) {
		t.Helper()
		if got, err := compilerFor(tg); err != nil || !slices.Equal(got, want) {
			t.Errorf("compilerFor(%v) = %q, %v, want %q", tg, got, err, want)
		}
	}
	refuse := func(tg target, want string) {
		t.Helper()
		if got, err := compilerFor(tg); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("compilerFor(%v) = %q, %v, want an error with %q", tg, got, err, want)
		}
	}
	gcc := arm.gnuCPU() + "-linux-gnu-gcc"
	refuse(arm, "install zig (ziglang.org) or "+gcc)
	fakeCompiler(t, dir, "zig", arm)
	expect(arm, "zig", "cc", "-target", arm.gnuCPU()+"-linux-gnu", "-fno-sanitize=undefined")
	fakeCompiler(t, dir, gcc, arm)
	expect(arm, gcc)
	t.Setenv("CC", "mycc -x y")
	fakeCompiler(t, dir, "mycc", arm)
	expect(arm, "mycc", "-x", "y")
	refuse(mac, `the C compiler "mycc -x y" builds for `+arm.String()+", not for "+mac.String())
	refuse(hostTarget, "not for "+hostTarget.String())
	fakeCompiler(t, dir, "my cc", arm) // the name of a program, with a space
	t.Setenv("CC", "my cc")
	expect(arm, "my cc")
}
