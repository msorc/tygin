package main

import (
	"os/exec"
	"testing"
)

// At most one of --check-overflow, --warn-overflow and --no-check-overflow.
func TestOverflowFlagsClash(t *testing.T) {
	for _, c := range []struct {
		check, warn, off, clash bool
	}{
		{false, false, false, false},
		{true, false, false, false},
		{false, true, false, false},
		{false, false, true, false},
		{true, true, false, true},
		{true, false, true, true},
		{false, true, true, true},
		{true, true, true, true},
	} {
		if got := overflowFlagsClash(c.check, c.warn, c.off); got != c.clash {
			t.Errorf("overflowFlagsClash(%v, %v, %v) = %v, want %v", c.check, c.warn, c.off, got, c.clash)
		}
	}
}

// Only gcc itself gets gcc's vectorizer flag: clang also defines
// __GNUC__, and it rejects the flag.
func TestGCCMacros(t *testing.T) {
	for macros, want := range map[string]bool{
		"#define __GNUC__ 16\n#define __GNUC_MINOR__ 2\n":     true,
		"#define __GNUC__ 4\n#define __clang__ 1\n":           false,
		"#define __GNUC__ 9\n#define __INTEL_COMPILER 2021\n": false,
		"#define __TINYC__ 928\n":                             false,
		"":                                                    false,
	} {
		if got := gccMacros(macros); got != want {
			t.Errorf("gccMacros(%q) = %v, want %v", macros, got, want)
		}
	}
}

func TestDefaultCFlags(t *testing.T) {
	if got := defaultCFlags([]string{"no-such-compiler"}, false); got != "-O2" {
		t.Errorf("unknown compiler: %q, want -O2", got)
	}
	if got := defaultCFlags([]string{"no-such-compiler"}, true); got != "-g -O0" {
		t.Errorf("debug build: %q, want -g -O0", got)
	}
	if _, err := exec.LookPath("clang"); err == nil {
		if got := defaultCFlags([]string{"clang"}, false); got != "-O2" {
			t.Errorf("clang: %q, want -O2", got)
		}
	}
}
