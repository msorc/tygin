package main

import (
	"runtime/debug"
	"strings"
	"testing"
)

func TestBuildVersion(t *testing.T) {
	commit := []debug.BuildSetting{{Key: "vcs.revision", Value: "1a0f9316cb6abc9e8fc9"}}
	for _, c := range []struct {
		name, module string
		settings     []debug.BuildSetting
		want         string
	}{
		{"checkout of a tag", "v0.1.1+dirty", commit, "v0.1.1+dirty"},
		{"checkout after a tag", "v0.1.2-0.20261222144248-1a0f9316cb6a", commit, "v0.1.2-0.20261222144248-1a0f9316cb6a"},
		{"commit only", "(devel)", commit, "devel 1a0f9316cb6a"},
		{"go install", "v0.1.0", nil, "v0.1.0"},
		{"no repository", "(devel)", nil, "devel"},
		{"nothing known", "", nil, "devel"},
	} {
		bi := &debug.BuildInfo{Main: debug.Module{Version: c.module}, Settings: c.settings}
		if got := buildVersion(bi); got != c.want {
			t.Errorf("%s: got %q, want %q", c.name, got, c.want)
		}
	}
}

func TestUsageNamesVersion(t *testing.T) {
	old := version
	t.Cleanup(func() { version = old })
	version = "v1.2.3"
	var out strings.Builder
	printUsage(&out)
	if first, _, _ := strings.Cut(out.String(), "\n"); first != "tygin v1.2.3 — the Tygin compiler" {
		t.Errorf("first line: %q", first)
	}
	if strings.Contains(out.String(), "%!") {
		t.Error("the usage text has a stray format verb")
	}
}
