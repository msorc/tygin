package main

import (
	"bytes"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/msorc/tygin"
	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/static"
)

func initIn(t *testing.T, args ...string) (int, string) {
	t.Helper()
	var out bytes.Buffer
	status := runInit(args, &out, &out)
	return status, out.String()
}

func TestInit(t *testing.T) {
	dir := filepath.Join(t.TempDir(), "new", "demo")
	status, out := initIn(t, dir)
	if status != 0 || strings.Contains(out, "kept") {
		t.Fatalf("status %d\n%s", status, out)
	}
	read := func(name string) string {
		t.Helper()
		b, err := os.ReadFile(filepath.Join(dir, name))
		if err != nil {
			t.Fatal(err)
		}
		return string(b)
	}
	if got := read("tygin.pkg"); got != "package demo\nversion 0.1.0\n" {
		t.Errorf("tygin.pkg: %q", got)
	}
	read(".gitignore")
	err := fs.WalkDir(tygin.Skill(), ".", func(path string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return err
		}
		want, err := fs.ReadFile(tygin.Skill(), path)
		if err == nil && read(tygin.SkillDir+"/"+path) != string(want) {
			t.Errorf("%s differs from the skill", path)
		}
		return err
	})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.HasPrefix(read(tygin.SkillDir+"/SKILL.md"), "---\nname: tygin\n") {
		t.Error("SKILL.md is not the skill")
	}

	// main.tgn is formatted and verifies.
	src := read("main.tgn")
	if got, err := format.Source("main.tgn", src); err != nil || got != src {
		t.Errorf("main.tgn is not formatted (%v)", err)
	}
	if solver, err := static.NewSolver(); err != nil {
		t.Log("no SMT solver:", err)
	} else {
		res, err := load.Load(filepath.Join(dir, "main.tgn"), load.Options{})
		if err != nil {
			t.Fatal(err)
		}
		if errs := check.Check(res.Prog, solver); len(errs) > 0 {
			t.Error(errs[0])
		}
	}
}

// Nothing that exists is changed, and the output says so.
func TestInitKeeps(t *testing.T) {
	dir := t.TempDir()
	files := []string{"tygin.pkg", "main.tgn", ".gitignore", tygin.SkillDir + "/SKILL.md"}
	for _, f := range files {
		f = filepath.Join(dir, f)
		if err := os.MkdirAll(filepath.Dir(f), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(f, []byte("mine"), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	status, out := initIn(t, dir)
	if status != 0 || strings.Count(out, "kept ") != 4 || strings.Contains(out, "wrote") || !strings.Contains(out, "tygin init -skill") {
		t.Errorf("status %d\n%s", status, out)
	}
	for _, f := range files {
		if b, err := os.ReadFile(filepath.Join(dir, f)); err != nil || string(b) != "mine" {
			t.Errorf("%s: %q, %v", f, b, err)
		}
	}

	// -skill replaces the skill only, and names what does not belong to it.
	stale := filepath.Join(dir, tygin.SkillDir, "references", "stale.md")
	if err := os.MkdirAll(filepath.Dir(stale), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(stale, nil, 0o644); err != nil {
		t.Fatal(err)
	}
	status, out = initIn(t, "-skill", dir)
	if status != 0 || !strings.Contains(out, "wrote ") || !strings.Contains(out, "stale.md is not part") {
		t.Errorf("status %d\n%s", status, out)
	}
	if b, _ := os.ReadFile(filepath.Join(dir, "main.tgn")); string(b) != "mine" {
		t.Errorf("-skill changed main.tgn: %q", b)
	}
	if b, _ := os.ReadFile(filepath.Join(dir, tygin.SkillDir, "SKILL.md")); !strings.HasPrefix(string(b), "---\n") {
		t.Errorf("-skill left SKILL.md: %q", b)
	}
	if status, out = initIn(t, "-skill", dir); status != 0 || !strings.Contains(out, "it is this compiler's") {
		t.Errorf("status %d\n%s", status, out)
	}
}

func TestInitErrors(t *testing.T) {
	dir := filepath.Join(t.TempDir(), "two words")
	if status, out := initIn(t, dir); status != 1 || !strings.Contains(out, "-name NAME") {
		t.Errorf("status %d\n%s", status, out)
	}
	if status, out := initIn(t, "-name", "github.com/you/demo", dir); status != 0 || !strings.Contains(out, "for package github.com/you/demo\n") {
		t.Errorf("status %d\n%s", status, out)
	}
	for _, args := range [][]string{{"a", "b"}, {"-nope"}, {"-skill", "-name", "x"}, {"-skill", "-service"}} {
		if status, out := initIn(t, args...); status != 2 || !strings.Contains(out, "usage: tygin init") {
			t.Errorf("%q: status %d\n%s", args, status, out)
		}
	}
}

// The service replaces an untouched starter, and nothing else.
func TestInitService(t *testing.T) {
	dir := t.TempDir()
	if status, out := initIn(t, "-name", "example.com/shop", dir); status != 0 {
		t.Fatalf("status %d\n%s", status, out)
	}
	if err := os.Remove(filepath.Join(dir, ".gitignore")); err != nil {
		t.Fatal(err)
	}
	status, out := initIn(t, "-service", dir)
	if status != 0 || strings.Count(out, "wrote ") != 7 || strings.Count(out, "kept ") != 2 {
		t.Fatalf("status %d\n%s", status, out)
	}
	names, err := fs.Glob(tygin.Service(), "*.tgn")
	if err != nil || len(names) != 6 {
		t.Fatalf("%q, %v", names, err)
	}
	for _, name := range names {
		want, err := fs.ReadFile(tygin.Service(), name)
		if err != nil {
			t.Fatal(err)
		}
		if got, err := os.ReadFile(filepath.Join(dir, name)); err != nil || !bytes.Equal(got, want) {
			t.Errorf("%s differs from the service's (%v)", name, err)
		}
		// Its imports are found in a directory of any name.
		if _, err := load.Load(filepath.Join(dir, name), load.Options{}); err != nil {
			t.Error(err)
		}
	}
	if status, out = initIn(t, "-service", dir); status != 0 || strings.Contains(out, "wrote ") {
		t.Errorf("again: status %d\n%s", status, out)
	}

	// A file of the user's stops it before it writes any.
	dir = t.TempDir()
	mine := filepath.Join(dir, "store.tgn")
	if err := os.WriteFile(mine, []byte("mine"), 0o644); err != nil {
		t.Fatal(err)
	}
	status, out = initIn(t, "-service", dir)
	if status != 1 || !strings.Contains(out, "store.tgn exists") {
		t.Errorf("status %d\n%s", status, out)
	}
	if left, err := os.ReadDir(dir); err != nil || len(left) != 1 {
		t.Errorf("%v, %v", left, err)
	}
}
