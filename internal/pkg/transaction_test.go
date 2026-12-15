package pkg

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestRollbackPair(t *testing.T) {
	dir := t.TempDir()
	file, err := Init(dir, "example.org/project")
	if err != nil {
		t.Fatal(err)
	}
	base, m, _, err := readProject(file)
	if err != nil {
		t.Fatal(err)
	}
	m.SetRequire("example.org/lib", "v1.0.0")
	// A directory allows staging beside the lock file but rejects rename.
	target := LockPath(file)
	if err := os.Mkdir(target, 0755); err != nil {
		t.Fatal(err)
	}
	if err := publishPair(m, &Lock{File: target}); err == nil {
		t.Fatal("expected rename failure")
	}
	if err := unchanged(file, base.manifest); err != nil {
		t.Fatal(err)
	}
	if err := writeAtomic(target, []byte("data"), 0644); err == nil {
		t.Fatal("expected writeAtomic to fail")
	}
	entries, err := os.ReadDir(dir)
	if err != nil || len(entries) != 2 {
		t.Fatalf("temporary files left behind: %v, %v", entries, err)
	}
}

func TestStalePackageUpdate(t *testing.T) {
	file, err := Init(t.TempDir(), "example.org/project")
	if err != nil {
		t.Fatal(err)
	}
	base, m, old, err := readProject(file)
	if err != nil {
		t.Fatal(err)
	}
	newer := []byte("package example.org/renamed\n")
	if err := os.WriteFile(file, newer, 0644); err != nil {
		t.Fatal(err)
	}
	if err := base.commit(m, true, old, &Lock{File: LockPath(file)}, Env{}); err == nil {
		t.Fatal("accepted stale update")
	}
	if err := unchanged(file, newer); err != nil {
		t.Fatal(err)
	}
}

func TestTidyMissingImportPreservesProject(t *testing.T) {
	dir := t.TempDir()
	file := filepath.Join(dir, ManifestName)
	before := []byte("package example.org/project\nrequire example.org/unused v1.0.0\n")
	if err := os.WriteFile(file, before, 0644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "main.tgn"), []byte("import \"example.org/missing/lib\"\n"), 0644); err != nil {
		t.Fatal(err)
	}
	if err := Tidy(file, Env{}); err == nil || !strings.Contains(err.Error(), "no require") {
		t.Fatalf("expected missing import, got %v", err)
	}
	if err := unchanged(file, before); err != nil {
		t.Fatal(err)
	}
	if err := unchanged(LockPath(file), nil); err != nil {
		t.Fatal(err)
	}
}
