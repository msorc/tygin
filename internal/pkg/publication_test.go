package pkg

import (
	"os"
	"path/filepath"
	"testing"
)

func TestConcurrentPublication(t *testing.T) {
	cache := t.TempDir()
	const path, version = "example.org/lib", "v1.0.0"
	publish := func(commit string) error {
		src := t.TempDir()
		if err := os.WriteFile(filepath.Join(src, "data"), []byte(commit), 0644); err != nil {
			return err
		}
		_, err := store(cache, path, version, src, commit)
		return err
	}
	// Both fetches have passed the cache check before either publishes.
	if err := publish("first"); err != nil {
		t.Fatal(err)
	}
	dst := ModDir(cache, path, version)
	before, err := os.Stat(dst)
	if err != nil {
		t.Fatal(err)
	}
	if err := publish("first"); err != nil {
		t.Fatal(err)
	}
	if err := publish("late"); err == nil {
		t.Fatal("accepted conflicting fetch")
	}
	after, err := os.Stat(dst)
	if err != nil || !os.SameFile(before, after) {
		t.Fatalf("replaced published tree: %v", err)
	}
	info, ok := ReadInfo(cache, path, version)
	if !ok || info.Commit != "first" {
		t.Fatalf("lost winning metadata: %+v", info)
	}
}
