package pkg_test

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/pkg"
)

func TestParseManifest(t *testing.T) {
	src := "// my project\npackage example.com/me/app\nversion 1.0.0\n\nrequire example.com/u/a v1.2.0 # note\nrequire example.com/u/b 0.3.1\nreplace example.com/u/b => ../b\n"
	m, err := pkg.ParseManifest("/p/tygin.pkg", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	if m.Name != "example.com/me/app" || m.Version != "v1.0.0" || len(m.Requires) != 2 || m.Requires[1].Version != "v0.3.1" || m.Replace("example.com/u/b").Dir != "../b" {
		t.Fatalf("manifest = %+v", m)
	}
	m.SetRequire("example.com/u/c", "v2.0.0")
	m.SetRequire("example.com/u/a", "v1.3.0")
	m.DropRequire("example.com/u/b")
	want := "// my project\npackage example.com/me/app\nversion 1.0.0\n\nrequire example.com/u/a v1.3.0\nrequire example.com/u/c v2.0.0\nreplace example.com/u/b => ../b\n"
	if got := string(m.Bytes()); got != want {
		t.Errorf("edited:\n%s\nwant:\n%s", got, want)
	}
	n, _ := pkg.ParseManifest("x", pkg.NewManifest("example.com/x/y"))
	n.SetRequire("example.com/u/a", "v1.0.0")
	if got := string(n.Bytes()); got != "package example.com/x/y\nversion 0.1.0\n\nrequire example.com/u/a v1.0.0\n" {
		t.Errorf("first require:\n%s", got)
	}
	for _, bad := range []string{
		"version 1.0.0\n",                          // no package
		"package a.b/c\nrequire nohost/x v1.0.0\n", // not a path
		"package a.b/c\nrequire a.b/d 1.0\n",       // not a version
		"package a.b/c\nrequire a.b/d v1.0.0\nrequire a.b/d v1.1.0\n",
		"package a.b/c\nreplace a.b/d ../d\n",
		"package a.b/c\nfrobnicate\n",
	} {
		if _, err := pkg.ParseManifest("f", []byte(bad)); err == nil {
			t.Errorf("accepted %q", bad)
		}
	}
}

func TestVersions(t *testing.T) {
	for in, want := range map[string]string{"v1.2.3": "v1.2.3", "1.2.3": "v1.2.3", "v1.2": "", "v01.2.3": "", "v1.2.3-rc1": "", "": ""} {
		if got := pkg.Canon(in); got != want {
			t.Errorf("Canon(%q) = %q, want %q", in, got, want)
		}
	}
	a, _ := pkg.ParseVersion("v1.10.0")
	b, _ := pkg.ParseVersion("v1.9.9")
	if !b.Less(a) || a.Less(b) {
		t.Error("v1.9.9 < v1.10.0")
	}
}

// fake is a Source over in-memory packages: path -> version -> files.
type fake map[string]map[string]map[string]string

func (f fake) Versions(p string) ([]string, error) {
	var vs []string
	for v := range f[p] {
		vs = append(vs, v)
	}
	return vs, nil
}

func (f fake) Fetch(p, v, dst string) (string, error) {
	files, ok := f[p][v]
	if !ok {
		return "", os.ErrNotExist
	}
	for name, src := range files {
		fp := filepath.Join(dst, filepath.FromSlash(name))
		os.MkdirAll(filepath.Dir(fp), 0o755)
		if err := os.WriteFile(fp, []byte(src), 0o644); err != nil {
			return "", err
		}
	}
	return "commit-" + strings.ReplaceAll(p, "/", "-") + "-" + v, nil
}

func write(t *testing.T, file, src string) {
	t.Helper()
	os.MkdirAll(filepath.Dir(file), 0o755)
	if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
}

func read(t *testing.T, file string) string {
	t.Helper()
	b, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	return string(b)
}

// Minimal version selection: the highest version anyone asks for, not
// the newest that exists.
func TestMVS(t *testing.T) {
	src := fake{
		"example.com/u/a": {
			"v1.0.0": {"tygin.pkg": "package example.com/u/a\nrequire example.com/u/c v1.1.0\n", "a.tgn": "fn a() -> int = 1\n"},
		},
		"example.com/u/b": {
			"v1.0.0": {"tygin.pkg": "package example.com/u/b\nrequire example.com/u/c v1.2.0\n", "b.tgn": "fn b() -> int = 2\n"},
		},
		"example.com/u/c": {
			"v1.1.0": {"c.tgn": "fn c() -> int = 11\n"},
			"v1.2.0": {"c.tgn": "fn c() -> int = 12\n"},
			"v1.3.0": {"c.tgn": "fn c() -> int = 13\n"},
		},
	}
	dir := t.TempDir()
	mf := filepath.Join(dir, "app", pkg.ManifestName)
	write(t, mf, "package example.com/me/app\n")
	env := pkg.Env{Cache: filepath.Join(dir, "cache"), Source: src}
	if err := pkg.Get(mf, []string{"example.com/u/a", "example.com/u/b@1.0.0"}, env); err != nil {
		t.Fatal(err)
	}
	lock := read(t, pkg.LockPath(mf))
	for _, want := range []string{"example.com/u/a v1.0.0 commit-", "example.com/u/b v1.0.0 ", "example.com/u/c v1.2.0 commit-example.com-u-c-v1.2.0 sha256:"} {
		if !strings.Contains(lock, want) {
			t.Errorf("lock lacks %q:\n%s", want, lock)
		}
	}
	if pkg.Cached(env.Cache, "example.com/u/c", "v1.3.0") || pkg.Cached(env.Cache, "example.com/u/c", "v1.1.0") == false {
		t.Error("expected c v1.1.0 (reached) fetched and v1.3.0 not")
	}
	if err := pkg.Verify(mf, env); err != nil {
		t.Fatal(err)
	}
	// Requiring c directly at a higher version wins; a lower one does not.
	if err := pkg.Get(mf, []string{"example.com/u/c@v1.1.0"}, env); err != nil {
		t.Fatal(err)
	}
	if lock := read(t, pkg.LockPath(mf)); !strings.Contains(lock, "example.com/u/c v1.2.0") {
		t.Errorf("c should stay at v1.2.0:\n%s", lock)
	}
	if err := pkg.Get(mf, []string{"example.com/u/c@v1.3.0"}, env); err != nil {
		t.Fatal(err)
	}
	if lock := read(t, pkg.LockPath(mf)); !strings.Contains(lock, "example.com/u/c v1.3.0") {
		t.Errorf("c should move to v1.3.0:\n%s", lock)
	}
	// tidy: no file imports anything, so every require goes
	write(t, filepath.Join(dir, "app", "main.tgn"), "import \"example.com/u/a/a\"\nfn main() { }\n")
	if err := pkg.Tidy(mf, env); err != nil {
		t.Fatal(err)
	}
	m := read(t, mf)
	if !strings.Contains(m, "require example.com/u/a v1.0.0") || strings.Contains(m, "u/b") || strings.Contains(m, "u/c") {
		t.Errorf("tidy manifest:\n%s", m)
	}
	if lock := read(t, pkg.LockPath(mf)); strings.Contains(lock, "u/b") || !strings.Contains(lock, "example.com/u/c v1.1.0") {
		t.Errorf("tidy lock:\n%s", lock)
	}
	// A dependency whose manifest names another package is an error.
	src["example.com/u/d"] = map[string]map[string]string{"v1.0.0": {"tygin.pkg": "package example.com/u/other\n"}}
	if err := pkg.Get(mf, []string{"example.com/u/d"}, env); err == nil || !strings.Contains(err.Error(), "says 'package example.com/u/other'") {
		t.Errorf("err = %v", err)
	}
}

func TestVerifyAndHashMismatch(t *testing.T) {
	src := fake{"example.com/u/a": {"v1.0.0": {"a.tgn": "fn a() -> int = 1\n"}}}
	dir := t.TempDir()
	mf := filepath.Join(dir, "app", pkg.ManifestName)
	write(t, mf, "package example.com/me/app\n")
	env := pkg.Env{Cache: filepath.Join(dir, "cache"), Source: src}
	if err := pkg.Get(mf, []string{"example.com/u/a"}, env); err != nil {
		t.Fatal(err)
	}
	f := filepath.Join(pkg.ModDir(env.Cache, "example.com/u/a", "v1.0.0"), "a.tgn")
	if fi, _ := os.Stat(f); fi.Mode().Perm()&0o222 != 0 {
		t.Errorf("cached file is writable: %v", fi.Mode())
	}
	os.Chmod(f, 0o644)
	write(t, f, "fn a() -> int = 666\n")
	err := pkg.Verify(mf, env)
	if err == nil || !strings.Contains(err.Error(), "do not match tygin.lock") {
		t.Errorf("verify after tampering: %v", err)
	}
	p, _ := pkg.OpenProject(mf, nil)
	p.Cache = env.Cache
	if _, rerr := p.Resolve("example.com/u/a/a", true); rerr == nil || !strings.Contains(rerr.Msg, "do not match") {
		t.Errorf("resolve after tampering: %v", rerr)
	}
	// get notices too, instead of locking the changed files
	if err := pkg.Get(mf, nil, env); err == nil || !strings.Contains(err.Error(), "do not match") {
		t.Errorf("get after tampering: %v", err)
	}
	// a moved tag: other files at the same version
	os.RemoveAll(pkg.ModDir(env.Cache, "example.com/u/a", "v1.0.0"))
	os.Remove(pkg.ModDir(env.Cache, "example.com/u/a", "v1.0.0") + ".info")
	src["example.com/u/a"]["v1.0.0"]["a.tgn"] = "fn a() -> int = 2\n"
	if err := pkg.Get(mf, nil, env); err == nil || !strings.Contains(err.Error(), "was moved") {
		t.Errorf("get after a moved tag: %v", err)
	}
	// without a source, a missing package is reported, not fetched
	os.RemoveAll(env.Cache)
	if err := pkg.Verify(mf, env); err == nil || !strings.Contains(err.Error(), "not in the module cache") {
		t.Errorf("verify without cache: %v", err)
	}
}

func TestResolve(t *testing.T) {
	src := fake{"example.com/u/a": {"v1.0.0": {"a.tgn": "fn a() -> int = 1\n", "sub/s.tgn": "fn s() -> int = 1\n"}}}
	dir := t.TempDir()
	mf := filepath.Join(dir, "app", pkg.ManifestName)
	write(t, mf, "package example.com/me/app\nreplace example.com/u/local => ../local\n")
	write(t, filepath.Join(dir, "local", "x.tgn"), "fn x() -> int = 1\n")
	env := pkg.Env{Cache: filepath.Join(dir, "cache"), Source: src}
	t.Setenv("TYGIN_PKG", env.Cache)
	if err := pkg.Get(mf, []string{"example.com/u/a"}, env); err != nil {
		t.Fatal(err)
	}
	p, err := pkg.OpenProject(mf, nil)
	if err != nil {
		t.Fatal(err)
	}
	r, rerr := p.Resolve("example.com/u/a/sub/s", true)
	if rerr != nil || r.Show != "example.com/u/a@v1.0.0" || r.Sub != "sub/s.tgn" {
		t.Errorf("resolve = %+v, %v", r, rerr)
	}
	r, rerr = p.Resolve("example.com/u/local/x", true)
	if rerr != nil || r.Show != "" || r.Dir != filepath.Join(dir, "local") {
		t.Errorf("replace = %+v, %v", r, rerr)
	}
	r, rerr = p.Resolve("example.com/me/app/lib/x", true)
	if rerr != nil || r.Dir != filepath.Join(dir, "app") || r.Sub != "lib/x.tgn" {
		t.Errorf("own = %+v, %v", r, rerr)
	}
	if r, rerr := p.Resolve("example.com/other/x", true); r != nil || rerr != nil {
		t.Errorf("unknown = %+v, %v", r, rerr)
	}
	if _, rerr := p.Resolve("example.com/u/a", true); rerr == nil {
		t.Error("a package path without a file resolved")
	}
	if _, rerr := p.Resolve("example.com/u/a/../b/x", true); rerr == nil {
		t.Error("an import leaving the package resolved")
	}
	// a require newer than the lock
	write(t, mf, "package example.com/me/app\nrequire example.com/u/a v1.5.0\n")
	p, _ = pkg.OpenProject(mf, nil)
	if _, rerr := p.Resolve("example.com/u/a/a", true); rerr == nil || !strings.Contains(rerr.Msg, "but tygin.pkg requires v1.5.0") {
		t.Errorf("stale lock: %v", rerr)
	}
}

// gitRepo makes a repository at base/p with one commit and tag per
// version.
func gitRepo(t *testing.T, base, p string, versions []string, files []map[string]string) {
	t.Helper()
	dir := filepath.Join(base, filepath.FromSlash(p))
	os.MkdirAll(dir, 0o755)
	run := func(args ...string) {
		c := exec.Command("git", args...)
		c.Dir = dir
		c.Env = append(os.Environ(), "GIT_AUTHOR_NAME=t", "GIT_AUTHOR_EMAIL=t@t", "GIT_COMMITTER_NAME=t", "GIT_COMMITTER_EMAIL=t@t", "GIT_CONFIG_GLOBAL=/dev/null")
		var errb bytes.Buffer
		c.Stderr = &errb
		if err := c.Run(); err != nil {
			t.Fatalf("git %v: %v %s", args, err, errb.String())
		}
	}
	run("init", "-q")
	for i, v := range versions {
		for name, src := range files[i] {
			write(t, filepath.Join(dir, filepath.FromSlash(name)), src)
		}
		run("add", "-A")
		run("commit", "-q", "-m", v)
		run("tag", v)
	}
}

// The git source end to end: tags, the latest version, shallow clones.
func TestGit(t *testing.T) {
	if _, err := exec.LookPath("git"); err != nil {
		t.Skip("git is not installed")
	}
	base := t.TempDir()
	gitRepo(t, base, "example.com/u/lib", []string{"v1.0.0", "v1.1.0"}, []map[string]string{
		{"tygin.pkg": "package example.com/u/lib\n", "lib.tgn": "fn one() -> int = 1\n"},
		{"lib.tgn": "fn one() -> int = 11\n"},
	})
	gitRepo(t, base, "example.com/u/other", []string{"v0.1.0"}, []map[string]string{{"o.tgn": "fn o() -> int = 0\n", "notes.txt": "x"}})
	t.Setenv("TYGIN_PKG_GIT", base)
	g := pkg.Git{}
	vs, err := g.Versions("example.com/u/lib")
	if err != nil || len(vs) != 2 {
		t.Fatalf("versions = %v, %v", vs, err)
	}
	dir := t.TempDir()
	mf := filepath.Join(dir, "app", pkg.ManifestName)
	write(t, mf, "package example.com/me/app\n")
	env := pkg.Env{Cache: filepath.Join(dir, "cache"), Source: g}
	if err := pkg.Get(mf, []string{"example.com/u/lib", "example.com/u/other@v0.1.0"}, env); err != nil {
		t.Fatal(err)
	}
	if m := read(t, mf); !strings.Contains(m, "require example.com/u/lib v1.1.0") {
		t.Errorf("manifest:\n%s", m)
	}
	cached := pkg.ModDir(env.Cache, "example.com/u/lib", "v1.1.0")
	if got := read(t, filepath.Join(cached, "lib.tgn")); got != "fn one() -> int = 11\n" {
		t.Errorf("cached lib.tgn = %q", got)
	}
	if _, err := os.Stat(filepath.Join(cached, ".git")); err == nil {
		t.Error("the cache keeps .git")
	}
	lock := read(t, pkg.LockPath(mf))
	if in, _ := pkg.ReadInfo(env.Cache, "example.com/u/lib", "v1.1.0"); len(in.Commit) != 40 || !strings.Contains(lock, in.Commit) {
		t.Errorf("commit %q not in lock:\n%s", in.Commit, lock)
	}
	if err := pkg.Verify(mf, env); err != nil {
		t.Fatal(err)
	}
	if err := pkg.Get(mf, []string{"example.com/u/lib@v9.0.0"}, env); err == nil {
		t.Error("fetched a version without a tag")
	}
}
