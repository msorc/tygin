package pkg

import (
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"

	"github.com/misha/tygin/internal/syntax"
)

// Env is what the 'tygin pkg' commands work with.
type Env struct {
	Cache  string    // the module cache (CacheDir())
	Source Source    // where versions come from (Git{}); nil: no network
	Out    io.Writer // progress messages
}

func (e Env) printf(format string, args ...any) {
	if e.Out != nil {
		fmt.Fprintf(e.Out, format, args...)
	}
}

// Init writes a new manifest in dir for a package named name.
func Init(dir, name string) (string, error) {
	file := filepath.Join(dir, ManifestName)
	if _, err := os.Stat(file); err == nil {
		return "", fmt.Errorf("%s already exists", file)
	}
	if name == "" || strings.ContainsAny(name, " \t\n#") {
		return "", fmt.Errorf("%q cannot name a package; give a path like github.com/you/project", name)
	}
	if err := os.WriteFile(file, NewManifest(name), 0o644); err != nil {
		return "", err
	}
	return file, nil
}

// readLock reads the lock file next to a manifest (nil if there is none).
func readLock(manifest string) (*Lock, error) {
	lf := LockPath(manifest)
	src, err := os.ReadFile(lf)
	if os.IsNotExist(err) {
		return nil, nil
	}
	if err != nil {
		return nil, err
	}
	l, perr := ParseLock(lf, src)
	if perr != nil {
		return nil, perr
	}
	return l, nil
}

// fetch makes sure a package version is in the cache.
func (e Env) fetch(p, version string) *Error {
	if Cached(e.Cache, p, version) {
		return nil
	}
	if e.Source == nil {
		return errorf("the package %s@%s is not in the module cache (%s)", p, version, e.Cache).
			note("run 'tygin pkg get' to fetch it")
	}
	e.printf("fetching %s %s\n", p, version)
	tmpRoot := filepath.Join(e.Cache, ".tmp")
	if err := os.MkdirAll(tmpRoot, 0o755); err != nil {
		return errorf("cannot create the module cache: %v", err)
	}
	tmp, err := os.MkdirTemp(tmpRoot, "fetch-")
	if err != nil {
		return errorf("cannot create the module cache: %v", err)
	}
	defer func() { makeWritable(tmp); os.RemoveAll(tmp) }()
	dst := filepath.Join(tmp, "src")
	commit, ferr := e.Source.Fetch(p, version, dst)
	if ferr != nil {
		return errorf("cannot fetch %s %s: %v", p, version, ferr)
	}
	if _, err := store(e.Cache, p, version, dst, commit); err != nil {
		return errorf("cannot store %s %s in the module cache: %v", p, version, err)
	}
	return nil
}

// reqs is the requirement function of BuildList: from the cache,
// fetching versions that are missing when a source is set.
func (e Env) reqs(p, version string) ([]Require, *Error) {
	if err := e.fetch(p, version); err != nil {
		return nil, err
	}
	return manifestReqs(p, version, filepath.Join(ModDir(e.Cache, p, version), ManifestName))
}

// latest is the highest released version of a package.
func (e Env) latest(p string) (string, *Error) {
	if e.Source == nil {
		return "", errorf("no source to list the versions of %s", p)
	}
	vs, err := e.Source.Versions(p)
	if err != nil {
		return "", errorf("cannot list the versions of %s: %v", p, err)
	}
	if len(vs) == 0 {
		return "", errorf("%s has no released versions", p).note("versions are git tags vMAJOR.MINOR.PATCH, like v1.0.0")
	}
	sort.Slice(vs, func(i, j int) bool { return less(vs[i], vs[j]) })
	return vs[len(vs)-1], nil
}

// Get adds or updates required packages ('PATH', 'PATH@VERSION' or
// 'PATH@latest'; none: just fetch what the manifest needs), fetches
// every package of the build list into the cache and rewrites the lock
// file. A package version already in the lock file must still hash to
// the locked hash: a moved tag or a changed cache is an error.
func Get(manifest string, args []string, env Env) error {
	m, perr := ReadManifest(manifest)
	if perr != nil {
		return perr
	}
	old, err := readLock(manifest)
	if err != nil {
		return err
	}
	changed := false
	for _, a := range args {
		p, v, _ := strings.Cut(a, "@")
		if !ValidPath(p) {
			return fmt.Errorf("%q is not a package path; write a host name and a path, like github.com/you/lib", p)
		}
		if p == m.Name {
			return fmt.Errorf("%s is this project itself", p)
		}
		switch {
		case v == "" || v == "latest":
			if r := m.Replace(p); r != nil && v == "" {
				return fmt.Errorf("%s is replaced by %s in %s; give a version (%s@v1.0.0) to require it", p, r.Dir, ManifestName, p)
			}
			lv, lerr := env.latest(p)
			if lerr != nil {
				return lerr
			}
			v = lv
		case Canon(v) == "":
			return fmt.Errorf("%q is not a version; versions are tags vMAJOR.MINOR.PATCH, like v1.2.0", v)
		default:
			v = Canon(v)
		}
		if r := m.Require(p); r == nil || r.Version != v {
			m.SetRequire(p, v)
			changed = true
		}
	}
	l, berr := writeLock(m, old, env)
	if berr != nil {
		return berr
	}
	if changed {
		if err := m.Write(); err != nil {
			return err
		}
	}
	return writeLockFile(manifest, old, l, env)
}

// writeLock computes the build list (fetching what is missing) and its
// lock entries, checked against the old lock file.
func writeLock(m *Manifest, old *Lock, env Env) (*Lock, error) {
	list, berr := BuildList(m, env.reqs)
	if berr != nil {
		return nil, berr
	}
	l := &Lock{File: LockPath(m.File)}
	for _, s := range list {
		if s.Replace != "" {
			continue // local: nothing to lock
		}
		in, ok := ReadInfo(env.Cache, s.Path, s.Version)
		if !ok {
			return nil, errorf("the package %s@%s is not in the module cache", s.Path, s.Version)
		}
		e := LockEntry{Path: s.Path, Version: s.Version, Commit: in.Commit, Hash: in.Hash}
		if err := CheckCached(env.Cache, &e); err != nil {
			return nil, err
		}
		if o := old.Entry(s.Path); o != nil && o.Version == e.Version && (o.Hash != e.Hash || o.Commit != e.Commit) {
			return nil, errorf("%s@%s does not match %s", s.Path, s.Version, LockName).
				note("locked: commit %s, %s; fetched: commit %s, %s", o.Commit, o.Hash, e.Commit, e.Hash).
				note("the tag %s was moved, or the cache was changed; check the package before you trust it, then delete its line from %s", s.Version, LockName)
		}
		l.Entries = append(l.Entries, e)
	}
	return l, nil
}

func writeLockFile(manifest string, old, l *Lock, env Env) error {
	for _, e := range l.Entries {
		if o := old.Entry(e.Path); o == nil || o.Version != e.Version {
			c := e.Commit
			if len(c) > 12 {
				c = c[:12]
			}
			env.printf("%s %s (commit %s)\n", e.Path, e.Version, c)
		}
	}
	if old != nil {
		for _, o := range old.Entries {
			if l.Entry(o.Path) == nil {
				env.printf("%s removed\n", o.Path)
			}
		}
	}
	if len(l.Entries) == 0 && old == nil {
		return nil // nothing to lock and no lock file to update
	}
	return writeAtomic(LockPath(manifest), l.Bytes(), 0o644)
}

var importLine = regexp.MustCompile(`(?m)^\s*import\s+"([^"]*)"`)

// ProjectImports lists the package imports of the project's own .tgn
// files (the manifest's directory tree, without hidden directories and
// directories with a manifest of their own), by importing file.
func ProjectImports(m *Manifest) (map[string][]string, error) {
	out := map[string][]string{}
	root := m.Dir()
	err := filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			if p != root {
				if strings.HasPrefix(d.Name(), ".") {
					return filepath.SkipDir
				}
				if _, err := os.Stat(filepath.Join(p, ManifestName)); err == nil {
					return filepath.SkipDir
				}
			}
			return nil
		}
		if !strings.HasSuffix(p, ".tgn") {
			return nil
		}
		src, err := os.ReadFile(p)
		if err != nil {
			return err
		}
		var imps []string
		if prog, perr := syntax.ParseFile(p, string(src)); perr == nil {
			for _, im := range prog.Imports {
				imps = append(imps, im.Path)
			}
		} else {
			for _, mt := range importLine.FindAllStringSubmatch(string(src), -1) {
				imps = append(imps, mt[1])
			}
		}
		for _, im := range imps {
			if LooksLikePackage(im) {
				out[p] = append(out[p], im)
			}
		}
		return nil
	})
	return out, err
}

// Tidy drops the requires no project file imports, recomputes the build
// list and rewrites the lock file. Imports that no require provides are
// reported.
func Tidy(manifest string, env Env) error {
	m, perr := ReadManifest(manifest)
	if perr != nil {
		return perr
	}
	old, err := readLock(manifest)
	if err != nil {
		return err
	}
	imps, err := ProjectImports(m)
	if err != nil {
		return err
	}
	used := map[string]bool{}
	var missing []string
	files := make([]string, 0, len(imps))
	for f := range imps {
		files = append(files, f)
	}
	sort.Strings(files)
	for _, f := range files {
		for _, im := range imps[f] {
			best := ""
			for _, c := range append(requirePaths(m), m.Name) {
				if within(im, c) && len(c) > len(best) {
					best = c
				}
			}
			if best == "" {
				rel, _ := filepath.Rel(m.Dir(), f)
				missing = append(missing, fmt.Sprintf("%s imports %q, which no require of %s provides (run 'tygin pkg get PATH')", rel, im, ManifestName))
				continue
			}
			used[best] = true
		}
	}
	changed := false
	for _, r := range append([]Require(nil), m.Requires...) {
		if !used[r.Path] {
			m.DropRequire(r.Path)
			env.printf("dropped require %s %s (not imported)\n", r.Path, r.Version)
			changed = true
		}
	}
	l, werr := writeLock(m, old, env)
	if werr != nil {
		return werr
	}
	if changed {
		if err := m.Write(); err != nil {
			return err
		}
	}
	if err := writeLockFile(manifest, old, l, env); err != nil {
		return err
	}
	if len(missing) > 0 {
		return fmt.Errorf("%s", strings.Join(missing, "\n"))
	}
	return nil
}

func requirePaths(m *Manifest) []string {
	var ps []string
	for _, r := range m.Requires {
		ps = append(ps, r.Path)
	}
	for _, r := range m.Replaces {
		ps = append(ps, r.Path)
	}
	return ps
}

// Verify checks, without the network, that the lock file is the build
// list of the manifests in the cache and that every locked package's
// files hash to its locked hash (and its commit is the one fetched).
func Verify(manifest string, env Env) error {
	m, perr := ReadManifest(manifest)
	if perr != nil {
		return perr
	}
	l, err := readLock(manifest)
	if err != nil {
		return err
	}
	env.Source = nil
	var problems []string
	list, berr := BuildList(m, env.reqs)
	if berr != nil {
		return berr
	}
	want := map[string]string{}
	for _, s := range list {
		if s.Replace == "" {
			want[s.Path] = s.Version
		}
	}
	if l == nil && len(want) > 0 {
		return fmt.Errorf("%s has no lock file; run 'tygin pkg get'", manifest)
	}
	paths := make([]string, 0, len(want))
	for p := range want {
		paths = append(paths, p)
	}
	sort.Strings(paths)
	for _, p := range paths {
		e := l.Entry(p)
		switch {
		case e == nil:
			problems = append(problems, fmt.Sprintf("%s %s is in the build list but not in %s", p, want[p], LockName))
		case e.Version != want[p]:
			problems = append(problems, fmt.Sprintf("%s locks %s %s, but the build list selects %s", LockName, p, e.Version, want[p]))
		}
	}
	n := 0
	if l != nil {
		for i := range l.Entries {
			e := &l.Entries[i]
			if _, ok := want[e.Path]; !ok {
				problems = append(problems, fmt.Sprintf("%s locks %s, which nothing requires (run 'tygin pkg tidy')", LockName, e.Path))
				continue
			}
			if cerr := CheckCached(env.Cache, e); cerr != nil {
				problems = append(problems, cerr.Error())
				continue
			}
			if in, ok := ReadInfo(env.Cache, e.Path, e.Version); ok && in.Commit != e.Commit {
				problems = append(problems, fmt.Sprintf("%s@%s: %s records commit %s, the cache %s", e.Path, e.Version, LockName, e.Commit, in.Commit))
				continue
			}
			n++
		}
	}
	if len(problems) > 0 {
		return fmt.Errorf("%s", strings.Join(problems, "\n"))
	}
	env.printf("%d package(s) verified\n", n)
	return nil
}
