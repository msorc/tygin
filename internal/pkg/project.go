package pkg

import (
	"os"
	"path"
	"strings"
)

// Project is a manifest with its lock file, as the loader uses it to
// resolve package imports. It never fetches anything.
type Project struct {
	Manifest *Manifest
	Lock     *Lock // nil when there is no lock file
	Cache    string

	verified map[string]*Error // per "path@version": the cache check's result
}

// OpenProject reads a manifest and the lock file next to it. read reads
// a file (os.ReadFile when nil).
func OpenProject(manifest string, read func(string) ([]byte, error)) (*Project, *Error) {
	// The shared lock only keeps a concurrent 'tygin pkg get' from
	// being seen half-written. Without it (no directory yet in an
	// editor, or a file system without flock) read unlocked.
	if dir, err := projectLock(manifest, lockShared); err == nil {
		defer dir.Close()
	}
	if read == nil {
		read = os.ReadFile
	}
	src, err := read(manifest)
	if err != nil {
		return nil, errorf("cannot read %s: %v", manifest, unwrap(err))
	}
	m, perr := ParseManifest(manifest, src)
	if perr != nil {
		return nil, perr
	}
	p := &Project{Manifest: m, Cache: CacheDir(), verified: map[string]*Error{}}
	lf := LockPath(manifest)
	if lsrc, err := read(lf); err == nil {
		l, lerr := ParseLock(lf, lsrc)
		if lerr != nil {
			return nil, lerr
		}
		p.Lock = l
	} else if !os.IsNotExist(err) {
		return nil, errorf("cannot read %s: %v", lf, unwrap(err))
	}
	return p, nil
}

// Resolved is a package import resolved to a file on disk.
type Resolved struct {
	Path, Version string // the package
	Dir           string // its root directory on disk
	// Show is "PATH@VERSION" for a package in the cache, the prefix of
	// its files' names in diagnostics; "" for a local directory (a
	// replace line, or the project itself), whose files are named by
	// their paths like any relative import.
	Show string
	Sub  string // the file inside the package, a slash path ending in .tgn
}

// Resolve finds the package an import path names. fromProject is true
// for an import in one of the project's own files: those may import
// only packages the manifest requires (or replaces). It returns nil and
// no error when no package of the project matches the path.
func (p *Project) Resolve(imp string, fromProject bool) (*Resolved, *Error) {
	m := p.Manifest
	best := ""
	consider := func(c string) {
		if within(imp, c) && len(c) > len(best) {
			best = c
		}
	}
	if ValidPath(m.Name) {
		consider(m.Name)
	}
	for _, r := range m.Replaces {
		consider(r.Path)
	}
	for _, r := range m.Requires {
		consider(r.Path)
	}
	if p.Lock != nil {
		for _, e := range p.Lock.Entries {
			consider(e.Path)
		}
	}
	if best == "" {
		return nil, nil
	}
	sub := subPath(imp, best)
	if sub == "" {
		return nil, errorf("%q names the package %s, not a file in it", imp, best).
			note("import a file of the package: \"%s/FILE\" (FILE.tgn at the package's root)", best)
	}
	if !cleanSub(sub) {
		return nil, errorf("the import %q leaves the package %s", imp, best)
	}
	sub = path.Clean(sub)
	if !strings.HasSuffix(sub, ".tgn") {
		sub += ".tgn"
	}
	if best == m.Name {
		return &Resolved{Path: best, Version: m.Version, Dir: m.Dir(), Sub: sub}, nil
	}
	if r := m.Replace(best); r != nil {
		return &Resolved{Path: best, Dir: m.ReplaceDir(r), Sub: sub}, nil
	}
	req := m.Require(best)
	if fromProject && req == nil {
		return nil, errorf("the package %s is not required by %s", best, m.File).
			note("it is only a dependency of another package; to import it, run 'tygin pkg get %s'", best)
	}
	e := p.Lock.Entry(best)
	if e == nil {
		if p.Lock == nil {
			return nil, errorf("%s has no lock file", m.File).
				note("run 'tygin pkg get' to fetch the required packages and write %s", LockName)
		}
		return nil, errorf("%s has no entry for %s", p.Lock.File, best).
			note("run 'tygin pkg get' to bring it up to date with %s", ManifestName)
	}
	if req != nil && less(e.Version, req.Version) {
		return nil, errorf("%s locks %s %s, but %s requires %s", p.Lock.File, best, e.Version, ManifestName, req.Version).
			note("run 'tygin pkg get' to bring it up to date")
	}
	if err := p.verify(e); err != nil {
		return nil, err
	}
	return &Resolved{Path: best, Version: e.Version, Dir: ModDir(p.Cache, e.Path, e.Version), Show: e.Path + "@" + e.Version, Sub: sub}, nil
}

// verify checks once that a locked package is in the cache with the
// locked hash.
func (p *Project) verify(e *LockEntry) *Error {
	key := e.Path + "@" + e.Version
	if err, done := p.verified[key]; done {
		return err
	}
	err := CheckCached(p.Cache, e)
	p.verified[key] = err
	return err
}

// CheckCached checks that a locked package version is in the cache and
// that its files hash to the locked hash.
func CheckCached(cache string, e *LockEntry) *Error {
	key := e.Path + "@" + e.Version
	dir := ModDir(cache, e.Path, e.Version)
	if fi, err := os.Stat(dir); err != nil || !fi.IsDir() {
		return errorf("the package %s is not in the module cache", key).
			note("looked in %s; run 'tygin pkg get' to fetch it", dir)
	}
	h, err := HashDir(dir)
	if err != nil {
		return errorf("cannot read the package %s: %v", key, err)
	}
	if h != e.Hash {
		return errorf("the files of %s do not match %s", key, LockName).
			note("the lock file records %s, the cache at %s hashes to %s", e.Hash, dir, h).
			note("the cached copy was changed: delete %s (and its .info file) and run 'tygin pkg get'", dir)
	}
	return nil
}
