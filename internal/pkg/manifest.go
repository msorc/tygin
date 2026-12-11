// Package pkg implements versioned packages: the manifest (tygin.pkg),
// the lock file (tygin.lock), the module cache, minimal version
// selection and fetching tagged versions with git.
//
// A package is a directory tree of .tgn files at a git repository's
// root, named by a path such as "github.com/user/repo"; a version is a
// git tag vX.Y.Z. A project's manifest lists the packages it requires
// and the lowest version of each it accepts. Every package may have a
// manifest of its own; the build list (one version per package) is
// computed by minimal version selection over all of them and recorded
// in the lock file together with the commit and a content hash of each
// package. The loader (internal/load) resolves 'import
// "github.com/user/repo/sub/file"' through the lock file to the read-only
// module cache, verifying the hash, and never touches the network.
package pkg

import (
	"fmt"
	"os"
	"path"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
)

// ManifestName and LockName are the file names of a project's manifest
// and lock file.
const (
	ManifestName = "tygin.pkg"
	LockName     = "tygin.lock"
)

// Error is a problem with a manifest, a lock file, the cache or an
// import. File and Line place it in a manifest or lock file (Line 0:
// not tied to a line).
type Error struct {
	File  string
	Line  int
	Msg   string
	Notes []string
}

func (e *Error) Error() string {
	var b strings.Builder
	if e.File != "" {
		b.WriteString(e.File)
		if e.Line > 0 {
			fmt.Fprintf(&b, ":%d", e.Line)
		}
		b.WriteString(": ")
	}
	b.WriteString(e.Msg)
	for _, n := range e.Notes {
		b.WriteString("\n  = ")
		b.WriteString(n)
	}
	return b.String()
}

func errorf(format string, args ...any) *Error {
	return &Error{Msg: fmt.Sprintf(format, args...)}
}

func (e *Error) note(format string, args ...any) *Error {
	e.Notes = append(e.Notes, fmt.Sprintf(format, args...))
	return e
}

// ---- versions ----

// Version is a semantic version MAJOR.MINOR.PATCH.
type Version struct{ Major, Minor, Patch int }

// ParseVersion reads "v1.2.3" or "1.2.3".
func ParseVersion(s string) (Version, bool) {
	s = strings.TrimPrefix(s, "v")
	parts := strings.Split(s, ".")
	if len(parts) != 3 {
		return Version{}, false
	}
	var n [3]int
	for i, p := range parts {
		if p == "" || (len(p) > 1 && p[0] == '0') {
			return Version{}, false
		}
		v, err := strconv.Atoi(p)
		if err != nil || v < 0 || strings.ContainsAny(p, "+-") {
			return Version{}, false
		}
		n[i] = v
	}
	return Version{n[0], n[1], n[2]}, true
}

// String is the tag form "v1.2.3".
func (v Version) String() string { return fmt.Sprintf("v%d.%d.%d", v.Major, v.Minor, v.Patch) }

// Less orders versions.
func (v Version) Less(w Version) bool {
	if v.Major != w.Major {
		return v.Major < w.Major
	}
	if v.Minor != w.Minor {
		return v.Minor < w.Minor
	}
	return v.Patch < w.Patch
}

// Canon normalizes a version to its tag form, or "" if it is not one.
func Canon(s string) string {
	v, ok := ParseVersion(s)
	if !ok {
		return ""
	}
	return v.String()
}

// less compares two canonical versions.
func less(a, b string) bool {
	va, _ := ParseVersion(a)
	vb, _ := ParseVersion(b)
	return va.Less(vb)
}

// ---- package paths ----

// ValidPath tells whether p can name a package: slash-separated
// elements of letters, digits and "._~-", the first containing a dot
// (a host name), none empty, "." or "..".
func ValidPath(p string) bool {
	if p == "" || strings.HasSuffix(p, "/") {
		return false
	}
	elems := strings.Split(p, "/")
	if !strings.Contains(elems[0], ".") || len(elems) < 2 {
		return false
	}
	for _, e := range elems {
		if e == "" || e == "." || e == ".." || strings.HasPrefix(e, ".") {
			return false
		}
		for _, r := range e {
			ok := r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' || r >= '0' && r <= '9' || strings.ContainsRune("._~-", r)
			if !ok {
				return false
			}
		}
	}
	return true
}

// LooksLikePackage tells whether an import path names a package rather
// than a file relative to the importer: its first element contains a dot
// and is not "." or "..", and it is not absolute.
func LooksLikePackage(imp string) bool {
	if imp == "" || strings.HasPrefix(imp, "/") || filepath.IsAbs(imp) {
		return false
	}
	first, _, _ := strings.Cut(imp, "/")
	return strings.Contains(first, ".") && first != "." && first != ".." && !strings.HasSuffix(first, ".tgn")
}

// within tells whether imp is path p or a path below it.
func within(imp, p string) bool {
	return imp == p || strings.HasPrefix(imp, p+"/")
}

// ---- manifest ----

// Require is a 'require PATH VERSION' line.
type Require struct {
	Path, Version string
	Line          int // 1-based
}

// Replace is a 'replace PATH => DIR' line: the package's files come from
// DIR (relative to the manifest's directory), never from the cache.
type Replace struct {
	Path, Dir string
	Line      int
}

// Manifest is a parsed tygin.pkg.
type Manifest struct {
	File     string // path of the manifest file
	Name     string // 'package NAME'
	Version  string // 'version X.Y.Z' (canonical), "" if absent
	Requires []Require
	Replaces []Replace

	lines []string // the text, for rewriting in place
}

// Dir is the directory of the manifest: the project root.
func (m *Manifest) Dir() string { return filepath.Dir(m.File) }

// ParseManifest reads a manifest. Lines are 'package NAME', 'version
// X.Y.Z', 'require PATH VERSION' and 'replace PATH => DIR'; blank lines
// and comments ('//' or '#' to the end of the line) are ignored.
func ParseManifest(file string, src []byte) (*Manifest, *Error) {
	m := &Manifest{File: file, lines: strings.Split(strings.TrimSuffix(string(src), "\n"), "\n")}
	bad := func(line int, format string, args ...any) *Error {
		e := errorf(format, args...)
		e.File, e.Line = file, line
		return e
	}
	seenReq, seenRep := map[string]int{}, map[string]int{}
	nameLine, verLine := 0, 0
	for i, ln := range m.lines {
		n := i + 1
		f := fields(ln)
		if len(f) == 0 {
			continue
		}
		switch f[0] {
		case "package":
			if len(f) != 2 {
				return nil, bad(n, "malformed package line").note("write 'package NAME', for example 'package github.com/you/project'")
			}
			if nameLine != 0 {
				return nil, bad(n, "a second package line").note("the first is on line %d", nameLine)
			}
			m.Name, nameLine = f[1], n
		case "version":
			if len(f) != 2 || Canon(f[1]) == "" {
				return nil, bad(n, "malformed version line").note("write 'version X.Y.Z', for example 'version 0.1.0'")
			}
			if verLine != 0 {
				return nil, bad(n, "a second version line").note("the first is on line %d", verLine)
			}
			m.Version, verLine = Canon(f[1]), n
		case "require":
			if len(f) != 3 {
				return nil, bad(n, "malformed require line").note("write 'require PATH VERSION', for example 'require github.com/you/lib v1.2.0'")
			}
			if !ValidPath(f[1]) {
				return nil, bad(n, "%q is not a package path", f[1]).note("a package path is a host name and a path, like github.com/you/lib")
			}
			v := Canon(f[2])
			if v == "" {
				return nil, bad(n, "%q is not a version", f[2]).note("versions are git tags vMAJOR.MINOR.PATCH, like v1.2.0")
			}
			if prev, dup := seenReq[f[1]]; dup {
				return nil, bad(n, "%s is required twice", f[1]).note("the first require is on line %d", prev)
			}
			seenReq[f[1]] = n
			m.Requires = append(m.Requires, Require{Path: f[1], Version: v, Line: n})
		case "replace":
			if len(f) != 4 || f[2] != "=>" {
				return nil, bad(n, "malformed replace line").note("write 'replace PATH => DIR', for example 'replace github.com/you/lib => ../lib'")
			}
			if !ValidPath(f[1]) {
				return nil, bad(n, "%q is not a package path", f[1]).note("a package path is a host name and a path, like github.com/you/lib")
			}
			if prev, dup := seenRep[f[1]]; dup {
				return nil, bad(n, "%s is replaced twice", f[1]).note("the first replace is on line %d", prev)
			}
			seenRep[f[1]] = n
			m.Replaces = append(m.Replaces, Replace{Path: f[1], Dir: f[3], Line: n})
		default:
			return nil, bad(n, "unknown manifest line %q", f[0]).note("a tygin.pkg has 'package', 'version', 'require' and 'replace' lines")
		}
	}
	if nameLine == 0 {
		return nil, bad(0, "the manifest has no package line").note("start it with 'package NAME', for example 'package github.com/you/project'")
	}
	return m, nil
}

// fields splits a manifest or lock line into words, without comments.
func fields(ln string) []string {
	if i := strings.Index(ln, "//"); i >= 0 {
		ln = ln[:i]
	}
	if i := strings.Index(ln, "#"); i >= 0 {
		ln = ln[:i]
	}
	return strings.Fields(ln)
}

// ReadManifest reads and parses the manifest file.
func ReadManifest(file string) (*Manifest, *Error) {
	src, err := os.ReadFile(file)
	if err != nil {
		return nil, errorf("cannot read %s: %v", file, unwrap(err))
	}
	return ParseManifest(file, src)
}

// Require returns the require line of a package, or nil.
func (m *Manifest) Require(p string) *Require {
	for i := range m.Requires {
		if m.Requires[i].Path == p {
			return &m.Requires[i]
		}
	}
	return nil
}

// Replace returns the replace line of a package, or nil.
func (m *Manifest) Replace(p string) *Replace {
	for i := range m.Replaces {
		if m.Replaces[i].Path == p {
			return &m.Replaces[i]
		}
	}
	return nil
}

// ReplaceDir is the absolute directory a replace line names.
func (m *Manifest) ReplaceDir(r *Replace) string {
	d := filepath.FromSlash(r.Dir)
	if !filepath.IsAbs(d) {
		d = filepath.Join(m.Dir(), d)
	}
	a, err := filepath.Abs(d)
	if err != nil {
		return d
	}
	return a
}

// SetRequire sets the required version of a package: the existing line
// is rewritten, or a new one is added after the last require (or at the
// end). Other lines and comments stay as they are.
func (m *Manifest) SetRequire(p, version string) {
	text := "require " + p + " " + version
	if r := m.Require(p); r != nil {
		m.lines[r.Line-1] = text
		r.Version = version
		return
	}
	at := 0 // insert after this many lines
	for _, r := range m.Requires {
		at = max(at, r.Line)
	}
	if at == 0 {
		at = len(m.lines)
		if at > 0 && strings.TrimSpace(m.lines[at-1]) != "" {
			// a blank line between the header and the first require
			m.lines = append(m.lines, "")
			at++
		}
	}
	m.lines = append(m.lines[:at], append([]string{text}, m.lines[at:]...)...)
	m.reparse()
}

// DropRequire removes the require line of a package.
func (m *Manifest) DropRequire(p string) {
	r := m.Require(p)
	if r == nil {
		return
	}
	m.lines = append(m.lines[:r.Line-1], m.lines[r.Line:]...)
	m.reparse()
}

// reparse refreshes the parsed lines after an edit.
func (m *Manifest) reparse() {
	n, err := ParseManifest(m.File, m.Bytes())
	if err != nil {
		panic("pkg: an edited manifest does not parse: " + err.Error())
	}
	*m = *n
}

// Bytes is the manifest's text.
func (m *Manifest) Bytes() []byte {
	return []byte(strings.Join(m.lines, "\n") + "\n")
}

// Write saves the manifest.
func (m *Manifest) Write() error {
	return writeAtomic(m.File, m.Bytes(), 0o644)
}

// NewManifest is the text of a new project's manifest.
func NewManifest(name string) []byte {
	return []byte("package " + name + "\nversion 0.1.0\n")
}

// FindManifest walks up from dir to the nearest directory holding a
// manifest and returns its path ("" if there is none). exists reports
// whether a file exists (os.Stat when nil).
func FindManifest(dir string, exists func(string) bool) string {
	if exists == nil {
		exists = func(p string) bool {
			fi, err := os.Stat(p)
			return err == nil && !fi.IsDir()
		}
	}
	d, err := filepath.Abs(dir)
	if err != nil {
		return ""
	}
	for {
		p := filepath.Join(d, ManifestName)
		if exists(p) {
			return p
		}
		up := filepath.Dir(d)
		if up == d {
			return ""
		}
		d = up
	}
}

// ---- lock file ----

// LockEntry is one package of the build list.
type LockEntry struct {
	Path, Version string
	Commit        string // the git commit of the tag
	Hash          string // "sha256:..." over the package's files (HashDir)
	Line          int
}

// Lock is a parsed tygin.lock: the build list, sorted by path.
type Lock struct {
	File    string
	Entries []LockEntry
}

const lockHeader = "# tygin.lock: the exact versions of every package this project builds\n" +
	"# with, written by 'tygin pkg get' and 'tygin pkg tidy'; do not edit.\n" +
	"# PATH VERSION COMMIT HASH\n"

// ParseLock reads a lock file: one 'PATH VERSION COMMIT HASH' line per
// package.
func ParseLock(file string, src []byte) (*Lock, *Error) {
	l := &Lock{File: file}
	seen := map[string]int{}
	for i, ln := range strings.Split(string(src), "\n") {
		f := fields(ln)
		if len(f) == 0 {
			continue
		}
		bad := func(format string, args ...any) *Error {
			e := errorf(format, args...)
			e.File, e.Line = file, i+1
			return e.note("tygin.lock is written by 'tygin pkg get'; delete it and run 'tygin pkg get' to make it again")
		}
		if len(f) != 4 || !ValidPath(f[0]) || Canon(f[1]) != f[1] || !strings.HasPrefix(f[3], "sha256:") {
			return nil, bad("malformed lock line")
		}
		if prev, dup := seen[f[0]]; dup {
			return nil, bad("%s is locked twice (first on line %d)", f[0], prev)
		}
		seen[f[0]] = i + 1
		l.Entries = append(l.Entries, LockEntry{Path: f[0], Version: f[1], Commit: f[2], Hash: f[3], Line: i + 1})
	}
	return l, nil
}

// Entry returns the entry of a package, or nil.
func (l *Lock) Entry(p string) *LockEntry {
	if l == nil {
		return nil
	}
	for i := range l.Entries {
		if l.Entries[i].Path == p {
			return &l.Entries[i]
		}
	}
	return nil
}

// Bytes is the lock file's text, entries sorted by path.
func (l *Lock) Bytes() []byte {
	es := append([]LockEntry(nil), l.Entries...)
	sort.Slice(es, func(i, j int) bool { return es[i].Path < es[j].Path })
	var b strings.Builder
	b.WriteString(lockHeader)
	for _, e := range es {
		fmt.Fprintf(&b, "%s %s %s %s\n", e.Path, e.Version, e.Commit, e.Hash)
	}
	return []byte(b.String())
}

// LockPath is the lock file next to a manifest.
func LockPath(manifest string) string {
	return filepath.Join(filepath.Dir(manifest), LockName)
}

// subPath is the part of an import path below a package path ("" for
// the package itself).
func subPath(imp, p string) string {
	return strings.TrimPrefix(strings.TrimPrefix(imp, p), "/")
}

// cleanSub tells whether a path inside a package stays inside it.
func cleanSub(sub string) bool {
	c := path.Clean(sub)
	return c != ".." && !strings.HasPrefix(c, "../") && !path.IsAbs(c)
}

func unwrap(err error) error {
	if pe, ok := err.(*os.PathError); ok {
		return pe.Err
	}
	return err
}
