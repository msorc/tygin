package pkg

import (
	"os"
	"path/filepath"
	"sort"
)

// Selected is one package of a build list.
type Selected struct {
	Path    string
	Version string // "" for a replaced package that no manifest requires
	// Replace is the directory of a package replaced by the root
	// manifest ("" when it comes from the cache).
	Replace string
}

// reqsFunc gives the requirements of a package version, reading its
// manifest (fetching the version first when the caller allows it).
type reqsFunc func(p, version string) ([]Require, *Error)

// BuildList runs minimal version selection: starting from the root
// manifest's requirements, it follows the requirements of every version
// it reaches and selects, for each package, the highest version any of
// them requires. That is the lowest version that satisfies everyone, so
// a build never moves to a newer release by itself (a new release of a
// dependency changes nothing until some manifest asks for it). Only the
// root manifest's replace lines apply: a replaced package's
// requirements come from the manifest in its directory.
func BuildList(root *Manifest, reqs reqsFunc) ([]Selected, *Error) {
	sel := map[string]string{}
	replaced := map[string]string{}
	for i := range root.Replaces {
		r := &root.Replaces[i]
		replaced[r.Path] = root.ReplaceDir(r)
	}
	type node struct{ p, v string }
	var queue []node
	seen := map[node]bool{}
	push := func(p, v string) {
		if p == root.Name {
			return // a dependency that requires the project itself
		}
		if _, ok := replaced[p]; ok {
			if v != "" && (sel[p] == "" || less(sel[p], v)) {
				sel[p] = v
			} else if _, in := sel[p]; !in {
				sel[p] = ""
			}
			v = "" // every version of a replaced package is its directory
		} else if sel[p] == "" || less(sel[p], v) {
			sel[p] = v
		}
		n := node{p, v}
		if !seen[n] {
			seen[n] = true
			queue = append(queue, n)
		}
	}
	for _, r := range root.Requires {
		push(r.Path, r.Version)
	}
	for _, r := range root.Replaces {
		push(r.Path, "")
	}
	for len(queue) > 0 {
		n := queue[0]
		queue = queue[1:]
		var rs []Require
		var err *Error
		if dir, ok := replaced[n.p]; ok {
			rs, err = localReqs(n.p, dir)
		} else {
			rs, err = reqs(n.p, n.v)
		}
		if err != nil {
			return nil, err
		}
		for _, r := range rs {
			push(r.Path, r.Version)
		}
	}
	out := make([]Selected, 0, len(sel))
	for p, v := range sel {
		out = append(out, Selected{Path: p, Version: v, Replace: replaced[p]})
	}
	sort.Slice(out, func(i, j int) bool { return out[i].Path < out[j].Path })
	return out, nil
}

// localReqs reads the requirements of a replaced package's directory.
func localReqs(p, dir string) ([]Require, *Error) {
	if fi, err := os.Stat(dir); err != nil || !fi.IsDir() {
		return nil, errorf("%s is replaced by %s, which is not a directory", p, dir)
	}
	return manifestReqs(p, "", filepath.Join(dir, ManifestName))
}

// manifestReqs reads a dependency's manifest (none: no requirements) and
// checks that it names the package it was fetched as.
func manifestReqs(p, version, file string) ([]Require, *Error) {
	src, err := os.ReadFile(file)
	if os.IsNotExist(err) {
		return nil, nil
	}
	if err != nil {
		return nil, errorf("cannot read %s: %v", file, unwrap(err))
	}
	m, perr := ParseManifest(file, src)
	if perr != nil {
		return nil, perr
	}
	if m.Name != p {
		at := p
		if version != "" {
			at += "@" + version
		}
		e := errorf("the manifest of %s says 'package %s'", at, m.Name)
		e.File = file
		return nil, e.note("a package's manifest must name the path it is fetched from")
	}
	return m.Requires, nil
}
