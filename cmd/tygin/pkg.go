package main

import (
	"fmt"
	"os"
	"path/filepath"

	"github.com/misha/tygin/internal/pkg"
)

const pkgUsage = `usage:
  tygin pkg init [NAME]          write a tygin.pkg for the package NAME here
                                 (default: the directory's name)
  tygin pkg get [PATH[@VERSION]...]  require PATH at VERSION (default: its
                                 latest vX.Y.Z tag), fetch the build list
                                 into the module cache, write tygin.lock
  tygin pkg tidy                 drop requires no file imports; rewrite tygin.lock
  tygin pkg verify               check tygin.lock against the manifests and the
                                 cached files (no network)

environment:
  TYGIN_PKG      the module cache (default: ~/.cache/tygin/pkg)
  TYGIN_PKG_GIT  where repositories are fetched from: $TYGIN_PKG_GIT/PATH
                 (default: https://PATH)
`

// runPkg implements 'tygin pkg ...'.
func runPkg(args []string) int {
	if len(args) == 0 {
		fmt.Fprint(os.Stderr, pkgUsage)
		return 2
	}
	env := pkg.Env{Cache: pkg.CacheDir(), Source: pkg.Git{}, Out: os.Stdout}
	wd, err := os.Getwd()
	if err != nil {
		fmt.Fprintln(os.Stderr, "tygin pkg:", err)
		return 1
	}
	manifest := func() (string, bool) {
		m := pkg.FindManifest(wd, nil)
		if m == "" {
			fmt.Fprintf(os.Stderr, "tygin pkg %s: no %s in %s or any directory above it; create one with 'tygin pkg init'\n", args[0], pkg.ManifestName, wd)
			return "", false
		}
		return m, true
	}
	var rerr error
	switch args[0] {
	case "init":
		if len(args) > 2 {
			fmt.Fprint(os.Stderr, pkgUsage)
			return 2
		}
		name := filepath.Base(wd)
		if len(args) == 2 {
			name = args[1]
		}
		var file string
		if file, rerr = pkg.Init(wd, name); rerr == nil {
			fmt.Printf("wrote %s for package %s\n", file, name)
		}
	case "get":
		m, ok := manifest()
		if !ok {
			return 1
		}
		rerr = pkg.Get(m, args[1:], env)
	case "tidy", "verify":
		if len(args) != 1 {
			fmt.Fprint(os.Stderr, pkgUsage)
			return 2
		}
		m, ok := manifest()
		if !ok {
			return 1
		}
		if args[0] == "tidy" {
			rerr = pkg.Tidy(m, env)
		} else {
			rerr = pkg.Verify(m, env)
		}
	default:
		fmt.Fprint(os.Stderr, pkgUsage)
		return 2
	}
	if rerr != nil {
		fmt.Fprintf(os.Stderr, "tygin pkg %s: %v\n", args[0], rerr)
		return 1
	}
	return 0
}
