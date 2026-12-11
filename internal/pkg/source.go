package pkg

import (
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"strings"
)

// Source fetches package versions: the network side of 'tygin pkg get'.
// Nothing else in Tygin uses it; loading a program reads the cache only.
type Source interface {
	// Versions lists the released versions of a package (canonical
	// "vX.Y.Z", any order).
	Versions(p string) ([]string, error)
	// Fetch writes the files of a version into the empty directory dst
	// and returns the commit it came from.
	Fetch(p, version, dst string) (commit string, err error)
}

// Git fetches packages with the git command. A package path p is the
// repository https://p, or $TYGIN_PKG_GIT/p when that is set (a mirror,
// or a local directory of repositories).
type Git struct{}

// URL is the repository of a package.
func (Git) URL(p string) string {
	if base := os.Getenv("TYGIN_PKG_GIT"); base != "" {
		return strings.TrimSuffix(base, "/") + "/" + p
	}
	return "https://" + p
}

func runGit(dir string, args ...string) (string, error) {
	if _, err := exec.LookPath("git"); err != nil {
		return "", fmt.Errorf("fetching packages needs the git command, which is not on PATH")
	}
	c := exec.Command("git", args...)
	c.Dir = dir
	c.Env = append(os.Environ(), "GIT_TERMINAL_PROMPT=0", "GIT_ADVICE=0")
	var out, errb bytes.Buffer
	c.Stdout, c.Stderr = &out, &errb
	if err := c.Run(); err != nil {
		msg := strings.TrimSpace(errb.String())
		if msg == "" {
			msg = err.Error()
		}
		return "", fmt.Errorf("git %s: %s", args[0], msg)
	}
	return out.String(), nil
}

// Versions lists the vX.Y.Z tags of the repository.
func (g Git) Versions(p string) ([]string, error) {
	out, err := runGit("", "ls-remote", "--tags", g.URL(p))
	if err != nil {
		return nil, err
	}
	seen := map[string]bool{}
	var vs []string
	for _, ln := range strings.Split(out, "\n") {
		f := strings.Fields(ln)
		if len(f) != 2 {
			continue
		}
		tag := strings.TrimSuffix(strings.TrimPrefix(f[1], "refs/tags/"), "^{}")
		if v := Canon(tag); v != "" && v == tag && !seen[v] {
			seen[v] = true
			vs = append(vs, v)
		}
	}
	return vs, nil
}

// Fetch clones the tag (shallow) into dst.
func (g Git) Fetch(p, version, dst string) (string, error) {
	if _, err := runGit("", "-c", "advice.detachedHead=false", "clone", "--quiet", "--depth", "1", "--branch", version, g.URL(p), dst); err != nil {
		return "", err
	}
	out, err := runGit(dst, "rev-parse", "HEAD")
	if err != nil {
		return "", err
	}
	return strings.TrimSpace(out), nil
}
