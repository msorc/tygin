package pkg

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"
)

// CacheDir is the module cache: $TYGIN_PKG, else tygin/pkg in the user's
// cache directory (~/.cache/tygin/pkg on Linux).
func CacheDir() string {
	if d := os.Getenv("TYGIN_PKG"); d != "" {
		if a, err := filepath.Abs(d); err == nil {
			return a
		}
		return d
	}
	base, err := os.UserCacheDir()
	if err != nil {
		home, _ := os.UserHomeDir()
		base = filepath.Join(home, ".cache")
	}
	return filepath.Join(base, "tygin", "pkg")
}

// ModDir is the directory of a package version in the cache:
// CACHE/github.com/user/repo@v1.2.0.
func ModDir(cache, p, version string) string {
	return filepath.Join(cache, filepath.FromSlash(p)+"@"+version)
}

// infoFile records the commit and hash of a cached package version next
// to its directory (CACHE/github.com/user/repo@v1.2.0.info).
func infoFile(cache, p, version string) string {
	return ModDir(cache, p, version) + ".info"
}

// Info is what the cache knows about a package version.
type Info struct{ Commit, Hash string }

// ReadInfo reads the info file of a cached package version.
func ReadInfo(cache, p, version string) (Info, bool) {
	b, err := os.ReadFile(infoFile(cache, p, version))
	if err != nil {
		return Info{}, false
	}
	var in Info
	for _, ln := range strings.Split(string(b), "\n") {
		f := strings.Fields(ln)
		if len(f) == 2 {
			switch f[0] {
			case "commit":
				in.Commit = f[1]
			case "hash":
				in.Hash = f[1]
			}
		}
	}
	return in, in.Hash != ""
}

// Cached tells whether a package version is in the cache.
func Cached(cache, p, version string) bool {
	_, ok := ReadInfo(cache, p, version)
	fi, err := os.Stat(ModDir(cache, p, version))
	return ok && err == nil && fi.IsDir()
}

// HashDir is the content hash of a package: sha256 over the sorted list
// of its regular files (slash paths relative to dir, each with the
// sha256 of its bytes), skipping version control directories. Every
// file counts, not only .tgn ones: C files named by 'link' lines and the
// package's own manifest are part of what a build uses.
func HashDir(dir string) (string, error) {
	type ent struct{ rel, sum string }
	var es []ent
	err := filepath.WalkDir(dir, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			if p != dir && (d.Name() == ".git" || d.Name() == ".hg" || d.Name() == ".svn") {
				return filepath.SkipDir
			}
			return nil
		}
		if !d.Type().IsRegular() {
			return nil
		}
		b, err := os.ReadFile(p)
		if err != nil {
			return err
		}
		rel, _ := filepath.Rel(dir, p)
		s := sha256.Sum256(b)
		es = append(es, ent{filepath.ToSlash(rel), hex.EncodeToString(s[:])})
		return nil
	})
	if err != nil {
		return "", err
	}
	sort.Slice(es, func(i, j int) bool { return es[i].rel < es[j].rel })
	h := sha256.New()
	for _, e := range es {
		fmt.Fprintf(h, "%s  %s\n", e.sum, e.rel)
	}
	return "sha256:" + hex.EncodeToString(h.Sum(nil)), nil
}

// store moves a fetched tree (src, without .git) into the cache as
// p@version, makes its files read-only and writes its info file. It
// returns the content hash.
func store(cache, p, version, src, commit string) (string, error) {
	if err := os.RemoveAll(filepath.Join(src, ".git")); err != nil {
		return "", err
	}
	hash, err := HashDir(src)
	if err != nil {
		return "", err
	}
	dst := ModDir(cache, p, version)
	if err := os.MkdirAll(filepath.Dir(dst), 0o755); err != nil {
		return "", err
	}
	// Prepare the tree privately. Only publication needs serialization.
	if err := filepath.WalkDir(src, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.Type().IsRegular() {
			return os.Chmod(path, 0444)
		}
		return nil
	}); err != nil {
		return "", err
	}
	lock, err := os.OpenFile(dst+".lock", os.O_CREATE|os.O_RDWR, 0644)
	if err != nil {
		return "", err
	}
	defer lock.Close()
	if err := flock(lock, lockExclusive); err != nil {
		return "", err
	}

	// A competing fetch may have finished since Env.fetch checked.
	if Cached(cache, p, version) {
		winner, _ := ReadInfo(cache, p, version)
		if winner.Commit != commit || winner.Hash != hash {
			return "", fmt.Errorf("concurrent fetch of %s@%s produced a different commit or hash", p, version)
		}
		return hash, nil
	}
	// Remove stale metadata before installing the tree. The .info file
	// is the completion marker and must appear last.
	if err := os.Remove(infoFile(cache, p, version)); err != nil && !os.IsNotExist(err) {
		return "", err
	}
	if err := os.RemoveAll(dst); err != nil {
		return "", err
	}
	if err := os.Rename(src, dst); err != nil {
		return "", err
	}
	info := fmt.Sprintf("commit %s\nhash %s\n", commit, hash)
	if err := writeAtomic(infoFile(cache, p, version), []byte(info), 0o644); err != nil {
		return "", err
	}
	return hash, nil
}

func makeWritable(dir string) {
	filepath.WalkDir(dir, func(p string, d fs.DirEntry, err error) error {
		if err == nil {
			if d.IsDir() {
				os.Chmod(p, 0o755)
			} else {
				os.Chmod(p, 0o644)
			}
		}
		return nil
	})
}

// stage finishes writing and closes the file before it can be published.
// The caller owns the temporary name on success.
func stage(file string, data []byte, perm os.FileMode) (string, error) {
	tmp, err := os.CreateTemp(filepath.Dir(file), "."+filepath.Base(file)+".*")
	if err != nil {
		return "", err
	}
	_, err = tmp.Write(data)
	if err == nil {
		err = tmp.Chmod(perm)
	}
	if closeErr := tmp.Close(); err == nil {
		err = closeErr
	}
	if err != nil {
		os.Remove(tmp.Name())
		return "", err
	}
	return tmp.Name(), nil
}

func writeAtomic(file string, data []byte, perm os.FileMode) error {
	tmp, err := stage(file, data, perm)
	if err != nil {
		return err
	}
	defer os.Remove(tmp)
	return os.Rename(tmp, file)
}
