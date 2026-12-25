package pkg

import (
	"bytes"
	"fmt"
	"os"
	"path/filepath"
)

// The lock is not on one of the two files: both can change inode during an update.
// Hold the lock only for the snapshot or publication, never for fetching.
func projectLock(manifest string, mode int) (*os.File, error) {
	dir, err := openLock(filepath.Dir(manifest))
	if err != nil {
		return nil, err
	}
	if err := flock(dir, mode); err != nil {
		dir.Close()
		return nil, err
	}
	return dir, nil
}

type snapshot struct {
	manifest, lock []byte // nil lock means the file did not exist
}

func readProject(file string) (snapshot, *Manifest, *Lock, error) {
	var base snapshot
	p, err := OpenProject(file, func(path string) ([]byte, error) {
		b, e := os.ReadFile(path)
		if e == nil {
			if path == file {
				base.manifest = b
			} else {
				base.lock = b
			}
		}
		return b, e
	})
	if err != nil {
		return base, nil, nil, err
	}
	return base, p.Manifest, p.Lock, nil
}

func unchanged(path string, before []byte) error {
	b, err := os.ReadFile(path)
	if os.IsNotExist(err) && before == nil {
		return nil
	}
	if err != nil {
		return err
	}
	if before == nil || !bytes.Equal(b, before) {
		return fmt.Errorf("%s changed during package update; retry the command", path)
	}
	return nil
}

func (base snapshot) commit(m *Manifest, changed bool, old, next *Lock, env Env) error {
	if err := base.publish(m, changed, old, next); err != nil {
		return err
	}
	reportChanges(old, next, env)
	return nil
}

func (base snapshot) publish(m *Manifest, changed bool, old, next *Lock) error {
	dir, err := projectLock(m.File, lockExclusive)
	if err != nil {
		return err
	}
	defer dir.Close()
	if err := unchanged(m.File, base.manifest); err != nil {
		return err
	}
	if err := unchanged(next.File, base.lock); err != nil {
		return err
	}
	switch {
	case old == nil && len(next.Entries) == 0:
		if changed {
			return m.Write()
		}
		return nil
	case !changed:
		return writeAtomic(next.File, next.Bytes(), 0o644)
	default:
		return publishPair(m, next)
	}
}

// Stage both outputs and retain the original inode for rollback. Even
// a failed rollback leaves the original available at the reported path.
func publishPair(m *Manifest, next *Lock) error {
	manifest, err := stage(m.File, m.Bytes(), 0o644)
	if err != nil {
		return err
	}
	defer os.Remove(manifest)
	lock, err := stage(next.File, next.Bytes(), 0o644)
	if err != nil {
		return err
	}
	defer os.Remove(lock)
	backup := manifest + ".original"
	if err := os.Link(m.File, backup); err != nil {
		// No hard links on this file system: keep a copy instead.
		orig, rerr := os.ReadFile(m.File)
		if rerr != nil {
			return rerr
		}
		if werr := os.WriteFile(backup, orig, 0o644); werr != nil {
			os.Remove(backup)
			return err
		}
	}
	if err := rename(manifest, m.File); err != nil {
		os.Remove(backup)
		return err
	}
	if err := rename(lock, next.File); err != nil {
		if rollback := rename(backup, m.File); rollback != nil {
			return fmt.Errorf("%w; cannot restore %s from %s: %v", err, m.File, backup, rollback)
		}
		return err
	}
	if err := os.Remove(backup); err != nil {
		return fmt.Errorf("updated %s and %s but could not remove the backup: %w", m.File, next.File, err)
	}
	return nil
}
