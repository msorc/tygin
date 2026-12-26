package check_test

import (
	"crypto/sha256"
	"path/filepath"
	"sort"
	"sync"
	"testing"

	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/static"
)

// The text of every solver query is a function of the program alone:
// never of Go's map iteration order or of goroutine scheduling (the
// disk cache, and proofs that hold under one solver version, depend on
// it). Each program is checked twice and the multisets of query hashes
// must be equal.
func TestQueriesDeterministic(t *testing.T) {
	s, err := static.NewSolver()
	if err != nil {
		t.Skip(err)
	}
	t.Cleanup(s.Close)
	var files []string
	for _, p := range []string{"../../examples/*.tgn", "../../apps/*.tgn", "../../std/*.tgn"} {
		m, _ := filepath.Glob(p)
		files = append(files, m...)
	}
	if testing.Short() {
		files = []string{"../../examples/hints.tgn", "../../examples/permutation.tgn", "../../std/hashmap.tgn", "../../apps/order_book.tgn"}
	}
	var mu sync.Mutex
	var cur []string
	s.OnQuery = func(script string) {
		h := sha256.Sum256([]byte(script))
		mu.Lock()
		cur = append(cur, string(h[:8]))
		mu.Unlock()
	}
	hashes := func(path string) []string {
		res, lerr := load.Load(path, load.Options{})
		if lerr != nil {
			t.Fatalf("%s: %v", path, lerr)
		}
		mu.Lock()
		cur = nil
		mu.Unlock()
		check.CheckWarn(res.Prog, s)
		mu.Lock()
		defer mu.Unlock()
		out := append([]string(nil), cur...)
		sort.Strings(out)
		return out
	}
	for _, path := range files {
		a, b := hashes(path), hashes(path)
		if len(a) == 0 && filepath.ToSlash(path) != "../../std/errors.tgn" { // std/errors has nothing to prove
			t.Errorf("%s: no queries seen", path)
		}
		if len(a) != len(b) {
			t.Errorf("%s: %d queries, then %d", path, len(a), len(b))
			continue
		}
		for i := range a {
			if a[i] != b[i] {
				t.Errorf("%s: the queries differ between two checks", path)
				break
			}
		}
	}
}
