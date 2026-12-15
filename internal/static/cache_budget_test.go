package static

import (
	"crypto/sha256"
	"strings"
	"testing"
)

func TestProofCacheBudget(t *testing.T) {
	s := fakeSolver(t, "exit 1")
	first := sha256.Sum256([]byte("first"))
	s.remember(first, cached{r: Valid})
	large := cached{Invalid, map[string]string{"v0": strings.Repeat("x", proofCacheBudget/2)}}
	s.remember(sha256.Sum256([]byte("second")), large)
	last := sha256.Sum256([]byte("third"))
	s.remember(last, large)
	if _, ok := s.cache[first]; ok || s.cache[last].r != Invalid || s.cacheBytes > proofCacheBudget {
		t.Fatal("cache did not evict the old generation")
	}
	before := s.cacheBytes
	s.remember(last, large)
	if s.cacheBytes != before {
		t.Fatal("duplicate answer counted twice")
	}
}
