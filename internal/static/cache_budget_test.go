package static

import (
	"crypto/sha256"
	"strings"
	"testing"
)

func TestProofCacheBudget(t *testing.T) {
	s := fakeSolver(t, "exit 1")
	key := func(s string) [sha256.Size]byte { return sha256.Sum256([]byte(s)) }
	third := cached{Invalid, map[string]string{"v0": strings.Repeat("x", proofCacheBudget/6)}}
	s.remember(key("first"), cached{r: Valid})
	s.remember(key("a"), third)
	s.remember(key("b"), third)
	// Full: "first", "a" and "b" become the older generation.
	s.remember(key("c"), third)
	if _, ok := s.cache[key("first")]; ok || len(s.older) != 3 {
		t.Fatal("a full generation was not set aside")
	}
	// A hit in the older generation moves to the current one.
	if c, ok := s.recall(key("first")); !ok || c.r != Valid {
		t.Fatal("older answer lost")
	}
	if _, ok := s.cache[key("first")]; !ok {
		t.Fatal("older hit not moved to the current generation")
	}
	// The next full generation drops the older one, but "first" stays.
	s.remember(key("d"), third)
	s.remember(key("e"), third)
	if _, ok := s.recall(key("a")); ok {
		t.Fatal("the older generation was kept")
	}
	if _, ok := s.recall(key("first")); !ok {
		t.Fatal("a recently used answer was dropped")
	}
	if s.cacheBytes > proofCacheBudget/2 {
		t.Fatal("over budget")
	}
	before := s.cacheBytes
	s.remember(key("e"), third)
	if s.cacheBytes != before {
		t.Fatal("duplicate answer counted twice")
	}
	s.remember(key("huge"), cached{Invalid, map[string]string{"v0": strings.Repeat("x", proofCacheBudget/2)}})
	if _, ok := s.cache[key("huge")]; ok {
		t.Fatal("an answer larger than a generation was kept")
	}
}
