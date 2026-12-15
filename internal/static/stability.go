package static

import (
	"context"
	"fmt"
	"math/rand"
	"os/exec"
	"strings"
	"time"
)

// Proof stability. A proof that holds only by the luck of the solver's
// search (its random choices, the order of the facts) may fail with the
// next solver version. 'tygin check -stability N' checks a program N
// times, run k with Seed k: the solver's random seeds set to k and the
// facts of every query asserted in an order shuffled by k (run 0 is the
// plain configuration), and reports the obligations whose answer or
// time changes.

// seedOptions are the solver options of a seed ("" for 0: Z3's default).
func seedOptions(seed int) string {
	if seed == 0 {
		return ""
	}
	return fmt.Sprintf("(set-option :smt.random_seed %d)\n(set-option :sat.random_seed %d)\n", seed, seed)
}

// shuffled is hyps in the order of the solver's Seed (as given for 0).
// The order is a function of the seed and the facts' count only, so a
// query is the same text in every run with that seed.
func (s *Solver) shuffled(hyps []Term) []Term {
	if s.Seed == 0 || len(hyps) < 2 {
		return hyps
	}
	out := append([]Term(nil), hyps...)
	r := rand.New(rand.NewSource(int64(s.Seed)*7919 + int64(len(hyps))))
	r.Shuffle(len(out), func(i, j int) { out[i], out[j] = out[j], out[i] })
	return out
}

// DisableDiskCache makes every answer come from the solver (the memory
// cache still answers a query asked twice in one run).
func (s *Solver) DisableDiskCache() { s.cacheDir = "" }

// Version is the solver's version line ('Z3 version 4.13.0 - 64 bit'),
// or "" if it does not say.
func (s *Solver) Version() string {
	s.versionOnce.Do(func() {
		ctx, cancel := context.WithTimeout(s.ctx, 5*time.Second)
		defer cancel()
		cmd := exec.CommandContext(ctx, s.Path, "--version")
		cmd.WaitDelay = time.Second
		out, err := cmd.Output()
		if err == nil {
			s.version = strings.TrimSpace(strings.SplitN(string(out), "\n", 2)[0])
		}
	})
	return s.version
}
