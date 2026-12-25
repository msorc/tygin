package static

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

// Result of a validity query.
type Result int

const (
	Valid Result = iota
	Invalid
	Unknown // the solver gave up at once (quantifiers, nonlinear arithmetic)
	Timeout // the solver ran out of time (Solver.TimeoutMs)
	// Canceled: the solver's context ended (an editor session closing or
	// moving on) before an answer. Never cached; the checker drops the
	// obligation without a report, as the whole check is abandoned.
	Canceled
)

// Solver discharges proof obligations by calling an external SMT
// solver (Z3 by default) over SMT-LIB 2.
//
// Queries go to a pool of long-lived solver processes, each query
// wrapped in (push)/(pop), so many functions can be checked at once
// without paying for a process start per obligation. Solver is safe
// for concurrent use.
type Solver struct {
	ctx       context.Context
	Path      string
	TimeoutMs int
	// RetryFailures keeps unknown and timed-out answers out of the
	// in-memory cache, for long sessions (the editor) where a query
	// that failed under load may succeed later.
	RetryFailures bool
	queries       atomic.Int64

	mu sync.Mutex
	// The in-memory proof cache, in two generations: answers go into
	// cache; when it is full it becomes older (whose answers are
	// dropped) and a new cache starts. A hit in older moves to cache, so
	// what a session keeps asking stays.
	cache      map[[sha256.Size]byte]cached
	older      map[[sha256.Size]byte]cached
	cacheBytes int
	// slots limits how many queries run at once; idle holds the started
	// processes that are free (guarded by mu). Taking the most recently
	// used one keeps a few warm processes busy instead of starting a new
	// one per query.
	slots chan struct{}
	idle  []*proc
	// cacheDir holds proof results between runs ("" disables it).
	cacheDir string
	// OneShot disables the process pool: every query starts a solver.
	OneShot bool
	// Seed, when not 0, perturbs every query the way another solver
	// version might (stability.go): the solver's random seeds are set to
	// it and the facts are asserted in an order shuffled by it. Such
	// answers never go to the disk cache.
	Seed int
	// OnQuery, when set, sees the canonical text of every query asked
	// (cache hits too), for tests that compare runs.
	OnQuery func(script string)
	// slack is how long past TimeoutMs a whole exchange may take (pipe
	// writes, model reads, a one-shot retry); tests shorten it.
	slack time.Duration

	versionOnce sync.Once
	version     string
}

// Queries is the number of obligations sent to the solver (cache misses).
func (s *Solver) Queries() int { return int(s.queries.Load()) }

type cached struct {
	r Result
	m map[string]string
}

// Keep long editor sessions bounded. Charge an allowance for each map
// entry as well as the model strings. Each generation holds at most half
// the budget, and the older one is dropped a generation at a time:
// dropped answers are still on disk when caching is enabled.
const proofCacheBudget = 16 << 20

func cachedSize(c cached) int {
	size := 128
	for k, v := range c.m {
		size += 96 + len(k) + len(v)
	}
	return size
}

// recall looks key up in both generations, moving an older hit to the
// current one.
func (s *Solver) recall(key [sha256.Size]byte) (cached, bool) {
	s.mu.Lock()
	c, ok := s.cache[key]
	if !ok {
		c, ok = s.older[key]
		if ok {
			delete(s.older, key)
			s.store(key, c, cachedSize(c))
		}
	}
	s.mu.Unlock()
	return c, ok
}

func (s *Solver) remember(key [sha256.Size]byte, c cached) {
	size := cachedSize(c)
	if size > proofCacheBudget/2 {
		return
	}
	if c.m != nil {
		// Model tokens can be slices of a much larger solver response.
		model := make(map[string]string, len(c.m))
		for k, v := range c.m {
			model[strings.Clone(k)] = strings.Clone(v)
		}
		c.m = model
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if _, ok := s.cache[key]; ok {
		return
	}
	delete(s.older, key)
	s.store(key, c, size)
}

// store adds an entry to the current generation, starting a new one
// when it is full (s.mu held).
func (s *Solver) store(key [sha256.Size]byte, c cached, size int) {
	if s.cacheBytes+size > proofCacheBudget/2 {
		s.older = s.cache
		s.cache = make(map[[sha256.Size]byte]cached)
		s.cacheBytes = 0
	}
	s.cache[key] = c
	s.cacheBytes += size
}

// FindSolver locates the SMT solver: $TYGIN_SMT (a name looked up on PATH,
// or a path), else a z3 beside the running executable (symlinks resolved,
// so a release archive works from a link on PATH), else z3 on PATH.
func FindSolver() (string, error) {
	if path := os.Getenv("TYGIN_SMT"); path != "" {
		full, err := exec.LookPath(path)
		if err != nil {
			return "", fmt.Errorf("SMT solver %q (from TYGIN_SMT) not found: %v", path, err)
		}
		return full, nil
	}
	if exe, err := os.Executable(); err == nil {
		if real, err := filepath.EvalSymlinks(exe); err == nil { // not on every volume of Windows
			exe = real
		}
		// LookPath of a path tests that it can be run, and adds .exe on Windows.
		if beside, err := exec.LookPath(filepath.Join(filepath.Dir(exe), "z3")); err == nil {
			return beside, nil
		}
	}
	if full, err := exec.LookPath("z3"); err == nil {
		return full, nil
	}
	return "", errors.New("SMT solver z3 not found: it is looked for in $TYGIN_SMT, next to the tygin binary, and on PATH. " +
		"Use a tygin release archive (it ships z3), or install Z3 (pip install z3-solver, apt install z3, brew install z3) and put it on PATH, or set TYGIN_SMT to its path")
}

func NewSolver() (*Solver, error) {
	return NewSolverContext(context.Background())
}

// NewSolverContext cancels running queries when ctx is done. Call Close
// after all users have returned to release idle processes.
func NewSolverContext(ctx context.Context) (*Solver, error) {
	full, err := FindSolver()
	if err != nil {
		return nil, err
	}
	s := &Solver{ctx: ctx, Path: full, TimeoutMs: 5000, cache: make(map[[sha256.Size]byte]cached), slack: 10 * time.Second}
	s.OneShot = os.Getenv("TYGIN_SMT_ONESHOT") != ""
	switch dir := os.Getenv("TYGIN_CACHE"); dir {
	case "off":
	case "":
		if base, err := os.UserCacheDir(); err == nil {
			s.cacheDir = filepath.Join(base, "tygin", "smt")
		}
	default:
		s.cacheDir = dir
	}
	s.slots = make(chan struct{}, runtime.NumCPU())
	return s, nil
}

// Close stops the pooled solver processes.
func (s *Solver) Close() {
	s.mu.Lock()
	idle := s.idle
	s.idle = nil
	s.mu.Unlock()
	for _, p := range idle {
		p.stop()
	}
}

// proc is one interactive solver process.
type proc struct {
	cmd    *exec.Cmd
	in     io.WriteCloser
	stdout io.ReadCloser
	out    *bufio.Reader
	// opts are the options the process starts with (and gets again
	// after a reset).
	opts string
}

const doneMark = "<<tygin-done>>"

func startProc(path string, timeoutMs, seed int) (*proc, error) {
	cmd := exec.Command(path, "-in", "-smt2")
	in, err := cmd.StdinPipe()
	if err != nil {
		return nil, err
	}
	out, err := cmd.StdoutPipe()
	if err != nil {
		return nil, err
	}
	cmd.Stderr = cmd.Stdout
	if err := cmd.Start(); err != nil {
		return nil, err
	}
	p := &proc{cmd: cmd, in: in, stdout: out, out: bufio.NewReader(out),
		opts: fmt.Sprintf("(set-option :print-success false)\n(set-option :produce-models true)\n(set-option :timeout %d)\n(set-option :rlimit 0)\n(set-option "+extensional+" true)\n%s", timeoutMs, seedOptions(seed))}
	return p, nil
}

func (p *proc) stop() {
	p.in.Close()
	done := make(chan struct{})
	go func() { p.cmd.Wait(); close(done) }()
	select {
	case <-done:
	case <-time.After(time.Second):
		p.cmd.Process.Kill()
		<-done
	}
}

// run sends one query (declarations and assertions, without check-sat)
// and returns the solver's answer text: the check-sat result, then the
// model when the answer is sat.
//
// Every query starts with (reset): what Z3 learned from earlier queries
// survives (pop) and steers its search (quantifier instantiation, case
// splits), so a borderline query could be proved or time out depending
// on which queries this process happened to solve before, that is on
// scheduling. After a reset the answer, and a counterexample model, is
// the same however the queries are spread over processes. The query is
// still asked inside (push), so Z3 uses the same (incremental) solver
// in every process, including the first query of a fresh one.
func (p *proc) run(body string) (string, error) {
	q := "(reset)\n" + p.opts + "(push 1)\n" + body + "(check-sat)\n(echo \"" + doneMark + "\")\n"
	if _, err := io.WriteString(p.in, q); err != nil {
		return "", err
	}
	first, err := p.readUntilMark()
	if err != nil {
		return "", err
	}
	text := strings.TrimSpace(first)
	if text == "sat" {
		// The model of this clean-state run (refuted goals are rare:
		// proved ones never pay for it).
		if _, err := io.WriteString(p.in, "(get-model)\n(echo \""+doneMark+"\")\n"); err != nil {
			return "", err
		}
		out, err := p.readUntilMark()
		if err != nil {
			return "", err
		}
		text += "\n" + strings.TrimSpace(out)
	}
	if text == "unknown" {
		// Out of time, or given up at once? The message differs.
		if _, err := io.WriteString(p.in, "(get-info :reason-unknown)\n(echo \""+doneMark+"\")\n"); err != nil {
			return "", err
		}
		out, err := p.readUntilMark()
		if err != nil {
			return "", err
		}
		text += "\n" + strings.TrimSpace(out)
	}
	return text, nil
}

func (p *proc) readUntilMark() (string, error) {
	var b strings.Builder
	for {
		line, err := p.out.ReadString('\n')
		if strings.TrimSpace(line) == doneMark {
			return b.String(), nil
		}
		b.WriteString(line)
		if err != nil {
			return b.String(), err
		}
	}
}

// Check asks whether hyps ⊢ goal for all values of vars. If not, it
// returns a counterexample model keyed by variable ID.
func (s *Solver) Check(vars []*Var, hyps []Term, goal Term) (Result, map[string]string, error) {
	if b, ok := goal.(BoolC); ok && b.V {
		return Valid, nil, nil
	}
	if hasB2I(goal) || hasB2IAny(hyps) { // b2i.go
		hyps = mapTerms(hyps, lowerB2I)
		goal = lowerB2I(goal)
	}
	vars, goal = openGoal(vars, goal)
	// Facts unrelated to the goal can carry megabytes of float facts:
	// ask without them first (relevance.go).
	if kept, ok := relevantHyps(hyps, goal); ok {
		r, _, err := s.check(vars, lowerAll(kept), lowerSeg(goal), limit{ms: s.TimeoutMs / attemptShare})
		if err != nil || r == Valid {
			return r, nil, err
		}
	}
	r, m, err := s.checkSeg(vars, hyps, goal, limit{})
	if err != nil || r == Valid || r == Canceled {
		return r, m, err
	}
	if needsBits(hyps, goal) {
		return s.bitRetry(vars, lowerAll(hyps), lowerSeg(goal), r, m) // bitvec.go
	}
	return r, m, err
}

// Cheap reports whether the goal is proved within workLimit: for a goal
// that a runtime test can stand for, where a failed proof needs no
// explanation and is common. The limit is on the solver's work, not on
// time, so the answer does not depend on the machine or its load and is
// kept on disk either way.
func (s *Solver) Cheap(vars []*Var, hyps []Term, goal Term) (Result, error) {
	if b, ok := goal.(BoolC); ok && b.V {
		return Valid, nil
	}
	if hasB2I(goal) || hasB2IAny(hyps) {
		hyps = mapTerms(hyps, lowerB2I)
		goal = lowerB2I(goal)
	}
	vars, goal = openGoal(vars, goal)
	l := limit{work: workLimit}
	if kept, ok := relevantHyps(hyps, goal); ok {
		if r, _, err := s.check(vars, lowerAll(kept), lowerSeg(goal), l); err != nil || r == Valid {
			return r, err
		}
	}
	r, m, err := s.checkSeg(vars, hyps, goal, l)
	if err == nil && r != Valid && r != Canceled && needsBits(hyps, goal) {
		r, _, err = s.bitRetry(vars, lowerAll(hyps), lowerSeg(goal), r, m) // bitvec.go
	}
	return r, err
}

// workLimit bounds a query of Cheap, in Z3's resource units
// ('rlimit'): about a quarter of a second. Of the 39,151 obligations
// proved in 118 files of examples/ and their imports it proves all but 50,
// nearly all of those 'ensures' about floats, which never come here.
const workLimit = 500000

// limit bounds a query below Solver.TimeoutMs. With ms it is an attempt
// in that time, whose only useful answer is Valid (relevance.go). With
// work it is bounded by the solver's own count of its steps, which is
// the same in every run.
type limit struct{ ms, work int }

// Try reports whether the goal is proved within a fraction of the time
// limit: for a fact that is worth having only if it is cheap.
func (s *Solver) Try(vars []*Var, hyps []Term, goal Term) bool {
	return s.try(vars, hyps, goal, s.TimeoutMs/attemptShare)
}

// Contradictory reports whether the facts are proved to exclude each
// other. It gives up early: most facts do not, and a model of
// quantified ones can take the solver forever.
func (s *Solver) Contradictory(facts []Term) bool {
	return s.try(nil, facts, Bool(false), s.TimeoutMs/contradictionShare)
}

func (s *Solver) try(vars []*Var, hyps []Term, goal Term, ms int) bool {
	if b, ok := goal.(BoolC); ok && b.V {
		return true
	}
	if hasB2I(goal) || hasB2IAny(hyps) {
		hyps = mapTerms(hyps, lowerB2I)
		goal = lowerB2I(goal)
	}
	vars, goal = openGoal(vars, goal)
	r, _, err := s.check(vars, lowerAll(hyps), lowerSeg(goal), limit{ms: ms})
	return err == nil && r == Valid
}

// lowerAll is lowerSeg of every term.
func lowerAll(ts []Term) []Term {
	out := make([]Term, len(ts))
	for i, t := range ts {
		out[i] = lowerSeg(t)
	}
	return out
}

// checkSeg is Check without the bit-vector retry. With a limit no
// counterexample is looked for.
func (s *Solver) checkSeg(vars []*Var, hyps []Term, goal Term, l limit) (Result, map[string]string, error) {
	if !hasSeg(goal) && !hasSegAny(hyps) {
		return s.check(vars, hyps, goal, l)
	}
	// Slices (seg.go): reads become reads of the array; the slices left
	// are macros.
	lowered := make([]Term, len(hyps))
	for i, h := range hyps {
		lowered[i] = lowerSeg(h)
	}
	goal = lowerSeg(goal)
	r, m, err := s.check(vars, lowered, goal, l)
	if err != nil || r != Unknown {
		return r, m, err
	}
	// Z3 gives up at once when the terms apply an uninterpreted function
	// to a slice (mset(a[lo..hi], n)): it has no model for it. With the
	// slices' lengths fixed they are finite store chains, which have
	// models (sliceModel, seg.go): a model found so is a counterexample
	// to all the facts.
	if l == (limit{}) {
		if m2, ok := s.sliceModel(vars, lowered, goal); ok {
			return Invalid, m2, nil
		}
	}
	if hasSeg(goal) {
		return r, m, err
	}
	// Else a goal that does not mention slices is asked again without
	// the facts about slices:
	// proved, it holds (fewer facts); refuted, the model is a
	// counterexample to the facts without them (PartialModel).
	var kept []Term
	for _, h := range lowered {
		if !hasSeg(h) {
			kept = append(kept, h)
		}
	}
	r2, m2, err2 := s.check(vars, kept, goal, l)
	switch {
	case err2 != nil:
	case r2 == Valid:
		return Valid, nil, nil
	case r2 == Invalid:
		if m2 == nil {
			m2 = map[string]string{}
		}
		m2[PartialModel] = "slices"
		return Invalid, m2, nil
	}
	return r, m, err
}

// PartialModel is a key in a counterexample model whose facts left out
// those about slices of arrays (see Check).
const PartialModel = "#partial"

// check is Check after slices have been lowered, within l.
func (s *Solver) check(vars []*Var, hyps []Term, goal Term, l limit) (Result, map[string]string, error) {
	used := map[string]*Var{}
	for _, h := range hyps {
		FreeVars(h, used)
	}
	FreeVars(goal, used)
	for _, v := range vars {
		if _, ok := used[v.ID]; ok {
			used[v.ID] = v
		}
	}
	var body strings.Builder
	for _, h := range s.shuffled(hyps) { // stability.go
		if c, ok := h.(BoolC); ok && c.V {
			continue
		}
		fmt.Fprintf(&body, "(assert %s)\n", h.SMT())
	}
	all := append(append([]Term(nil), hyps...), goal)
	fdecls, ffacts := floatSupport(all, used) // float.go
	decls, facts := bitSupport(all)           // bits.go
	decls = append(decls, segSupport(all)...) // seg.go
	decls = append(decls, b2iSupport(all)...) // b2i.go
	facts = append(facts, ffacts...)
	for _, f := range facts {
		fmt.Fprintf(&body, "(assert %s)\n", f)
	}
	fmt.Fprintf(&body, "(assert (not %s))\n", goal.SMT())
	// Rename variables by first appearance, so the same obligation gets
	// the same script however its variables were numbered: that is what
	// makes the cache (in memory and on disk) hit across runs.
	// Uninterpreted functions and bound variables appear in the text too.
	funs := map[string]string{}
	bound := map[string]*Var{}
	collect := func(t Term) {
		walk(t, func(x Term) {
			switch x := x.(type) {
			case *UF:
				funs[x.Name] = x.decl()
			case *Quant:
				for _, v := range x.Vars {
					bound[v.ID] = v
				}
			}
		})
	}
	for _, h := range hyps {
		collect(h)
	}
	collect(goal)
	names := map[string]*Var{}
	for id, v := range used {
		names[id] = v
	}
	for id, v := range bound {
		names[id] = v
	}
	canon, order := canonicalize(body.String(), names)
	var b strings.Builder
	if l.ms > 0 {
		fmt.Fprintf(&b, "(set-option :timeout %d)\n", l.ms)
	}
	if l.work > 0 {
		fmt.Fprintf(&b, "(set-option :rlimit %d)\n", l.work)
	}
	for _, d := range fdecls { // the float sort, before functions over it
		b.WriteString(d + "\n")
	}
	for _, d := range structSupport(all, used) { // struct.go
		b.WriteString(d + "\n")
	}
	fnames := make([]string, 0, len(funs))
	for n := range funs {
		fnames = append(fnames, n)
	}
	sort.Strings(fnames)
	for _, n := range fnames {
		b.WriteString(funs[n] + "\n")
	}
	for _, d := range decls {
		b.WriteString(d + "\n")
	}
	for k, id := range order {
		if _, isBound := bound[id]; isBound {
			continue
		}
		fmt.Fprintf(&b, "(declare-const v%d %s)\n", k, used[id].S.smt())
	}
	b.WriteString(canon)
	r, m, err := s.answerParts(b.String(), order, l, holdsContents(all, used))
	for id, v := range used {
		if v.S == SF32 && m[id] != "" {
			m[id] = f32Value(m[id]) // float.go
		}
	}
	return r, m, err
}

// answerParts is answer for a script about structs that hold arrays, if
// parts says so. Z3 can search for a model of those until the time limit:
// its axiom that arrays with equal cells are equal makes it compare every two
// arrays in every two elements. So a query without a quick answer is asked
// again without the axiom. Proved, it holds (fewer axioms); a model found then
// may have two equal arrays that it calls different, and is the counterexample
// of a goal that was not proved with the axiom either.
func (s *Solver) answerParts(script string, order []string, l limit, parts bool) (Result, map[string]string, error) {
	if !parts || l != (limit{}) {
		return s.answer(script, order, l)
	}
	quick := limit{ms: s.TimeoutMs / partsShare}
	r, m, err := s.answer(fmt.Sprintf("(set-option :timeout %d)\n", quick.ms)+script, order, quick)
	if err != nil || r == Valid || r == Invalid || r == Canceled {
		return r, m, err
	}
	return s.answer("(set-option "+extensional+" false)\n"+script, order, l)
}

const (
	partsShare  = 10 // of the time limit: the first try of answerParts
	extensional = ":smt.array.extensional"
)

// answer asks a canonical script (variables v0, v1, ... standing for
// the IDs in order), through the caches, and maps the model back to IDs.
// An attempt that fails is not counted: the obligation is asked again.
func (s *Solver) answer(script string, order []string, l limit) (Result, map[string]string, error) {
	back := func(c cached) (Result, map[string]string, error) {
		if c.m == nil {
			return c.r, nil, nil
		}
		m := map[string]string{}
		for k, id := range order {
			if v, ok := c.m[fmt.Sprintf("v%d", k)]; ok {
				m[id] = prettyValue(v) // again: older disk caches kept raw values
			}
		}
		return c.r, m, nil
	}
	if s.OnQuery != nil {
		s.OnQuery(script)
	}
	key := sha256.Sum256([]byte(script))
	c, ok := s.recall(key)
	if !ok {
		c, ok = s.loadDisk(script)
		if ok {
			s.remember(key, c)
		}
	}
	if ok {
		return back(c)
	}
	start := time.Now()
	text := s.ask(script)
	if text == "canceled" {
		return Canceled, nil, nil // not counted, never cached
	}
	if l.ms == 0 || strings.HasPrefix(text, "unsat") {
		s.queries.Add(1)
	}
	first, rest, _ := strings.Cut(text, "\n")
	var res cached
	switch strings.TrimSpace(first) {
	case "unsat":
		res = cached{Valid, nil}
	case "sat":
		res = cached{Invalid, parseModel(rest)}
	case "unknown":
		res = cached{Unknown, nil}
		if strings.Contains(rest, "timeout") || strings.Contains(rest, "canceled") {
			res.r = Timeout // the reason, asked for after 'unknown'
		}
	case "timeout":
		res = cached{Timeout, nil}
	default:
		return Unknown, nil, fmt.Errorf("unexpected solver output: %s\n--- query ---\n%s", text, script)
	}
	// Z3 says "canceled" both for its own limit on work and, in some
	// versions, for one on time: an answer that came well before the time
	// limit is the former.
	if l.work > 0 && text != "timeout" && time.Since(start) < time.Duration(s.TimeoutMs)*time.Millisecond/2 {
		if res.r == Timeout {
			res.r = Unknown
		}
		s.remember(key, res)
		s.storeDisk(script, res)
		return back(res)
	}
	// Unknown and timeout depend on the machine and its load: never on
	// disk, and in memory only for one-off runs. An editor session asks
	// again, as a later check can succeed after a transient failure.
	switch {
	case res.r == Valid || res.r == Invalid:
		s.remember(key, res)
		s.storeDisk(script, res)
	case !s.RetryFailures && s.ctx.Err() == nil:
		s.remember(key, res)
	}
	return back(res)
}

// canonicalize renames the variables in an SMT text to v0, v1, ... in
// order of first appearance, returning the text and the original IDs.
func canonicalize(text string, vars map[string]*Var) (string, []string) {
	var out strings.Builder
	var order []string
	index := map[string]int{}
	i := 0
	for i < len(text) {
		c := text[i]
		if c == '(' || c == ')' || c == ' ' || c == '\n' {
			out.WriteByte(c)
			i++
			continue
		}
		j := i
		for j < len(text) && text[j] != '(' && text[j] != ')' && text[j] != ' ' && text[j] != '\n' {
			j++
		}
		tok := text[i:j]
		if _, isVar := vars[tok]; isVar {
			k, seen := index[tok]
			if !seen {
				k = len(order)
				index[tok] = k
				order = append(order, tok)
			}
			fmt.Fprintf(&out, "v%d", k)
		} else {
			out.WriteString(tok)
		}
		i = j
	}
	return out.String(), order
}

// The disk cache keeps proof results between runs, so re-checking a
// program only sends the obligations that changed. It lives in
// $TYGIN_CACHE (default: the user cache dir); TYGIN_CACHE=off disables it.
func (s *Solver) cacheFile(script string) string {
	if s.cacheDir == "" || s.Seed != 0 {
		return ""
	}
	// The solver's version is part of the key: an answer is kept only
	// for the solver that gave it (a newer one may time out instead).
	sum := sha256.Sum256([]byte(s.Path + "\x00" + s.Version() + "\x00" + script))
	return filepath.Join(s.cacheDir, hex.EncodeToString(sum[:]))
}

func (s *Solver) loadDisk(script string) (cached, bool) {
	f := s.cacheFile(script)
	if f == "" {
		return cached{}, false
	}
	data, err := os.ReadFile(f)
	if err != nil {
		return cached{}, false
	}
	lines := strings.Split(strings.TrimRight(string(data), "\n"), "\n")
	var c cached
	switch lines[0] {
	case "valid":
		c.r = Valid
	case "unknown": // of a limited query (answer)
		c.r = Unknown
	case "invalid":
		c.r = Invalid
		c.m = map[string]string{}
		for _, l := range lines[1:] {
			if k, v, ok := strings.Cut(l, " "); ok {
				c.m[k] = v
			}
		}
	default:
		return cached{}, false
	}
	return c, true
}

func (s *Solver) storeDisk(script string, c cached) {
	f := s.cacheFile(script)
	if f == "" {
		return
	}
	var b strings.Builder
	switch c.r {
	case Valid:
		b.WriteString("valid\n")
	case Unknown:
		b.WriteString("unknown\n")
	default:
		b.WriteString("invalid\n")
		keys := make([]string, 0, len(c.m))
		for k := range c.m {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		for _, k := range keys {
			fmt.Fprintf(&b, "%s %s\n", k, c.m[k])
		}
	}
	if err := os.MkdirAll(s.cacheDir, 0o755); err != nil {
		return
	}
	tmp := f + ".tmp" + fmt.Sprint(os.Getpid())
	if os.WriteFile(tmp, []byte(b.String()), 0o644) == nil {
		if os.Rename(tmp, f) != nil {
			os.Remove(tmp) // on Windows, while another tygin reads f
		}
	}
}

// ask runs a query on a pooled process, falling back to a fresh
// one-shot process if the pooled one fails.
func (s *Solver) ask(script string) string {
	return s.askContext(s.ctx, script)
}

func (s *Solver) askContext(parent context.Context, script string) string {
	select {
	case s.slots <- struct{}{}:
	case <-parent.Done():
		return "canceled"
	}
	defer func() { <-s.slots }()
	if parent.Err() != nil {
		return "canceled"
	}
	// Z3's own timeout covers check-sat only. Bound the entire exchange,
	// including pipe writes, model reads and any one-shot retry.
	ctx, cancel := context.WithTimeout(parent, time.Duration(s.TimeoutMs)*time.Millisecond+s.slack)
	defer cancel()
	if !s.OneShot {
		var p *proc
		s.mu.Lock()
		if k := len(s.idle); k > 0 {
			p = s.idle[k-1]
			s.idle = s.idle[:k-1]
		}
		s.mu.Unlock()
		var err error
		if p == nil { // processes start lazily, at most one per slot
			p, err = startProc(s.Path, s.TimeoutMs, s.Seed)
		}
		if err == nil {
			interrupted := make(chan struct{})
			stop := context.AfterFunc(ctx, func() {
				p.cmd.Process.Kill()
				p.in.Close()
				p.stdout.Close()
				close(interrupted)
			})
			text, err := p.run(script)
			if !stop() {
				<-interrupted
				p.stop()
				// The deadline may pass just after a complete answer.
				if parent.Err() != nil {
					return "canceled"
				}
				if err == nil && !strings.Contains(text, "(error") {
					return strings.TrimSpace(text)
				}
				return "timeout"
			}
			if err == nil && !strings.Contains(text, "(error") {
				s.mu.Lock()
				s.idle = append(s.idle, p)
				s.mu.Unlock()
				return strings.TrimSpace(text)
			}
			p.stop() // a fresh process next time
		}
	}
	// Inside (push) like the pooled processes, so the answer is the same.
	full := fmt.Sprintf("(set-option :produce-models true)\n(set-option :timeout %d)\n%s(push 1)\n%s(check-sat)\n(get-info :reason-unknown)\n(get-model)\n", s.TimeoutMs, seedOptions(s.Seed), script)
	cmd := exec.CommandContext(ctx, s.Path, "-in", "-smt2")
	cmd.WaitDelay = time.Second
	cmd.Stdin = strings.NewReader(full)
	var out bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &out
	_ = cmd.Run() // z3 exits non-zero when (get-model) follows unsat
	if parent.Err() != nil {
		return "canceled"
	}
	if ctx.Err() != nil {
		return "timeout"
	}
	return strings.TrimSpace(out.String())
}

// parseModel reads (define-fun x () Int 5) entries from a Z3 model.
func parseModel(s string) map[string]string {
	m := map[string]string{}
	toks := tokenizeSexp(s)
	for i := 0; i+1 < len(toks); i++ {
		if toks[i] == "(" && toks[i+1] == "define-fun" && i+5 < len(toks) {
			name := toks[i+2]
			// skip "(" ")" sort
			j := i + 3
			if toks[j] == "(" && toks[j+1] == ")" {
				j += 2
			}
			_, j = readSexp(toks, j) // the sort, possibly (Array Int Int)
			val, _ := readSexp(toks, j)
			pv := prettyValue(val)
			if strings.ContainsAny(pv, "()") { // raw SMT ((lambda ...), as-array ...): not shown
				continue
			}
			m[name] = pv
		}
	}
	return m
}

func tokenizeSexp(s string) []string {
	var toks []string
	cur := ""
	flush := func() {
		if cur != "" {
			toks = append(toks, cur)
			cur = ""
		}
	}
	for _, c := range s {
		switch c {
		case '(', ')':
			flush()
			toks = append(toks, string(c))
		case ' ', '\n', '\t', '\r':
			flush()
		default:
			cur += string(c)
		}
	}
	flush()
	return toks
}

func readSexp(toks []string, i int) (string, int) {
	if i >= len(toks) {
		return "", i
	}
	if toks[i] != "(" {
		return toks[i], i + 1
	}
	depth := 0
	var parts []string
	for ; i < len(toks); i++ {
		parts = append(parts, toks[i])
		if toks[i] == "(" {
			depth++
		} else if toks[i] == ")" {
			depth--
			if depth == 0 {
				return strings.Join(parts, " "), i + 1
			}
		}
	}
	return strings.Join(parts, " "), i
}

func prettyValue(v string) string {
	if strings.Contains(v, ".") && !strings.Contains(v, "tgf_") { // a real
		toks := strings.Fields(strings.NewReplacer("(", " ( ", ")", " ) ").Replace(v))
		if tree, _ := parseTree(toks, 0); tree != nil {
			if r, ok := realValue(expandLets(tree, nil)); ok {
				return realText(r) // real.go
			}
		}
	}
	if strings.Contains(v, "tgf_") {
		toks := strings.Fields(strings.NewReplacer("(", " ( ", ")", " ) ").Replace(v))
		if tree, _ := parseTree(toks, 0); tree != nil {
			if s, ok := floatValue(expandLets(tree, nil)); ok { // float.go
				return s
			}
		}
	}
	if strings.Contains(v, "store") || strings.Contains(v, "as const") {
		toks := strings.Fields(strings.NewReplacer("(", " ( ", ")", " ) ").Replace(v))
		if tree, _ := parseTree(toks, 0); tree != nil {
			if s, ok := arrayValue(expandLets(tree, nil), false); ok {
				return s
			}
		}
	}
	v = strings.ReplaceAll(v, "( ", "(")
	v = strings.ReplaceAll(v, " )", ")")
	if strings.HasPrefix(v, "(- ") && strings.HasSuffix(v, ")") {
		return "-" + strings.TrimSuffix(strings.TrimPrefix(v, "(- "), ")")
	}
	return v
}

// expandLets replaces Z3's (let ((a!1 v) ...) body) in a model value by
// the body with each name replaced by its value.
func expandLets(s *sexp, env map[string]*sexp) *sexp {
	if s.list == nil {
		if v, ok := env[s.atom]; ok {
			return v
		}
		return s
	}
	if len(s.list) == 3 && s.list[0].atom == "let" && s.list[0].list == nil && s.list[1].list != nil {
		inner := map[string]*sexp{}
		for k, v := range env {
			inner[k] = v
		}
		for _, b := range s.list[1].list {
			if len(b.list) == 2 && b.list[0].list == nil {
				inner[b.list[0].atom] = expandLets(b.list[1], env) // let binds in parallel
			}
		}
		return expandLets(s.list[2], inner)
	}
	out := &sexp{list: make([]*sexp, len(s.list))}
	for i, c := range s.list {
		out.list[i] = expandLets(c, env)
	}
	return out
}

// sexp is a parsed model value: an atom or a list.
type sexp struct {
	atom string
	list []*sexp
}

func parseTree(toks []string, i int) (*sexp, int) {
	if i >= len(toks) {
		return nil, i
	}
	if toks[i] != "(" {
		return &sexp{atom: toks[i]}, i + 1
	}
	n := &sexp{list: []*sexp{}}
	i++
	for i < len(toks) && toks[i] != ")" {
		var c *sexp
		c, i = parseTree(toks, i)
		if c == nil {
			return nil, i
		}
		n.list = append(n.list, c)
	}
	return n, i + 1
}

func scalarValue(s *sexp) (string, bool) {
	if s.list == nil {
		return s.atom, true
	}
	if len(s.list) == 2 && s.list[0].atom == "-" && s.list[1].list == nil {
		return "-" + s.list[1].atom, true
	}
	return "", false
}

// cellValue is an element of an array value: a scalar, or the row of an
// array of rows (arrayValue).
func cellValue(s *sexp) (string, bool) {
	if v, ok := floatValue(s); ok {
		return v, true
	}
	if v, ok := structValue(s); ok {
		return v, true // struct.go
	}
	if v, ok := rowValue(s); ok {
		return v, true // rowsort.go
	}
	if v, ok := scalarValue(s); ok {
		return v, true
	}
	return arrayValue(s, true)
}

// arrayValue renders (store ... ((as const (Array Int Int)) d) ...) as
// [i: v, ..., others: d]. In a row of an array of rows (row), entry -1
// is left out: it holds the row's length (check/rows.go).
func arrayValue(s *sexp, row bool) (string, bool) {
	var idx []string
	vals := map[string]string{}
	for {
		if len(s.list) == 4 && s.list[0].atom == "store" {
			i, ok1 := scalarValue(s.list[2])
			v, ok2 := cellValue(s.list[3])
			if !ok1 || !ok2 {
				return "", false
			}
			if _, seen := vals[i]; !seen && (!row || i != "-1") { // outer stores win
				idx = append(idx, i)
				vals[i] = v
			}
			s = s.list[1]
			continue
		}
		if len(s.list) == 2 && len(s.list[0].list) == 3 && s.list[0].list[0].atom == "as" && s.list[0].list[1].atom == "const" {
			d, ok := cellValue(s.list[1])
			if !ok {
				return "", false
			}
			sort.Slice(idx, func(a, b int) bool {
				x, _ := strconv.Atoi(idx[a])
				y, _ := strconv.Atoi(idx[b])
				return x < y
			})
			parts := make([]string, 0, len(idx)+1)
			for _, i := range idx {
				parts = append(parts, i+": "+vals[i])
			}
			parts = append(parts, "others: "+d)
			return "[" + strings.Join(parts, ", ") + "]", true
		}
		return "", false
	}
}

// openGoal proves a goal that rounds floats under a 'forall' for fresh
// variables instead of the bound ones: the facts about a rounding are made
// per query for the terms it names (floatSupport), and no term with a
// bound variable gets them. Other goals stay as they are: opening them
// gains nothing, and changes how the solver searches.
func openGoal(vars []*Var, goal Term) ([]*Var, Term) {
	under := false
	walk(goal, func(t Term) {
		if q, ok := t.(*Quant); ok && q.All && !under {
			walk(q.Body, func(t Term) {
				if a, ok := t.(*App); ok && roundingOps[a.Op] {
					under = true
				}
			})
		}
	})
	if !under {
		return vars, goal
	}
	goal = skolem(goal, new(int)) // bitvec.go
	free := map[string]*Var{}
	FreeVars(goal, free)
	for _, v := range vars {
		delete(free, v.ID)
	}
	var fresh []*Var
	for _, v := range free {
		fresh = append(fresh, v)
	}
	sort.Slice(fresh, func(i, j int) bool { return IDLess(fresh[i].ID, fresh[j].ID) })
	return append(append([]*Var(nil), vars...), fresh...), goal
}

// roundingOps are the operations whose results are rounded.
var roundingOps = map[string]bool{"f+": true, "f-": true, "f*": true, "f/": true, "sqrt": true, "to_float": true, "to_f32": true}
