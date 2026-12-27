package check

import (
	"slices"
	"sort"
	"strings"
	"sync"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Info is what the checker learned about source positions, for tools
// such as the language server: the inferred index type of every local
// where it is bound (parameters, let, var, tuple parts, record and
// match patterns) and where it is used, with the path facts known
// there. Only CheckWithInfo fills it; Check pays nothing.
//
// Bodies are checked in parallel, so entries are added under mu.
type Info struct {
	mu sync.Mutex
	at map[diag.Pos][]*Entry
	// picks: the calls of a method name several owners share, with the
	// declaration each one runs (overload.go).
	picks []Pick
	// loops: the loop invariants the checker inferred (loopinfer.go).
	loops []*LoopFacts
	// Warnings are the diagnostics that do not fail the check (CheckWarn).
	Warnings []*diag.Error
	// audit, when set, is called once the bodies have been checked
	// without errors, with the declarations before instances (audit.go).
	audit func(c *checker, declared []*syntax.FnDecl)
	// first ends the check of a declaration at its first error.
	first bool
}

// Entry describes a local at one position.
type Entry struct {
	Pos     diag.Pos
	Name    string
	Type    string   // e.g. "int(n + 1)" or "arr(int, n)"
	Facts   []string // facts about the type's indices at this point
	Decl    string   // the declaration (an instance name like "f[int]" for generics)
	Binding bool     // bound here, rather than used
	Ghost   bool     // a 'ghost let': exists only in proofs
}

// Pick is a call of a shared method name and the method it runs.
type Pick struct {
	Call     diag.Pos // the call (for x.f(), where x starts)
	Name     string   // f as written
	Decl     diag.Pos // the method's declaration
	Spelling string   // its name in the merged program ("p.get")
}

// Picks lists the calls of shared method names the check resolved.
func (in *Info) Picks() []Pick {
	if in == nil {
		return nil
	}
	in.mu.Lock()
	defer in.mu.Unlock()
	return append([]Pick(nil), in.picks...)
}

func (in *Info) addPick(p Pick) {
	in.mu.Lock()
	defer in.mu.Unlock()
	for _, q := range in.picks {
		if q.Call == p.Call && q.Name == p.Name {
			return
		}
	}
	in.picks = append(in.picks, p)
}

// Loops lists the loops for which the checker inferred invariants, in
// source order; a loop of a generic function may have one per instance.
func (in *Info) Loops() []*LoopFacts {
	if in == nil {
		return nil
	}
	in.mu.Lock()
	defer in.mu.Unlock()
	out := append([]*LoopFacts(nil), in.loops...)
	sort.SliceStable(out, func(i, j int) bool {
		a, b := out[i], out[j]
		if a.Pos != b.Pos {
			return a.Pos.File < b.Pos.File || a.Pos.File == b.Pos.File && a.Pos.Before(b.Pos)
		}
		return a.Decl < b.Decl
	})
	return out
}

func (in *Info) addLoop(l *LoopFacts) {
	in.mu.Lock()
	defer in.mu.Unlock()
	for i, o := range in.loops {
		if o.Pos == l.Pos && slices.Equal(o.Inferred, l.Inferred) {
			if l.Decl < o.Decl { // another instance: the same one every time
				in.loops[i] = l
			}
			return
		}
	}
	in.loops = append(in.loops, l)
}

// take adds what one check of a declaration learned.
func (in *Info) take(p *Info) {
	for _, es := range p.at {
		for _, e := range es {
			in.add(e)
		}
	}
	for _, x := range p.picks {
		in.addPick(x)
	}
}

// String renders the entry as Tygin-like text: "x: int(n + 1)".
func (e *Entry) String() string {
	if e.Ghost {
		return "ghost " + e.Name + ": " + e.Type
	}
	return e.Name + ": " + e.Type
}

// records tells whether the body being checked adds to Info: the functions
// that a 'derive' stands for have no names at their positions.
func (fs *fstate) records() bool { return fs.c.info != nil && fs.sig.Decl.Derived == nil }

// CheckWithInfo is Check that also returns the position table. A
// declaration with an error has entries up to the error.
func CheckWithInfo(prog *syntax.Program, solver *static.Solver) ([]*diag.Error, *Info) {
	info := &Info{at: map[diag.Pos][]*Entry{}}
	var errs []*diag.Error
	errs, info.Warnings = diag.Split(checkProgram(prog, solver, info, Options{}))
	return errs, info
}

// BuiltinNames lists the names the checker defines itself: built-in
// functions, the built-in enums and their variants, and reserved type
// names. The language server never renames or resolves these.
func BuiltinNames() []string {
	var out []string
	for n := range builtins {
		out = append(out, n)
	}
	for n := range textPrelude {
		out = append(out, n)
	}
	for n := range preludeVariants {
		out = append(out, n)
	}
	return append(out, "conn", "listener", "udp", "process", "text", "file", "sender", "receiver", "task")
}

// At returns the entries at a position: usually one, several for the
// instances of a generic function.
func (in *Info) At(p diag.Pos) []*Entry {
	if in == nil {
		return nil
	}
	in.mu.Lock()
	defer in.mu.Unlock()
	return append([]*Entry(nil), in.at[p]...)
}

// Bindings lists the locals bound in a file ("" is the root file), in
// source order.
func (in *Info) Bindings(file string) []*Entry {
	if in == nil {
		return nil
	}
	in.mu.Lock()
	var out []*Entry
	for p, es := range in.at {
		if p.File == file && len(es) > 0 && es[0].Binding {
			out = append(out, es[0])
		}
	}
	in.mu.Unlock()
	sort.Slice(out, func(i, j int) bool { return out[i].Pos.Before(out[j].Pos) })
	return out
}

func (in *Info) add(e *Entry) {
	in.mu.Lock()
	defer in.mu.Unlock()
	for _, old := range in.at[e.Pos] {
		if old.Decl == e.Decl || (old.Type == e.Type && strings.Join(old.Facts, "") == strings.Join(e.Facts, "")) {
			return // first wins: a body may be visited more than once
		}
	}
	if len(in.at[e.Pos]) < 4 {
		in.at[e.Pos] = append(in.at[e.Pos], e)
	}
}

// recordBind notes a local bound at pos. shown is the type as inferred
// (int(n + 1)); bound is the type the binding got (int(x) with x == n + 1).
func (fs *fstate) recordBind(name string, shown, bound Ty, pos diag.Pos) {
	if !fs.records() || name == "_" || strings.Contains(name, "?") || strings.HasPrefix(name, "index of ") {
		return // 'index of x' is the hidden counter of 'for x in a'; '?' marks a name made by desugaring 'e?' (try.go)
	}
	skip := ""
	if a, ok := shown.(TyInt); ok {
		_, wasVar := a.Idx.(*static.Var)
		if b, ok := bound.(TyInt); ok && !wasVar {
			skip = static.Eq(b.Idx, a.Idx).String() // the definition itself
		}
	}
	ts := fs.c.typeText(shown)
	if strings.Contains(ts, "index of ") { // the hidden counter of 'for x in a': say only the kind
		if i := strings.Index(ts, "("); i > 0 {
			ts = ts[:i]
		}
	}
	fs.pass.info.add(&Entry{Pos: pos, Name: name, Type: ts, Facts: fs.factsAbout(skip, shown, bound),
		Decl: fs.fnName(), Binding: true})
}

// recordParam notes a parameter.
func (fs *fstate) recordParam(b *binding) {
	if !fs.records() {
		return
	}
	fs.pass.info.add(&Entry{Pos: b.pos, Name: b.name, Type: fs.c.bindingType(b), Facts: fs.factsAbout("", b.ty),
		Decl: fs.fnName(), Binding: true})
}

// recordUse notes a use of a local.
func (fs *fstate) recordUse(e *syntax.VarE, b *binding) {
	if !fs.records() || strings.Contains(e.Name, "?") || strings.HasPrefix(e.Name, "index of ") {
		return
	}
	fs.pass.info.add(&Entry{Pos: e.Pos, Name: e.Name, Type: fs.c.bindingType(b), Facts: fs.factsAbout("", b.ty),
		Decl: fs.fnName(), Ghost: b.ghost})
}

func (c *checker) bindingType(b *binding) string {
	if b.borrowed {
		return "&" + c.typeText(b.ty)
	}
	return c.typeText(b.ty)
}

const maxFacts = 6

// factsAbout lists the current path facts that mention an index of one
// of the types, short ones only.
func (fs *fstate) factsAbout(skip string, tys ...Ty) []string {
	vs := map[string]*static.Var{}
	for _, t := range tys {
		for _, term := range indexTerms(t) {
			static.FreeVars(term, vs)
		}
	}
	if len(vs) == 0 {
		return nil
	}
	var out []string
	seen := map[string]bool{skip: true}
	for _, h := range fs.hyps {
		hv := map[string]*static.Var{}
		static.FreeVars(h, hv)
		hit := false
		for id := range hv {
			if vs[id] != nil {
				hit = true
				break
			}
		}
		if !hit {
			continue
		}
		s := h.String()
		if seen[s] || len(s) > 80 || strings.Contains(s, "?") || strings.Contains(s, "index of ") {
			continue
		}
		seen[s] = true
		out = append(out, s)
		if len(out) == maxFacts {
			break
		}
	}
	return out
}

// indexTerms lists the static indices that appear in a type.
func indexTerms(t Ty) []static.Term {
	switch t := t.(type) {
	case TyInt:
		return []static.Term{t.Idx}
	case TyU64:
		return []static.Term{t.Idx}
	case TyI128:
		return []static.Term{t.Idx}
	case TyBool:
		return []static.Term{t.Idx}
	case TyFloat:
		if t.Idx != nil {
			return []static.Term{t.Idx}
		}
		return nil
	case TyArr:
		return []static.Term{t.Len}
	case TyRec:
		return t.Idx
	case TyEnum:
		return t.Idx
	case TyChan:
		if t.Count != nil {
			return []static.Term{t.Count}
		}
	case TyTup:
		var out []static.Term
		for _, e := range t.Elems {
			out = append(out, indexTerms(e)...)
		}
		return out
	}
	return nil
}
