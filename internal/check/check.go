package check

import (
	"fmt"
	"runtime"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

type checker struct {
	// overflowFiles: each file's 'overflow' header line (read-only).
	overflowFiles map[string]string
	hardened      bool // Options.Hardened
	solver        *static.Solver
	sigs          map[string]*Sig
	recs          *table[*RecDef]  // records, including instances of generic ones
	enums         *table[*EnumDef] // enums, including instances of generic ones
	variants      map[string]*VariantDef
	declared      map[string]string // every user type name: "type" or "enum"
	externs       map[string]*syntax.ExternTypeDecl
	// externFns are the names of extern fns (read-only once set).
	externFns map[string]bool
	// fnFields maps the names of record fields of function type to a
	// record declaring one (method.go; read-only).
	fnFields map[string]string
	fields   map[string]string // every record field name, the same way
	// converts maps "E1 -> E2" to the 'convert fn' '?' applies
	// (convert.go; read-only once set).
	converts map[string]*syntax.FnDecl
	generics map[string]*generic
	insts    map[string]*Sig // instances of generics, by "f[int, State]"
	pending  []*Sig          // instances whose bodies still need checking
	specs    map[string]*SpecDef
	// specInsts holds the instances of generic spec fns (genspec.go).
	specInsts sync.Map
	// Generic types, by name, and the variants of generic enums. These
	// are written before bodies are checked; instances go to enums/recs.
	genEnums    map[string]*syntax.EnumDecl
	genRecs     map[string]*syntax.TypeDecl
	genVariants map[string]*syntax.EnumDecl
	// passSums are the pass-through summaries of generic functions,
	// computed before bodies are checked (read-only afterwards).
	passSums map[string][]val
	// writeSets[f][i]: f may write the array it borrows as parameter i.
	writeSets map[string][]bool
	// dataWrites[f][i]: f may change the tracked contents of parameter i
	// (writeSets without the writes into elements, rows.go).
	dataWrites map[string][]bool
	// fieldWrites says which fields of its parameters a function may
	// write (fieldpaths.go).
	fieldWrites fieldWrites
	// elemWrites says which elements of the arrays in them (keptelems.go).
	elemWrites elemWrites
	// structSorts holds the static.Sort of each extern struct whose
	// arrays' contents are tracked (structarr.go).
	structSorts sync.Map
	// noStructSort holds the names of the records that have none.
	noStructSort sync.Map
	// groups maps a declaration index (Sig.Index) to its recursive group
	// (scc.go); computed before bodies are checked, read-only afterwards.
	groups map[int]*recGroup
	// callNodes and callEdges are the call graph the groups were made
	// from, kept for the calls of declared operators, which are found
	// while bodies are checked (under mu) and recorded in opCalls
	// (operators.go).
	callNodes []string
	callEdges map[string][]string
	ops       operators
	opCalls   []opCall
	// specsReady is set once spec fns are elaborated; record invariants
	// (which may use them) elaborated before that wait in lateInv.
	specsReady bool
	lateInv    []*RecDef
	// implsReady is set once the impls are registered (traits.go). Types
	// and spec fns are elaborated before that: what they need of an impl
	// waits in lateImpls (needImpls).
	implsReady bool
	lateImpls  []func()
	counter    atomic.Int64
	// mu guards sigs, insts and pending once bodies are checked in parallel.
	mu sync.RWMutex
	// info, when set, records the types of locals for tools (info.go).
	info *Info
	// Traits (traits.go): written before bodies are checked, read-only
	// afterwards. methodOf maps a method to its trait; impls maps a
	// trait and a type to its impl; implFor maps an impl method to its
	// type, implSpec to the trait's method at that type (also written,
	// under mu, for instances of generic impls). genImpls are the
	// generic impls of each trait; defaultCopies maps an impl method
	// copied from a trait's default body to that trait.
	traits        map[string]*traitDef
	methodOf      map[string]string
	impls         map[string]map[string]*implDef
	implFor       map[string]syntax.TypeExpr
	implSpec      map[string]*Sig
	genImpls      map[string][]*genImpl
	assocImpls    map[string][]*assocImpl // impls' associated types (assoc.go)
	defaultCopies map[string]string
	// hashTrait and hashName name the standard Hash trait and its method
	// (hashspec.go), "" when the program has none.
	hashTrait, hashName string
	// fnWants maps the key of every function type met so far to one
	// TyFn of that type, so an expected type can travel as a want key
	// (fnval.go).
	fnWants sync.Map
	// dynLayouts are the method tables of trait objects, by trait,
	// made on first use under dynMu (dyn.go).
	dynMu      sync.Mutex
	dynLayouts map[string][]dynEntry
}

// Jobs is how many declarations are checked at once (0: one per CPU).
var Jobs int

func (c *checker) sig(name string) (*Sig, bool) {
	c.mu.RLock()
	defer c.mu.RUnlock()
	s, ok := c.sigs[name]
	return s, ok
}

// parallel runs check(i) for i in [0, n) on Jobs workers and returns
// the errors of each, in order.
func parallel(n int, check func(i int) []*diag.Error) [][]*diag.Error {
	errs := make([][]*diag.Error, n)
	jobs := Jobs
	if jobs <= 0 {
		jobs = runtime.NumCPU()
	}
	next := make(chan int)
	var wg sync.WaitGroup
	for w := 0; w < jobs; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := range next {
				func() {
					defer func() {
						if r := recover(); r != nil {
							fl, ok := r.(fail)
							if !ok {
								panic(r)
							}
							errs[i] = append(errs[i], fl.err)
						}
					}()
					errs[i] = check(i)
				}()
			}
		}()
	}
	for i := 0; i < n; i++ {
		next <- i
	}
	close(next)
	wg.Wait()
	return errs
}

var builtins = map[string]bool{
	"len": true, "arr_new": true, "replace": true, "free": true, "print": true, "println": true, "read_int": true, "read_byte": true,
	"channel": true, "send": true, "recv": true, "clone": true, "close": true, "sleep_ms": true,
	"join": true, "yield_now": true,
}

// Check type-checks a program. It returns all diagnostics found. In a
// body, a failed proof obligation is reported and then assumed, so
// checking goes on (up to MaxErrors per declaration); any other error
// ends the declaration.
func Check(prog *syntax.Program, solver *static.Solver) []*diag.Error {
	errs, _ := CheckWarn(prog, solver)
	return errs
}

// CheckWarn is Check that also returns the warnings (overflow proofs
// that failed in warn mode, see CheckOverflow; contracts that can never
// hold, vacuous.go). Warnings do not make a
// program wrong.
func CheckWarn(prog *syntax.Program, solver *static.Solver) (errs, warns []*diag.Error) {
	return CheckWith(prog, solver, Options{})
}

// Options change how a program is checked.
type Options struct {
	// Hardened (the --hardened flag) marks what guards memory for a test
	// at run time although it is proved (gradual.go: proveGuard). It
	// changes the C code only, never which programs are accepted.
	Hardened bool
}

// CheckWith is CheckWarn with options.
func CheckWith(prog *syntax.Program, solver *static.Solver, o Options) (errs, warns []*diag.Error) {
	return diag.Split(checkProgram(prog, solver, nil, o))
}

func checkProgram(prog *syntax.Program, solver *static.Solver, info *Info, o Options) []*diag.Error {
	ovf := prog.OverflowFiles
	if ovf == nil && prog.Overflow != "" {
		ovf = map[string]string{"": prog.Overflow} // a single parsed file, not loaded
	}
	c := &checker{hardened: o.Hardened, overflowFiles: ovf, solver: solver, info: info, sigs: map[string]*Sig{}, recs: newTable[*RecDef](),
		enums: newTable[*EnumDef](), genEnums: map[string]*syntax.EnumDecl{}, genRecs: map[string]*syntax.TypeDecl{},
		genVariants: map[string]*syntax.EnumDecl{}, variants: map[string]*VariantDef{}, declared: map[string]string{},
		externs: map[string]*syntax.ExternTypeDecl{}, generics: map[string]*generic{}, insts: map[string]*Sig{}, specs: map[string]*SpecDef{},
		traits: map[string]*traitDef{}, methodOf: map[string]string{}, impls: map[string]map[string]*implDef{},
		implFor: map[string]syntax.TypeExpr{}, implSpec: map[string]*Sig{}, genImpls: map[string][]*genImpl{},
		defaultCopies: map[string]string{}, dynLayouts: map[string][]dynEntry{}}
	var errs []*diag.Error
	c.fnFields, errs = desugarMethods(prog) // method.go: x.f(a) becomes f(x, a), T.m(a) m[Self = T](a)
	c.fields = fieldNames(prog, false)
	if err := addTextPrelude(prog); err != nil { // text.go: line, opened, maybe_int, result, option
		return []*diag.Error{err}
	}
	guard := func(f func()) {
		defer func() {
			if r := recover(); r != nil {
				if fl, ok := r.(fail); ok {
					// A trait's signature is elaborated for every impl
					// that copies a default: report its error once.
					for _, e := range errs {
						if e.Pos == fl.err.Pos && e.Msg == fl.err.Msg {
							return
						}
					}
					errs = append(errs, fl.err)
					return
				}
				panic(r)
			}
		}()
		f()
	}
	if expandConsts(prog, guard); len(errs) > 0 { // consts.go: literals in place of constants
		return errs
	}
	if expandDerives(prog, guard); len(errs) > 0 { // derive.go: the impls that 'derive' stands for
		return errs
	}
	desugarTry(prog)                                 // try.go: 'e?' becomes a match
	errs = append(errs, c.registerConverts(prog)...) // convert.go
	for _, ed := range prog.Enums {
		guard(func() { noBoundName(ed.Name, ed.Pos) }) // bounds.go
		if c.declared[ed.Name] == "" {
			c.declared[ed.Name] = "enum"
		}
	}
	for _, td := range prog.Types {
		guard(func() { noBoundName(td.Name, td.Pos) })
		if c.declared[td.Name] == "" {
			c.declared[td.Name] = "type"
		}
	}
	c.registerTraits(prog, guard) // traits.go
	c.registerAssoc(prog, guard)  // assoc.go
	c.checkProjections(prog, guard)
	c.hashName = c.stdHashMethod() // hashspec.go
	if c.hashName != "" {
		c.hashTrait = c.methodOf[c.hashName]
	}
	guard(func() { c.registerExterns(prog) }) // ffi.go
	guard(func() { c.registerGenericTypes(prog) })
	if len(errs) > 0 {
		return errs
	}
	// Enums and records, as one group: they may refer to each other.
	if !c.elabTypes(prog, func(f func()) bool { n := len(errs); guard(f); return len(errs) == n }) {
		return errs
	}
	// Spec fns next, in order: their bodies may use earlier specs, and
	// every signature may use any of them.
	for _, d := range prog.Decls {
		if d.Kind != syntax.KSpec {
			continue
		}
		guard(func() {
			if builtins[d.Name] || c.variants[d.Name] != nil || c.specs[d.Name] != nil {
				errf(d.Pos, "'%s' is already defined", d.Name)
			}
			if d.Owner != "" {
				errf(d.Pos, "a 'spec fn' cannot be inside 'impl'")
			}
			c.contractFields(d)
			c.specs[d.Name] = c.elabSpec(d, len(c.specs))
		})
	}
	if len(errs) > 0 {
		return errs
	}
	c.specsReady = true
	for _, def := range c.lateInv {
		guard(func() { c.recInv(def) })
	}
	c.lateInv = nil
	if len(errs) > 0 {
		return errs
	}
	c.registerTraitMethods(guard) // traits.go
	c.registerImpls(prog, guard)
	c.implsReady = true
	for _, f := range c.lateImpls {
		guard(f)
	}
	c.lateImpls = nil
	c.checkImplBindings(guard) // assoc.go
	if len(errs) > 0 {
		return errs
	}
	c.markParamIters(prog)                         // forin.go
	c.writeSets = computeWrites(prog.Decls, false) // after impls get their names
	c.dataWrites = computeWrites(prog.Decls, true)
	c.fieldWrites = computeFieldWrites(prog.Decls, c.writeSets)
	c.elemWrites = computeElemWrites(prog.Decls, c.writeSets)
	var clauseErrs []*diag.Error
	for i, d := range prog.Decls {
		if d.Kind == syntax.KSpec {
			continue
		}
		guard(func() {
			if d.For != nil && len(d.TypeParams) > 0 {
				return // a method of a generic impl (traits.go): instantiated per type
			}
			if c.specs[d.Name] != nil {
				errf(d.Pos, "'%s' is already defined as a 'spec fn'", d.Name)
			}
			c.contractFields(d) // fieldvis.go: private fields in the contract
			if d.Owner != "" && d.For == nil {
				if _, ok := c.recs.get(d.Owner); !ok && c.genRecs[d.Owner] == nil {
					errf(d.Pos, "'impl %s': no such type", d.Owner)
				}
			}
			if d.Name == "unit" {
				throw(diag.Errorf(d.Pos, "'unit' is a type name and cannot name a function").
					Note("it is fine as a parameter or variable name; pick another name for the function"))
			}
			if builtins[d.Name] {
				hint := "a name that says what it does"
				if d.Owner != "" {
					hint = fmt.Sprintf("'%s_%s'", d.Name, d.Owner)
				}
				if d.Extern {
					hint = fmt.Sprintf("'c_%s', bound to the C symbol: extern fn c_%s(...) = \"%s\"", d.Name, d.Name, d.CSym)
				}
				throw(diag.Errorf(d.Pos, "'%s' is a built-in and cannot be redefined", d.Name).
					Note("built-in names (free, len, close, send, recv, slice, replace, print, ...) are reserved; pick another, such as %s", hint))
			}
			if v := c.variants[d.Name]; v != nil {
				errf(d.Pos, "'%s' is already a variant of enum '%s'", d.Name, v.Enum.Name)
			}
			if prev, dup := c.sigs[d.Name]; dup {
				throw(diag.Errorf(d.Pos, "'%s' is defined twice", d.Name).
					Note("first definition at %s", lineRef(d.Pos, prev.Decl.Pos)))
			}
			if prev, dup := c.generics[d.Name]; dup {
				throw(diag.Errorf(d.Pos, "'%s' is defined twice", d.Name).
					Note("first definition at %s", lineRef(d.Pos, prev.decl.Pos)))
			}
			if d.Extern {
				c.checkExtern(d) // ffi.go
			}
			if d.Test {
				c.checkTestDecl(d) // testing.go
			}
			if len(d.TypeParams) > 0 {
				c.registerGeneric(d, i)
				return
			}
			sig := c.elabSigPartial(d, i)
			c.sigs[d.Name] = sig
			if sig.Partial != nil {
				for _, e := range sig.Partial.errs {
					if !hasDiag(clauseErrs, e) {
						clauseErrs = append(clauseErrs, e)
					}
				}
			}
		})
	}
	c.implSpecs(prog, guard) // traits.go
	if len(errs) > 0 {
		return append(errs, clauseErrs...)
	}
	// An error in a clause drops only that clause (Sig.Partial): bodies
	// and callers are still checked.
	errs = append(errs, clauseErrs...)
	c.registerOperators(prog, guard) // operators.go
	errs = append(errs, c.buildGroups(prog)...)
	declared := prog.Decls                   // without instances: Sig.Index is an index of it
	c.hashAgreement(prog, prog.Decls, guard) // hashagree.go: equal keys hash alike
	c.passSums = c.passSummaries()
	// A bounded generic is checked once against its bounds (bounds.go):
	// its archetype instance is queued like any instance.
	for _, d := range prog.Decls {
		if g := c.generics[d.Name]; g != nil && g.decl == d && bounded(d) {
			guard(func() { c.instantiateAs(g, c.archetypes(g), d.Pos, nil, true) })
		}
	}
	// So are default methods and generic impls (traits.go).
	c.checkDefaults(guard)
	c.checkGenericImpls(guard)
	// Bodies are independent: check them in parallel, reporting errors
	// in declaration order.
	var todo []*Sig
	for _, d := range prog.Decls {
		if len(d.TypeParams) == 0 && d.Kind != syntax.KSpec {
			todo = append(todo, c.sigs[d.Name])
		}
	}
	// Errors in an impl's copy of a trait's default method are dropped
	// when the default's own check (against the trait) found the same.
	var copies []*diag.Error
	for i, es := range parallel(len(todo), func(i int) []*diag.Error { return c.checkDecl(todo[i]) }) {
		if tr := c.defaultCopies[todo[i].Decl.Name]; tr != "" {
			for _, e := range es {
				copies = append(copies, c.noteDefault(todo[i].Decl, tr, e))
			}
			continue
		}
		errs = append(errs, es...)
	}
	// Check instances of generics, in rounds: checking one may queue more.
	// Each becomes an ordinary declaration for the code generator.
	// Instances that only check bounded generics (Sig.Arch) are not
	// compiled, and the errors they find are not repeated by the
	// concrete instances.
	type found struct {
		err  *diag.Error
		arch bool
	}
	var inst []found
	for _, e := range copies {
		inst = append(inst, found{e, false})
	}
	archSeen := map[string]bool{}
	// An archetype error stands for every instance: a concrete instance's
	// error at the same place is the same mistake, seen at one type.
	errKey := func(e *diag.Error) string { return e.Pos.File + "\x00" + e.Pos.String() }
	for len(c.pending) > 0 {
		round := c.pending
		c.pending = nil
		sort.Slice(round, func(i, j int) bool { return round[i].Decl.Name < round[j].Decl.Name })
		for i, es := range parallel(len(round), func(i int) []*diag.Error {
			es := c.checkDecl(round[i])
			for _, e := range es {
				if round[i].ArchRoot {
					archClean(e)
				} else {
					noteInstance(round[i].Decl, e)
				}
			}
			return es
		}) {
			for _, e := range es {
				if round[i].Arch {
					archSeen[errKey(e)] = true
				}
				inst = append(inst, found{e, round[i].Arch})
			}
		}
		for _, s := range round {
			// A trait method's template instantiated at a trait object
			// (dyn.go) has no body: its calls go through the table.
			if !s.Arch && !(s.Decl.Body == nil && s.Decl.Trait != "" && s.Decl.For == nil) {
				prog.Decls = append(prog.Decls, s.Decl)
			}
		}
	}
	// The instances of a generic that grows without end (generic.go) repeat
	// its errors, up to hundreds of times: one at each place is enough.
	grows := slices.ContainsFunc(inst, func(f found) bool { return strings.HasSuffix(f.err.Msg, growingMsg) })
	for _, f := range inst {
		if grows && hasDiag(errs, f.err) {
			continue
		}
		if f.arch || !archSeen[errKey(f.err)] {
			errs = append(errs, f.err)
		}
	}
	errs = append(errs, c.operatorCycles(declared)...)
	c.hashOperators(prog, declared, guard)       // hashagree.go
	errs = append(errs, c.vacuousContracts()...) // vacuous.go
	if hard, _ := diag.Split(errs); len(hard) == 0 {
		errs = append(errs, c.parallelEffects(prog)...) // effects.go
		if info != nil && info.audit != nil {
			info.audit(c, declared) // audit.go
		}
	}
	// Instances of generic types become ordinary declarations too (the
	// C generator orders them by dependency).
	for _, k := range c.enums.keys() {
		if def := c.enums.at(k); def.Generic != "" && !isArch(k) {
			prog.Enums = append(prog.Enums, def.Decl)
		}
	}
	for _, k := range c.recs.keys() {
		if def := c.recs.at(k); def.Generic != "" && !isArch(k) {
			prog.Types = append(prog.Types, def.Decl)
		}
	}
	if m, ok := c.sigs["main"]; !ok {
		errs = append(errs, diag.Errorf(diag.Pos{Line: 1, Col: 1}, "program has no 'fn main()'"))
	} else if m.Decl.Kind != syntax.KFn || len(m.Params) != 0 {
		errs = append(errs, diag.Errorf(m.Decl.Pos, "'main' must be a function with no parameters"))
	} else if _, ok := m.RetTy.(TyUnit); !ok || len(m.Hyps) > 0 {
		errs = append(errs, diag.Errorf(m.Decl.Pos, "'main' must return unit and have no 'requires'"))
	}
	return errs
}

// hasDiag reports whether errs has an error with e's position and message.
func hasDiag(errs []*diag.Error, e *diag.Error) bool {
	for _, x := range errs {
		if x.Pos == e.Pos && x.Msg == e.Msg {
			return true
		}
	}
	return false
}

// ---- per-function state ----

type binding struct {
	name        string
	ty          Ty // for a 'var', its current value's type
	borrowed    bool
	pos         diag.Pos
	mutable     bool         // declared with 'var'
	nat         *syntax.TNat // a 'var' annotated nat (stays >= 0) or u8, i32, ... (stays in range)
	natInferred bool         // nat is the initial value's fixed-width type, not an annotation
	view        bool         // a payload bound by a borrowed 'match': read-only
	counter     bool         // the counter of a 'for' loop: immutable, stepped by the loop
	captured    bool         // a closure's copy of a local of the enclosing function (closure.go)
	ghost       bool         // bound by 'ghost let': a static value, only for erased code (spec.go)

	// lent: borrowed from a '&' parameter (directly, through fields
	// bound by matching it, or by a 'var' stepping through it), so the
	// value outlives every local of the call.
	lent bool
	// loan: for a lent binding that points into a value owned by a
	// local, that local (the list a 'for x in l' loop walks, forin.go):
	// the binding is valid only while the loop runs, so it may not flow
	// into a borrowing 'var' that lives longer. nil: lent for the call.
	loan *binding
	// of: for a borrowed local ('let t = &place;', localborrow.go), the
	// variable the place starts from, which may not change while t is in
	// scope; ofText is the place as written.
	of     *binding
	ofText string
	// src: for a value that the program has not named (try.go), the
	// expression that it is.
	src string
}

func (b *binding) linear() bool {
	return isLinear(b.ty) && !b.borrowed
}

type scope struct {
	name string
	b    *binding
	up   *scope
}

type fstate struct {
	c *checker
	// deferring is the 'defer' whose copy is being checked (defer.go).
	deferring *syntax.DeferS
	// deferRun is the same, with the borrows it ended (defer.go).
	deferRun *deferRun
	// deferUses are the places where deferred copies use values, by
	// the position of the use (defer.go), to explain joins.
	deferUses map[diag.Pos]*syntax.DeferS
	// warning makes the next failed proof a warning (noOverflow).
	warning bool
	// wrapping marks the u64 operators under a wrap_u64 that C computes
	// modulo 2^64: they are not checked for overflow (u64.go).
	wrapping map[*syntax.BinE]bool
	// widening holds the arguments of the enclosing to_i128 calls
	// (i128.go), for a note on their overflow.
	widening []syntax.Expr
	// known are the types of operands that were checked already, taken
	// out when the call an operator stands for (opCall) infers its
	// arguments (operators.go).
	known  map[syntax.Expr]Ty
	opCall *syntax.CallE
	// placeOK is a field or element expression that may be linear
	// because it is only looked at (placeArg, structural.go).
	placeOK syntax.Expr
	// tempOK is the value or the variable of a '?' that may be a temporary
	// where it is borrowed next (temp.go).
	tempOK syntax.Expr
	// want is the enum instance a value is expected to have ("" if
	// unknown), so a bare None of a generic enum can find its type.
	want string
	// wantIdx are the expected indices of a want enum, where known (nil
	// entries: unknown), for constructors (constructPre).
	wantIdx []static.Term
	// wantParts are the expectations of a tuple's parts, where a tuple
	// is expected (expect).
	wantParts []expect
	// wantArg is the expected type as a type argument (nil: unknown),
	// so a static trait method's Self can come from it (expect.arg).
	wantArg syntax.TypeExpr
	wantTy  func() Ty // the whole expected type (stop.go)
	// spawning is set while the call of a 'spawn' statement is checked.
	spawning bool
	// spawnCall is the call of a 'spawn f(x)' expression while it is
	// checked as a call (task.go).
	spawnCall *syntax.CallE
	sig       *Sig
	vars      []*static.Var
	hyps      []static.Term
	// follows says which contents a loop or a call that wrote some, now the
	// variable of this ID, found there (kept.go).
	follows  map[string]static.Term
	scope    *scope
	ghost    bool
	consumed map[*binding]diag.Pos
	// operandAssigns: whether an operand in the body assigns a var (held.go):
	// 0 not looked yet, 1 no, 2 yes.
	operandAssigns int
	assigns        int        // counts assignments to 'var's, to spot them where they are not allowed
	wrote          []*binding // the values whose array contents were written, in order (directly, through fields or by calls)
	// elemReads is the record type of the last read of each array
	// element used as a place 'a[i].f' (fieldPlace): a call that writes
	// an array inside it re-proves the element's invariant (writtenArgs).
	elemReads map[*syntax.IndexE]TyRec
	// rowIdx is the index of the last read of each row a[i] of an array
	// whose rows' contents are tracked (rows.go): a write into the row,
	// or a call that writes it, stores the new row at that index.
	rowIdx map[*syntax.IndexE]static.Term
	// viewAt are the ranges lent in place as a[i..j] (view.go).
	viewAt map[*syntax.SliceE]viewRange
	erased int // > 0 inside code that is erased (asserts, lemma arguments)
	// loop is the innermost loop being checked (nil outside loops).
	loop *loopCtx
	// dead is set after a 'break', a 'continue' or an early return
	// (ReturnS), and after an abort, todo or exit (stop.go): the rest of
	// the path never runs (its facts include false).
	dead deadKind
	// params are the function's parameters, for an early return.
	params []*binding
	// early is the position of the '?' whose early return is checked.
	early diag.Pos
	// returned is the type of the value whose contract is being checked
	// (checkReturn).
	returned Ty
	// refilled is where each var array last got a new array.
	refilled map[*binding]diag.Pos
	// births say where the variables in vars were made (goal.go).
	births []birth
	// errs are the errors so far. A failed proof obligation was assumed
	// afterwards, so later errors hold "if the earlier ones are fixed";
	// after a structural error checking went on from a poisoned state
	// (recover.go).
	errs []*diag.Error
	// Error recovery (recover.go): linear values an error may have used
	// up, poison variables (by ID), unknown names already reported, and a
	// counter that moves whenever a poisoned value is touched.
	lenient map[*binding]bool
	poison  map[string]bool
	unknown map[string]bool
	taint   int
	// explains holds notes for vars the user never wrote and that have
	// no readable name (by var ID); see fs.explain.
	explains map[string]string
	// Gradual verification (gradual.go): checked is set in a checked or
	// trusted fn (failed index, divisor and match proofs become runtime
	// checks); trusted in a trusted fn, whose own contract (result type
	// indices and 'ensures', checked while contract is set) is not proved.
	checked, trusted bool
	contract         bool
	// clo is set in the body of a closure: names not bound in it are
	// looked up in the enclosing function and captured (closure.go).
	clo *closureCtx
	// par is the parallel loop whose body is being checked (parallel.go).
	par *parCtx
	// pass is the check of the whole declaration this is part of.
	pass *declPass
}

// MaxErrors caps the errors reported for one declaration.
const MaxErrors = 10

// tooMany stops checking a declaration that reached MaxErrors.
type tooMany struct{}

// CheckOverflow makes every runtime +, -, *, / and % prove that its
// result fits in int64 and reports failures as errors in every file,
// whatever its header says (the --check-overflow mode). NoCheckOverflow
// turns the checks off in every file (--no-check-overflow), and
// WarnOverflow reports failures as warnings in every file
// (--warn-overflow). With none of them, a file's own 'overflow
// off|warn|check' header line decides, and a file without one is in
// check mode: a failed proof is an error.
var CheckOverflow, NoCheckOverflow, WarnOverflow bool

type overflowMode int

const (
	overflowWarn overflowMode = iota
	overflowError
	overflowOff
)

// overflowModeAt is the mode for an operation in the file of pos.
func (c *checker) overflowModeAt(pos diag.Pos) overflowMode {
	switch {
	case CheckOverflow:
		return overflowError
	case NoCheckOverflow:
		return overflowOff
	case WarnOverflow:
		return overflowWarn
	}
	switch c.overflowFiles[pos.File] {
	case "off":
		return overflowOff
	case "warn":
		return overflowWarn
	}
	return overflowError
}

const (
	minInt64 = -1 << 63
	maxInt64 = 1<<63 - 1
)

func inInt64(t static.Term) static.Term {
	return static.And(static.Bin(">=", t, static.Int(minInt64)), static.Bin("<=", t, static.Int(maxInt64)))
}

// noOverflow proves, unless overflow checking is off where the
// operation is, that result fits in int64. Operands are runtime values, so they are in range already.
// In a checked or trusted fn a failed proof (when overflow is an error
// there) sets *flag instead, and the C code tests the operation
// (gradual.go: proveOverflow).
func (fs *fstate) noOverflow(pos diag.Pos, op string, flag *bool, result static.Term, operands ...static.Term) {
	fs.overflowGoal(pos, op, flag, inInt64(result), result, operands...)
}

// divNoOverflow is noOverflow for l / r and l % r. The range of a quotient
// is hard for the solver when r is unknown, but MinInt64 / -1 is the only
// one that does not fit (and C makes MinInt64 % -1 undefined too).
func (fs *fstate) divNoOverflow(pos diag.Pos, op string, flag *bool, l, r static.Term) {
	fs.overflowGoal(pos, op, flag, static.Or(static.Bin("distinct", l, static.Int(minInt64)), static.Bin("distinct", r, static.Int(-1))),
		TruncDiv(l, r), l, r)
}

// overflowGoal is noOverflow with a goal that says for these operands that
// result fits.
func (fs *fstate) overflowGoal(pos diag.Pos, op string, flag *bool, goal, result static.Term, operands ...static.Term) {
	if fs.ghost || fs.erased > 0 {
		return
	}
	mode := fs.c.overflowModeAt(pos)
	if mode == overflowOff {
		return
	}
	mark := len(fs.hyps)
	for _, o := range operands {
		fs.assume(inInt64(o))
	}
	fix := fs.boundNote(mode, flag)
	if n := fs.widenNote(pos); n != "" {
		fix = n // i128.go
	}
	fs.assumeRuntimeInts()
	msg := fmt.Sprintf("this '%s' may overflow int64", op)
	if mode == overflowWarn {
		fs.warning = true
		fs.prove(goal, pos, msg,
			"every runtime result should fit in [-2^63, 2^63 - 1]; this is a warning only because of 'overflow warn' (or --warn-overflow)",
			fix)
		fs.warning = false
	} else {
		fs.proveOverflow(goal, pos, msg, flag,
			"every runtime result must fit in [-2^63, 2^63 - 1]",
			fix)
	}
	fs.hyps = fs.hyps[:mark]
	fs.assume(inInt64(result)) // a checked result is a runtime value from now on
}

// boundNote is the advice for an operation whose result may be out of
// range. A checked fn (flag: where the C code can record the test) helps
// only where a failed proof is an error (gradual.go).
func (fs *fstate) boundNote(mode overflowMode, flag *bool) string {
	fix := "bound the operands with 'requires', an 'if' or, for what a loop computes, an invariant (for a sum: s <= 1000 * i)"
	if d := fs.sig.Decl; mode == overflowError && flag != nil && !d.Checked && !d.Trusted {
		fix += "; or let a 'checked fn' test the result at run time"
	}
	return fix
}

// assumeRuntimeInts assumes that every int and array length bound to a
// name is in the int64 range: it is (or was) a runtime value.
// Static-only indices are not, and neither are ghosts, which may be any
// integers.
func (fs *fstate) assumeRuntimeInts() {
	for s := fs.scope; s != nil; s = s.up {
		if s.b.ghost {
			continue
		}
		for _, t := range runtimeInts(fs.c, s.b.ty) {
			fs.assume(inInt64(t))
		}
	}
}

// runtimeInts lists the index terms of a value's runtime ints: an int,
// an array's length, and a record's int fields.
func runtimeInts(c *checker, t Ty) []static.Term {
	switch t := t.(type) {
	case TyInt:
		return []static.Term{t.Idx}
	case TyArr:
		return []static.Term{t.Len}
	case TyRec:
		def := c.recs.at(t.Name)
		m := def.inst(t.Idx)
		var out []static.Term
		for _, f := range def.Fields {
			if fi, ok := f.Ty.(TyInt); ok && len(f.Holes) == 0 {
				out = append(out, static.Subst(fi.Idx, m))
			}
		}
		return out
	}
	return nil
}

func (fs *fstate) fresh(display string, s static.Sort) *static.Var {
	v := fs.c.freshVar(display, s)
	fs.vars = append(fs.vars, v)
	return v
}

func (fs *fstate) assume(t static.Term) {
	if b, ok := t.(static.BoolC); ok && b.V {
		return
	}
	fs.hyps = append(fs.hyps, t)
}

func (fs *fstate) bind(name string, ty Ty, borrowed bool, pos diag.Pos) *binding {
	if f, ok := ty.(TyFloat); ok && f.Idx == nil {
		ty = fs.someFloat(name, f.W32) // a name stands for one value
	}
	b := &binding{name: name, ty: ty, borrowed: borrowed, pos: pos}
	fs.scope = &scope{name: name, b: b, up: fs.scope}
	return b
}

func (fs *fstate) lookupBinding(name string) *binding {
	for s := fs.scope; s != nil; s = s.up {
		if s.name == name {
			return s.b
		}
	}
	if fs.clo != nil {
		return fs.clo.capture(fs, name)
	}
	return nil
}

func (fs *fstate) look(name string) (sym, bool) {
	if name == boolIntKey {
		return sym{}, fs.sig != nil && inInstanceOf(fs.sig.Decl) // boolint.go
	}
	if b := fs.lookupBinding(name); b != nil {
		switch t := b.ty.(type) {
		case TyInt:
			return sym{term: t.Idx}, true
		case TyU64:
			return sym{term: t.Idx}, true
		case TyI128:
			return sym{term: t.Idx}, true
		case TyBool:
			return sym{term: t.Idx}, true
		case TyFloat:
			if t.Idx != nil {
				return sym{term: t.Idx}, true
			}
			return sym{other: floatName(t.W32)}, true
		case TyArr:
			return fs.c.rowSym(t.Elem, sym{arrLen: t.Len, arrData: t.Data, opaque: t.Data == nil}), true
		case TyData:
			if t.Len != nil { // a seq: len(s) and s[i..j] know its length
				return sym{arrData: t.Idx, arrLen: t.Len}, true
			}
			return dataSym(t.Idx), true
		case TyEnum:
			return fs.c.enumSym(t), true
		case TyChan:
			if t.Count != nil {
				return sym{chanLeft: t.Count}, true
			}
			return sym{other: tyString(b.ty)}, true
		case TyRec:
			return fs.c.recSym(t), true
		case TyTup:
			return fs.c.tupSym(t), true
		case TyStr:
			return strSym, true
		case TyErr:
			// Its 'let' failed. (An int: where a bool is wanted, the error
			// that follows is dropped as a consequence.)
			fs.taint++
			return sym{term: fs.poisonVar(static.SInt)}, true
		default:
			return sym{other: tyString(b.ty)}, true
		}
	}
	if v, ok := fs.sig.Names[name]; ok {
		return sym{term: v}, true
	}
	if p, ok := strings.CutPrefix(name, "old "); ok {
		if fs.par != nil {
			return fs.oldSym(p) // parallel.go
		}
		for _, ps := range fs.sig.Params {
			if a, isArr := ps.Ty.(TyArr); isArr && ps.Name == p && ps.Borrow {
				return fs.c.rowSym(a.Elem, sym{arrData: a.Data, opaque: a.Data == nil}), true // the contents on entry
			}
			if r, isRec := ps.Ty.(TyRec); isRec && ps.Name == p && ps.Borrow {
				return fs.c.recParamSym(r), true
			}
		}
		return sym{}, false
	}
	return fs.c.constSym(name)
}

// prove discharges goal under the current path facts, or records an
// error with a readable message and a counterexample. It reports
// whether the goal was proved; a failed goal is assumed afterwards
// unless that contradicts the facts.
func (fs *fstate) prove(goal static.Term, pos diag.Pos, msg string, notes ...string) bool {
	return fs.proveWhy(goal, pos, msg, nil, notes...)
}

// failure tells a proof that failed more about why, in user terms:
// shown replaces the goal in the "cannot prove" note (if not ""), and
// explain, given the counterexample (nil if the solver gave up), adds
// notes after it.
type failure struct {
	shown   string
	explain func(model map[string]string) []string
}

// proveWhy is prove with a failure to explain a failed goal (may be nil).
func (fs *fstate) proveWhy(goal static.Term, pos diag.Pos, msg string, why *failure, notes ...string) bool {
	if fs.trusted && fs.contract {
		return false // a trusted fn's own contract: not proved, not reported, trusted by callers
	}
	if fs.pass.search {
		return true // a pass that only looks for loop invariants (loopinfer.go)
	}
	r, model, err := fs.solve(goal, pos, msg) // stability.go
	if err != nil {
		throw(diag.Errorf(pos, "SMT solver error: %v", err))
	}
	if r == static.Valid {
		return true
	}
	if r == static.Canceled {
		return false // the check is abandoned: nothing to report
	}
	if fs.dependsOnPoison(goal) {
		return false // about a value whose checking failed: not meaningful
	}
	ren, versions := fs.apart(goal) // goal.go
	if len(ren) > 0 {
		goal = static.Subst(goal, ren)
	}
	e := diag.Errorf(pos, "%s", msg)
	e.Warning, e.Overflow = fs.warning, fs.warning
	for _, n := range notes {
		e.Note("%s", n)
	}
	if b, ok := goal.(static.BoolC); !ok || b.V {
		if why != nil && why.shown != "" {
			e.SetGoal(why.shown)
		} else {
			e.SetGoal(goal.String())
			if n := openedNote(goal); n != "" {
				e.Note("%s", n)
			}
		}
		for _, n := range versions {
			e.Note("%s", n)
		}
		for _, n := range fs.explainNotes(goal) {
			e.Note("%s", n)
		}
	}
	if _, ok := model[static.BitsRange]; ok && r == static.Invalid {
		e.Note("%s", bitsRangeNote)
	} else if r == static.Invalid {
		if cx := formatModel(goal, model); len(cx) > 0 {
			_, partial := model[static.PartialModel]
			e.SetCounterexample(cx, partial)
			if _, uf := model[static.SliceModel]; uf {
				e.Note("an uninterpreted spec fn of a slice (mset(a[i..j], n)) is known only through the facts and lemma calls about it: these values may break only what a lemma call about the slice (mset_swap, mset_store) would state")
			}
		}
	}
	if r == static.Invalid {
		nanNote(e, goal, model) // samevalue.go
	}
	if why != nil && why.explain != nil {
		var m map[string]string
		if r == static.Invalid {
			m = model
		}
		for _, n := range why.explain(m) {
			e.Note("%s", n)
		}
	}
	switch r {
	case static.Invalid:
		e.Verdict = diag.Refuted
	case static.Timeout:
		e.Verdict = diag.Timeout
		e.Note("the solver ran out of time (%gs) without an answer: the goal may hold, but it is too hard as stated", float64(fs.c.solver.TimeoutMs)/1000)
		e.Note("break it into steps the solver can take one at a time: 'assert' the intermediate facts, call a lemma for the hard part, or state a 'forall' only over the range you use")
	case static.Unknown:
		e.Verdict = diag.Unknown
		if static.MentionsSlice(goal) {
			e.Note("the solver gave up without a counterexample: it finds none for an uninterpreted spec fn of a slice (mset(a[i..j], n)); check the lemma calls about the slice and their arguments")
		} else {
			e.Note("the solver gave up without a counterexample (quantifiers or nonlinear arithmetic it cannot decide); an 'assert' or a lemma call may help")
		}
	}
	if n := gradualNote(fs.sig.Decl); n != "" {
		e.Note("%s", n)
	}
	e.Goal = shorten(e.Goal)
	for i, n := range e.Notes {
		e.Notes[i] = shorten(n)
	}
	for i, v := range e.Counterexample {
		e.Counterexample[i].Value = shorten(v.Value)
	}
	// Report it, assume it, and go on: the rest of the body is checked
	// as if this obligation held, which finds the next independent error.
	fs.aboutLoops(e)
	fs.report(e)
	fs.assumeIfConsistent(goal)
	return false
}

// assumeIfConsistent assumes a goal that failed to prove, unless it
// contradicts the facts (a claim shown false, like 'assert v == 6' when
// v is 5): assuming it would make the rest of the body vacuously true
// and hide its errors.
func (fs *fstate) assumeIfConsistent(goal static.Term) {
	if fs.pass.search {
		return
	}
	r, _, err := fs.c.solver.Check(fs.vars, append(fs.hyps[:len(fs.hyps):len(fs.hyps)], goal), static.Bool(false))
	if err == nil && r != static.Valid {
		fs.assume(goal)
	}
}

// formatModel is the part of a counterexample about goal, by source names.
func formatModel(goal static.Term, model map[string]string) []diag.Value {
	vs := map[string]*static.Var{}
	static.FreeVars(goal, vs)
	var parts []diag.Value
	seen := map[string]bool{}
	ids := make([]string, 0, len(vs))
	for id := range vs {
		ids = append(ids, id)
	}
	sort.Slice(ids, func(i, j int) bool { return static.IDLess(ids[i], ids[j]) })
	for _, id := range ids {
		v := vs[id]
		val, ok := model[id]
		if !ok || v.Display == "" || seen[v.Display] {
			continue
		}
		seen[v.Display] = true
		if n, err := strconv.Atoi(val); err == nil && v.Names != nil && n >= 0 && n < len(v.Names) {
			val = v.Names[n]
		} else if v.Names != nil && v.S.IsArray() {
			val = tagArray(val, v.Names)
		}
		parts = append(parts, diag.Value{Name: v.Display, Value: val})
	}
	return parts
}

// tagArray shows the elements of a model array of enum tags,
// "[1: 2, others: 0]", as variant names: "[1: Blue, others: Red]".
// Values outside the tag range stay numbers.
func tagArray(val string, names []string) string {
	if !strings.HasPrefix(val, "[") || !strings.HasSuffix(val, "]") {
		return val
	}
	entries := strings.Split(val[1:len(val)-1], ", ")
	for i, en := range entries {
		k, x, ok := strings.Cut(en, ": ")
		if !ok {
			return val
		}
		if n, err := strconv.Atoi(x); err == nil && n >= 0 && n < len(names) {
			entries[i] = k + ": " + names[n]
		}
	}
	return "[" + strings.Join(entries, ", ") + "]"
}

func copyConsumed(m map[*binding]diag.Pos) map[*binding]diag.Pos {
	n := make(map[*binding]diag.Pos, len(m))
	for k, v := range m {
		n[k] = v
	}
	return n
}

// ---- declarations ----

// checkBody checks a body once, as pass p says (loopinfer.go), and
// returns its errors in source order: the failed proof obligations, then
// perhaps the error that ended the check.
func (c *checker) checkBody(sig *Sig, p *declPass) (errs []*diag.Error) {
	d := sig.Decl
	if (d.Kind == syntax.KAxiom || d.Extern || d.Trait != "" && d.For == nil) && len(sig.Slices) == 0 {
		return nil // trusted: an axiom, a C function (ffi.go) or a trait's contract
	}
	fs := &fstate{c: c, sig: sig, pass: p, ghost: d.Kind == syntax.KLemma, consumed: map[*binding]diag.Pos{},
		checked: d.Checked || d.Trusted, trusted: d.Trusted}
	defer func() {
		if r := recover(); r != nil {
			if fl, ok := r.(fail); ok {
				fs.errs = append(fs.errs, fl.err)
			} else if _, ok := r.(tooMany); !ok {
				panic(r)
			}
		}
		errs = fs.errs
		for i, e := range errs {
			errs[i] = derivedErr(d, e) // derive.go
		}
		sort.SliceStable(errs, func(i, j int) bool {
			a, b := errs[i].Pos, errs[j].Pos
			return a.Line < b.Line || (a.Line == b.Line && a.Col < b.Col)
		})
	}()
	if d.Test && d.Ret != nil {
		c.testShows(sig) // testing.go
	}
	fs.implFits(sig) // an impl's method refines its trait's (traits.go)
	fs.vars = append(fs.vars, sig.Statics...)
	for _, h := range sig.Hyps {
		fs.assume(h)
	}
	if sig.Partial != nil {
		// A dropped 'requires' may have said anything about these: goals
		// that depend on them are not reported (recover.go).
		for _, v := range sig.Partial.req {
			fs.markPoison(v)
		}
	}
	fs.sigSlices() // the contract's slices are in bounds (spec.go)
	if d.Kind == syntax.KAxiom || d.Extern || d.Trait != "" && d.For == nil {
		return fs.errs // only its slices are checked
	}
	var params []*binding
	for i, p := range sig.Params {
		params = append(params, fs.bind(p.Name, p.Ty, p.Borrow, d.Params[i].Pos))
		params[len(params)-1].lent = p.Borrow
		fs.recordParam(params[i])
	}
	if d.Kind == syntax.KLemma && len(d.Decreases) == 0 && callsSelf(d.Body, d.Name) {
		fs.report(diag.Errorf(d.Pos, "recursive lemma '%s' needs a 'decreases' clause to show it terminates", d.Name))
	}
	fs.params = params
	checkJumps(d.Body, false, false)
	// Statements and block results recover from their own errors; this
	// catches the rest (a body written '= expr').
	var body Ty = TyErr{}
	fs.recovering(d.Body, nil, func() { body = fs.inferExpect(d.Body, expectTy(sig.RetTy, sig.RetVars)) })
	fs.assumePosts()
	if !hasErr(body) && fs.dead != jumped {
		fs.recovering(nil, nil, func() { fs.checkReturn(body, d.Body) })
	}
	for _, b := range params {
		if fs.mustUse(b) && fs.dead == alive {
			fs.report(fs.c.archLinear(paramLeakErr(b), b.ty))
		}
	}
	return fs.errs
}

// assumePosts ties what the function leaves in the arrays (and records)
// it borrowed and may write to their current contents: the function
// returns here.
func (fs *fstate) assumePosts() {
	fs.paramsKept()
	for i, p := range fs.sig.Params {
		if a, ok := fs.params[i].ty.(TyArr); ok && p.Post != nil {
			fs.assume(static.Eq(p.Post, a.Data))
		}
		if t, ok := fs.params[i].ty.(TyTup); ok && p.PostIdx != nil {
			for j, l := range fs.c.tupLeaves(t, "") {
				if v := p.PostIdx[j]; v != nil {
					fs.assume(static.Eq(v, l.term))
				}
			}
		}
		if r, ok := fs.params[i].ty.(TyRec); ok && p.PostIdx != nil {
			for j, v := range p.PostIdx {
				if v != nil {
					fs.assume(static.Eq(v, r.Idx[j]))
				}
			}
		}
	}
}

// earlyReturn checks the early return of a '?' in a loop or in a
// statement's branch (try.go): the value against the result type and
// the 'ensures', as at the end of the body. Owned linear values were
// checked by tryCheck at the '?'. The rest of the path never runs.
func (fs *fstate) earlyReturn(s *syntax.ReturnS) {
	if fs.dead == jumped { // after an abort it never runs, but it is compiled
		return
	}
	if fs.par != nil {
		throw(diag.Errorf(s.Pos, "'?' cannot leave the function from a parallel loop: other iterations are running").
			Note("keep the result of each iteration in an array, and look for an error after the loop"))
	}
	if fs.params == nil && len(fs.sig.Params) > 0 {
		errf(s.Pos, "'?' cannot return early here")
	}
	t := fs.inferExpect(s.Val, expectTy(fs.sig.RetTy, fs.sig.RetVars))
	fs.assumePosts()
	fs.stateKept(s.Pos, "this early return") // closure.go
	fs.early = s.Pos
	defer func() { fs.early = diag.Pos{} }()
	if !hasErr(t) {
		fs.checkReturn(t, s.Val)
	}
	fs.assume(static.Bool(false))
	fs.dead = jumped
}

func callsSelf(e syntax.Expr, name string) bool {
	found := false
	walkExpr(e, func(x syntax.Expr) {
		if c, ok := x.(*syntax.CallE); ok && c.Name == name {
			found = true
		}
	})
	return found
}

func walkExpr(e syntax.Expr, f func(syntax.Expr)) {
	if e == nil {
		return
	}
	f(e)
	switch e := e.(type) {
	case *syntax.BinE:
		walkExpr(e.L, f)
		walkExpr(e.R, f)
	case *syntax.UnE:
		walkExpr(e.X, f)
	case *syntax.CallE:
		for _, a := range e.Args {
			walkExpr(a, f)
		}
		if e.Field != nil {
			walkExpr(e.Field, f)
		}
	case *syntax.ClosureE:
		// A closure's body is code of the function it is written in: its
		// calls are edges of the call graph, its '?'s and writes count.
		walkExpr(e.Body, f)
	case *syntax.IndexE:
		walkExpr(e.Arr, f)
		walkExpr(e.Idx, f)
	case *syntax.UpdE:
		walkExpr(e.Arr, f)
		walkExpr(e.Idx, f)
		walkExpr(e.Val, f)
	case *syntax.SliceE:
		walkExpr(e.Arr, f)
		walkExpr(e.Lo, f)
		walkExpr(e.Hi, f)
	case *syntax.FieldE:
		walkExpr(e.X, f)
	case *syntax.TryE:
		walkExpr(e.X, f)
	case *syntax.TupleE:
		for _, x := range e.Elems {
			walkExpr(x, f)
		}
	case *syntax.RecE:
		for _, fi := range e.Fields {
			walkExpr(fi.Val, f)
		}
	case *syntax.QuantE:
		for _, g := range e.Triggers {
			for _, x := range g {
				walkExpr(x, f)
			}
		}
		walkExpr(e.Body, f)
	case *syntax.MatchE:
		walkExpr(e.Scrut, f)
		for _, a := range e.Arms {
			walkExpr(a.Body, f)
		}
	case *syntax.SelectE:
		for _, a := range e.Arms {
			walkExpr(a.Op, f)
			walkExpr(a.Body, f)
		}
	case *syntax.IfE:
		walkExpr(e.Cond, f)
		walkExpr(e.Then, f)
		walkExpr(e.Else, f)
	case *syntax.BlockE:
		for _, s := range e.Stmts {
			switch s := s.(type) {
			case *syntax.LetS:
				walkExpr(s.Val, f)
			case *syntax.AssertS:
				walkExpr(s.Cond, f)
				if s.By != nil {
					walkExpr(s.By, f)
				}
			case *syntax.RevealS:
				walkExpr(s.Fn, f)
			case *syntax.AssignIdxS:
				walkExpr(s.Arr, f)
				walkExpr(s.Idx, f)
				walkExpr(s.Val, f)
			case *syntax.AssignFieldS:
				walkExpr(s.Place, f)
				walkExpr(s.Val, f)
			case *syntax.ExprS:
				walkExpr(s.X, f)
			case *syntax.DeferS:
				walkExpr(s.X, f)
			case *syntax.LetTupS:
				walkExpr(s.Val, f)
			case *syntax.LetRecS:
				walkExpr(s.Val, f)
			case *syntax.VarS:
				walkExpr(s.Val, f)
			case *syntax.AssignS:
				walkExpr(s.Val, f)
			case *syntax.SpawnS:
				walkExpr(s.Call, f)
			case *syntax.ReturnS:
				walkExpr(s.Val, f)
			case *syntax.WhileS:
				walkExpr(s.Cond, f)
				for _, inv := range s.Invs {
					walkExpr(inv, f)
				}
				for _, m := range s.Decreases {
					walkExpr(m, f)
				}
				walkExpr(s.Body, f)
			case *syntax.ForS:
				walkExpr(s.Iter, f)
				walkExpr(s.Lo, f)
				walkExpr(s.Hi, f)
				walkExpr(s.Step, f)
				for _, inv := range s.Clauses() {
					walkExpr(inv, f)
				}
				walkExpr(s.Body, f)
			}
		}
		walkExpr(e.Result, f)
	}
}

// matchTy checks that got has the shape of want, calling solve on each
// pair of corresponding indices.
func matchTy(want, got Ty, pos diag.Pos, solve func(want, have static.Term)) {
	if _, poisoned := got.(TyErr); poisoned {
		return // already reported
	}
	bad := func() {
		errf(pos, "expected %s, found %s", shape(want), shape(got))
	}
	switch w := want.(type) {
	case TyUnit:
		if _, ok := got.(TyUnit); !ok {
			bad()
		}
	case TyStr:
		if _, ok := got.(TyStr); !ok {
			bad()
		}
	case TyFloat:
		g, ok := got.(TyFloat)
		if !ok {
			bad()
		}
		if g.W32 != w.W32 {
			conv := "to_float(x) (exact)"
			if w.W32 {
				conv = "to_f32(x) (rounds to the nearest f32)"
			}
			throw(diag.Errorf(pos, "expected %s, found %s", floatName(w.W32), floatName(g.W32)).
				Note("f32 and float do not mix implicitly: convert with %s", conv))
		}
		if w.Idx != nil && g.Idx != nil {
			solve(w.Idx, g.Idx)
		}
	case TyInt:
		g, ok := got.(TyInt)
		if !ok {
			if isU64(got) {
				throw(diag.Errorf(pos, "expected int, found u64").
					Note("ints and u64 values do not mix implicitly: convert with to_int(x) (proved <= 2^63 - 1)"))
			}
			if isI128(got) {
				throw(diag.Errorf(pos, "expected int, found i128").Note(i128Mix + "convert with to_int(x) (proved to fit)"))
			}
			bad()
		}
		solve(w.Idx, g.Idx)
	case TyU64:
		g, ok := asU64(got)
		if !ok {
			if _, isInt := got.(TyInt); isInt {
				throw(diag.Errorf(pos, "expected u64, found int").
					Note("ints and u64 values do not mix implicitly: convert with to_u64(x) (proved >= 0) or wrap_u64(x) (its bits)"))
			}
			bad()
		}
		solve(w.Idx, g)
	case TyI128:
		g, ok := asI128(got)
		if !ok {
			switch got.(type) {
			case TyInt, TyU64:
				throw(diag.Errorf(pos, "expected i128, found %s", shape(got)).Note(i128Mix + "convert with to_i128(x)"))
			}
			bad()
		}
		solve(w.Idx, g)
	case TyBool:
		g, ok := got.(TyBool)
		if !ok {
			bad()
		}
		solve(w.Idx, g.Idx)
	case TyArr:
		g, ok := got.(TyArr)
		if !ok || g.Elem != w.Elem {
			bad()
		}
		solve(w.Len, g.Len)
		if w.Data != nil && g.Data != nil {
			solve(w.Data, g.Data)
		}
	case TyChan:
		g, ok := got.(TyChan)
		if !ok || !sameChan(g, w) {
			bad()
		}
		if w.Count != nil {
			solve(w.Count, g.Count)
		}
	case TyFile:
		if !sameHandle(w, got) {
			bad()
		}
	case TyHandle:
		if g, ok := got.(TyHandle); !ok || g.Name != w.Name {
			bad()
		}
	case TyRec:
		g, ok := got.(TyRec)
		if !ok || g.Name != w.Name {
			bad()
		}
		for i := range w.Idx {
			solve(w.Idx[i], g.Idx[i])
		}
	case TyEnum:
		g, ok := got.(TyEnum)
		if !ok || g.Name != w.Name {
			bad()
		}
		for i := range w.Idx {
			solve(w.Idx[i], g.Idx[i])
		}
	case TyFn:
		if g, ok := got.(TyFn); !ok || g.key != w.key {
			errf(pos, "expected %s, found %s", tyString(want), tyString(got))
		}
	case TyTup:
		g, ok := got.(TyTup)
		if !ok || len(g.Elems) != len(w.Elems) {
			bad()
		}
		for i := range w.Elems {
			matchTy(w.Elems[i], g.Elems[i], pos, solve)
		}
	}
}

// leakErr explains a linear value that was never used up.
// paramLeakErr is leakErr for an owned parameter, which could have
// been borrowed instead (not a tuple: tuples are not borrowed).
func paramLeakErr(b *binding) *diag.Error {
	err := leakErr(b)
	if _, tup := b.ty.(TyTup); !tup {
		err.Note("or take it as '&%s' to borrow it instead", shape(b.ty))
	}
	return err
}

func leakErr(b *binding) *diag.Error {
	if b.unnamed() {
		return diag.Errorf(b.pos, "%s would be leaked; bind it with 'let' first", b.called()).
			Note("it is only borrowed here, so nothing would free it: write 'let tmp = %s;' before this statement, use 'tmp' here, and '%s' after its last use", b.written(), dropCode(b.ty, "tmp"))
	}
	if ch, ok := b.ty.(TyChan); ok && ch.Task {
		return diag.Errorf(b.pos, "task '%s' (%s) is never joined", b.name, ch).
			Note("a task handle is linear: join(%s) waits for the task and gives its result (also for a task[unit]), or pass it to a function that joins it", b.name)
	}
	if ch, ok := b.ty.(TyChan); ok {
		return diag.Errorf(b.pos, "channel endpoint '%s' (%s) is never closed", b.name, ch).
			Note("endpoints are linear: call close(%s), or pass it to a task that closes it", b.name)
	}
	if en, ok := b.ty.(TyEnum); ok && isArch(en.Name) {
		p := archDisplay(en.Name)
		return diag.Errorf(b.pos, "'%s' of type parameter '%s' is never used up", b.name, p).
			Note("without Copy, '%s' may be linear (texts and records have Eq, Ord, Show and traits too), so its values must be returned or passed on; with [%s: Copy] they can be dropped", p, p)
	}
	if f, ok := b.ty.(TyFn); ok {
		how := "call it (which uses it up), free(%s), pass it on or return it"
		if f.kind() == "own" {
			how = "free(%s) when it is no longer called, pass it on or return it"
		}
		return diag.Errorf(b.pos, "function value '%s' (%s) is never used up", b.name, f.text).
			Note("an '%s fn' owns the values its closure captured: "+how, f.kind(), b.name)
	}
	if tr, ok := dynOf(b.ty); ok {
		return diag.Errorf(b.pos, "trait object '%s' (dyn %s) is never freed", b.name, tr).
			Note("a 'dyn' value owns the value it packs: free(%s) (which frees that value too), pass it on or return it", b.name)
	}
	if en, ok := b.ty.(TyEnum); ok {
		return diag.Errorf(b.pos, "%s '%s' is never used up", en.Name, b.name).
			Note("'%s' values are linear: free(%s), take it apart with 'match', pass it on or return it", en.Name, b.name)
	}
	if r, ok := b.ty.(TyRec); ok {
		return diag.Errorf(b.pos, "%s '%s' is never used up", r.Name, b.name).
			Note("'%s' values are linear: pass '%s' to a function that consumes it, return it, or free(%s)", r.Name, b.name, b.name)
	}
	if t, ok := b.ty.(TyTup); ok && b.name == "_" {
		return diag.Errorf(b.pos, "the part '_' is a tuple %s with linear parts, which would be lost", shape(t)).
			Note("take it apart with a nested pattern, e.g. 'let (x, (a, b)) = ...;', and use each part up")
	}
	if t, ok := b.ty.(TyTup); ok {
		return diag.Errorf(b.pos, "tuple '%s' %s is never used up", b.name, shape(t)).
			Note("it holds linear parts: take it apart with 'let (...) = %s;' and use each part up, pass it on or return it", b.name)
	}
	if e := textLeak(b); e != nil { // text.go
		return e
	}
	if h, ok := b.ty.(TyHandle); ok {
		return diag.Errorf(b.pos, "%s '%s' is never released", h.Name, b.name).
			Note("'%s' is an extern handle and linear: free(%s) calls its drop function; or pass it to an extern fn that takes it, or return it", h.Name, b.name)
	}
	return diag.Errorf(b.pos, "array '%s' is never freed", b.name).
		Note("owned arrays are linear: call free(%s), return it, or pass it on before it goes out of scope", b.name)
}

func resultPos(e syntax.Expr) diag.Pos {
	if b, ok := e.(*syntax.BlockE); ok && b.Result != nil {
		return resultPos(b.Result)
	}
	return e.Info().Pos
}

// checkReturn matches the body's type against the declared return type,
// solving existentials, and proves 'ensures'.
func (fs *fstate) checkReturn(got Ty, body syntax.Expr) {
	sig := fs.sig
	pos := resultPos(body)
	exist := map[string]bool{}
	for _, v := range sig.RetVars {
		exist[v.ID] = true
	}
	m := map[string]static.Term{}
	var eqs []static.Term
	solve := func(want, have static.Term) {
		if v, ok := want.(*static.Var); ok && exist[v.ID] {
			if _, done := m[v.ID]; !done {
				m[v.ID] = have
				return
			}
		}
		fv := map[string]*static.Var{}
		static.FreeVars(want, fv)
		for id := range fv {
			if exist[id] {
				if _, done := m[id]; !done {
					errf(pos, "cannot infer the result index '%s' from the expression %s; name it directly, e.g. '-> int(%s)'", fv[id], want, fv[id])
				}
			}
		}
		eqs = append(eqs, static.Eq(want, have))
	}
	if _, isUnit := got.(TyUnit); isUnit {
		if b, ok := body.(*syntax.BlockE); ok && b.Result == nil && len(b.Stmts) > 0 {
			if _, ret := sig.RetTy.(TyUnit); !ret {
				if _, last := b.Stmts[len(b.Stmts)-1].(*syntax.ExprS); last {
					throw(diag.Errorf(b.Stmts[len(b.Stmts)-1].StmtPos(), "the body produces unit, but '%s' returns %s", sig.Decl.Name, shape(sig.RetTy)).
						Note("remove the trailing ';' so this expression becomes the result"))
				}
			}
		}
	}
	if _, ok := sig.RetTy.(TyUnit); ok {
		if _, ok := got.(TyUnit); !ok {
			throw(diag.Errorf(pos, "this function returns unit, but the body produces %s", shape(got)).
				Note("add '-> %s' to the signature, or end the body with ';'", shape(got)))
		}
	}
	matchTy(sig.RetTy, got, pos, solve)
	for _, v := range sig.RetVars {
		if _, ok := m[v.ID]; !ok {
			m[v.ID] = fs.fresh(v.Display, v.S) // unconstrained existential
		}
	}
	fs.contract, fs.returned = true, got // a trusted fn skips these (gradual.go)
	defer func() { fs.contract, fs.returned = false, nil }()
	for _, eq := range eqs {
		notes := []string{fmt.Sprintf("declared: %s", fs.c.typeText(substTy(sig.RetTy, m))),
			fmt.Sprintf("actual:   %s", fs.c.typeText(got))}
		if fs.early.Line > 0 {
			notes = append(notes, fmt.Sprintf("here: the early return of the '?' on line %d", fs.early.Line))
		}
		fs.prove(static.Subst(eq, m), pos, "the result does not match the declared return type", notes...)
	}
	for i, e := range sig.Ens {
		p := pos
		note := "postcondition"
		off := len(sig.Ens) - len(sig.EnsPos)
		if fs.clo != nil {
			fs.prove(static.Subst(e, m), p, "the closure's result may not satisfy the 'ensures' of its type", fs.closureNote())
			continue
		}
		if i >= off {
			p = sig.EnsPos[i-off]
			note = "the 'ensures' clause"
		} else if i >= off-sig.Inferred {
			note = "the fact inferred for this generic function (its result is one of its inputs, as the body shows)"
		}
		notes := []string{fmt.Sprintf("%s must hold for every value the function returns", note)}
		if why, ok := sig.EnsWhy[e.String()]; ok && i < off {
			notes = []string{why}
		}
		if fs.early.Line > 0 {
			notes = append(notes, fmt.Sprintf("here: the early return of the '?' on line %d", fs.early.Line))
		}
		fs.prove(static.Subst(e, m), p, "postcondition may not hold", notes...)
	}
}
