package syntax

import (
	"strings"

	"github.com/msorc/tygin/internal/diag"
)

// RKind is the runtime representation kind, filled in by the checker
// and consumed by the code generator. Proofs and indices are erased.
type RKind int

const (
	RUnknown RKind = iota
	RInt
	RBool
	RUnit
	RStr
	RArr
	RRec
	RTup
	REnum
	RChan // a channel endpoint: Elem is the element, Name "send" or "recv"
	RByte // an element of a text: a text is an RArr of RByte
	RFile // an open file handle
	RFloat
	RHandle // a handle of an 'extern type' (Name): a C pointer
	RFn     // a function value: Elems are the parameters, Elem the result
	RDyn    // a trait object 'dyn Tr' (Name is the trait): a box and a method table
	RU64    // an unsigned 64-bit integer: uint64_t
	RF32    // an f32: C float (RFloat is a double)
	RI128   // a signed 128-bit integer: __int128
)

type RType struct {
	Kind  RKind
	Elem  *RType   // for RArr
	Name  string   // for RRec and REnum
	Elems []*RType // for RTup
	// Ref marks a borrowed record ('&R' in a parameter, of a function,
	// a function type or a trait object's method): C passes a pointer
	// to it, so the callee's writes into its fields reach the caller.
	Ref bool
}

// RefRT is the runtime type of a parameter '&T' whose T has runtime
// type t: a record or a tuple is passed by pointer (Ref), anything else
// as t.
func RefRT(t *RType) *RType {
	if t == nil || t.Kind != RRec && t.Kind != RTup {
		return t
	}
	c := *t
	c.Ref = true
	return &c
}

// Node is embedded in every expression.
type Node struct {
	Pos diag.Pos
	RT  *RType // set by the checker
	// FnConv is set by the checker on a function value of kind RT.Name
	// used where a value of kind FnConv ("own" or "once") is expected:
	// cgen wraps it (see cgen/closure.go).
	FnConv string
	// RTFit is set by the checker on an expression of a fixed-width
	// store (an array element, a field, a var, a let with an annotation)
	// in a checked or trusted fn whose value could not be proved to fit
	// in the type it names ("u8", ...): the C code tests the value at
	// run time (gradual verification).
	RTFit string
	// AsText is set by the checker on a str that is lent where a text is
	// borrowed (RT stays RStr): cgen makes the text's struct around its
	// bytes (check/lend.go).
	AsText bool
	// Temp is set by the checker on a linear value made where it is only
	// borrowed: what borrows it frees it when it is done (check/temp.go).
	Temp bool
}

func (n *Node) Info() *Node { return n }

type Expr interface{ Info() *Node }

type (
	IntE struct {
		Node
		Val int64
		// Wide marks a literal above the largest int (2^63 .. 2^64 - 1):
		// Val holds its bits, and it can only be a u64 (check/u64.go).
		Wide bool
		// Big is the value of a constant that neither form holds (an i128
		// beyond 64 bits), in decimal; "" otherwise.
		Big string
		// Const is the name of the constant this literal was put in place
		// of ("" for one that was written), for messages; Type is then
		// its type when it is "u64", "i128" or a fixed width ("u8", ...).
		Const, Type string
	}
	BoolE struct {
		Node
		Val   bool
		Const string
	}
	StrE struct {
		Node
		Val   string
		Const string
	}
	// FloatE is a float literal; Text is its source spelling (kept by
	// the formatter and emitted to C as written, minus '_').
	FloatE struct {
		Node
		Val  float64
		Text string
		F32  bool // an f32 literal (suffix f32): Val is a binary32 value
		// Const is set as in IntE; Val may then be negative.
		Const string
	}
	UnitE struct{ Node }
	VarE  struct {
		Node
		Name string
		// LenOf is set by the checker when Name is a static length
		// recovered at runtime from an array: n becomes len(LenOf).
		// LenOf is a variable, or a field path like "p.items".
		// LenRec is then the type of that variable, if it is a record.
		LenOf  string
		LenRec string
		// Ctor is set by the checker when Name is a payload-free variant.
		Ctor *CtorRef
		// Fn is set by the checker when Name is a top-level function used
		// as a value: the function's name.
		Fn string
	}
	BinE struct {
		Node
		Op string
		// Iff marks a '==' written '<==>': both sides must be conditions.
		// It means the same and binds looser.
		Iff bool
		// OpPos is where the operator stands (zero in code that the
		// compiler makes).
		OpPos diag.Pos
		L, R  Expr
		// RTCheck is set by the checker on a '/' or '%' in a checked or
		// trusted fn whose divisor could not be proved nonzero: the C
		// code tests it at run time (gradual verification).
		RTCheck bool
		// RTProved is set by the checker with --hardened on a '/' or '%'
		// whose divisor it did prove nonzero: tested all the same.
		RTProved bool
		// RTOverflow is set by the checker on a runtime '+', '-', '*',
		// '<<', '/' or '%' (of ints, u64 or i128 values) in a checked or
		// trusted fn whose result could not be proved in range: the C
		// code tests for overflow at run time (gradual verification).
		RTOverflow bool
		// RTShift is set by the checker on a runtime '<<' or '>>' in a
		// checked or trusted fn whose amount could not be proved in
		// 0..63: the C code tests it at run time.
		RTShift bool
		// StructEq is set by the checker on a '==' or '!=' that compares
		// records or enums with payloads field by field (not by tag).
		StructEq bool
		// StructOrd is set on a '<', '<=', '>' or '>=' that compares
		// texts (bytes) or records (field by field).
		StructOrd bool
		// Call is set by the checker on an operator of extern structs:
		// the call it stands for (check/operators.go).
		Call *CallE
		// Known is CallE.Known for an '=='.
		Known bool
	}
	UnE struct {
		Node
		Op   string
		X    Expr
		Call *CallE // as BinE.Call
		// RTOverflow: as BinE.RTOverflow, for a negation '-x'.
		RTOverflow bool
	}
	StaticArg struct {
		Name string
		Val  Expr     // an index argument, or a type name like 'State'
		Ty   TypeExpr // a type argument written as a type: f[T = int]
		Pos  diag.Pos
	}
	CallE struct {
		Node
		Name       string
		StaticArgs []StaticArg
		Args       []Expr
		Erased     bool // lemma/axiom call: no runtime code
		// Bare marks 'V[i = e]' written without parentheses (only
		// variants may be used this way).
		Bare bool
		// Known is set by the checker on a same_value in an instance of a
		// generic that may compare the parts with a static value only
		// (check/opaque.go).
		Known bool
		// Ctor is set by the checker when Name is an enum variant.
		Ctor *CtorRef
		// CName is set by the checker for calls to an instance of a
		// generic function.
		CName string
		// Indirect is set by the checker for a call through a function
		// value (Name is a local): the value's runtime type (RFn).
		Indirect *RType
		// FnValue is set by the checker for 'f[T = int]' written without
		// arguments: the instance as a function value (CName).
		FnValue bool
		// RTCheck is set by the checker on a replace(a, i, v) in a
		// checked or trusted fn whose index could not be proved in
		// bounds: the C code tests it at run time.
		RTCheck bool
		// RTProved: as BinE.RTProved, for the index of a replace.
		RTProved bool
		// RTConv is set by the checker on a conversion to_u8(x), ...,
		// to_u64(x) or to_int(x) in a checked or trusted fn whose
		// argument could not be proved to fit: the C code tests it.
		RTConv bool
		// ReqChecks are set by the checker on a call in a checked or
		// trusted fn: the preconditions (a callee's 'requires'
		// conjuncts, a built-in's bounds) it could not prove, which the C
		// code tests before the call, after evaluating the arguments
		// once, left to right.
		ReqChecks []ReqCheck
		// Field is set for a call through a function value held in a
		// record field, x.f(args); Name is then "".
		Field *FieldE
		// Method is set by the parser for every x.f(args): the name f,
		// renamed like a call's name by qualified imports. Unless f is a
		// field that holds a function value, the checker rewrites the
		// call to the method call f(x, args) (Field nil, Name = Method;
		// check/method.go), and Method stays set to say so.
		Method string
		// Overloads is set by the loader when Name (or Method) names
		// several methods the file sees (functions of 'impl T' blocks or
		// trait methods of different owners): their spellings. The
		// checker picks the one for the first argument's type and sets
		// Name to it (check/overload.go).
		Overloads []string
		// Fmt is set for an interpolated text f"...": Name is FmtName and
		// Args are the holes' expressions, in order.
		Fmt []FmtPart
		// DynPack is set by the checker on 'dyn Tr(x)' (Name "dyn Tr"),
		// Dyn on a trait method called on a trait object (dyn.go).
		DynPack *DynPack
		Dyn     *DynCall
		// Spawn is set for the expression 'spawn f(args)': the call runs
		// as a new task, and the value is a linear task[T] handle that
		// join(t) waits on (check/task.go). The statement 'spawn f(x);'
		// is a SpawnS instead.
		Spawn bool
	}
	IndexE struct {
		Node
		Arr Expr
		Idx Expr
		// RTCheck is set by the checker on an index in a checked or
		// trusted fn that could not be proved in bounds: the C code
		// tests it at run time (gradual verification).
		RTCheck bool
		// RTProved: as BinE.RTProved, for this index.
		RTProved bool
	}
	// UpdE is the static array update a[i := v]: the contents of a with
	// element i replaced by v. It is erased (specifications and lemma
	// arguments only).
	UpdE struct {
		Node
		Arr, Idx, Val Expr
	}
	// SliceE is a[i..j]. In specifications, ghosts and lemma arguments it
	// is the contents a[i], ..., a[j-1], shifted to start at index 0, and
	// erased. As an argument for a '&' parameter (and in 'let t =
	// &a[i..j];') it is a view: a borrow of those elements in place
	// (check/view.go). A copy is slice(a, i, j).
	SliceE struct {
		Node
		Arr, Lo, Hi Expr
		// RTCheck is set by the checker on a view whose bounds a checked or
		// trusted fn tests at run time.
		RTCheck bool
		// RTProved: as BinE.RTProved, for these bounds.
		RTProved bool
	}
	IfE struct {
		Node
		Cond       Expr
		Then, Else Expr // Else may be nil (unit)
		// Op is "&&" or "||" for an 'if' the checker made from one with a
		// '?' on its right side (try.go).
		Op string
	}
	FieldInit struct {
		Name string
		Val  Expr
		Pos  diag.Pos
	}
	// RecE constructs a record: order[s = 0] { id: 1, price: 30 }
	RecE struct {
		Node
		Type       string
		StaticArgs []StaticArg
		Fields     []FieldInit
	}
	// FieldE reads a field: o.price
	FieldE struct {
		Node
		X     Expr
		Field string
	}
	TupleE struct {
		Node
		Elems []Expr
	}
	BlockE struct {
		Node
		Stmts  []Stmt
		Result Expr // nil means unit
	}
	// QuantE is a static quantifier: forall i, j :: body (erased).
	QuantE struct {
		Node
		All    bool
		Vars   []string
		Tys    []TypeExpr // int when not written
		VarPos []diag.Pos
		// Param[i]: the type of variable i was a type parameter, which
		// an instance replaced.
		Param []bool
		// Triggers are the instantiation patterns 'forall i {a[i]} {f(i)}
		// :: body': each brace group is one (multi-)pattern.
		Triggers [][]Expr
		Body     Expr
	}
	// MatchE takes an enum value apart: match e { V(x, y) => ..., _ => ... }
	MatchE struct {
		Node
		Scrut Expr
		Arms  []*MatchArm
		// Owned is set by the checker when the match takes apart an owned
		// value of a linear enum: each arm with a payload frees the node.
		Owned bool
		// RTCheck is set by the checker on a match in a checked or
		// trusted fn whose missing arms could not be proved unreachable:
		// the C switch stops the program in its default case.
		RTCheck bool
		// RTProved: as BinE.RTProved, for missing arms.
		RTProved bool
		// Try is set for a match the checker made from 'e?' (try.go).
		Try *TryInfo
	}
	// TryE is the propagation operator 'e?': the value inside Ok (Some),
	// or else the whole function returns the Err (None). The checker
	// desugars it into a 'match' before checking (try.go); Bad holds
	// the error for a '?' it cannot desugar.
	TryE struct {
		Node
		X   Expr
		Bad *diag.Error
		// Cleanup are the deferred statements its early return runs
		// first, innermost first: copies of the 'defer' and 'errdefer'
		// expressions in scope (check/defer.go).
		Cleanup []Stmt
	}
	// ClosureE is a function value written in place, which may use
	// (capture) the locals around it: |x: int, y| x + y + k, or with a
	// result type (and then a block body) |x: int| -> int requires x > 0
	// { x + k }. A parameter's type may be left out where a function type
	// is expected.
	ClosureE struct {
		Node
		Params   []Param // Ty is nil where it is left out
		Ret      *Ret    // nil: not written
		Requires []Expr
		Ensures  []Expr
		Body     Expr
		// Set by the checker: the captured locals, in the order their
		// values are stored in the closure's environment, and the kind of
		// function value the closure is ("", "own" or "once", as TFn.Kind).
		Captures []Capture
		Kind     string
	}
	// SelectE waits until one of several channel operations is
	// ready, does it, and runs its arm:
	// select { x = recv(rx) => ..., send(tx, v) => ..., closed(rx) => ..., after(ms) => ... }
	SelectE struct {
		Node
		Arms []*SelectArm
	}
)

// SelectArm is one arm of a 'select'. Op is recv(rx), send(tx, v), closed(ep) or
// after(ms); Bind names the value a recv arm receives ("" for none).
type SelectArm struct {
	Pos     diag.Pos
	Bind    string
	BindPos diag.Pos
	Op      *CallE
	Body    Expr
}

// Capture is a local a closure captures, with its runtime type.
type Capture struct {
	Name string
	RT   *RType
	Move bool // a linear value moved into the closure (freed with it)
	Mut  bool // the body assigns it: state kept between calls (an 'own fn')
}

// TryInfo marks a 'match' made from 'e?': Kind is "result" or
// "option", Pos is the '?'.
type TryInfo struct {
	Kind string
	Pos  diag.Pos
	// Cleaned names the values the early return's cleanup (its
	// 'defer's and 'errdefer's) uses up, so they do not leak there.
	Cleaned map[string]bool
	// Early is set when the Err (None) arm is a block that returns from
	// the function at once (ReturnS), so it has no value.
	Early bool
	// Value is 'e?' as written, for a value that the program has not named.
	Value string
}

// CtorRef tells the code generator which variant a constructor builds.
type CtorRef struct {
	Enum   string
	Tag    int
	Fields []string // payload field names, in order
}

// MatchArm is one 'Variant(binds) => body' arm; Variant is "_" for
// the catch-all arm.
type MatchArm struct {
	Pos     diag.Pos
	Variant string
	Binds   []string // "_" ignores a field
	BindPos []diag.Pos
	Body    Expr
	// set by the checker
	Tag    int      // -1 for "_"
	Fields []string // payload field names, in order
}

type Stmt interface{ StmtPos() diag.Pos }

type (
	LetS struct {
		Pos  diag.Pos
		Name string
		Ty   TypeExpr // optional
		Val  Expr
		// Ghost: 'ghost let x = e;' names a static value (an int, a bool
		// or array contents) for proofs. Val is erased; no code.
		Ghost bool
		// Borrow: 'let t = &place;' names a place without moving or copying
		// what it holds (check/localborrow.go).
		Borrow bool
	}
	// AssertS is 'assert e;' (proved) or, with Assume, 'assume e;'
	// (taken as a fact without proof; only in a trusted fn). Both are
	// erased.
	AssertS struct {
		Pos    diag.Pos
		Cond   Expr
		Assume bool
		// By is the proof of 'assert e by { ... }': proof steps (lemma
		// calls, asserts, ghost lets, reveals) whose facts help prove e
		// and are dropped after it (only e is kept).
		By *BlockE
	}
	AssignIdxS struct {
		Pos           diag.Pos
		Arr, Idx, Val Expr
		// RTCheck, RTProved: as in IndexE, for a write a[i] = v.
		RTCheck  bool
		RTProved bool
		// Op is "+" for 'a[i] += v' (Val is then 'a[i] + v'); else "".
		Op string
	}
	// AssignFieldS sets a copyable field in place: a[i].price = 5;
	// r.id = 7; (the place is always a field read).
	AssignFieldS struct {
		Pos   diag.Pos
		Place *FieldE
		Val   Expr
		Op    string // as AssignIdxS.Op
	}
	ExprS struct {
		Pos diag.Pos
		X   Expr
		// Defer is set on the copies of a deferred expression that the
		// checker puts at the exits of its block (check/defer.go).
		Defer *DeferS
	}
	// LetTupS: let (a, b) = e; or, nested, let ((a, b), c) = e;
	LetTupS struct {
		Pos     diag.Pos
		Names   []string
		NamePos []diag.Pos
		Val     Expr
		// Sub[i] is set when component i is itself a pattern: Names[i]
		// is then a generated name (ending in '?', see TupName) and
		// Sub[i] takes it apart (its Val is a VarE of that name). Sub
		// is nil when no component is nested.
		Sub []*LetTupS
	}
	FieldPat struct {
		Field, Name string
		Pos         diag.Pos
	}
	// LetRecS: let order { id: i, price: p } = o;  (consumes o)
	LetRecS struct {
		Pos    diag.Pos
		Type   string
		Fields []FieldPat
		Val    Expr
	}
)

// VarS declares a mutable local: var i = 0;  (int, bool, str, enum or array)
type VarS struct {
	Pos  diag.Pos
	Name string
	Ty   TypeExpr // optional; 'nat' is kept on every assignment
	Val  Expr
	// Ghost: 'ghost var x = e;' is a mutable ghost (an int, a bool or
	// array contents), changed only by 'ghost x = e;'. Erased; no code.
	Ghost bool
}

// AssignS updates a 'var': i = i + 1; with Ghost, 'ghost x = e;'
// updates a ghost var (erased).
type AssignS struct {
	Pos   diag.Pos
	Name  string
	Val   Expr
	Ghost bool
	Op    string // as AssignIdxS.Op: 'x += v' has Val 'x + v'
	// Reduce is set by the checker on 's = min(s, e)' or 's = max(s,
	// e)' that updates a parallel loop's reduction (check/reduce.go):
	// Val is then not a call but that operator on s and e.
	Reduce string
}

// SpawnS: spawn f(args); runs the call as a new green thread.
type SpawnS struct {
	Pos  diag.Pos
	Call *CallE
	ID   int // set by the code generator
}

func (s *SpawnS) StmtPos() diag.Pos { return s.Pos }

// WhileS: while c invariant I decreases D { body }
type WhileS struct {
	Pos       diag.Pos
	Cond      Expr
	Invs      []Expr
	Decreases []Expr // empty: the loop may run forever; several: a lexicographic tuple
	Body      *BlockE
}

// ForS: for i in lo..hi [rev] [step k] invariant I { body }. lo, hi
// and k are evaluated once, before the loop; i runs over lo, lo+k, ...
// below hi (with rev: hi-1, hi-1-k, ... down to lo) and is bound
// (immutable) in the body only.
//
// 'for x in a' and 'for i, x in a' (Iter set, Elem the element's name)
// iterate over an array; the checker's desugaring (check/forin.go) fills
// Lo and Hi (0 and len(a)), names a hidden index ('index of x') when
// there is no i, and puts 'let x = a[i];' first in the body. The
// formatter prints Iter and leaves the desugaring out.
type ForS struct {
	Pos     diag.Pos
	Var     string
	VarPos  diag.Pos
	Elem    string // 'x' of 'for x in a' / 'for i, x in a'; "" for a range
	ElemPos diag.Pos
	Iter    Expr // the array of 'for x in a'; nil for a range
	Lo, Hi  Expr
	Rev     bool // 'rev': from hi-1 down to lo
	Step    Expr // 'step k'; nil: 1
	Invs    []Expr
	Body    *BlockE
	// Next is set by the checker for a loop over an iterator, until it is
	// rewritten: the methods that may give its items (check/forin.go).
	Next []string
	// Cursor is set by the checker for 'for x in l' over a list: the
	// hidden borrowing variable that walks l. Body is then the checker's
	// 'match cursor { Nil => break, Cons(x, t) => { cursor = t; body } }'
	// (check/forin.go), and Lo, Hi are unused.
	Cursor string
	// Par is set for 'parallel for' (check/parallel.go).
	Par *ParS
}

// ParS is what only a parallel loop has: 'owns a[i], b[lo..hi]' (each an
// IndexE or a SliceE, both erased) and its 'ensures' clauses.
type ParS struct {
	Pos     diag.Pos // 'parallel'
	Owns    []Expr
	Ensures []Expr
	Reduce  []*Reduction
	// Captures are the locals around the loop that its body uses at run
	// time, set by the checker.
	Captures []Capture
}

// Reduction is one 's with op' of a 'reduce' clause (check/reduce.go).
type Reduction struct {
	Name    string
	NamePos diag.Pos
	Op      string // + * min max & | ^ && ||
	OpPos   diag.Pos
	RT      *RType // the type of s, set by the checker
}

// ReduceOps are the operators a 'reduce' clause may name.
var ReduceOps = map[string]bool{"+": true, "*": true, "min": true, "max": true, "&": true, "|": true, "^": true, "&&": true, "||": true}

// clauses are the expressions of the loop's own clauses.
func (s *ParS) clauses() []Expr {
	if s == nil {
		return nil
	}
	return append(append([]Expr(nil), s.Owns...), s.Ensures...)
}

// Clauses are the erased expressions of a 'for': its invariants, or what
// a parallel loop owns and ensures.
func (s *ForS) Clauses() []Expr {
	return append(append([]Expr(nil), s.Invs...), s.Par.clauses()...)
}

// ReturnS returns Val from the function at once. It has no syntax: the
// desugaring of '?' (check/try.go) makes it for a '?' inside a loop or
// a statement-position 'if'/'match', where the rest of the function is
// not a 'match' arm.
type ReturnS struct {
	Pos diag.Pos
	Val Expr
}

func (s *ReturnS) StmtPos() diag.Pos { return s.Pos }

// DeferS is 'defer e;': e runs at every exit of the enclosing block
// (its end, a 'break' or 'continue' out of it, and the early return of
// a '?'), the latest 'defer' first. With Err, 'errdefer e;', e runs
// only at the early return of a '?'. The checker replaces it by copies
// of e at those exits (check/defer.go) and keeps it only when it is not
// allowed, with Bad set.
type DeferS struct {
	Pos   diag.Pos
	X     Expr
	Err   bool
	Bad   *diag.Error
	Block diag.Pos // set by the checker: where its block's statements start
}

func (s *DeferS) StmtPos() diag.Pos { return s.Pos }

// Keyword is 'defer' or 'errdefer'.
func (s *DeferS) Keyword() string {
	if s.Err {
		return "errdefer"
	}
	return "defer"
}

// RevealS is 'reveal f;': the definition of the opaque spec fn f holds
// from here on in this path (inside an 'assert ... by' block: only
// there). Erased.
type RevealS struct {
	Pos diag.Pos
	Fn  *VarE
}

func (s *RevealS) StmtPos() diag.Pos { return s.Pos }

// BreakS leaves the innermost loop: break;  ContinueS starts its next
// iteration: continue;
type (
	BreakS    struct{ Pos diag.Pos }
	ContinueS struct{ Pos diag.Pos }
)

func (s *BreakS) StmtPos() diag.Pos    { return s.Pos }
func (s *ContinueS) StmtPos() diag.Pos { return s.Pos }

func (s *VarS) StmtPos() diag.Pos    { return s.Pos }
func (s *AssignS) StmtPos() diag.Pos { return s.Pos }
func (s *WhileS) StmtPos() diag.Pos  { return s.Pos }
func (s *ForS) StmtPos() diag.Pos    { return s.Pos }

func (s *LetTupS) StmtPos() diag.Pos { return s.Pos }

// AllNames lists the names a tuple pattern binds, nested ones included
// (and the generated names of nested parts).
func (s *LetTupS) AllNames() []string {
	out := append([]string(nil), s.Names...)
	for _, sub := range s.Sub {
		if sub != nil {
			out = append(out, sub.AllNames()...)
		}
	}
	return out
}

// Pattern prints a tuple pattern as written: (a, (b, c)).
func (s *LetTupS) Pattern() string {
	parts := make([]string, len(s.Names))
	for i, n := range s.Names {
		if i < len(s.Sub) && s.Sub[i] != nil {
			n = s.Sub[i].Pattern()
		}
		parts[i] = n
	}
	return "(" + strings.Join(parts, ", ") + ")"
}
func (s *LetRecS) StmtPos() diag.Pos { return s.Pos }

func (s *LetS) StmtPos() diag.Pos         { return s.Pos }
func (s *AssertS) StmtPos() diag.Pos      { return s.Pos }
func (s *AssignIdxS) StmtPos() diag.Pos   { return s.Pos }
func (s *AssignFieldS) StmtPos() diag.Pos { return s.Pos }
func (s *ExprS) StmtPos() diag.Pos        { return s.Pos }

// TypeExpr is a surface type.
type TypeExpr interface{ TPos() diag.Pos }

type (
	TInt struct {
		Pos diag.Pos
		Idx Expr // nil: unconstrained
	}
	TBool struct {
		Pos diag.Pos
		Idx Expr
	}
	// TNat is an int with a range: nat (Fixed == "", >= 0) or a
	// fixed-width integer type (Fixed is "u8", "u16", "u32", "i8",
	// "i16" or "i32"; see FixedRange).
	TNat struct {
		Pos   diag.Pos
		Fixed string
	}
	TUnit struct{ Pos diag.Pos }
	TStr  struct{ Pos diag.Pos }
	// TFloat is a float: a C double, or with W32 an f32 (a C float).
	TFloat struct {
		Pos diag.Pos
		W32 bool
	}
	// TU64 is an unsigned 64-bit integer: its own kind of value, with
	// arithmetic modulo nothing (checked to stay in 0..2^64 - 1) and
	// explicit wrapping (check/u64.go). It never mixes with int.
	// u64(e) says its value is e (Idx), like int(e).
	TU64 struct {
		Pos diag.Pos
		Idx Expr
	}
	// TReal is a real number (check/real.go). It exists only in proofs:
	// the parser takes it in spec fns, lemmas and axioms alone.
	TReal struct {
		Pos diag.Pos
	}
	// TI128 is a signed 128-bit integer (check/i128.go), separate from int
	// as a u64 is.
	TI128 struct {
		Pos diag.Pos
		Idx Expr
	}
	TArr struct {
		Pos  diag.Pos
		Elem TypeExpr
		Len  Expr
	}
	TRef struct { // &T : borrowed, not consumed
		Pos   diag.Pos
		Inner TypeExpr
	}
	TNamed struct { // a user type: order(s, p), option[int]
		Pos      diag.Pos
		Name     string
		TypeArgs []TypeExpr // option[int]: arguments of a generic type
		Args     []Expr
		// ArgNames is set on a trait object that fixes associated types
		// ('dyn Iter[Item = int]'): the name of each of TypeArgs.
		ArgNames []string
	}
	TTuple struct {
		Pos   diag.Pos
		Elems []TypeExpr
	}
	// TFn is a function type: fn(int, &arr(int)) -> bool. Parameter
	// names are optional ("" when not written); with them the type may
	// carry a contract: fn(x: int) -> (r: int) requires x >= 0 ensures r >= x.
	//
	// Kind is "" for a copyable function value, "own" for a linear one
	// that owns what it captured and is called through a borrow any
	// number of times ('own fn(int) -> int'), and "once" for a linear one
	// whose call uses it up ('once fn() -> int', check/closure.go).
	TFn struct {
		Pos      diag.Pos
		Kind     string
		Params   []Param
		Ret      *Ret // nil: unit
		Requires []Expr
		Ensures  []Expr
		// ArgKey is set (by the checker) on a function type with indices
		// or a contract used as a type argument: its canonical spelling,
		// clauses included, so TypeString names its instances apart from
		// those of the plain type (option[fn(int) -> int]).
		ArgKey string
	}
	// TProj is an associated type: 'T.Item' or '(T as Iter).Item' (Base
	// is the type parameter, or Self, it is projected from; nested
	// projections 'T.Item.Key' have a TProj base). Explicit marks the
	// 'as' form; Trait is the trait declaring Name, as written there or
	// filled in by the checker. In every instance the checker replaces a
	// projection by the impl's binding (check/assoc.go), so none reaches
	// the code generator.
	TProj struct {
		Pos      diag.Pos
		Base     TypeExpr
		Trait    string
		Name     string
		Explicit bool
	}
)

func (t *TProj) TPos() diag.Pos { return t.Pos }

func (t *TNamed) TPos() diag.Pos { return t.Pos }
func (t *TFn) TPos() diag.Pos    { return t.Pos }
func (t *TTuple) TPos() diag.Pos { return t.Pos }

func (t *TInt) TPos() diag.Pos   { return t.Pos }
func (t *TBool) TPos() diag.Pos  { return t.Pos }
func (t *TNat) TPos() diag.Pos   { return t.Pos }
func (t *TUnit) TPos() diag.Pos  { return t.Pos }
func (t *TStr) TPos() diag.Pos   { return t.Pos }
func (t *TFloat) TPos() diag.Pos { return t.Pos }
func (t *TU64) TPos() diag.Pos   { return t.Pos }
func (t *TReal) TPos() diag.Pos  { return t.Pos }
func (t *TI128) TPos() diag.Pos  { return t.Pos }
func (t *TArr) TPos() diag.Pos   { return t.Pos }
func (t *TRef) TPos() diag.Pos   { return t.Pos }

type DeclKind int

const (
	KFn DeclKind = iota
	KLemma
	KAxiom
	KSpec // 'spec fn': a static function, defined by its body or uninterpreted
)

func (k DeclKind) String() string {
	return [...]string{"fn", "lemma", "axiom", "spec fn"}[k]
}

type StaticParam struct {
	Name string
	Sort string // "int", "bool", "type" or the name of an enum
	Pos  diag.Pos
	// Bounds of a type parameter ('T: Ord + Show'): the built-in bound
	// and trait names in source order. Sort is then "type"; 'T: type'
	// has none. A single trait bound in a function's brackets ('[T:
	// Hash]') parses as an index sort; the checker moves it here.
	Bounds []string
	// Proj is set on a bound of an associated type in a function's
	// brackets ('[I: Iter, I.Item: Ord + Copy]'); Name is then its
	// spelling, and FnDecl.AssocBounds holds it.
	Proj *TProj
	// Eqs are the equality constraints on associated types written
	// with the bounds ('I: Iter[Item = int]').
	Eqs []AssocEq
}

// AssocEq is 'Item = int' in the bound 'Iter[Item = int]': the
// associated type Name of the bound's trait (or of a supertrait) must
// be Ty. Trait is the trait that declares Name, set by the checker.
type AssocEq struct {
	Bound string
	Trait string
	Name  string
	Ty    TypeExpr
	Pos   diag.Pos
}

// BoundNames are the built-in bounds a type parameter may have.
var BoundNames = map[string]bool{"Eq": true, "Ord": true, "Copy": true, "Show": true}

type Param struct {
	Name string
	Ty   TypeExpr
	Pos  diag.Pos
}

// Ret is a result: one type, or several (a tuple). Names are optional
// binders usable in 'ensures' ("" when unnamed).
type Ret struct {
	Names []string
	Tys   []TypeExpr
}

// WriteName is a parameter named in a 'writes' clause.
type WriteName struct {
	Name string
	Pos  diag.Pos
}

type FnDecl struct {
	Owner        string // set for functions inside 'impl T { ... }'
	Pub          bool   // 'pub fn': other files may name it
	Pos          diag.Pos
	Kind         DeclKind
	Name         string
	TypeParams   []StaticParam // [T: type]: the function is generic
	StaticParams []StaticParam
	Params       []Param
	Ret          *Ret // nil: unit
	Requires     []Expr
	Ensures      []Expr
	Decreases    []Expr // a tuple of measures, compared lexicographically
	Body         Expr   // nil for axioms and extern fns
	// BodyPos and BodyEnd are where the first and the last token of the
	// body start.
	BodyPos, BodyEnd diag.Pos
	// Extern marks 'extern fn': a C function with no body, called as
	// CSym (the name as written when no '= "symbol"' is given; it is
	// not renamed by qualified imports).
	Extern bool
	CSym   string
	// Writes are the parameters an extern fn's 'writes a, b' clause
	// names: the borrowed arrays the C function may write (check/ffi.go).
	Writes []WriteName
	// Parallel is an extern fn's 'parallel' clause: the C function may be
	// called from several threads at once, gives the same result for the
	// same arguments and never waits (trusted).
	Parallel    bool
	ParallelPos diag.Pos
	// Checked marks 'checked fn': an array index, divisor or 'match'
	// whose proof fails becomes a runtime check instead of an error.
	// Trusted marks 'trusted fn': the same, and no other proof
	// obligation of the body is reported (callers rely on its 'ensures'
	// unproved). See docs/language/gradual.md.
	Checked bool
	Trusted bool
	// Opaque marks 'opaque spec fn': uninterpreted except after
	// 'reveal f;' (check/spec.go).
	Opaque bool
	// Convert marks 'convert fn': the conversion between two error
	// types that '?' applies when an operand's error type differs from
	// the function's (check/convert.go).
	Convert bool
	// Test marks 'test fn': run by 'tygin test', not part of the program
	// (docs/tooling.md, "Testing").
	Test bool
	// Bench marks 'bench fn' (which is also a Test: verified, uncallable,
	// not part of the program): run by 'tygin bench' (docs/tooling.md).
	Bench bool
	// ShowErr is set (by the checker) on a Test that returns a result
	// whose error can be printed.
	ShowErr bool
	// ErrDefers are the body's 'errdefer's, which desugaring removes from
	// it (set by the checker, for its messages; check/defer.go).
	ErrDefers []*DeferS
	// Set on an instance of a generic function, made by the checker.
	CName   string   // C name, unique per instance
	InstPos diag.Pos // the call that first needed it
	// Trait is set on a method of 'trait Tr { ... }' (which has no body;
	// 'Self' is the implementing type) and on a method of 'impl Tr for
	// T { ... }', whose For is then T. An impl method keeps the
	// method's name as written; the checker renames it 'm[T]'.
	Trait string
	For   TypeExpr
	// ImplParams are the type parameters of a generic impl ('impl[T:
	// Hash] Hash for option[T]'), copied to each of its methods; For
	// then mentions them.
	ImplParams []StaticParam
	// AssocBounds are the bounds on associated types in the brackets
	// ('[I: Iter, I.Item: Ord + Copy]'), each with Proj set.
	AssocBounds []StaticParam
	// Derived is set on a function that a 'derive' item stands for.
	Derived *DeriveDecl
}

// AssocDecl is 'type Item;' or 'type Key: Ord + Copy;' in a trait: an
// associated type, which each impl binds ('type Item = int;').
type AssocDecl struct {
	Pos    diag.Pos
	Name   string
	Bounds []string // every impl's binding must have them
}

// AssocBind is 'type Item = int;' in 'impl Tr for T { ... }'. Each has
// its own copy of the impl's trait, type (For, at the same position as
// its methods' For) and type parameters, like the impl's methods.
type AssocBind struct {
	Pos        diag.Pos
	Name       string
	Ty         TypeExpr
	Trait      string
	For        TypeExpr
	ImplParams []StaticParam
}

// TraitDecl is 'trait Name { fn m(x: &Self) -> int ... }': a bound that
// types satisfy by an 'impl Name for T' giving every method.
type TraitDecl struct {
	Pos  diag.Pos
	Name string
	Pub  bool // 'pub trait': other files may name it and its methods
	// Supers are the supertraits ('trait Ord2: Eq2 + Show'): traits
	// or built-in bounds every impl's type must also have.
	Supers  []string
	Methods []*FnDecl // each has Trait == Name; a Body is a default method
	Assoc   []*AssocDecl
}

type FieldDecl struct {
	Name string
	Ty   TypeExpr
	Pos  diag.Pos
	// Pub: the field is read and written outside the record's file
	// too; a field without it is private to that file and the type's
	// impl blocks (DESIGN.md, "Visibility").
	Pub bool
}

// TypeDecl declares a linear record type indexed by static parameters.
type TypeDecl struct {
	Pos        diag.Pos
	Name       string
	Pub        bool          // 'pub type': other files may name it
	TypeParams []StaticParam // type box[T: type] { ... }: generic
	Params     []StaticParam
	Requires   []Expr // invariant on the indices
	Fields     []FieldDecl
	// CStruct marks 'extern struct name { fields }': a C struct passed
	// by value across the FFI. Its values are copyable and built
	// anywhere; the parser gives it one index per int and bool field,
	// named like the field (check/cstruct.go).
	CStruct bool
}

// EnumDecl declares a sum type. An enum without index parameters is
// indexed by its tag: State(s) is a State whose variant is s. With
// parameters, each variant may constrain them with 'where'.
type EnumDecl struct {
	Pos        diag.Pos
	Name       string
	Pub        bool          // 'pub enum': other files may name it and its variants
	TypeParams []StaticParam // enum option[T: type] { ... }: generic
	Params     []StaticParam
	Variants   []VariantDecl
	// Linear is set by the checker for a recursive (or otherwise linear)
	// enum, whose values are pointers to heap nodes.
	Linear bool
}

type VariantDecl struct {
	Pos    diag.Pos
	Name   string
	Fields []FieldDecl // payload, in order
	Where  Expr        // nil: no constraint
}

// ExternTypeDecl declares an opaque linear handle owned by C code:
// 'extern type session drop "session_close"'. In C its values are 'void *',
// and free(h) calls the drop function.
type ExternTypeDecl struct {
	Pos  diag.Pos
	Name string
	Pub  bool
	Drop string // the C function that releases a handle
}

// Link is 'link "m"' (a C library: -lm) or 'link "glue.c"' (a C
// source, object or archive file, relative to the file that names it).
type Link struct {
	Path string
	Pos  diag.Pos
	// Src is the C source of a file of the embedded standard library,
	// which is not on disk: cgen puts it after the generated C.
	Src string
}

// IsFile tells whether a link names a file rather than a library.
func (l Link) IsFile() bool {
	for _, ext := range []string{".c", ".o", ".a", ".so", ".dylib"} {
		if len(l.Path) > len(ext) && l.Path[len(l.Path)-len(ext):] == ext {
			return true
		}
	}
	return false
}

type Program struct {
	Enums   []*EnumDecl
	Types   []*TypeDecl
	Decls   []*FnDecl
	Externs []*ExternTypeDecl
	Traits  []*TraitDecl
	Consts  []*ConstDecl
	// Operators are the 'operator + = f' lines.
	Operators []*OperatorDecl
	// Derives are the 'derive Json for T;' items. The checker puts the
	// impls they stand for into Decls (check/derive.go).
	Derives []*DeriveDecl
	// AssocBinds are the 'type Item = int;' lines of every trait impl.
	AssocBinds []*AssocBind
	// ConstScope gives the constants each file may name (its own and
	// those of the files it imports), by diag.Pos.File, in a program
	// merged by the loader; nil: every file may name every constant.
	ConstScope map[string]map[string]bool
	// Links are the 'link' lines; in a program merged by the loader,
	// file paths are resolved against the directory of their file.
	Links []Link
	// Overflow is the file's 'overflow off|warn|check' header line ("" if
	// there is none; the loader gives a merged program OverflowFiles).
	Overflow    string
	OverflowPos diag.Pos
	// OverflowFiles maps a file (diag.Pos.File: "" is the root) to its
	// Overflow line, in a program merged by the loader.
	OverflowFiles map[string]string
	// Checked is the file's 'checked' header line: the loader makes
	// every plain 'fn' of the file a checked fn (FnDecl.Checked; not
	// trusted, extern, convert fns, lemmas, axioms or spec fns).
	Checked    bool
	CheckedPos diag.Pos

	// The fields below describe the source text. The checker and the
	// code generator do not use them; the loader, the formatter and the
	// language server do.

	// Imports are the 'import "path"' lines at the top of the file.
	Imports []Import
	// Items are the top-level declarations in source order.
	Items []Item
	// Comments are all comments of the file, in order.
	Comments []Comment
	// Layout holds source details that the AST itself drops.
	Layout *Layout
}

// Import is 'import "path"': all top-level declarations of another file.
// With 'as alias' they are qualified: the importer writes alias.name.
type Import struct {
	Path  string
	Alias string // "" for a plain import
	Pub   bool   // 'pub import': importers of this file see the imported file's pub names too
	Pos   diag.Pos
}

// Item is one top-level declaration; exactly one of Enum, Type, Fn,
// Impl, Extern, Trait, Const, Operator and Derive is set. End is the position of its last token.
type Item struct {
	Pos, End diag.Pos
	Enum     *EnumDecl
	Type     *TypeDecl
	Fn       *FnDecl
	Impl     *ImplBlock
	Extern   *ExternTypeDecl
	Trait    *TraitDecl
	Const    *ConstDecl
	Operator *OperatorDecl
	Derive   *DeriveDecl
}

// ImplBlock is 'impl T { fns }' as written (each FnDecl also has
// Owner), or 'impl Tr for T { fns }' (Trait and For set, Type the name
// of T when T is a named type; each FnDecl has its own copy of For).
type ImplBlock struct {
	Pos, End diag.Pos
	Type     string
	Trait    string
	For      TypeExpr
	// TypeParams of a generic impl: 'impl[T: Hash] Hash for option[T]'.
	TypeParams []StaticParam
	Fns        []*FnDecl
	Types      []*AssocBind // 'type Item = int;' (impls of traits only)
}

// Layout records what the parser sees but the AST does not keep.
type Layout struct {
	// Ends maps a node to the position of its last token. Keys are
	// *FnDecl, *TypeDecl, *EnumDecl, *TraitDecl, *BlockE, *MatchE, *MatchArm,
	// *SelectE, *SelectArm and every Stmt.
	Ends map[any]diag.Pos
	// Parens marks expressions written inside parentheses.
	Parens map[Expr]bool
	// IntText is the spelling of integer literals written with '_'.
	IntText map[*IntE]string
	// StrText is the source of the str and f-text literals written
	// between """ quotes, which the formatter keeps.
	StrText map[Expr]string
	// EqBody marks functions whose body was written '= expr'.
	EqBody map[*FnDecl]bool
	// Opens maps a *TypeDecl to the position of the '{' of its fields.
	Opens map[any]diag.Pos
}

// ReqCheck is a precondition of a call tested at run time (CallE.ReqChecks).
type ReqCheck struct {
	Cond *CheckTerm
	Pos  diag.Pos
	Msg  string // what failed, for the runtime message
	// Proved: as BinE.RTProved, the checker did prove it (--hardened).
	Proved bool
}

// CheckTerm is a condition over a call's arguments that the C code
// evaluates (ReqCheck). Integers are computed exactly: the checker
// admits only terms whose every intermediate value fits in 127 bits,
// and the C code computes them in __int128.
type CheckTerm struct {
	// Op is "int" (Val), "bool" (Val "true"/"false"), "arg" (argument
	// Arg, then the record fields Path, then Get), "argc"
	// (arg_count()), "neg", "!", "ite", or a binary operator: + - * < <=
	// > >= == != && || ==>.
	Op   string
	Val  string
	Arg  int
	Path []string
	// Get is "val" (an int, u64 or i128), "bool", "len" (of an array or
	// text) or "tag" (of a simple enum) for an "arg".
	Get string
	// Label is the source name of the value an "arg" reads (a
	// parameter, a length like 'n'), for the runtime message; "" for
	// values it does not name.
	Label string
	Args  []*CheckTerm
}
