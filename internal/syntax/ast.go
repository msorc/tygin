package syntax

import "github.com/misha/tygin/internal/diag"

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
)

type RType struct {
	Kind  RKind
	Elem  *RType   // for RArr
	Name  string   // for RRec
	Elems []*RType // for RTup
}

// Node is embedded in every expression.
type Node struct {
	Pos diag.Pos
	RT  *RType // set by the checker
}

func (n *Node) Info() *Node { return n }

type Expr interface{ Info() *Node }

type (
	IntE struct {
		Node
		Val int64
	}
	BoolE struct {
		Node
		Val bool
	}
	StrE struct {
		Node
		Val string
	}
	UnitE struct{ Node }
	VarE  struct {
		Node
		Name string
		// LenOf is set by the checker when Name is a static length
		// recovered at runtime from an array: n becomes len(LenOf).
		LenOf string
	}
	BinE struct {
		Node
		Op   string
		L, R Expr
	}
	UnE struct {
		Node
		Op string
		X  Expr
	}
	StaticArg struct {
		Name string
		Val  Expr
		Pos  diag.Pos
	}
	CallE struct {
		Node
		Name       string
		StaticArgs []StaticArg
		Args       []Expr
		Erased     bool // lemma/axiom call: no runtime code
	}
	IndexE struct {
		Node
		Arr Expr
		Idx Expr
	}
	IfE struct {
		Node
		Cond       Expr
		Then, Else Expr // Else may be nil (unit)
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
)

type Stmt interface{ StmtPos() diag.Pos }

type (
	LetS struct {
		Pos  diag.Pos
		Name string
		Ty   TypeExpr // optional
		Val  Expr
	}
	AssertS struct {
		Pos  diag.Pos
		Cond Expr
	}
	AssignIdxS struct {
		Pos           diag.Pos
		Arr, Idx, Val Expr
	}
	ExprS struct {
		Pos diag.Pos
		X   Expr
	}
	// LetTupS: let (a, b) = e;
	LetTupS struct {
		Pos     diag.Pos
		Names   []string
		NamePos []diag.Pos
		Val     Expr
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

func (s *LetTupS) StmtPos() diag.Pos { return s.Pos }
func (s *LetRecS) StmtPos() diag.Pos { return s.Pos }

func (s *LetS) StmtPos() diag.Pos       { return s.Pos }
func (s *AssertS) StmtPos() diag.Pos    { return s.Pos }
func (s *AssignIdxS) StmtPos() diag.Pos { return s.Pos }
func (s *ExprS) StmtPos() diag.Pos      { return s.Pos }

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
	TNat  struct{ Pos diag.Pos }
	TUnit struct{ Pos diag.Pos }
	TStr  struct{ Pos diag.Pos }
	TArr  struct {
		Pos  diag.Pos
		Elem TypeExpr
		Len  Expr
	}
	TRef struct { // &T : borrowed, not consumed
		Pos   diag.Pos
		Inner TypeExpr
	}
	TNamed struct { // a user record type: order(s, p)
		Pos  diag.Pos
		Name string
		Args []Expr
	}
	TTuple struct {
		Pos   diag.Pos
		Elems []TypeExpr
	}
)

func (t *TNamed) TPos() diag.Pos { return t.Pos }
func (t *TTuple) TPos() diag.Pos { return t.Pos }

func (t *TInt) TPos() diag.Pos  { return t.Pos }
func (t *TBool) TPos() diag.Pos { return t.Pos }
func (t *TNat) TPos() diag.Pos  { return t.Pos }
func (t *TUnit) TPos() diag.Pos { return t.Pos }
func (t *TStr) TPos() diag.Pos  { return t.Pos }
func (t *TArr) TPos() diag.Pos  { return t.Pos }
func (t *TRef) TPos() diag.Pos  { return t.Pos }

type DeclKind int

const (
	KFn DeclKind = iota
	KLemma
	KAxiom
)

func (k DeclKind) String() string {
	return [...]string{"fn", "lemma", "axiom"}[k]
}

type StaticParam struct {
	Name string
	Sort string // "int" or "bool"
	Pos  diag.Pos
}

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

type FnDecl struct {
	Owner        string // set for functions inside 'impl T { ... }'
	Pos          diag.Pos
	Kind         DeclKind
	Name         string
	StaticParams []StaticParam
	Params       []Param
	Ret          *Ret // nil: unit
	Requires     []Expr
	Ensures      []Expr
	Decreases    Expr
	Body         Expr // nil for axioms
}

type FieldDecl struct {
	Name string
	Ty   TypeExpr
	Pos  diag.Pos
}

// TypeDecl declares a linear record type indexed by static parameters.
type TypeDecl struct {
	Pos      diag.Pos
	Name     string
	Params   []StaticParam
	Requires []Expr // invariant on the indices
	Fields   []FieldDecl
}

type Program struct {
	Types []*TypeDecl
	Decls []*FnDecl
}
