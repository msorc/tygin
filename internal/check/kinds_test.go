package check

import (
	"go/ast"
	"go/parser"
	"go/token"
	"path/filepath"
	"reflect"
	"sort"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/syntax"
)

// The analyses that look for names and writes in the syntax (walkExpr and
// what is built on it, freeNames) skip a kind they do not know without a
// word, and a skipped write is a false proof. So every kind is listed
// here, with whether it writes by itself, and a new kind or a new field
// fails a test until it is handled.

// exprKinds and stmtKinds are all the kinds of internal/syntax/ast.go.
var exprKinds = []syntax.Expr{
	&syntax.IntE{}, &syntax.BoolE{}, &syntax.StrE{}, &syntax.FloatE{}, &syntax.UnitE{}, &syntax.VarE{},
	&syntax.BinE{}, &syntax.UnE{}, &syntax.CallE{}, &syntax.IndexE{}, &syntax.UpdE{}, &syntax.SliceE{},
	&syntax.IfE{}, &syntax.RecE{}, &syntax.FieldE{}, &syntax.TupleE{}, &syntax.BlockE{}, &syntax.QuantE{},
	&syntax.MatchE{}, &syntax.TryE{}, &syntax.ClosureE{}, &syntax.SelectE{},
}

var stmtKinds = []syntax.Stmt{
	&syntax.LetS{}, &syntax.VarS{}, &syntax.LetTupS{}, &syntax.LetRecS{}, &syntax.AssertS{}, &syntax.ExprS{},
	&syntax.AssignS{}, &syntax.AssignIdxS{}, &syntax.AssignFieldS{}, &syntax.SpawnS{}, &syntax.WhileS{},
	&syntax.ForS{}, &syntax.ReturnS{}, &syntax.DeferS{}, &syntax.RevealS{}, &syntax.BreakS{}, &syntax.ContinueS{},
}

// writers are the kinds that write a place by themselves, in an example
// that writes 'v'. Every other kind writes only through its parts: list
// one here, and teach it to the analyses of TestWriters, if it does not.
// (A 'for x in it' over an iterator writes it: walkWrites.)
var writers = map[string]syntax.Expr{
	"AssignS": stmtExpr(&syntax.AssignS{Name: "v", Val: &syntax.IntE{}}),
	"AssignIdxS": stmtExpr(&syntax.AssignIdxS{Arr: &syntax.VarE{Name: "v"}, Idx: &syntax.IntE{},
		Val: &syntax.IntE{}}),
	"AssignFieldS": stmtExpr(&syntax.AssignFieldS{Place: &syntax.FieldE{X: &syntax.VarE{Name: "v"}, Field: "f"}, Val: &syntax.IntE{}}),
	"CallE":        &syntax.CallE{Name: "replace", Args: []syntax.Expr{&syntax.VarE{Name: "v"}, &syntax.IntE{}, &syntax.IntE{}}},
	"ForS": stmtExpr(&syntax.ForS{Iter: &syntax.VarE{Name: "v"}, Next: []string{"next"},
		Body: &syntax.BlockE{}}),
}

// notWalked are the fields that the analyses need not look into.
var notWalked = map[string]string{
	"BinE.Call":             "set when the body is checked, from L and R",
	"UnE.Call":              "set when the body is checked, from X",
	"CallE.StaticArgs.Val":  "static: erased",
	"RecE.StaticArgs.Val":   "static: erased",
	"TryE.Cleanup":          "copies of the block's 'defer's, which are walked",
	"ClosureE.Requires":     "a contract: erased",
	"ClosureE.Ensures":      "a contract: erased",
	"ExprS.Defer":           "the 'defer' that X is a copy of",
	"LetTupS.Sub.Val":       "a generated name",
	"freeNames: RevealS.Fn": "a spec fn, not a local",
}

func stmtExpr(s syntax.Stmt) syntax.Expr { return &syntax.BlockE{Stmts: []syntax.Stmt{s}} }

func kindOf(x any) string { return reflect.TypeOf(x).Elem().Name() }

// TestKindsListed compares the lists above with the syntax tree.
func TestKindsListed(t *testing.T) {
	files, err := filepath.Glob("../syntax/*.go")
	if err != nil || len(files) == 0 {
		t.Fatal("no source of internal/syntax: ", err)
	}
	var exprs, stmts []string
	for _, name := range files {
		f, err := parser.ParseFile(token.NewFileSet(), name, nil, 0)
		if err != nil {
			t.Fatal(err)
		}
		ast.Inspect(f, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.TypeSpec:
				st, ok := n.Type.(*ast.StructType)
				if !ok {
					return true
				}
				for _, fd := range st.Fields.List { // an Expr embeds Node
					if id, ok := fd.Type.(*ast.Ident); ok && id.Name == "Node" && len(fd.Names) == 0 {
						exprs = append(exprs, n.Name.Name)
					}
				}
			case *ast.FuncDecl:
				if n.Name.Name == "StmtPos" && n.Recv != nil {
					stmts = append(stmts, n.Recv.List[0].Type.(*ast.StarExpr).X.(*ast.Ident).Name)
				}
			}
			return true
		})
	}
	var haveE, haveS []string
	for _, e := range exprKinds {
		haveE = append(haveE, kindOf(e))
	}
	for _, s := range stmtKinds {
		haveS = append(haveS, kindOf(s))
	}
	same := func(what string, want, have []string) {
		sort.Strings(want)
		sort.Strings(have)
		if !reflect.DeepEqual(want, have) {
			t.Errorf("the %s kinds of internal/syntax are\n%v\nand this test knows\n%v\n"+
				"handle the new one in walkExpr, freeNames and the write analyses, then list it here", what, want, have)
		}
	}
	same("expression", exprs, haveE)
	same("statement", stmts, haveS)
}

// plant puts a variable into every place of the node v that holds an
// expression, named by the path of fields to it.
func plant(v reflect.Value, path string, names map[string]bool) {
	mark := func() *syntax.VarE {
		names[path] = true
		return &syntax.VarE{Name: path}
	}
	switch v.Interface().(type) {
	case syntax.Node, syntax.TypeExpr:
		return
	case *syntax.VarE:
		v.Set(reflect.ValueOf(mark()))
		return
	case *syntax.CallE:
		v.Set(reflect.ValueOf(&syntax.CallE{Name: "g", Args: []syntax.Expr{mark()}}))
		return
	case *syntax.FieldE:
		v.Set(reflect.ValueOf(&syntax.FieldE{X: mark(), Field: "f"}))
		return
	case *syntax.BlockE:
		v.Set(reflect.ValueOf(&syntax.BlockE{Result: mark()}))
		return
	case *syntax.LetTupS:
		v.Set(reflect.ValueOf(&syntax.LetTupS{}))
		path += ".Val"
		v.Elem().FieldByName("Val").Set(reflect.ValueOf(mark()))
		return
	case *syntax.DeferS:
		v.Set(reflect.ValueOf(&syntax.DeferS{X: mark()}))
		return
	}
	switch v.Type() {
	case reflect.TypeFor[syntax.Expr]():
		v.Set(reflect.ValueOf(mark()))
		return
	case reflect.TypeFor[syntax.Stmt]():
		v.Set(reflect.ValueOf(&syntax.ExprS{X: mark()}))
		return
	}
	switch v.Kind() {
	case reflect.Slice:
		one := reflect.New(v.Type().Elem()).Elem()
		before := len(names)
		plant(one, path, names)
		if len(names) > before {
			v.Set(reflect.Append(v, one))
		}
	case reflect.Pointer: // an arm, a 'parallel' clause
		if strings.Count(path, ".") > 6 {
			return // a type that holds itself
		}
		one, before := reflect.New(v.Type().Elem()), len(names)
		plant(one.Elem(), path, names)
		if len(names) > before {
			v.Set(one)
		}
	case reflect.Struct:
		if v.Type().PkgPath() == reflect.TypeFor[syntax.VarE]().PkgPath() {
			plantFields(v, path, names)
		}
	}
}

func plantFields(v reflect.Value, path string, names map[string]bool) {
	for i := range v.NumField() {
		if f := v.Type().Field(i); f.IsExported() {
			plant(v.Field(i), path+"."+f.Name, names)
		}
	}
}

// TestKindsWalked looks for the names in every field of every kind.
func TestKindsWalked(t *testing.T) {
	used := map[string]bool{}
	try := func(kind string, e syntax.Expr, names map[string]bool) {
		seen := map[string]map[string]bool{"walkExpr": {}, "freeNames": {}}
		walkExpr(e, func(x syntax.Expr) {
			if v, ok := x.(*syntax.VarE); ok {
				seen["walkExpr"][v.Name] = true
			}
		})
		for _, n := range freeNames(&syntax.ClosureE{Body: e}) {
			seen["freeNames"][n.name] = true
		}
		for by, saw := range seen {
			for n := range names {
				if saw[n] {
					continue
				}
				_, all := notWalked[n]
				_, one := notWalked[by+": "+n]
				if !all && !one {
					t.Errorf("%s does not look into %s", by, n)
				}
				used[n], used[by+": "+n] = true, true
			}
		}
	}
	for _, k := range exprKinds {
		names := map[string]bool{}
		v := reflect.New(reflect.TypeOf(k).Elem())
		if kindOf(k) != "VarE" {
			plantFields(v.Elem(), kindOf(k), names)
		}
		try(kindOf(k), v.Interface().(syntax.Expr), names)
	}
	for _, k := range stmtKinds {
		names := map[string]bool{}
		v := reflect.New(reflect.TypeOf(k).Elem())
		plantFields(v.Elem(), kindOf(k), names)
		try(kindOf(k), stmtExpr(v.Interface().(syntax.Stmt)), names)
	}
	for n := range notWalked {
		if !used[n] {
			t.Errorf("notWalked lists %s, which is walked or does not exist", n)
		}
	}
}

// TestWriters asks every write analysis for the write of each writer.
func TestWriters(t *testing.T) {
	c := &checker{dataWrites: map[string][]bool{"next": {true}}, fieldWrites: fieldWrites{"next": {{"": true}}}}
	for k, e := range writers {
		assigned := map[string]bool{}
		c.assignedIn(e, assigned)
		if !assigned["v"] {
			t.Errorf("assignedIn misses the write of %s", k)
		}
		if k == "AssignS" {
			re := map[string]bool{}
			reassignedIn(e, re)
			if !re["v"] {
				t.Errorf("reassignedIn misses the write of %s", k)
			}
			continue // a whole new value: the paths do not matter
		}
		found := false
		c.fieldWrites.in(e, func(*syntax.CallE) bool { return false }, func(root, _ string) { found = found || root == "v" })
		if !found {
			t.Errorf("fieldWrites.in misses the write of %s", k)
		}
	}
}
