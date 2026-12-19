package syntax

import "github.com/msorc/tygin/internal/diag"

// declList is what a file holds after its 'import', 'link', 'overflow'
// and 'checked' lines (parser.program).
const declList = "a file holds 'fn', 'type', 'enum', 'trait', 'impl', 'const', 'test fn', 'bench fn', " +
	"'checked fn', 'trusted fn', 'convert fn', 'spec fn', 'opaque spec fn', 'lemma', 'axiom', 'extern fn', " +
	"'extern type', 'extern struct', 'operator' and 'derive' declarations, after its 'import', 'link', 'overflow' and 'checked' lines"

// otherWords are the words other languages start a declaration with:
// what they declare, and the Tygin form ($ is the name written).
var otherWords = map[string]struct{ what, form, name string }{
	"struct":    {"a record is declared with 'type'", "type $ { x: int, y: int }", "point"},
	"record":    {"a record is declared with 'type'", "type $ { x: int, y: int }", "point"},
	"class":     {"Tygin has no classes: a record is declared with 'type', its functions in 'impl'", "type $ { x: int, y: int } impl $ { fn area(p: &$) -> int = p.x }", "point"},
	"data":      {"a record is declared with 'type', a choice of variants with 'enum'", "type $ { x: int, y: int } or enum $ { Circle(r: int), Empty }", "shape"},
	"union":     {"a choice of variants is declared with 'enum'", "enum $ { Circle(r: int), Empty }", "shape"},
	"func":      {"a function is declared with 'fn'", "fn $(x: int) -> int = x", "name"},
	"function":  {"a function is declared with 'fn'", "fn $(x: int) -> int = x", "name"},
	"fun":       {"a function is declared with 'fn'", "fn $(x: int) -> int = x", "name"},
	"def":       {"a function is declared with 'fn'", "fn $(x: int) -> int = x", "name"},
	"interface": {"an interface is a 'trait'", "trait $ { fn area(s: &Self) -> int }", "Shape"},
	"protocol":  {"an interface is a 'trait'", "trait $ { fn area(s: &Self) -> int }", "Shape"},
	"trait":     {"a trait is a name and a block of methods", "trait $ { fn area(s: &Self) -> int }", "Shape"},
	"let":       {"there are no global variables: 'let' goes inside a function; a constant, whose name starts with a capital letter, is declared with 'const'", "const LIMIT = 10", ""},
	"var":       {"there are no global variables: 'var' goes inside a function; a constant, whose name starts with a capital letter, is declared with 'const'", "const LIMIT = 10", ""},
	"static":    {"there are no global variables; a constant, whose name starts with a capital letter, is declared with 'const'", "const LIMIT = 10", ""},
	"use":       {"a file is imported by its path, before all declarations", `import "std/vec"`, ""},
	"using":     {"a file is imported by its path, before all declarations", `import "std/vec"`, ""},
	"include":   {"a file is imported by its path, before all declarations", `import "std/vec"`, ""},
	"from":      {"a file is imported by its path, before all declarations", `import "std/vec"`, ""},
	"requires":  {"clauses go between the result type and the body", "fn f(x: int) -> (r: int) requires x > 0 ensures r > x { x + 1 }", ""},
	"ensures":   {"clauses go between the result type and the body", "fn f(x: int) -> (r: int) requires x > 0 ensures r > x { x + 1 }", ""},
	"decreases": {"clauses go between the result type and the body", "fn f(n: nat) -> int decreases n { .. }", ""},
	"public":    {"a declaration other files may use starts with 'pub'", "pub fn name(x: int) -> int = x", ""},
	"export":    {"a declaration other files may use starts with 'pub'", "pub fn name(x: int) -> int = x", ""},
}

// notDecl is the error for the token t (just read) where a declaration
// should start.
func (p *parser) notDecl(t Token) *diag.Error {
	if p.inImpl {
		return diag.Errorf(t.Pos, "expected 'fn' or '}' in an 'impl' block, found %s", t).
			Note("an 'impl' block holds functions, each 'fn name(...) -> T { ... }' (with 'pub' for other files to call it); fields and other declarations go outside it")
	}
	err := diag.Errorf(t.Pos, "expected a declaration at top level, found %s", t)
	if t.Kind == StrLit {
		return err.Note("%s", declList)
	}
	if w, ok := otherWords[t.Text]; ok {
		name := w.name
		if n := p.peek(); n.Kind == Ident && name != "" {
			name = n.Text
		}
		form := ""
		for _, r := range w.form {
			if r == '$' {
				form += name
			} else {
				form += string(r)
			}
		}
		return err.Note("%s: %s", w.what, form)
	}
	switch t.Text {
	case "}":
		return err.Note("this '}' closes nothing: the declaration before it has ended already")
	case "overflow", "link", "checked":
		return err.Note("a '%s' line goes at the top of the file, with the imports", t.Text)
	}
	if t.Kind == Ident && (p.is("(") || p.is("=") || p.is(".")) || t.Kind == Keyword && statementWords[t.Text] {
		err = err.Note("statements go inside a function; the program starts in: fn main() { ... }")
	}
	return err.Note("%s", declList)
}

// statementWords are the keywords that start a statement.
var statementWords = map[string]bool{"if": true, "match": true, "while": true, "for": true, "assert": true, "spawn": true, "select": true}
