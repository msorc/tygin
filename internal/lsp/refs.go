package lsp

import (
	"fmt"
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/check"
	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/names"
	"github.com/msorc/tygin/internal/syntax"
)

// Name resolution for references and rename.
//
// The language server resolves identifiers lexically, per file: every
// identifier token gets a key naming what it refers to, and two tokens
// refer to the same thing when their keys are equal. Keys are
//
//	top|FILE|NAME      a top-level declaration (fn, const, enum, variant, type, trait, method, extern)
//	field|NAME         a record field or variant payload field (by name: the server has no types)
//	arg|KEY|NAME       a parameter, static parameter or result name of a top-level declaration
//	                   (also what a static argument 'f[n = e]' names)
//	local|FILE|L:C|NAME  a local, bound at that position (let, var, for, match arm, closure, quantifier)
//	imp|FILE|L:C|NAME  a name no one declares inside a declaration (an implicit index such as the n of
//	                   'arr(int, n)')
//	""                 built-ins and anything unresolved
//
// Scopes are found from the token stream (braces, statement ends, arm
// bodies), so renaming works on programs that do not check.

type occ struct {
	idx    int      // token index
	pos    diag.Pos // of the name token (File is not set)
	n      int      // length in bytes
	name   string
	key    string
	decl   bool
	sh     string // set when the token is both a field name and a local (a shorthand 'let T { f }'): the field
	dotted bool   // written after a ".": x.n
}

type binder struct {
	name     string
	tok      int
	from, to int // the token range where the name is visible
	key      string
	sh       string
}

type fileAn struct {
	f       *load.File
	abs     string
	toks    []syntax.Token
	occs    []*occ
	binders []*binder
	unitOf  []int
	units   []*unit
	match   []int
	encl    []int // the open bracket around each token, or -1
	claimed map[int]bool
	labels  map[int]bool // tokens that are field names in a literal, pattern or declaration
}

type unit struct {
	kind       string // fn, type, enum, trait
	start, end int
	name       string
	base       string // prefix of the keys of its parameters
	trait      bool   // a method of 'impl Tr for T'
	fieldsAt   int    // a type: the index of the "{" of its fields
}

// rootAn is what is known about one loaded program.
type rootAn struct {
	res       *load.Result
	decl      map[*load.File]map[string]string
	fields    map[string]map[string]bool // field name -> owners
	fnFields  map[string]bool            // fields of function type: x.f(args) calls the field, else f(x, args)
	kinds     map[string]string          // top key -> kind
	venum     map[string]string          // variant key -> its enum's key
	stdFields map[string]bool            // field names a standard library type declares
	files     []*fileAn
}

var preludeFields = check.PreludeFields()

var builtinNames = func() map[string]bool {
	m := map[string]bool{}
	for n := range names.Builtins {
		m[n] = true
	}
	for _, n := range check.BuiltinNames() {
		m[n] = true
	}
	for _, n := range []string{"Eq", "Ord", "Copy", "Show", "Self", "sender", "receiver", "task", "seq", "text", "file", "line", "opened",
		"maybe_int", "Eof", "Line", "OpenFailed", "Opened", "NotInt", "IsInt", "after", "closed", "old", "to_str",
		"byte", "in", "dyn", "own", "once", "_", "result", "option", "maybe", "maybe_float", "maybe_u64", "NotU64", "IsU64", "env", "Nothing", "Just", "Ok", "Err", "None", "Some", "Unset", "Set", "NotFloat", "IsFloat", "maybe_f32", "NotF32", "IsF32", "int", "u64", "i128", "bool", "nat", "str", "float", "f32", "unit", "arr"} {
		m[n] = true
	}
	return m
}()

// ---- lexing ----

func lexAll(src string) ([]syntax.Token, bool) {
	toks, _, err := syntax.LexFile("", src)
	if err != nil {
		return nil, false
	}
	var out []syntax.Token
	for _, t := range toks {
		switch t.Kind {
		case syntax.EOF:
		case syntax.FmtLit:
			out = append(out, fmtHoles(t)...)
		default:
			out = append(out, t)
		}
	}
	return out, true
}

// fmtHoles lexes the expressions inside the holes of an f-text.
func fmtHoles(t syntax.Token) []syntax.Token {
	var out []syntax.Token
	s := t.Text
	for i := 0; i < len(s); {
		switch {
		case s[i] == '\\':
			i += 2
		case (s[i] == '{' || s[i] == '}') && i+1 < len(s) && s[i+1] == s[i]:
			i += 2
		case s[i] == '{':
			e, spec := holeBounds(s, i)
			if e < 0 {
				return out
			}
			inner := s[i+1 : spec]
			sub, _, err := syntax.LexFile("", inner)
			if err == nil {
				for _, st := range sub {
					if st.Kind == syntax.EOF || st.Pos.Line != 1 {
						continue
					}
					at := t.At(i + 1)
					st.Pos = diag.Pos{Line: at.Line, Col: at.Col + st.Pos.Col - 1}
					st.Raw = holeMark(t.Pos)
					out = append(out, st)
				}
			}
			i = e + 1
		default:
			i++
		}
	}
	return out
}

// holeBounds returns the index of the '}' closing the hole opened at
// s[i], and where the expression ends (before a ':' format spec).
func holeBounds(s string, i int) (end, exprEnd int) {
	depth := 0
	exprEnd = -1
	for j := i; j < len(s); j++ {
		switch s[j] {
		case '"':
			for j++; j < len(s) && s[j] != '"'; j++ {
				if s[j] == '\\' {
					j++
				}
			}
		case '{', '(', '[':
			depth++
		case '}', ')', ']':
			depth--
			if depth == 0 {
				if exprEnd < 0 {
					exprEnd = j
				}
				return j, exprEnd
			}
		case ':':
			if depth == 1 && exprEnd < 0 && !(j+1 < len(s) && s[j+1] == ':') && !(j > 0 && s[j-1] == ':') {
				exprEnd = j
			}
		}
	}
	return -1, -1
}

// ---- declarations ----

// declaredNames lists the top-level names a file declares, as written
// (without the qualified-import prefix), with a kind.
func declaredNames(f *load.File) map[string]string {
	m := map[string]string{}
	if f.Prog == nil {
		return m
	}
	strip := f.Written
	for _, it := range f.Prog.Items {
		switch {
		case it.Fn != nil:
			m[strip(it.Fn.Name)] = "fn"
		case it.Impl != nil:
			if it.Impl.Trait == "" {
				for _, d := range it.Impl.Fns {
					m[strip(d.Name)] = "fn"
				}
			}
		case it.Enum != nil:
			m[strip(it.Enum.Name)] = "enum"
			for _, v := range it.Enum.Variants {
				m[strip(v.Name)] = "variant"
			}
		case it.Type != nil:
			m[strip(it.Type.Name)] = "type"
		case it.Extern != nil:
			m[strip(it.Extern.Name)] = "extern"
		case it.Const != nil:
			m[strip(it.Const.Name)] = "const"
		case it.Trait != nil:
			m[strip(it.Trait.Name)] = "trait"
			for _, d := range it.Trait.Methods {
				m[strip(d.Name)] = "fn"
			}
		}
	}
	return m
}

func newRootAn(res *load.Result) *rootAn {
	r := &rootAn{res: res, decl: map[*load.File]map[string]string{},
		fields: map[string]map[string]bool{}, fnFields: map[string]bool{}, kinds: map[string]string{}, venum: map[string]string{}, stdFields: map[string]bool{}}
	// The payload fields of the built-in enums (option's 'value'): read
	// in contracts as 'o.value', declared in no file, never renamed.
	for name, owners := range preludeFields {
		r.fields[name] = map[string]bool{}
		for _, ow := range owners {
			r.fields[name][ow] = true
		}
		r.stdFields[name] = true
	}
	for _, f := range res.Files {
		d := declaredNames(f)
		r.decl[f] = d
		for n, k := range d {
			r.kinds[topKey(f.Abs, n)] = k
		}
		if f.Prog == nil {
			continue
		}
		addField := func(name, owner string) {
			if r.fields[name] == nil {
				r.fields[name] = map[string]bool{}
			}
			r.fields[name][owner] = true
			if f.ReadOnly() {
				r.stdFields[name] = true
			}
		}
		for _, it := range f.Prog.Items {
			switch {
			case it.Type != nil:
				for _, fd := range it.Type.Fields {
					addField(fd.Name, it.Type.Name)
					if _, ok := fd.Ty.(*syntax.TFn); ok {
						r.fnFields[fd.Name] = true
					}
				}
			case it.Enum != nil:
				for _, v := range it.Enum.Variants {
					r.venum[topKey(f.Abs, strings.TrimPrefix(v.Name, f.Prefix+"."))] = topKey(f.Abs, strings.TrimPrefix(it.Enum.Name, f.Prefix+"."))
					for _, fd := range v.Fields {
						addField(fd.Name, it.Enum.Name+"."+v.Name)
					}
				}
			}
		}
	}
	return r
}

func topKey(abs, name string) string { return "top|" + abs + "|" + name }

func posKey(p diag.Pos) string { return fmt.Sprintf("%d:%d", p.Line, p.Col) }

func lessPos(a, b diag.Pos) bool { return a.Line < b.Line || (a.Line == b.Line && a.Col < b.Col) }

// ---- the file analysis ----

func (r *rootAn) analyze(f *load.File) *fileAn {
	toks, ok := lexAll(f.Src)
	if !ok || f.Prog == nil {
		return nil
	}
	a := &fileAn{f: f, abs: f.Abs, toks: toks, match: make([]int, len(toks)), unitOf: make([]int, len(toks))}
	n := len(toks)
	for i := range a.match {
		a.match[i] = -1
		a.unitOf[i] = -1
	}
	var stack []int
	for i, t := range toks {
		if t.Kind != syntax.Punct {
			continue
		}
		switch t.Text {
		case "(", "[", "{":
			stack = append(stack, i)
		case ")", "]", "}":
			if len(stack) > 0 {
				j := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				a.match[i], a.match[j] = j, i
			}
		}
	}
	a.encl = make([]int, n)
	stack = stack[:0]
	for i, t := range toks {
		a.encl[i] = -1
		if len(stack) > 0 {
			a.encl[i] = stack[len(stack)-1]
		}
		if t.Kind == syntax.Punct {
			switch t.Text {
			case "(", "[", "{":
				stack = append(stack, i)
			case ")", "]", "}":
				if len(stack) > 0 {
					stack = stack[:len(stack)-1]
				}
			}
		}
	}
	a.findUnits(r)
	a.collect(r)
	a.resolve(r)
	return a
}

// tokAt is the index of the first token at or after p.
func (a *fileAn) tokAt(p diag.Pos) int {
	return sort.Search(len(a.toks), func(i int) bool { return !lessPos(a.toks[i].Pos, p) })
}

// tokLast is the index of the last token at or before p.
func (a *fileAn) tokLast(p diag.Pos) int {
	j := sort.Search(len(a.toks), func(i int) bool { return lessPos(p, a.toks[i].Pos) }) - 1
	// the holes of an f-text that starts at p come after p
	for j+1 < len(a.toks) && a.toks[j+1].Raw == holeMark(p) {
		j++
	}
	return j
}

// holeMark is Raw of the tokens of an f-text's holes: it names the text.
func holeMark(p diag.Pos) string { return fmt.Sprintf("\x00hole%d:%d", p.Line, p.Col) }

func (a *fileAn) isDeclKw(i int) bool {
	return a.isK(i, "fn") || a.isK(i, "lemma") || a.isK(i, "axiom")
}

func (a *fileAn) isP(i int, s string) bool {
	return i >= 0 && i < len(a.toks) && a.toks[i].Kind == syntax.Punct && a.toks[i].Text == s
}

func (a *fileAn) isK(i int, s string) bool {
	return i >= 0 && i < len(a.toks) && a.toks[i].Kind == syntax.Keyword && a.toks[i].Text == s
}

func (a *fileAn) isIdent(i int) bool {
	return i >= 0 && i < len(a.toks) && a.toks[i].Kind == syntax.Ident
}

// endsOperand reports whether the token at i ends an operand, so that a
// '|' or '&' after it is the binary (bitwise) operator, not a closure's
// parameter list or a borrow in a type.
func (a *fileAn) endsOperand(i int) bool {
	if i < 0 || i >= len(a.toks) {
		return false
	}
	switch t := a.toks[i]; t.Kind {
	case syntax.Ident, syntax.IntLit, syntax.FloatLit, syntax.StrLit, syntax.FmtLit:
		return true
	case syntax.Keyword:
		return t.Text == "true" || t.Text == "false"
	}
	return a.isP(i, ")") || a.isP(i, "]") || a.isP(i, "?")
}

func (a *fileAn) isCloser(i int) bool {
	return a.isP(i, ")") || a.isP(i, "]") || a.isP(i, "}")
}

// skip returns the index of the matching closer if i opens a bracket.
func (a *fileAn) skip(i int) int {
	if i >= 0 && i < len(a.toks) && a.toks[i].Kind == syntax.Punct {
		switch a.toks[i].Text {
		case "(", "[", "{":
			if a.match[i] >= 0 {
				return a.match[i]
			}
			return len(a.toks) - 1
		}
	}
	return i
}

func (a *fileAn) fnKeyword(i int) int {
	if i < 0 {
		i = 0
	}
	if a.isDeclKw(i) {
		return i
	}
	if a.isDeclKw(i - 1) {
		return i - 1
	}
	for j := i; j < len(a.toks) && j < i+8; j++ {
		if a.isDeclKw(j) {
			return j
		}
	}
	return -1
}

func (a *fileAn) findUnits(r *rootAn) {
	abs := a.abs
	ends := map[any]diag.Pos{}
	if a.f.Prog.Layout != nil {
		ends = a.f.Prog.Layout.Ends
	}
	strip := func(n string) string {
		if a.f.Prefix != "" {
			return strings.TrimPrefix(n, a.f.Prefix+".")
		}
		return n
	}
	add := func(u *unit) {
		if u.start < 0 || u.end < u.start || u.end >= len(a.toks) {
			return
		}
		a.units = append(a.units, u)
		for i := u.start; i <= u.end; i++ {
			a.unitOf[i] = len(a.units) - 1
		}
	}
	fnUnit := func(fd *syntax.FnDecl, itemEnd int, top, trait bool) {
		k := a.fnKeyword(a.tokAt(fd.Pos))
		if k < 0 {
			return
		}
		end := itemEnd
		if e, ok := ends[fd]; ok {
			if j := a.tokLast(e); j >= k {
				end = j
			}
		}
		name := strip(fd.Name)
		u := &unit{kind: "fn", start: k, end: end, name: name, trait: trait}
		if top {
			u.base = "arg|" + topKey(abs, name) + "|"
		} else {
			u.base = "arg|local|" + abs + "|" + posKey(a.toks[k].Pos) + "|"
		}
		add(u)
	}
	for _, it := range a.f.Prog.Items {
		s, e := a.tokAt(it.Pos), a.tokLast(it.End)
		if s > e || e < 0 {
			continue
		}
		switch {
		case it.Fn != nil:
			fnUnit(it.Fn, e, true, false)
		case it.Impl != nil:
			for _, fd := range it.Impl.Fns {
				fnUnit(fd, e, it.Impl.Trait == "", it.Impl.Trait != "")
			}
		case it.Trait != nil:
			for _, fd := range it.Trait.Methods {
				fnUnit(fd, e, true, false)
			}
		case it.Type != nil, it.Enum != nil:
			kw := s
			// 'extern struct name { .. }' has no keyword 'type': its
			// contextual 'struct' starts the unit the same way.
			for kw < e && !a.isK(kw, "type") && !a.isK(kw, "enum") && !(it.Type != nil && it.Type.CStruct && a.toks[kw].Text == "struct") {
				kw++
			}
			name := ""
			kind := "type"
			if it.Type != nil {
				name = strip(it.Type.Name)
			} else {
				name, kind = strip(it.Enum.Name), "enum"
			}
			fa := e + 1
			for j := kw; j <= e; j++ {
				if a.isP(j, "{") && a.encl[j] < 0 {
					fa = j
					break
				}
			}
			add(&unit{kind: kind, start: kw, end: e, name: name, base: "arg|" + topKey(abs, name) + "|", fieldsAt: fa})
		}
	}
	// nested units (methods) come after their item: make them win
	sort.SliceStable(a.units, func(i, j int) bool { return a.units[i].start < a.units[j].start })
	for i := range a.unitOf {
		a.unitOf[i] = -1
	}
	for ui, u := range a.units {
		for i := u.start; i <= u.end; i++ {
			a.unitOf[i] = ui
		}
	}
}

func (a *fileAn) addBinder(tok, from, to int, key, sh string) {
	t := a.toks[tok]
	a.binders = append(a.binders, &binder{name: t.Text, tok: tok, from: from, to: to, key: key, sh: sh})
}

func (a *fileAn) localKey(tok int) string {
	t := a.toks[tok]
	return "local|" + a.abs + "|" + posKey(t.Pos) + "|" + t.Text
}

// collect finds the binders and the field names, claiming their tokens.
func (a *fileAn) collect(r *rootAn) {
	n := len(a.toks)
	claimed := map[int]bool{}
	a.labels = map[int]bool{}
	fieldOcc := func(i int, decl bool) {
		t := a.toks[i]
		a.labels[i] = true
		a.occs = append(a.occs, &occ{idx: i, pos: t.Pos, n: len(t.Text), name: t.Text, key: "field|" + t.Text, decl: decl})
		claimed[i] = true
	}
	// 'derive Json for T { field as "name", strict }': its contextual words
	// are no names, and the options of a record name its fields (those of an
	// enum its variants, which resolve finds)
	for _, it := range a.f.Prog.Items {
		if it.Derive == nil {
			continue
		}
		claimed[a.tokAt(it.Pos)] = true
		n, _ := it.Derive.For.(*syntax.TNamed)
		for _, o := range it.Derive.Opts {
			i := a.tokAt(o.Pos)
			if o.As == nil {
				claimed[i] = true
				continue
			}
			claimed[i+1] = true // as
			if n != nil && r.decl[a.f][a.f.Written(n.Name)] == "type" {
				fieldOcc(i, false)
			}
		}
	}
	// the type parameters of a generic impl ('impl[T: Hash] ...') or derive
	// are bound in the whole block
	for _, it := range a.f.Prog.Items {
		if (it.Impl == nil || len(it.Impl.TypeParams) == 0) && (it.Derive == nil || len(it.Derive.TypeParams) == 0) {
			continue
		}
		s, e := a.tokAt(it.Pos), a.tokLast(it.End)
		if s < 0 || s > e || !a.isP(s+1, "[") || a.match[s+1] < 0 {
			continue
		}
		for t := s + 2; t < a.match[s+1]; t++ {
			if a.isIdent(t) && (a.isP(t-1, "[") || a.isP(t-1, ",")) {
				a.addBinder(t, s, e, a.localKey(t), "")
				claimed[t] = true
			}
			t = a.skip(t)
		}
	}
	var stack []int
	for i := 0; i < n; i++ {
		t := a.toks[i]
		ui := a.unitOf[i]
		var u *unit
		if ui >= 0 {
			u = a.units[ui]
		}
		if t.Kind == syntax.Punct {
			switch t.Text {
			case "(", "[", "{":
				stack = append(stack, i)
			case ")", "]", "}":
				if len(stack) > 0 {
					stack = stack[:len(stack)-1]
				}
			}
		}
		// unit headers
		if u != nil && i == u.start {
			a.header(u, claimed, fieldOcc)
		}
		if u == nil {
			continue
		}
		enclosing := u.end
		if len(stack) > 0 && a.isP(stack[len(stack)-1], "{") && a.match[stack[len(stack)-1]] >= 0 {
			enclosing = a.match[stack[len(stack)-1]]
		}
		switch {
		case claimed[i]:
		case t.Kind == syntax.Keyword && (t.Text == "let" || t.Text == "var") && u.kind == "fn":
			a.letPattern(i, enclosing, u, claimed, fieldOcc)
		case t.Kind == syntax.Keyword && t.Text == "for" && u.kind == "fn" && a.isIdent(i+1) &&
			(a.toks[i+2].Text == "in" || (a.isP(i+2, ",") && a.isIdent(i+3) && a.toks[i+4].Text == "in")):
			// for i in lo..hi [rev] [step e], for x in a, for i, x in a
			vars := []int{i + 1}
			in := i + 2
			if a.isP(i+2, ",") {
				vars, in = append(vars, i+3), i+4
			}
			body := in + 1
			for body < n && !a.isP(body, "{") {
				body = a.skip(body) + 1
			}
			from := in + 1
			for from < n && !a.isP(from, "{") && !a.isK(from, "invariant") && !a.isK(from, "ensures") &&
				!(a.isIdent(from) && (a.toks[from].Text == "owns" || a.toks[from].Text == "reduce") && a.isIdent(from+1)) {
				if a.isIdent(from) && (a.toks[from].Text == "rev" || a.toks[from].Text == "step") {
					claimed[from] = true // contextual words of the loop header
				}
				from = a.skip(from) + 1
			}
			to := u.end
			if body < n && a.match[body] >= 0 {
				to = a.match[body]
			}
			for _, v := range vars {
				a.addBinder(v, from, to, a.localKey(v), "")
				claimed[v] = true
			}
			claimed[in] = true
		case t.Kind == syntax.Keyword && (t.Text == "match" || t.Text == "select") && u.kind == "fn":
			a.arms(i, t.Text == "select", u, claimed)
		case t.Kind == syntax.Punct && t.Text == "|" && u.kind == "fn" && !a.endsOperand(i-1):
			q := i + 1
			for q < n && !a.isP(q, "|") {
				q = a.skip(q) + 1
			}
			if q >= n {
				break
			}
			to := q
			for r := q + 1; r < n; r = a.skip(r) + 1 {
				if a.isCloser(r) || a.isP(r, ",") || a.isP(r, ";") {
					break
				}
				to = a.skip(r)
			}
			for j := i + 1; j < q; j++ {
				if a.isIdent(j) && (a.isP(j-1, "|") || a.isP(j-1, ",")) {
					a.addBinder(j, q, to, a.localKey(j), "")
					claimed[j] = true
				}
				j = a.skip(j)
			}
			i = q
		case t.Kind == syntax.Keyword && (t.Text == "forall" || t.Text == "exists"):
			q := i + 1
			trig := -1 // the first trigger group '{a[i]}', between the vars and '::'
			for q < n && !a.isP(q, "::") && !a.isCloser(q) && !a.isP(q, ";") {
				if a.isP(q, "{") {
					if trig < 0 {
						trig = q
					}
					q = a.skip(q)
				}
				q++
			}
			if !a.isP(q, "::") {
				break
			}
			vars, from := q, q
			if trig >= 0 {
				vars, from = trig, trig // the triggers see the bound vars
			}
			to := q
			for r := q + 1; r < n; r = a.skip(r) + 1 {
				if a.isCloser(r) || a.isP(r, ",") || a.isP(r, ";") || a.isP(r, "{") ||
					a.isK(r, "requires") || a.isK(r, "ensures") || a.isK(r, "decreases") || a.isK(r, "invariant") {
					break
				}
				to = a.skip(r)
			}
			for j := i + 1; j < vars; j++ {
				if a.isIdent(j) && (a.isP(j-1, ",") || j == i+1) {
					a.addBinder(j, from, to, a.localKey(j), "")
					claimed[j] = true
				}
			}
		case t.Kind == syntax.Ident && a.isP(i+1, ":") && (a.isP(i-1, "{") || a.isP(i-1, ",") || (u.kind == "enum" && a.isP(i-1, "(")) ||
			u.kind == "type" && a.isK(i-1, "pub") && (a.isP(i-2, "{") || a.isP(i-2, ","))) && len(stack) > 0: // 'pub id: int'
			top := stack[len(stack)-1]
			switch {
			case a.isP(top, "{"):
				fieldOcc(i, u.kind == "type")
			case a.isP(top, "(") && u.kind == "enum":
				fieldOcc(i, true)
			}
		}
	}
	// variant names in enum items are declarations
	sort.Slice(a.binders, func(i, j int) bool { return a.binders[i].tok < a.binders[j].tok })
	for _, b := range a.binders {
		t := a.toks[b.tok]
		a.occs = append(a.occs, &occ{idx: b.tok, pos: t.Pos, n: len(t.Text), name: t.Text, key: b.key, decl: true, sh: b.sh})
	}
	a.claimed = claimed
}

// header reads the parameters of a unit.
func (a *fileAn) header(u *unit, claimed map[int]bool, fieldOcc func(int, bool)) {
	j := u.start + 2 // after the keyword and the name
	hb := func(i int) {
		a.addBinder(i, u.start, u.end, u.base+a.toks[i].Text, "")
		claimed[i] = true
	}
	if a.isP(j, "[") && a.match[j] >= 0 {
		for t := j + 1; t < a.match[j]; t++ {
			if a.isIdent(t) && (a.isP(t-1, "[") || a.isP(t-1, ",")) {
				hb(t)
			}
			t = a.skip(t)
		}
		j = a.match[j] + 1
	}
	if a.isP(j, "(") && a.match[j] >= 0 {
		for t := j + 1; t < a.match[j]; t++ {
			if a.isIdent(t) && (a.isP(t-1, "(") || a.isP(t-1, ",")) && (u.kind != "fn" || a.isP(t+1, ":")) {
				hb(t)
			}
			t = a.skip(t)
		}
		j = a.match[j] + 1
	}
	if u.kind == "fn" && a.isP(j, "->") && a.isP(j+1, "(") && a.match[j+1] >= 0 {
		for t := j + 2; t < a.match[j+1]; t++ {
			if a.isIdent(t) && (a.isP(t-1, "(") || a.isP(t-1, ",")) && a.isP(t+1, ":") {
				hb(t)
			}
			t = a.skip(t)
		}
	}
}

// letPattern reads the binders of a let or var.
func (a *fileAn) letPattern(i, enclosing int, u *unit, claimed map[int]bool, fieldOcc func(int, bool)) {
	n := len(a.toks)
	j := i + 1
	type bd struct {
		tok int
		sh  string
	}
	var bs []bd
	end := j
	switch {
	case a.isIdent(j) && a.isP(j+1, "{") && a.match[j+1] >= 0:
		cl := a.match[j+1]
		for k := j + 2; k < cl; k++ {
			if !a.isIdent(k) {
				continue
			}
			if a.isP(k+1, ":") && a.isIdent(k+2) {
				fieldOcc(k, false)
				bs = append(bs, bd{k + 2, ""})
				k += 2
			} else {
				fieldOcc(k, false) // the token is a field and a local
				bs = append(bs, bd{k, a.toks[k].Text})
			}
		}
		end = cl
	case a.isP(j, "(") && a.match[j] >= 0:
		for k := j + 1; k < a.match[j]; k++ {
			if a.isIdent(k) && a.toks[k].Text != "_" {
				bs = append(bs, bd{k, ""})
			}
		}
		end = a.match[j]
	case a.isIdent(j):
		bs = append(bs, bd{j, ""})
		end = j
	}
	from := end + 1
	for from < n && !a.isP(from, ";") && !a.isCloser(from) {
		from = a.skip(from) + 1
	}
	for _, b := range bs {
		if a.toks[b.tok].Text == "_" {
			continue
		}
		a.addBinder(b.tok, from, enclosing, a.localKey(b.tok), b.sh)
		claimed[b.tok] = true
	}
}

// arms finds the binders of the arms of a match or select at token i.
func (a *fileAn) arms(i int, sel bool, u *unit, claimed map[int]bool) {
	n := len(a.toks)
	open := i + 1
	for open < n && !a.isP(open, "{") {
		open = a.skip(open) + 1
	}
	if open >= n || a.match[open] < 0 {
		return
	}
	cl := a.match[open]
	p := open + 1
	for p < cl {
		q := p
		for q < cl && !a.isP(q, "=>") {
			q = a.skip(q) + 1
		}
		if q >= cl {
			return
		}
		r := q + 1
		end := r
		if a.isP(r, "{") && a.match[r] >= 0 {
			end = a.match[r]
		} else {
			for end < cl && !a.isP(end, ",") {
				end = a.skip(end) + 1
			}
			end--
		}
		var bs []int
		if sel {
			if a.isIdent(p) && a.isP(p+1, "=") {
				bs = append(bs, p)
			}
		} else {
			for k := p; k < q; k++ {
				if a.isP(k, "(") && a.match[k] >= 0 {
					for m := k + 1; m < a.match[k]; m++ {
						if a.isIdent(m) && a.toks[m].Text != "_" && (a.isP(m-1, "(") || a.isP(m-1, ",")) {
							bs = append(bs, m)
						}
					}
					break
				}
			}
		}
		for _, b := range bs {
			a.addBinder(b, q, end, a.localKey(b), "")
			claimed[b] = true
		}
		p = end + 1
		if p < cl && a.isP(p, ",") {
			p++
		}
		if end < r {
			p = r + 1 // an empty arm body: keep going
		}
	}
}
