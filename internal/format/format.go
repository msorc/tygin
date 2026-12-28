// Package format prints a parsed Tygin program back as canonical source.
//
// The layout rules are deliberately simple and deterministic:
//
//   - Two spaces of indentation, one space around binary operators and
//     after commas, one statement per line.
//   - Parentheses the author wrote are kept; others are added only where
//     the grammar needs them.
//   - A block, 'if', 'match' or enum body stays on one line when it was
//     written on one line, has no statements and no comments, and the
//     line fits in Width columns. Otherwise it is broken: one statement,
//     arm or variant per line.
//   - A function, record type or 'while' header stays on one line when
//     it was written on one line, has no comments and fits in Width
//     columns. Otherwise each requires/ensures/decreases/invariant
//     clause goes on its own line, indented one level, and the body's
//     '{' (or '= expr') starts a line of its own.
//   - A '= expr' body written on the header's line stays there if it
//     fits (a block-like body may break after its opening line);
//     otherwise it goes on the next line, indented one level.
//   - A statement-level chain of one operator (a + b + c) that does not
//     fit is filled onto continuation lines starting with the operator.
//   - A chain of method calls (a.f(x).g(y)?.h()) that is a statement's
//     value, a result or the body of an arm, and does not fit, is broken
//     before every call: one call per line, indented one level. The first
//     call stays on the line of a plain receiver. A chain that fits goes
//     on one line. Other expressions are never wrapped.
//   - Record fields always go one per line, with a trailing comma.
//   - Comments are kept. A comment on its own line stays before the
//     declaration, statement, field or arm that follows it; a comment
//     after code stays at the end of that line (consecutive trailing
//     comments are aligned). A comment in the middle of an expression
//     moves to the end of the line the expression ends on.
//   - At most one blank line is kept between items, and none at the
//     start or end of a block.
package format

import (
	"slices"
	"sort"
	"strconv"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
)

// Width is the line width the layout rules aim for.
const Width = 80

// Source parses src and returns it formatted. file is used only for
// positions in a parse error.
func Source(file, src string) (string, *diag.Error) {
	prog, err := syntax.ParseFile(file, src)
	if err != nil {
		return "", err
	}
	return Program(prog), nil
}

// Program prints a program parsed by syntax.Parse or syntax.ParseFile
// (it needs Program.Items, Comments and Layout).
func Program(prog *syntax.Program) string {
	p := newPrinter(prog.Layout, prog.Comments)
	p.lastLine = 0
	// Imports and links, in source order.
	ims, lns := prog.Imports, prog.Links
	ov := prog.Overflow
	ck := prog.Checked
	for len(ims) > 0 || len(lns) > 0 || ov != "" || ck {
		if ck && (len(ims) == 0 || prog.CheckedPos.Before(ims[0].Pos)) && (len(lns) == 0 || prog.CheckedPos.Before(lns[0].Pos)) &&
			(ov == "" || prog.CheckedPos.Before(prog.OverflowPos)) {
			p.item(prog.CheckedPos)
			p.write("checked")
			p.lastLine = prog.CheckedPos.Line
			ck = false
			continue
		}
		if ov != "" && (len(ims) == 0 || prog.OverflowPos.Before(ims[0].Pos)) && (len(lns) == 0 || prog.OverflowPos.Before(lns[0].Pos)) {
			p.item(prog.OverflowPos)
			p.write("overflow " + ov)
			p.lastLine = prog.OverflowPos.Line
			ov = ""
			continue
		}
		if len(lns) == 0 || len(ims) > 0 && ims[0].Pos.Before(lns[0].Pos) {
			im := ims[0]
			ims = ims[1:]
			p.item(im.Pos)
			if im.Pub {
				p.write("pub ")
			}
			p.write("import " + quote(im.Path))
			if im.Alias != "" {
				p.write(" as " + im.Alias)
			}
			p.lastLine = im.Pos.Line
			continue
		}
		ln := lns[0]
		lns = lns[1:]
		p.item(ln.Pos)
		p.write("link " + quote(ln.Path))
		p.lastLine = ln.Pos.Line
	}
	for _, it := range prog.Items {
		p.item(it.Pos)
		switch {
		case it.Enum != nil:
			p.enumDecl(it.Enum)
		case it.Type != nil:
			p.typeDecl(it.Type)
		case it.Fn != nil:
			p.fnDecl(it.Fn)
		case it.Impl != nil:
			p.impl(it.Impl)
		case it.Extern != nil:
			p.write(ExternType(it.Extern))
		case it.Trait != nil:
			p.traitDecl(it.Trait)
		case it.Const != nil:
			p.constDecl(it.Const)
		case it.Operator != nil:
			p.write("operator " + it.Operator.Op + " = " + it.Operator.Fn)
		case it.Derive != nil:
			p.derive(it.Derive, it.End)
		}
		p.lastLine = it.End.Line
	}
	p.flushAll()
	return p.render()
}

// Signature prints a function's header and clauses on one line, without
// the body (for hover text).
func Signature(d *syntax.FnDecl) string {
	p := newPrinter(nil, nil)
	head, clauses := p.fnHead(d)
	return strings.Join(append([]string{head}, clauses...), " ")
}

// SignatureLines is Signature with the head and each clause on a line of
// its own.
func SignatureLines(d *syntax.FnDecl) []string {
	p := newPrinter(nil, nil)
	head, clauses := p.fnHead(d)
	return append([]string{head}, clauses...)
}

// Usage is what a caller needs to write a call of d: its name,
// parameters, result and 'requires', on one line.
func Usage(d *syntax.FnDecl) string {
	bare := *d
	bare.Pub, bare.Checked, bare.Trusted = false, false, false
	bare.Writes, bare.Ensures, bare.Decreases, bare.Parallel = nil, nil, nil, false
	return Signature(&bare)
}

// TypeHead prints the name of a type with its parameters.
func TypeHead(name string, typeParams, params []syntax.StaticParam) string {
	if len(typeParams) > 0 {
		name += "[" + staticParams(typeParams) + "]"
	}
	if len(params) > 0 {
		name += "(" + staticParams(params) + ")"
	}
	return name
}

// Variant prints a variant of an enum with its fields.
func Variant(v syntax.VariantDecl) string { return newPrinter(nil, nil).variant(v) }

// Decl prints a type or enum declaration without comments.
func Decl(td *syntax.TypeDecl, ed *syntax.EnumDecl) string {
	p := newPrinter(nil, nil)
	if td != nil {
		p.typeDecl(td)
	} else {
		p.enumDecl(ed)
	}
	return strings.TrimRight(p.render(), "\n")
}

// Const prints a constant declaration.
func Const(cd *syntax.ConstDecl) string {
	p := newPrinter(nil, nil)
	p.constDecl(cd)
	return strings.TrimRight(p.render(), "\n")
}

func (p *printer) constDecl(cd *syntax.ConstDecl) {
	if cd.Pub {
		p.write("pub ")
	}
	p.write("const " + cd.Name)
	if cd.Ty != nil {
		p.write(": " + p.typ(cd.Ty))
	}
	p.write(" = ")
	p.expr(cd.Val)
}

// ExternType prints an extern type declaration.
func ExternType(xd *syntax.ExternTypeDecl) string {
	return pubWord(xd.Pub) + "extern type " + xd.Name + " drop " + quote(xd.Drop)
}

// ExprString prints an expression on one line where possible.
func ExprString(e syntax.Expr) string {
	p := newPrinter(nil, nil)
	p.expr(e)
	return strings.TrimRight(p.render(), "\n")
}

// TypeString prints a type.
func TypeString(t syntax.TypeExpr) string { return newPrinter(nil, nil).typ(t) }

// ---- output lines ----

type oline struct {
	indent  int
	text    string
	comment string // trailing comment
	raw     bool   // text is printed as is, without indentation
	blank   bool
}

type printer struct {
	lay      *syntax.Layout
	comments []syntax.Comment
	ci       int // next comment to emit
	lines    []*oline
	indent   int
	lastLine int  // source line of the last thing emitted
	start    bool // at the start of a block: no blank line
	flat     bool // printing on one line: fail instead of breaking
	failed   bool
}

func newPrinter(lay *syntax.Layout, comments []syntax.Comment) *printer {
	if lay == nil {
		lay = &syntax.Layout{}
	}
	return &printer{lay: lay, comments: comments, lines: []*oline{{}}, start: true}
}

func (p *printer) cur() *oline { return p.lines[len(p.lines)-1] }

func (p *printer) write(s string) {
	l := p.cur()
	if l.blank || l.raw {
		l = &oline{}
		p.lines = append(p.lines, l)
	}
	if l.text == "" {
		l.indent = p.indent
	}
	l.text += s
	p.start = false
}

// nl starts a new line unless the current one is still empty.
func (p *printer) nl() {
	if p.flat {
		p.failed = true
		return
	}
	if l := p.cur(); l.text == "" && l.comment == "" && !l.blank && !l.raw {
		return
	}
	p.lines = append(p.lines, &oline{})
}

func (p *printer) blank() {
	if p.start || len(p.lines) == 0 {
		return
	}
	p.nl()
	if len(p.lines) >= 2 && p.lines[len(p.lines)-2].blank {
		return
	}
	l := p.cur()
	l.blank = true
	p.lines = append(p.lines, &oline{})
}

func (p *printer) col() int {
	l := p.cur()
	if l.text == "" || l.blank || l.raw {
		return 2 * p.indent
	}
	return textWidth(l)
}

// A literal over several lines is written into a line's text with its
// line breaks: the opening line, each line of the text without the
// indentation the source had, and the closing quotes with what follows
// them. render indents the lines one level deeper than the line it is in.

// flen is the length of s up to its first line break, the part that must
// fit on the line.
func flen(s string) int {
	if i := strings.IndexByte(s, '\n'); i >= 0 {
		return i
	}
	return len(s)
}

// textWidth is the width of the widest line of l that matters for
// alignment and breaking: its first line, or its closing line.
func textWidth(l *oline) int {
	i := strings.IndexByte(l.text, '\n')
	if i < 0 {
		return 2*l.indent + len(l.text)
	}
	last := l.text[strings.LastIndexByte(l.text, '\n')+1:]
	return max(2*l.indent+i, 2*(l.indent+1)+len(last))
}

// lastCode is the last line holding text, for trailing comments.
func (p *printer) lastCode() *oline {
	for i := len(p.lines) - 1; i >= 0; i-- {
		if l := p.lines[i]; !l.blank && (l.text != "" || l.comment != "") {
			return l
		}
	}
	return nil
}

// flush emits the comments that come before pos.
func (p *printer) flush(pos diag.Pos) {
	for p.ci < len(p.comments) && p.comments[p.ci].Pos.Before(pos) {
		p.emitComment(p.comments[p.ci])
		p.ci++
	}
}

func (p *printer) flushAll() {
	for p.ci < len(p.comments) {
		p.emitComment(p.comments[p.ci])
		p.ci++
	}
}

func (p *printer) emitComment(c syntax.Comment) {
	if c.Trailing {
		if l := p.lastCode(); l != nil {
			if l.comment != "" {
				l.comment += " "
			}
			l.comment += c.Text
			if c.End.Line > p.lastLine {
				p.lastLine = c.End.Line
			}
			return
		}
	}
	if p.lastLine > 0 && c.Pos.Line > p.lastLine+1 {
		p.blank()
	}
	p.nl()
	parts := strings.Split(c.Text, "\n")
	p.write(parts[0])
	for _, r := range parts[1:] {
		p.lines = append(p.lines, &oline{text: strings.TrimRight(r, " \t\r"), raw: true})
	}
	p.nl()
	p.lastLine = c.End.Line
}

// item starts a line-level item (declaration, statement, field, arm)
// that begins at pos: comments before it, a blank line if the source
// had one, then a fresh line.
func (p *printer) item(pos diag.Pos) {
	p.flush(pos)
	if p.lastLine > 0 && pos.Line > p.lastLine+1 {
		p.blank()
	}
	p.nl()
}

// hasComment reports whether a comment lies between from and to.
func (p *printer) hasComment(from, to diag.Pos) bool {
	for i := p.ci; i < len(p.comments); i++ {
		c := p.comments[i]
		if c.Pos.Before(from) {
			continue
		}
		return c.Pos.Before(to)
	}
	return false
}

func (p *printer) render() string {
	// Align runs of consecutive trailing comments.
	for i := 0; i < len(p.lines); {
		if p.lines[i].comment == "" || p.lines[i].text == "" || strings.Contains(p.lines[i].text, "\n") {
			i++
			continue
		}
		j, w := i, 0
		for j < len(p.lines) && p.lines[j].comment != "" && p.lines[j].text != "" && !p.lines[j].raw && !strings.Contains(p.lines[j].text, "\n") {
			if n := textWidth(p.lines[j]); n > w {
				w = n
			}
			j++
		}
		for k := i; k < j; k++ {
			l := p.lines[k]
			l.text += strings.Repeat(" ", w-textWidth(l))
		}
		i = j
	}
	var b strings.Builder
	for _, l := range p.lines {
		switch {
		case l.blank:
			b.WriteString("\n")
			continue
		case l.raw:
			if l.comment != "" {
				b.WriteString(l.text + " " + l.comment + "\n")
			} else {
				b.WriteString(l.text + "\n")
			}
			continue
		case l.text == "" && l.comment == "":
			continue
		}
		s := strings.Repeat("  ", l.indent) + indentBlock(l.text, l.indent+1)
		if l.comment != "" {
			if l.text != "" {
				s += "  "
			}
			s += l.comment
		}
		b.WriteString(strings.TrimRight(s, " ") + "\n")
	}
	out := strings.TrimLeft(b.String(), "\n")
	for strings.HasSuffix(out, "\n\n") {
		out = out[:len(out)-1]
	}
	return out
}

// sub prints a nested piece into a one-line string. ok is false when it
// cannot be printed on one line.
func (p *printer) sub(f func(q *printer)) (string, bool) {
	q := &printer{lay: p.lay, comments: p.comments, ci: p.ci, lines: []*oline{{}}, flat: true}
	f(q)
	if q.failed || len(q.lines) != 1 {
		return "", false
	}
	return q.lines[0].text, true
}

func (p *printer) fits(s string) bool { return p.col()+flen(s) <= Width }

// indentBlock indents the lines after the first of a text written by
// blockLit; an empty line stays empty and the others keep their spaces.
func indentBlock(text string, indent int) string {
	if !strings.Contains(text, "\n") {
		return text
	}
	parts := strings.Split(text, "\n")
	for i := 1; i < len(parts); i++ {
		if parts[i] != "" {
			parts[i] = strings.Repeat("  ", indent) + parts[i]
		}
	}
	return strings.Join(parts, "\n")
}

// blockLit is a literal written between """ quotes, as the text a
// printer line holds: the lines keep their content, and the closing
// quotes stand one level deeper than the line the literal opens on.
func blockLit(raw string) string {
	q := strings.Index(raw, `"""`)
	open, rest := raw[:q+3], raw[q+3:]
	if !strings.Contains(rest, "\n") {
		return raw
	}
	lines := strings.Split(rest, "\n")
	for i, l := range lines {
		lines[i] = strings.TrimSuffix(l, "\r")
	}
	n := len(lines) - 1
	indent := lines[n][:len(lines[n])-3]
	parts := []string{open}
	for _, l := range lines[1:n] {
		switch {
		case strings.HasPrefix(l, indent):
			l = l[len(indent):]
		case strings.Trim(l, " \t") == "":
			l = ""
		}
		parts = append(parts, l)
	}
	return strings.Join(append(parts, `"""`), "\n")
}

// ---- declarations ----

func (p *printer) end(n any) diag.Pos { return p.lay.Ends[n] }

func staticParams(ps []syntax.StaticParam) string {
	var parts []string
	for _, sp := range ps {
		if sp.Sort == "int" {
			parts = append(parts, sp.Name)
		} else if len(sp.Bounds) > 0 {
			bs := make([]string, len(sp.Bounds))
			for i, b := range sp.Bounds {
				bs[i] = b + syntax.EqsString(b, sp.Eqs, TypeString)
			}
			parts = append(parts, sp.Name+": "+strings.Join(bs, " + "))
		} else {
			parts = append(parts, sp.Name+": "+sp.Sort)
		}
	}
	return strings.Join(parts, ", ")
}

func (p *printer) enumDecl(ed *syntax.EnumDecl) {
	head := pubWord(ed.Pub) + "enum " + ed.Name
	if len(ed.TypeParams) > 0 {
		head += "[" + staticParams(ed.TypeParams) + "]"
	}
	if len(ed.Params) > 0 {
		head += "(" + staticParams(ed.Params) + ")"
	}
	vs := make([]string, len(ed.Variants))
	for i, v := range ed.Variants {
		vs[i] = p.variant(v)
	}
	end := p.end(ed)
	flat := head + " { " + strings.Join(vs, ", ") + " }"
	if len(vs) == 0 {
		flat = head + " {}"
	}
	if p.flat || (p.fits(flat) && !broken(ed.Pos, end) && (len(ed.Variants) == 0 || !p.hasComment(ed.Variants[0].Pos, end))) {
		p.write(flat)
		return
	}
	p.write(head + " {")
	p.indent++
	p.start = true
	for i, v := range ed.Variants {
		p.item(v.Pos)
		p.write(vs[i] + ",")
		p.lastLine = v.Pos.Line
	}
	p.flush(end)
	p.indent--
	p.nl()
	p.write("}")
}

func (p *printer) variant(v syntax.VariantDecl) string {
	s := v.Name
	if len(v.Fields) > 0 {
		var fs []string
		for i, f := range v.Fields {
			if f.Name == "_"+strconv.Itoa(i) {
				fs = append(fs, p.typ(f.Ty))
			} else {
				fs = append(fs, f.Name+": "+p.typ(f.Ty))
			}
		}
		s += "(" + strings.Join(fs, ", ") + ")"
	}
	if v.Where != nil {
		s += " where " + p.flatExpr(v.Where)
	}
	return s
}

// flatExpr prints e on one line even if it has blocks (used inside
// types and clauses, which are short in practice).
func (p *printer) flatExprs(es []syntax.Expr) string {
	parts := make([]string, len(es))
	for i, e := range es {
		parts[i] = p.flatExpr(e)
	}
	return strings.Join(parts, ", ")
}

func (p *printer) flatExpr(e syntax.Expr) string {
	if s, ok := p.sub(func(q *printer) { q.expr(e) }); ok {
		return s
	}
	q := &printer{lay: p.lay, lines: []*oline{{}}}
	q.expr(e)
	var parts []string
	for _, l := range q.lines {
		if t := strings.TrimSpace(l.text); t != "" {
			parts = append(parts, t)
		}
	}
	return strings.Join(parts, " ")
}

func (p *printer) typeDecl(td *syntax.TypeDecl) {
	head := pubWord(td.Pub) + "type " + td.Name
	if td.CStruct {
		head = pubWord(td.Pub) + "extern struct " + td.Name // its indices are implicit
	}
	if len(td.TypeParams) > 0 {
		head += "[" + staticParams(td.TypeParams) + "]"
	}
	if len(td.Params) > 0 && !td.CStruct {
		head += "(" + staticParams(td.Params) + ")"
	}
	var reqs []string
	for _, r := range td.Requires {
		reqs = append(reqs, "requires "+p.flatExpr(r))
	}
	end, brace := p.end(td), p.lay.Opens[td]
	one := strings.Join(append([]string{head}, reqs...), " ") + " {"
	if len(td.Requires) == 0 || (p.fits(one) && !p.hasComment(td.Requires[0].Info().Pos, brace) &&
		td.Requires[0].Info().Pos.Line == td.Pos.Line) {
		p.write(one)
	} else {
		p.write(head)
		p.indent++
		for i, r := range td.Requires {
			p.flush(r.Info().Pos)
			p.nl()
			p.write(reqs[i])
		}
		p.indent--
		p.flush(brace)
		p.nl()
		p.write("{")
	}
	if len(td.Fields) == 0 && !p.hasComment(td.Pos, end) {
		p.write("}")
		return
	}
	p.indent++
	p.start = true
	for _, f := range td.Fields {
		p.item(f.Pos)
		if f.Pub {
			p.write("pub ")
		}
		p.write(f.Name + ": " + p.typ(f.Ty) + ",")
		p.lastLine = f.Pos.Line
	}
	p.flush(end)
	p.indent--
	p.nl()
	p.write("}")
}

// ImplHead is the first line of an impl block, without the '{'.
func ImplHead(ib *syntax.ImplBlock) string {
	if ib.Trait != "" {
		head := "impl "
		if len(ib.TypeParams) > 0 {
			head = "impl[" + staticParams(ib.TypeParams) + "] "
		}
		return head + ib.Trait + " for " + newPrinter(nil, nil).typ(ib.For)
	}
	return "impl " + ib.Type
}

// DeriveHead is a derive item up to its ';' or braces.
func DeriveHead(d *syntax.DeriveDecl) string {
	head := "derive "
	if len(d.TypeParams) > 0 {
		head = "derive[" + staticParams(d.TypeParams) + "] "
	}
	return head + d.Trait + " for " + TypeString(d.For)
}

// derive prints the options on one line if they fit and hold no comment,
// else one per line.
func (p *printer) derive(d *syntax.DeriveDecl, end diag.Pos) {
	head := DeriveHead(d)
	opts := make([]string, len(d.Opts))
	for i, o := range d.Opts {
		if opts[i] = o.Name; o.As != nil {
			opts[i] += " as " + quote(*o.As)
		}
	}
	inside := p.hasComment(d.Pos, end)
	if len(opts) == 0 && !inside {
		p.write(head + ";")
		return
	}
	if line := head + " { " + strings.Join(opts, ", ") + " }"; !inside && p.fits(line) {
		p.write(line)
		return
	}
	p.write(head + " {")
	p.indent++
	p.start = true
	for i, o := range d.Opts {
		p.item(o.Pos)
		p.write(opts[i] + ",")
		p.lastLine = o.Pos.Line
	}
	p.flush(end)
	p.indent--
	p.nl()
	p.write("}")
}

// TraitHead is 'trait Name' with its supertraits, without the '{'.
func TraitHead(td *syntax.TraitDecl) string {
	if len(td.Supers) > 0 {
		return pubWord(td.Pub) + "trait " + td.Name + ": " + strings.Join(td.Supers, " + ")
	}
	return pubWord(td.Pub) + "trait " + td.Name
}

// AssocDecl prints 'type Item;' or 'type Key: Ord + Copy;'.
func AssocDecl(ad *syntax.AssocDecl) string {
	if len(ad.Bounds) > 0 {
		return "type " + ad.Name + ": " + strings.Join(ad.Bounds, " + ") + ";"
	}
	return "type " + ad.Name + ";"
}

// members prints the associated types and the functions of a trait or
// an impl in source order.
func (p *printer) members(types []any, typePos []diag.Pos, fns []*syntax.FnDecl) {
	i, j := 0, 0
	for i < len(types) || j < len(fns) {
		if i < len(types) && (j == len(fns) || typePos[i].Before(fns[j].Pos)) {
			p.item(typePos[i])
			switch t := types[i].(type) {
			case *syntax.AssocDecl:
				p.write(AssocDecl(t))
			case *syntax.AssocBind:
				p.write("type " + t.Name + " = " + p.typ(t.Ty) + ";")
			}
			p.lastLine = p.end(types[i]).Line
			i++
			continue
		}
		d := fns[j]
		p.item(d.Pos)
		p.fnDecl(d)
		p.lastLine = p.end(d).Line
		j++
	}
}

func (p *printer) traitDecl(td *syntax.TraitDecl) {
	p.write(TraitHead(td) + " {")
	p.indent++
	p.start = true
	var types []any
	var pos []diag.Pos
	for _, ad := range td.Assoc {
		types, pos = append(types, ad), append(pos, ad.Pos)
	}
	p.members(types, pos, td.Methods)
	p.flush(p.end(td))
	p.indent--
	p.nl()
	p.write("}")
}

// Trait prints a trait declaration without comments (for hover text).
func Trait(td *syntax.TraitDecl) string {
	var b strings.Builder
	b.WriteString(TraitHead(td) + " {\n")
	for _, ad := range td.Assoc {
		b.WriteString("  " + AssocDecl(ad) + "\n")
	}
	for _, d := range td.Methods {
		b.WriteString("  " + Signature(d) + "\n")
	}
	b.WriteString("}")
	return b.String()
}

func (p *printer) impl(ib *syntax.ImplBlock) {
	p.write(ImplHead(ib) + " {")
	p.indent++
	p.start = true
	var types []any
	var pos []diag.Pos
	for _, ab := range ib.Types {
		types, pos = append(types, ab), append(pos, ab.Pos)
	}
	p.members(types, pos, ib.Fns)
	p.flush(ib.End)
	p.indent--
	p.nl()
	p.write("}")
}

// fnHead returns the header ('fn f[..](..) -> T') and the clauses.
func (p *printer) fnHead(d *syntax.FnDecl) (string, []string) {
	var b strings.Builder
	b.WriteString(pubWord(d.Pub))
	if d.Extern {
		b.WriteString("extern ")
	}
	if d.Bench {
		b.WriteString("bench ")
	} else if d.Test {
		b.WriteString("test ")
	}
	if d.Convert {
		b.WriteString("convert ")
	}
	if d.Checked {
		b.WriteString("checked ")
	}
	if d.Trusted {
		b.WriteString("trusted ")
	}
	if d.Opaque {
		b.WriteString("opaque ")
	}
	b.WriteString(d.Kind.String() + " " + d.Name)
	if sp := append(append([]syntax.StaticParam(nil), d.TypeParams...), d.StaticParams...); len(sp) > 0 {
		sp = append(sp, d.AssocBounds...)
		// In source order: 'A: Iter' (a bound the parser cannot tell
		// from an enum sort) is a static parameter, 'B: Iter[Item =
		// A.Item]' a type parameter.
		sort.SliceStable(sp, func(i, j int) bool { return sp[i].Pos.Before(sp[j].Pos) })
		b.WriteString("[" + staticParams(sp) + "]")
	}
	var ps []string
	for _, pr := range d.Params {
		ps = append(ps, pr.Name+": "+p.typ(pr.Ty))
	}
	b.WriteString("(" + strings.Join(ps, ", ") + ")")
	if d.Ret != nil {
		b.WriteString(" -> " + p.ret(d.Ret))
	}
	var cl []string
	for _, r := range d.Requires {
		cl = append(cl, "requires "+p.flatExpr(r))
	}
	if len(d.Writes) > 0 {
		names := make([]string, len(d.Writes))
		for i, w := range d.Writes {
			names[i] = w.Name
		}
		cl = append(cl, "writes "+strings.Join(names, ", "))
	}
	for _, e := range d.Ensures {
		cl = append(cl, "ensures "+p.flatExpr(e))
	}
	if len(d.Decreases) > 0 {
		cl = append(cl, "decreases "+p.flatExprs(d.Decreases))
	}
	if d.Parallel {
		cl = append(cl, "parallel")
	}
	return b.String(), cl
}

// clausePos is where each clause that fnHead returns starts.
func clausePos(d *syntax.FnDecl) []diag.Pos {
	var out []diag.Pos
	for _, e := range d.Requires {
		out = append(out, e.Info().Pos)
	}
	if len(d.Writes) > 0 {
		out = append(out, d.Writes[0].Pos)
	}
	for _, e := range d.Ensures {
		out = append(out, e.Info().Pos)
	}
	if len(d.Decreases) > 0 {
		out = append(out, d.Decreases[0].Info().Pos)
	}
	if d.Parallel {
		out = append(out, d.ParallelPos)
	}
	return out
}

func (p *printer) ret(r *syntax.Ret) string {
	var parts []string
	named := len(r.Names) > 0 && r.Names[0] != ""
	for i, t := range r.Tys {
		if named {
			parts = append(parts, r.Names[i]+": "+p.typ(t))
		} else {
			parts = append(parts, p.typ(t))
		}
	}
	if named || len(parts) > 1 {
		return "(" + strings.Join(parts, ", ") + ")"
	}
	if f, ok := r.Tys[0].(*syntax.TFn); ok && len(f.Requires)+len(f.Ensures) > 0 {
		// Its clauses would otherwise read as the enclosing function's.
		return "(" + parts[0] + ")"
	}
	return parts[0]
}

func (p *printer) fnDecl(d *syntax.FnDecl) {
	head, cl := p.fnHead(d)
	at := clausePos(d)
	eq := p.lay.EqBody[d] || (d.Body != nil && !isBlock(d.Body))
	// Where the body starts, for comments inside the header.
	bodyPos := p.end(d)
	if d.Body != nil {
		bodyPos = d.Body.Info().Pos
	}
	oneHead := strings.Join(append([]string{head}, cl...), " ")
	sym := "" // an extern fn's '= "c_symbol"'
	if d.Extern && d.CSym != d.Name {
		sym = "= " + quote(d.CSym)
		oneHead += " " + sym
	}
	broken := len(cl) > 0 && (!p.fits(oneHead+" {") || p.hasComment(at[0], bodyPos) ||
		at[0].Line > d.Pos.Line)
	if broken {
		p.write(head)
		p.indent++
		for i, c := range cl {
			p.flush(at[i])
			p.nl()
			p.write(c)
		}
		if sym != "" {
			p.nl()
			p.write(sym)
		}
		p.indent--
		if d.Body == nil {
			return
		}
		p.flush(bodyPos)
		p.nl()
		if eq {
			p.write("= ")
			p.chain(d.Body)
		} else {
			p.block(d.Body.(*syntax.BlockE), true)
		}
		return
	}
	p.write(oneHead)
	if d.Body == nil {
		return
	}
	if !eq {
		p.write(" ")
		p.block(d.Body.(*syntax.BlockE), false)
		return
	}
	p.write(" =")
	// A body written on the header's line stays there if it can; one
	// written on the next line stays a continuation line.
	if d.Body.Info().Pos.Line == d.Pos.Line {
		s, ok := p.sub(func(q *printer) { q.expr(d.Body) })
		if ok && p.fits(" "+s) {
			p.write(" " + s)
			return
		}
		if ok && 2*(p.indent+1)+flen(s) <= Width {
			p.indent++
			p.nl()
			p.write(s)
			p.indent--
			return
		}
		if isBlockLike(d.Body) && !p.lay.Parens[d.Body] {
			p.write(" ")
			p.expr(d.Body)
			return
		}
	}
	p.indent++
	p.nl()
	p.exprWrap(d.Body)
	p.indent--
}

// broken reports whether the source spread a construct over several
// lines; the formatter keeps such constructs broken.
func broken(from, to diag.Pos) bool { return to.Line > from.Line }

func isBlock(e syntax.Expr) bool {
	_, ok := e.(*syntax.BlockE)
	return ok
}

func isBlockLike(e syntax.Expr) bool {
	switch e.(type) {
	case *syntax.IfE, *syntax.BlockE, *syntax.MatchE, *syntax.SelectE:
		return true
	}
	return false
}

// ---- types ----

func (p *printer) typ(t syntax.TypeExpr) string {
	switch t := t.(type) {
	case *syntax.TInt:
		if t.Idx != nil {
			return "int(" + p.flatExpr(t.Idx) + ")"
		}
		return "int"
	case *syntax.TBool:
		if t.Idx != nil {
			return "bool(" + p.flatExpr(t.Idx) + ")"
		}
		return "bool"
	case *syntax.TNat:
		return t.Name()
	case *syntax.TUnit:
		return "unit"
	case *syntax.TStr:
		return "str"
	case *syntax.TFloat:
		if t.W32 {
			return "f32"
		}
		return "float"
	case *syntax.TReal:
		return "real"
	case *syntax.TU64:
		if t.Idx != nil {
			return "u64(" + p.flatExpr(t.Idx) + ")"
		}
		return "u64"
	case *syntax.TI128:
		if t.Idx != nil {
			return "i128(" + p.flatExpr(t.Idx) + ")"
		}
		return "i128"
	case *syntax.TArr:
		if t.Len == nil {
			return "arr(" + p.typ(t.Elem) + ")"
		}
		return "arr(" + p.typ(t.Elem) + ", " + p.flatExpr(t.Len) + ")"
	case *syntax.TRef:
		return "&" + p.typ(t.Inner)
	case *syntax.TProj:
		if t.Explicit {
			return "(" + p.typ(t.Base) + " as " + t.Trait + ")." + t.Name
		}
		return p.typ(t.Base) + "." + t.Name
	case *syntax.TNamed:
		if t.Name == "seq" && len(t.TypeArgs) == 1 && len(t.Args) == 0 {
			return "seq(" + p.typ(t.TypeArgs[0]) + ")"
		}
		name := t.Name
		if len(t.TypeArgs) > 0 {
			var ts []string
			for i, a := range t.TypeArgs {
				if i < len(t.ArgNames) { // dyn Iter[Item = int]
					ts = append(ts, t.ArgNames[i]+" = "+p.typ(a))
					continue
				}
				ts = append(ts, p.typ(a))
			}
			name += "[" + strings.Join(ts, ", ") + "]"
		}
		if len(t.Args) == 0 {
			return name
		}
		var as []string
		for _, a := range t.Args {
			as = append(as, p.flatExpr(a))
		}
		return name + "(" + strings.Join(as, ", ") + ")"
	case *syntax.TTuple:
		var es []string
		for _, e := range t.Elems {
			es = append(es, p.typ(e))
		}
		return "(" + strings.Join(es, ", ") + ")"
	case *syntax.TFn:
		var ps []string
		for _, pr := range t.Params {
			if pr.Name != "" {
				ps = append(ps, pr.Name+": "+p.typ(pr.Ty))
			} else {
				ps = append(ps, p.typ(pr.Ty))
			}
		}
		s := syntax.FnKindPrefix(t.Kind) + "fn(" + strings.Join(ps, ", ") + ")"
		if t.Ret != nil {
			s += " -> " + p.ret(t.Ret)
		}
		for _, r := range t.Requires {
			s += " requires " + p.flatExpr(r)
		}
		for _, e := range t.Ensures {
			s += " ensures " + p.flatExpr(e)
		}
		return s
	}
	return "?"
}

// ---- blocks and statements ----

// block prints a block. A block without statements may go on one line;
// forceBreak keeps function bodies whose header was broken multi-line.
func (p *printer) block(b *syntax.BlockE, forceBreak bool) {
	end := p.end(b)
	if !forceBreak && len(b.Stmts) == 0 && !p.hasComment(b.Pos, end) && !broken(b.Pos, end) {
		if b.Result == nil {
			p.write("{}")
			return
		}
		if s, ok := p.sub(func(q *printer) { q.expr(b.Result) }); ok && p.fits("{ "+s+" }") {
			p.write("{ " + s + " }")
			return
		}
	}
	if p.flat {
		p.failed = true
		return
	}
	p.write("{")
	p.indent++
	p.start = true
	p.lastLine = b.Pos.Line
	for i, s := range b.Stmts {
		p.item(s.StmtPos())
		p.stmt(s, i == len(b.Stmts)-1 && b.Result == nil, next(b, i))
		if e := p.end(s); e.Line > 0 {
			p.lastLine = e.Line
		}
	}
	if b.Result != nil {
		p.item(startPos(b.Result))
		p.exprWrap(b.Result)
	}
	p.flush(end)
	p.indent--
	p.nl()
	p.write("}")
	p.lastLine = end.Line
}

func next(b *syntax.BlockE, i int) any {
	if i+1 < len(b.Stmts) {
		return b.Stmts[i+1]
	}
	if b.Result != nil {
		return b.Result
	}
	return nil
}

// startsWithMinus reports whether the source of n begins with '-',
// which would continue a preceding block-like expression statement.
func startsWithMinus(n any) bool {
	var e syntax.Expr
	switch n := n.(type) {
	case *syntax.ExprS:
		e = n.X
	case syntax.Expr:
		e = n
	default:
		return false
	}
	for {
		switch x := e.(type) {
		case *syntax.UnE:
			return x.Op == "-"
		case *syntax.BinE:
			e = x.L
		case *syntax.IndexE:
			e = x.Arr
		case *syntax.UpdE:
			e = x.Arr
		case *syntax.SliceE:
			e = x.Arr
		case *syntax.TryE:
			e = x.X
		case *syntax.FieldE:
			e = x.X
		default:
			return false
		}
	}
}

func (p *printer) stmt(s syntax.Stmt, lastNoResult bool, nxt any) {
	switch s := s.(type) {
	case *syntax.LetS:
		if s.Ghost {
			p.write("ghost ")
		}
		p.write("let " + s.Name)
		if s.Ty != nil {
			p.write(": " + p.typ(s.Ty))
		}
		p.write(" = ")
		if s.Borrow {
			p.write("&")
		}
		p.exprWrap(s.Val)
		p.write(";")
	case *syntax.VarS:
		if s.Ghost {
			p.write("ghost ")
		}
		p.write("var " + s.Name)
		if s.Ty != nil {
			p.write(": " + p.typ(s.Ty))
		}
		p.write(" = ")
		p.exprWrap(s.Val)
		p.write(";")
	case *syntax.AssignS:
		if s.Ghost {
			p.write("ghost ")
		}
		p.write(s.Name + assignOp(s.Op))
		p.assignVal(s.Op, s.Val)
		p.write(";")
	case *syntax.AssignFieldS:
		p.expr(s.Place)
		p.write(assignOp(s.Op))
		p.assignVal(s.Op, s.Val)
		p.write(";")
	case *syntax.AssignIdxS:
		p.postfixOperand(s.Arr)
		p.write("[")
		p.expr(s.Idx)
		p.write("]" + assignOp(s.Op))
		p.assignVal(s.Op, s.Val)
		p.write(";")
	case *syntax.AssertS:
		if s.Assume {
			p.write("assume ")
		} else {
			p.write("assert ")
		}
		p.expr(s.Cond)
		if s.By != nil {
			p.write(" by ")
			p.block(s.By, false)
			break
		}
		p.write(";")
	case *syntax.RevealS:
		p.write("reveal " + s.Fn.Name + ";")
	case *syntax.ExprS:
		p.exprWrap(s.X)
		if !isBlockLike(s.X) || p.lay.Parens[s.X] || lastNoResult || startsWithMinus(nxt) {
			p.write(";")
		}
	case *syntax.DeferS:
		p.write(s.Keyword() + " ")
		p.exprWrap(s.X)
		if !isBlockLike(s.X) || p.lay.Parens[s.X] || startsWithMinus(nxt) {
			p.write(";")
		}
	case *syntax.LetTupS:
		p.write("let " + s.Pattern() + " = ")
		p.exprWrap(s.Val)
		p.write(";")
	case *syntax.LetRecS:
		var fs []string
		for _, f := range s.Fields {
			if f.Name == f.Field {
				fs = append(fs, f.Field)
			} else {
				fs = append(fs, f.Field+": "+f.Name)
			}
		}
		if len(fs) == 0 {
			p.write("let " + s.Type + " {} = ")
		} else {
			p.write("let " + s.Type + " { " + strings.Join(fs, ", ") + " } = ")
		}
		p.exprWrap(s.Val)
		p.write(";")
	case *syntax.WhileS:
		p.while(s)
	case *syntax.ForS:
		p.forLoop(s)
	case *syntax.BreakS:
		p.write("break;")
	case *syntax.ContinueS:
		p.write("continue;")
	case *syntax.SpawnS:
		p.write("spawn ")
		p.exprWrap(s.Call)
		p.write(";")
	}
}

func (p *printer) while(s *syntax.WhileS) {
	cond := p.flatExpr(s.Cond)
	var cl []string
	var exprs []syntax.Expr
	for _, inv := range s.Invs {
		cl = append(cl, "invariant "+p.flatExpr(inv))
		exprs = append(exprs, inv)
	}
	if len(s.Decreases) > 0 {
		cl = append(cl, "decreases "+p.flatExprs(s.Decreases))
		exprs = append(exprs, s.Decreases...)
	}
	one := strings.Join(append([]string{"while " + cond}, cl...), " ")
	if len(cl) == 0 || (p.fits(one+" {") && !p.hasComment(exprs[0].Info().Pos, s.Body.Pos) &&
		exprs[0].Info().Pos.Line == s.Pos.Line) {
		p.write(one + " ")
		p.block(s.Body, true)
		return
	}
	p.write("while " + cond)
	p.indent++
	for i, c := range cl {
		p.flush(exprs[i].Info().Pos)
		p.nl()
		p.write(c)
	}
	p.indent--
	p.flush(s.Body.Pos)
	p.nl()
	p.block(s.Body, true)
}

func (p *printer) forLoop(s *syntax.ForS) {
	var head string
	switch {
	case s.Iter != nil && (s.Var == "" || strings.HasPrefix(s.Var, "index of ")):
		head = "for " + s.Elem + " in " + p.flatExpr(s.Iter)
	case s.Iter != nil:
		head = "for " + s.Var + ", " + s.Elem + " in " + p.flatExpr(s.Iter)
	default:
		head = "for " + s.Var + " in " + p.flatExpr(s.Lo) + ".." + p.flatExpr(s.Hi)
	}
	if s.Rev {
		head += " rev"
	}
	if s.Step != nil {
		head += " step " + p.flatExpr(s.Step)
	}
	var cl []string
	var at []diag.Pos // where each clause starts
	if s.Par != nil {
		head = "parallel " + head
		if len(s.Par.Owns) > 0 {
			owns := "owns " + p.flatExprs(s.Par.Owns)
			if first := s.Par.Owns[0].Info().Pos; p.fits(head+" "+owns+" {") && first.Line == s.Pos.Line {
				head += " " + owns
			} else {
				cl, at = append(cl, owns), append(at, first)
			}
		}
		if len(s.Par.Reduce) > 0 {
			var rs []string
			for _, r := range s.Par.Reduce {
				rs = append(rs, r.Name+" with "+r.Op)
			}
			red := "reduce " + strings.Join(rs, ", ")
			if first := s.Par.Reduce[0].NamePos; len(cl) == 0 && p.fits(head+" "+red+" {") && first.Line == s.Pos.Line {
				head += " " + red
			} else {
				cl, at = append(cl, red), append(at, first)
			}
		}
		for _, e := range s.Par.Ensures {
			cl, at = append(cl, "ensures "+p.flatExpr(e)), append(at, e.Info().Pos)
		}
	}
	for _, inv := range s.Invs {
		cl, at = append(cl, "invariant "+p.flatExpr(inv)), append(at, inv.Info().Pos)
	}
	one := strings.Join(append([]string{head}, cl...), " ")
	if len(cl) == 0 || (p.fits(one+" {") && !p.hasComment(at[0], s.Body.Pos) &&
		at[0].Line == s.Pos.Line) {
		p.write(one + " ")
		p.block(s.Body, true)
		return
	}
	p.write(head)
	p.indent++
	for i, c := range cl {
		p.flush(at[i])
		p.nl()
		p.write(c)
	}
	p.indent--
	p.flush(s.Body.Pos)
	p.nl()
	p.block(s.Body, true)
}

// ---- expressions ----

var precedence = syntax.Precedence

func (p *printer) expr(e syntax.Expr) {
	if _, tup := e.(*syntax.TupleE); p.lay.Parens[e] && !tup {
		p.write("(")
		p.bare(e)
		p.write(")")
		return
	}
	p.bare(e)
}

// exprWrap prints a statement-level expression. A chain of the same
// operator (a + b + c, a && b && c) that does not fit is filled onto
// continuation lines, indented one level, each starting with the
// operator.
func (p *printer) exprWrap(e syntax.Expr) {
	be, ok := e.(*syntax.BinE)
	if !ok || p.lay.Parens[e] || p.flat {
		p.chain(e)
		return
	}
	if s, ok := p.sub(func(q *printer) { q.expr(e) }); ok && p.fits(s) {
		p.write(s)
		return
	}
	prec := precedence[be.Sym()]
	if prec <= precedence["==>"] || prec == syntax.PrecCmp {
		p.expr(e)
		return
	}
	// Collect the left-associated chain: ((a op b) op c) ...
	var operands []syntax.Expr
	var ops []string
	cur := syntax.Expr(be)
	for {
		b, ok := cur.(*syntax.BinE)
		if !ok || p.lay.Parens[cur] || precedence[b.Sym()] != prec {
			break
		}
		operands = append(operands, b.R)
		ops = append(ops, b.Op)
		cur = b.L
	}
	operands = append(operands, cur)
	for i, j := 0, len(operands)-1; i < j; i, j = i+1, j-1 {
		operands[i], operands[j] = operands[j], operands[i]
	}
	for i, j := 0, len(ops)-1; i < j; i, j = i+1, j-1 {
		ops[i], ops[j] = ops[j], ops[i]
	}
	needs := func(x syntax.Expr, left bool) bool {
		switch x := x.(type) {
		case *syntax.BinE:
			xp := precedence[x.Sym()]
			if left {
				return xp < prec
			}
			return xp <= prec
		case *syntax.QuantE:
			return true
		}
		return false
	}
	p.paren(operands[0], needs(operands[0], true))
	p.indent++
	for i, x := range operands[1:] {
		s, ok := p.sub(func(q *printer) { q.paren(x, needs(x, false)) })
		if ok && p.fits(" "+ops[i]+" "+s) {
			p.write(" " + ops[i] + " " + s)
			continue
		}
		p.nl()
		p.write(ops[i] + " ")
		p.paren(x, needs(x, false))
	}
	p.indent--
}

// link prints what the postfix expression e adds to its operand: '.f(x)',
// '.name', '[i]' or '?' (of a plain call: its arguments).
func (p *printer) link(e syntax.Expr) {
	switch e := e.(type) {
	case *syntax.CallE:
		if e.Field != nil {
			p.write("." + e.Field.Field)
		}
		p.staticArgs(e.StaticArgs)
		if e.Bare {
			return
		}
		p.write("(")
		for i, a := range e.Args {
			if i > 0 {
				p.write(", ")
			}
			p.expr(a)
		}
		p.write(")")
	case *syntax.IndexE:
		p.write("[")
		p.expr(e.Idx)
		p.write("]")
	case *syntax.UpdE:
		p.write("[")
		p.expr(e.Idx)
		p.write(" := ")
		p.expr(e.Val)
		p.write("]")
	case *syntax.SliceE:
		p.write("[")
		p.expr(e.Lo)
		p.write("..")
		p.expr(e.Hi)
		p.write("]")
	case *syntax.FieldE:
		p.write("." + e.Field)
	case *syntax.TryE:
		p.write("?")
	}
}

// operand is what the postfix expression e is applied to, nil for other
// expressions (a method call is one, a plain call is not).
func operand(e syntax.Expr) syntax.Expr {
	switch e := e.(type) {
	case *syntax.CallE:
		if e.Field != nil && !e.Spawn {
			return e.Field.X
		}
	case *syntax.IndexE:
		return e.Arr
	case *syntax.SliceE:
		return e.Arr
	case *syntax.FieldE:
		return e.X
	case *syntax.TryE:
		if !isBlockLike(e.X) {
			return e.X
		}
	}
	return nil
}

// startPos is where the text of e begins: a '?' or an index has the
// position of its own sign, which a broken chain puts on a later line.
func startPos(e syntax.Expr) diag.Pos {
	pos := e.Info().Pos
	for x := operand(e); x != nil; x = operand(x) {
		if q := x.Info().Pos; q.Before(pos) {
			pos = q
		}
	}
	return pos
}

// chain prints e; a chain of method calls that does not fit on the line
// is broken before every call but, on a plain receiver, the first.
func (p *printer) chain(e syntax.Expr) {
	var links []syntax.Expr // from the receiver on
	base := e
	for !p.lay.Parens[base] {
		x := operand(base)
		if x == nil {
			break
		}
		links = append(links, base)
		base = x
	}
	slices.Reverse(links)
	_, called := base.(*syntax.CallE)
	breaks := map[int]bool{} // before these links
	from := -1               // the fields read before the next call
	for i, l := range links {
		call, isCall := l.(*syntax.CallE)
		if _, isField := l.(*syntax.FieldE); (isCall || isField) && from < 0 {
			from = i
		}
		if isCall && call.Field != nil {
			if called {
				breaks[from] = true
			}
			called, from = true, -1
		}
	}
	if len(breaks) == 0 || p.flat {
		p.expr(e)
		return
	}
	// On one line, unless a line gets too long (a closure in it may hold
	// lines of its own).
	saved, last := *p, *p.cur()
	saved.lines = slices.Clone(p.lines)
	n := len(p.lines)
	p.expr(e)
	long := false
	for _, l := range p.lines[n-1:] {
		long = long || !l.blank && !l.raw && textWidth(l) > Width
	}
	if !long {
		return
	}
	*p = saved
	*p.cur() = last
	p.postfixOperand(base)
	p.indent++
	for i, l := range links {
		if breaks[i] {
			p.nl()
		}
		p.link(l)
	}
	p.indent--
}

// paren prints e in parentheses if need is set and the author did not
// already write them.
func (p *printer) paren(e syntax.Expr, need bool) {
	if need && !p.lay.Parens[e] {
		p.write("(")
		p.bare(e)
		p.write(")")
		return
	}
	p.expr(e)
}

func (p *printer) postfixOperand(e syntax.Expr) {
	switch e.(type) {
	case *syntax.BinE, *syntax.UnE, *syntax.QuantE, *syntax.ClosureE:
		p.paren(e, true)
	default:
		p.expr(e)
	}
}

func (p *printer) bare(e syntax.Expr) {
	if n := syntax.ConstOf(e); n != "" {
		p.write(n) // a literal in place of a constant: its name
		return
	}
	switch e := e.(type) {
	case *syntax.IntE:
		if t, ok := p.lay.IntText[e]; ok {
			p.write(t)
		} else if e.Big != "" {
			p.write(e.Big)
		} else if e.Wide {
			p.write(strconv.FormatUint(uint64(e.Val), 10))
		} else {
			p.write(strconv.FormatInt(e.Val, 10))
		}
	case *syntax.BoolE:
		p.write(strconv.FormatBool(e.Val))
	case *syntax.StrE:
		if raw, ok := p.lay.StrText[e]; ok {
			p.write(blockLit(raw))
			break
		}
		p.write(quote(e.Val))
	case *syntax.FloatE:
		p.write(e.Text)
	case *syntax.UnitE:
		p.write("()")
	case *syntax.VarE:
		p.write(e.Name)
	case *syntax.BinE:
		prec := precedence[e.Sym()]
		needL, needR := false, false
		switch l := e.L.(type) {
		case *syntax.BinE:
			lp := precedence[l.Sym()]
			needL = lp < prec || (lp == prec && (e.Op == "==>" || prec == syntax.PrecCmp || e.Iff))
		case *syntax.QuantE, *syntax.ClosureE:
			needL = true
		}
		switch r := e.R.(type) {
		case *syntax.BinE:
			rp := precedence[r.Sym()]
			needR = rp < prec || (rp == prec && e.Op != "==>")
		case *syntax.QuantE, *syntax.ClosureE:
			needR = true
		}
		p.paren(e.L, needL)
		p.write(" " + e.Sym() + " ")
		p.paren(e.R, needR)
	case *syntax.UnE:
		p.write(e.Op)
		switch e.X.(type) {
		case *syntax.BinE, *syntax.UnE, *syntax.QuantE:
			p.paren(e.X, true)
		default:
			p.expr(e.X)
		}
	case *syntax.ClosureE:
		p.closure(e)
	case *syntax.CallE:
		if e.Spawn {
			p.write("spawn ")
		}
		if raw, ok := p.lay.StrText[e]; ok && e.Name == syntax.FmtName {
			p.write(blockLit(raw))
			break
		}
		if e.Name == syntax.FmtName { // e.Fmt is empty for f""
			p.write(`f"`)
			k := 0
			for _, part := range e.Fmt {
				if !part.Hole {
					p.write(fmtLit(part.Lit))
					continue
				}
				hole, ok := p.sub(func(q *printer) { q.expr(e.Args[k]) })
				if !ok || part.Comment {
					hole = part.Src
				}
				k++
				p.write("{" + hole)
				if part.Spec != "" {
					p.write(":" + part.Spec)
				}
				p.write("}")
			}
			p.write(`"`)
			break
		}
		if e.Field != nil {
			p.expr(e.Field.X)
		} else {
			p.write(e.Name)
		}
		p.link(e)
	case *syntax.IndexE:
		p.postfixOperand(e.Arr)
		p.link(e)
	case *syntax.UpdE:
		p.postfixOperand(e.Arr)
		p.link(e)
	case *syntax.SliceE:
		p.postfixOperand(e.Arr)
		p.link(e)
	case *syntax.FieldE:
		p.postfixOperand(e.X)
		p.link(e)
	case *syntax.TryE:
		if isBlockLike(e.X) {
			p.paren(e.X, true)
		} else {
			p.postfixOperand(e.X)
		}
		p.link(e)
	case *syntax.RecE:
		p.write(e.Type)
		p.staticArgs(e.StaticArgs)
		if len(e.Fields) == 0 {
			p.write(" {}")
			return
		}
		p.write(" { ")
		for i, f := range e.Fields {
			if i > 0 {
				p.write(", ")
			}
			p.write(f.Name + ": ")
			p.expr(f.Val)
		}
		p.write(" }")
	case *syntax.TupleE:
		p.write("(")
		for i, x := range e.Elems {
			if i > 0 {
				p.write(", ")
			}
			p.expr(x)
		}
		if len(e.Elems) == 1 {
			p.write(",")
		}
		p.write(")")
	case *syntax.BlockE:
		p.block(e, false)
	case *syntax.IfE:
		if e.Op != "" { // in a message: 'a && f()?' as the checker rewrote it
			r := e.Then
			if e.Op == "||" {
				r = e.Else
			}
			p.expr(&syntax.BinE{Node: e.Node, Op: e.Op, L: e.Cond, R: r})
			return
		}
		p.ifExpr(e)
	case *syntax.MatchE:
		if e.Try != nil {
			p.expr(e.Arms[0].Body) // likewise: the '?' is a name there ('f?')
			return
		}
		p.match(e)
	case *syntax.SelectE:
		p.selectExpr(e)
	case *syntax.QuantE:
		if e.All {
			p.write("forall ")
		} else {
			p.write("exists ")
		}
		for i, v := range e.Vars {
			if i > 0 {
				p.write(", ")
			}
			p.write(v)
			if ty := p.typ(e.Tys[i]); ty != "int" {
				p.write(": " + ty)
			}
		}
		for _, g := range e.Triggers {
			p.write(" {")
			for i, x := range g {
				if i > 0 {
					p.write(", ")
				}
				p.expr(x)
			}
			p.write("}")
		}
		p.write(" :: ")
		p.expr(e.Body)
	default:
		p.write("?")
	}
}

// closure prints |x: int, y| body, or with a result type and clauses
// |x: int| -> int requires ... { body }.
func (p *printer) closure(e *syntax.ClosureE) {
	var ps []string
	for _, prm := range e.Params {
		if prm.Ty != nil {
			ps = append(ps, prm.Name+": "+p.typ(prm.Ty))
		} else {
			ps = append(ps, prm.Name)
		}
	}
	if len(ps) == 0 {
		p.write("||")
	} else {
		p.write("|" + strings.Join(ps, ", ") + "|")
	}
	if e.Ret != nil {
		p.write(" -> " + p.ret(e.Ret))
	}
	for _, r := range e.Requires {
		p.write(" requires " + p.flatExpr(r))
	}
	for _, en := range e.Ensures {
		p.write(" ensures " + p.flatExpr(en))
	}
	p.write(" ")
	if b, ok := e.Body.(*syntax.BlockE); ok && !p.lay.Parens[b] {
		p.block(b, false)
		return
	}
	p.expr(e.Body)
}

func (p *printer) staticArgs(sas []syntax.StaticArg) {
	if len(sas) == 0 {
		return
	}
	p.write("[")
	for i, sa := range sas {
		if i > 0 {
			p.write(", ")
		}
		p.write(sa.Name + " = ")
		if sa.Ty != nil {
			p.write(p.typ(sa.Ty))
		} else {
			p.expr(sa.Val)
		}
	}
	p.write("]")
}

// ifEnd is the last position of an if/else chain.
func (p *printer) ifEnd(e *syntax.IfE) diag.Pos {
	switch el := e.Else.(type) {
	case *syntax.IfE:
		return p.ifEnd(el)
	case *syntax.BlockE:
		return p.end(el)
	}
	return p.end(e.Then)
}

func (p *printer) flatIf(e *syntax.IfE) (string, bool) {
	if p.hasComment(e.Pos, p.ifEnd(e)) || broken(e.Pos, p.ifEnd(e)) {
		return "", false
	}
	return p.sub(func(q *printer) {
		q.write("if ")
		q.expr(e.Cond)
		q.write(" ")
		q.block(e.Then.(*syntax.BlockE), false)
		for el := e.Else; el != nil; {
			q.write(" else ")
			if ei, ok := el.(*syntax.IfE); ok {
				q.write("if ")
				q.expr(ei.Cond)
				q.write(" ")
				q.block(ei.Then.(*syntax.BlockE), false)
				el = ei.Else
				continue
			}
			q.block(el.(*syntax.BlockE), false)
			break
		}
	})
}

func (p *printer) ifExpr(e *syntax.IfE) {
	if s, ok := p.flatIf(e); ok && p.fits(s) {
		p.write(s)
		return
	}
	if p.flat {
		p.failed = true
		return
	}
	p.write("if " + p.flatExpr(e.Cond) + " ")
	p.block(e.Then.(*syntax.BlockE), true)
	for el := e.Else; el != nil; {
		p.write(" else ")
		if ei, ok := el.(*syntax.IfE); ok && !p.lay.Parens[el] {
			p.write("if " + p.flatExpr(ei.Cond) + " ")
			p.block(ei.Then.(*syntax.BlockE), true)
			el = ei.Else
			continue
		}
		p.block(el.(*syntax.BlockE), true)
		break
	}
}

func (p *printer) arm(a *syntax.MatchArm) string {
	s := a.Variant
	if len(a.Binds) > 0 {
		s += "(" + strings.Join(a.Binds, ", ") + ")"
	}
	return s + " => "
}

func (p *printer) match(m *syntax.MatchE) {
	end := p.end(m)
	if !p.hasComment(m.Pos, end) && !broken(m.Pos, end) {
		s, ok := p.sub(func(q *printer) {
			q.write("match ")
			q.expr(m.Scrut)
			if len(m.Arms) == 0 {
				q.write(" {}")
				return
			}
			q.write(" { ")
			for i, a := range m.Arms {
				if i > 0 {
					q.write(", ")
				}
				q.write(q.arm(a))
				q.expr(a.Body)
			}
			q.write(" }")
		})
		if ok && p.fits(s) {
			p.write(s)
			return
		}
	}
	if p.flat {
		p.failed = true
		return
	}
	p.write("match " + p.flatExpr(m.Scrut) + " {")
	p.indent++
	p.start = true
	for _, a := range m.Arms {
		p.item(a.Pos)
		p.write(p.arm(a))
		p.chain(a.Body)
		_, isIf := a.Body.(*syntax.IfE)
		if !isBlockLike(a.Body) || isIf || p.lay.Parens[a.Body] {
			p.write(",") // an 'if' is an expression: it keeps its comma, unlike a block or a nested match
		}
		p.lastLine = p.end(a).Line
	}
	p.flush(end)
	p.indent--
	p.nl()
	p.write("}")
	p.lastLine = end.Line
}

func (p *printer) selectArm(a *syntax.SelectArm) string {
	s := ""
	if a.Bind != "" {
		s = a.Bind + " = "
	}
	return s + p.flatExpr(a.Op) + " => "
}

// selectExpr prints a 'select' like a 'match': on one line if it was
// written so and fits, otherwise one arm per line.
func (p *printer) selectExpr(m *syntax.SelectE) {
	end := p.end(m)
	if !p.hasComment(m.Pos, end) && !broken(m.Pos, end) {
		s, ok := p.sub(func(q *printer) {
			q.write("select { ")
			for i, a := range m.Arms {
				if i > 0 {
					q.write(", ")
				}
				q.write(q.selectArm(a))
				q.expr(a.Body)
			}
			q.write(" }")
		})
		if ok && p.fits(s) {
			p.write(s)
			return
		}
	}
	if p.flat {
		p.failed = true
		return
	}
	p.write("select {")
	p.indent++
	p.start = true
	for _, a := range m.Arms {
		p.item(a.Pos)
		p.write(p.selectArm(a))
		p.expr(a.Body)
		if !isBlockLike(a.Body) || p.lay.Parens[a.Body] {
			p.write(",")
		}
		p.lastLine = p.end(a).Line
	}
	p.flush(end)
	p.indent--
	p.nl()
	p.write("}")
	p.lastLine = end.Line
}

// fmtLit spells a literal piece of an f-text.
func fmtLit(s string) string {
	q := quote(s)
	return strings.NewReplacer("{", "{{", "}", "}}").Replace(q[1 : len(q)-1])
}

func quote(s string) string {
	var b strings.Builder
	b.WriteByte('"')
	for i := 0; i < len(s); i++ {
		switch c := s[i]; c {
		case '\n':
			b.WriteString(`\n`)
		case '\t':
			b.WriteString(`\t`)
		case '\r':
			b.WriteString(`\r`)
		case '"':
			b.WriteString(`\"`)
		case '\\':
			b.WriteString(`\\`)
		default:
			b.WriteByte(c)
		}
	}
	b.WriteByte('"')
	return b.String()
}

// assignOp is the text between a place and its value: " = " or, for a
// compound assignment, " += " and so on.
func assignOp(op string) string { return " " + op + "= " }

// assignVal prints the right side of an assignment; of 'x += e' only e
// (the parser made Val 'x + e').
func (p *printer) assignVal(op string, val syntax.Expr) {
	if b, ok := val.(*syntax.BinE); ok && op != "" && b.Op == op {
		val = b.R
	}
	p.exprWrap(val)
}

// pubWord is "pub " for a declaration marked 'pub'.
func pubWord(pub bool) string {
	if pub {
		return "pub "
	}
	return ""
}
