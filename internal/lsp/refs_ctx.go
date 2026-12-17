package lsp

import "github.com/msorc/tygin/internal/load"

// declKind is the kind of the top-level declaration the name means here.
func (a *fileAn) declKind(r *rootAn, name string) string {
	if k := r.decl[a.f][name]; k != "" {
		return k
	}
	if g := a.f.Lookup(name); g != nil {
		return r.decl[g][name]
	}
	return ""
}

func isTypeKind(k string) bool { return k == "type" || k == "enum" || k == "trait" || k == "extern" }

// typeContext tells whether the identifier at i is written where a type
// goes (after ':', '&' or '->', or as a type argument), so that a type
// and a variable of the same name stay apart.
func (a *fileAn) typeContext(i int) bool {
	if a.isP(i-1, ":") && a.labels[i-2] && a.unitOf[i] >= 0 && a.units[a.unitOf[i]].kind == "fn" {
		return false // 'T { f: v }': a value
	}
	if a.isP(i-1, ":") || a.isP(i-1, "&") && !a.endsOperand(i-2) || a.isP(i-1, "->") {
		return true
	}
	return (a.isP(i-1, "[") || a.isP(i-1, ",")) && a.encl[i] >= 0 && a.isP(a.encl[i], "[") && (a.isP(i+1, "]") || a.isP(i+1, ","))
}

// implMethod resolves the name of a method written in 'impl Tr for T { fn m }'
// to the method declared by the trait Tr (possibly in another file).
func (a *fileAn) implMethod(r *rootAn, i int, u *unit) string {
	if u == nil || !u.trait || i != u.start+1 {
		return ""
	}
	name := a.toks[i].Text
	impl := -1
	for j := u.start - 1; j >= 0 && j > u.start-40; j-- {
		if a.isK(j, "impl") {
			impl = j
			break
		}
	}
	if impl < 0 {
		return ""
	}
	var g *load.File
	switch {
	case a.isIdent(impl+1) && a.isP(impl+2, ".") && a.isIdent(impl+3):
		if h := a.f.Aliases[a.toks[impl+1].Text]; h != nil {
			g = h.ExportedBy(a.toks[impl+3].Text)
		}
	case a.isIdent(impl + 1):
		tn := a.toks[impl+1].Text
		if r.decl[a.f][tn] == "trait" {
			g = a.f
		} else {
			g = a.f.Lookup(tn)
		}
	}
	if g == nil || r.decl[g][name] != "fn" {
		return ""
	}
	return topKey(g.Abs, name)
}
