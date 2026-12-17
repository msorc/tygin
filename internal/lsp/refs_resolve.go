package lsp

import (
	"sort"

	"github.com/msorc/tygin/internal/syntax"
)

// resolve gives every identifier that collect did not claim its key.
func (a *fileAn) resolve(r *rootAn) {
	byName := map[string][]*binder{}
	for _, b := range a.binders {
		byName[b.name] = append(byName[b.name], b)
	}
	own := r.decl[a.f]
	keyOf := map[int]string{}
	for _, o := range a.occs {
		keyOf[o.idx] = o.key
	}
	seenImp := map[string]bool{}
	for i, t := range a.toks {
		if t.Kind != syntax.Ident || a.claimed[i] {
			continue
		}
		if t.Text == "ghost" && i+1 < len(a.toks) && a.toks[i+1].Kind == syntax.Keyword && (a.toks[i+1].Text == "let" || a.toks[i+1].Text == "var") {
			continue // 'ghost let', 'ghost var': a contextual keyword, not a symbol
		}
		if t.Text == "ghost" && i+2 < len(a.toks) && a.toks[i+1].Kind == syntax.Ident && a.toks[i+2].Text == "=" {
			continue // 'ghost x = e;'
		}
		if (t.Text == "by" && a.isP(i+1, "{")) || (t.Text == "reveal" && a.isIdent(i+1) && a.isP(i+2, ";")) || (t.Text == "opaque" && a.isK(i+1, "spec")) ||
			(t.Text == "struct" && a.isK(i-1, "extern")) {
			continue // 'assert e by { }', 'reveal f;', 'opaque spec fn', 'extern struct': contextual keywords
		}
		if (t.Text == "defer" || t.Text == "errdefer") && i+1 < len(a.toks) && syntax.StartsDeferred(a.toks[i+1]) {
			continue // 'defer e;', 'errdefer e;'
		}
		if t.Text == "writes" && a.isIdent(i+1) {
			continue // an extern fn's 'writes a, b' clause
		}
		if t.Text == "as" && a.isIdent(i-1) && a.isIdent(i+1) {
			continue // '(T as Iter).Item'
		}
		name := t.Text
		var u *unit
		if a.unitOf[i] >= 0 {
			u = a.units[a.unitOf[i]]
		}
		if name == "owns" && a.isIdent(i+1) || name == "parallel" && (a.isK(i+1, "for") || u != nil && a.isK(u.start, "extern") && a.encl[i] < 0) {
			continue // 'parallel for', 'owns a[i]', an extern fn's 'parallel' clause
		}
		if name == "reduce" && a.isIdent(i+1) && i+2 < len(a.toks) && a.toks[i+2].Text == "with" ||
			name == "with" && a.isIdent(i-1) && i+1 < len(a.toks) && syntax.ReduceOps[a.toks[i+1].Text] ||
			(name == "min" || name == "max") && i > 0 && a.toks[i-1].Text == "with" {
			continue // a parallel loop's 'reduce s with max'
		}
		key, decl := "", false
		bound := func() *binder {
			var best *binder
			for _, b := range byName[name] {
				if b.from <= i && i <= b.to && (best == nil || b.from >= best.from) {
					best = b
				}
			}
			return best
		}
		switch {
		case a.isP(i-1, ".") && a.methodCall(r, i):
			// x.f(args) is the call f(x, args): f resolves like a call's name
			if b := bound(); b != nil {
				key = b.key
			} else if own[name] != "" {
				key = topKey(a.abs, name)
			} else if g := a.f.Lookup(name); g != nil {
				key = topKey(g.Abs, name)
			}
		case a.isP(i-1, "."):
			key = a.afterDot(r, i)
		case a.f.Aliases[name] != nil && a.isP(i+1, ".") && bound() == nil:
			// the alias of a qualified import: not a symbol
		case a.isP(i+1, "=") && (a.isP(i-1, "[") || a.isP(i-1, ",")) && a.encl[i] >= 0 && a.isP(a.encl[i], "[") && a.isIdent(a.encl[i]-1):
			// a static argument f[n = e] names a parameter of f
			ck := keyOf[a.encl[i]-1]
			if r.kinds[ck] == "variant" { // V[T = e]: a parameter of the variant's enum
				ck = r.venum[ck]
			}
			switch r.kinds[ck] {
			case "fn", "type", "enum":
				key = "arg|" + ck + "|" + name
			}
		default:
			if k := a.implMethod(r, i, u); k != "" {
				key = k // the name of a method in 'impl Tr for T': the trait's method
			} else if b := bound(); b != nil && !(a.typeContext(i) && isTypeKind(a.declKind(r, name))) {
				key = b.key
			} else if u != nil && u.kind == "type" && i < u.fieldsAt && r.fields[name][u.name] {
				key = "field|" + name
			} else if own[name] != "" {
				key = topKey(a.abs, name)
				decl = a.declSite(i, u, own[name])
			} else if g := a.f.Lookup(name); g != nil {
				key = topKey(g.Abs, name)
			} else if builtinNames[name] {
				// built-in: no key
			} else if u != nil {
				key = "imp|" + a.abs + "|" + posKey(a.toks[u.start].Pos) + "|" + name
				if !seenImp[key] {
					seenImp[key], decl = true, true
				}
			}
		}
		keyOf[i] = key
		a.occs = append(a.occs, &occ{idx: i, pos: t.Pos, n: len(name), name: name, key: key, decl: decl, dotted: a.isP(i-1, ".")})
	}
	sort.SliceStable(a.occs, func(i, j int) bool { return a.occs[i].idx < a.occs[j].idx })
}

// declSite tells whether the identifier at i is where a top-level name is declared.
func (a *fileAn) declSite(i int, u *unit, kind string) bool {
	for _, k := range []string{"fn", "type", "enum", "trait"} {
		if a.isK(i-1, k) {
			return true
		}
	}
	if kind == "const" && a.isIdent(i-1) && a.toks[i-1].Text == "const" {
		return true
	}
	return kind == "variant" && u != nil && u.kind == "enum" && (a.isP(i-1, "{") || a.isP(i-1, ",")) &&
		(a.isP(i+1, "(") || a.isP(i+1, ",") || a.isP(i+1, "}") || a.isK(i+1, "where"))
}

// methodCall tells whether the identifier at i, after a '.', names the
// function of a method call x.f(args): followed by '(', not a member of
// a qualified import, and not a field of function type (check/method.go).
func (a *fileAn) methodCall(r *rootAn, i int) bool {
	if !a.isP(i+1, "(") || r.fnFields[a.toks[i].Text] {
		return false
	}
	if a.isIdent(i-2) && !a.isP(i-3, ".") && a.f.Aliases[a.toks[i-2].Text] != nil {
		return false
	}
	return true
}

// afterDot resolves the identifier after a '.': a member of a qualified
// import, a field, or a function.
func (a *fileAn) afterDot(r *rootAn, i int) string {
	name := a.toks[i].Text
	if a.isIdent(i-2) && !a.isP(i-3, ".") {
		alias := a.toks[i-2].Text
		if g := a.f.Aliases[alias]; g != nil {
			if r.decl[g][name] != "" {
				return topKey(g.Abs, name)
			}
			return ""
		}
	}
	if len(r.fields[name]) > 0 {
		return "field|" + name
	}
	if r.decl[a.f][name] != "" {
		return topKey(a.abs, name)
	}
	if g := a.f.Lookup(name); g != nil {
		return topKey(g.Abs, name)
	}
	return ""
}
