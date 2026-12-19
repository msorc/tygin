package load

import (
	"regexp"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/names"
	"github.com/msorc/tygin/internal/syntax"
)

// Hints for unknown names. When the checker reports "unknown function
// 'vec_append'" (or type, constant, variable, trait), Render adds a note:
// the std module that declares the name, so the import can be added, or
// else the names that may be meant (package names), with their
// signatures. The index of std names is built on the first unknown name
// only, so a program that checks pays nothing for it.

var unknownRe = regexp.MustCompile(`^unknown (function|type|constant|variable|trait|supertrait|bound|name) '([^']+)'`)

// Hinted is e with the hint note of an unknown name added (a copy; e
// itself when there is none). Render and the language server use it.
func (r *Result) Hinted(e *diag.Error) *diag.Error {
	if r == nil || r.Root == nil {
		return e
	}
	if h := r.hint(e); h != "" {
		c := *e
		c.Notes = append(append([]string(nil), e.Notes...), h)
		return &c
	}
	return e
}

// hint is the note for an unknown-name error e found in file f, or "".
func (r *Result) hint(e *diag.Error) string {
	ask := e.Ask
	if ask == nil {
		m := unknownRe.FindStringSubmatch(e.Msg)
		if m == nil {
			return r.traitHint(e)
		}
		ask = &diag.Ask{Name: m[2], Kind: m[1], Args: -1}
	}
	if strings.Contains(ask.Name, ".") {
		return ""
	}
	f := r.File(e.Pos.File)
	w := names.Want{Name: ask.Name, Recv: names.Head(ask.Recv), Method: ask.Method, Args: ask.Args, Wrong: ask.Wrong}
	switch ask.Kind {
	case "function":
		w.Kinds = []names.Kind{names.Func, names.Proof, names.Variant}
	case "type":
		w.Kinds = []names.Kind{names.Type}
	case "trait", "supertrait", "bound":
		w.Kinds = []names.Kind{names.Trait}
	default:
		w.Kinds = []names.Kind{names.Var, names.Const, names.Variant}
		if ask.Kind == "name" {
			w.Kinds = append(w.Kinds, names.Proof)
		}
		w.Args = -1
	}
	byN, std := stdIndex()
	cands := append(f.cands(), std...)
	for _, n := range ask.Locals {
		cands = append(cands, names.Cand{Name: n, Kind: names.Var, Near: true})
	}
	if mods := byN[ask.Name]; len(mods) > 0 && !ask.Wrong && !(ask.Kind == "function" && onlyType(ask.Name, std)) {
		// The name exists: the import is missing. A first argument of
		// another type means another function ('sort' of a vec).
		if hits := names.Rank(w, cands); ask.Recv == "" || len(hits) == 0 || hits[0].Name == ask.Name || w.Recv == "str" {
			return missingImport(ask.Name, mods, std)
		}
	}
	if w.Kinds[0] == names.Type || w.Kinds[0] == names.Trait {
		if t := names.BuiltinType(ask.Name); t != "" {
			return "did you mean the built-in " + t + "?"
		}
	}
	hits := names.Rank(w, cands)
	if ask.Kind == "function" && !ask.Wrong && (len(hits) == 0 || !hits[0].Near) {
		if t := names.Tip(ask.Name); t != "" {
			return t
		}
	}
	return didYouMean(hits)
}

// onlyType tells whether the name n of std is a type or trait.
func onlyType(n string, std []names.Cand) bool {
	for _, c := range std {
		if c.Name == n && c.Kind != names.Type && c.Kind != names.Trait {
			return false
		}
	}
	return true
}

// missingImport says which modules declare the name n.
func missingImport(n string, mods []string, std []names.Cand) string {
	adds := make([]string, len(mods))
	for i, mod := range mods {
		adds[i] = StdPath + "/" + mod
	}
	if len(adds) == 1 {
		h := "'" + n + "' is in " + adds[0] + `: add import "` + adds[0] + `"`
		for _, c := range std {
			if c.Name == n && c.Module == mods[0] && c.Kind == names.Func {
				return h + "\n" + c.Sig
			}
		}
		return h
	}
	q := make([]string, len(adds))
	for i, a := range adds {
		q[i] = `import "` + a + `"`
	}
	return "'" + n + "' is in " + strings.Join(adds, ", ") + ": add " + strings.Join(q, " or ")
}

// didYouMean words the suggestions: each with its declaration, and the
// import it needs.
func didYouMean(cs []names.Cand) string {
	where := func(c names.Cand) string {
		if c.Near || c.Module == "" {
			return ""
		}
		return "std/" + c.Module + `: add import "std/` + c.Module + `"`
	}
	switch len(cs) {
	case 0:
		return ""
	case 1:
		c := cs[0]
		s := "did you mean '" + c.Name + "'?"
		if at := where(c); at != "" {
			s += " it is in " + at
		}
		if c.Sig != "" && c.Sig != c.Name {
			s += "\n" + c.Sig
		}
		return s
	}
	s := "did you mean one of these?"
	for _, c := range cs {
		s += "\n"
		if c.Sig != "" {
			s += c.Sig
		} else {
			s += c.Name
		}
		if at := where(c); at != "" {
			s += "  (" + at + ")"
		}
	}
	return s
}

// memberHint suggests what 'alias.n' was meant to be, of the names that
// g, imported as alias, exports.
func (g *File) memberHint(alias, n string) string {
	var cands []names.Cand
	for _, h := range g.ExportFiles() {
		cands = append(cands, declCands(h.Prog, h.module(), true, func(n string, _ bool) (string, bool) {
			n = h.Written(n)
			return n, g.Exports(n)
		})...)
	}
	w := names.Want{Name: n, Args: -1, Kinds: []names.Kind{names.Func, names.Proof, names.Type, names.Trait, names.Variant, names.Const}}
	hits := names.Rank(w, cands)
	if len(hits) == 0 && g.module() != "" { // 'v.push' of std/vec: vec_push
		w.Name = g.module() + "_" + n
		hits = names.Rank(w, cands)
	}
	for i, c := range hits {
		hits[i].Name = alias + "." + c.Name
	}
	return didYouMean(hits)
}

// cands lists what f may name as it is: the built-ins, its own
// declarations and those of its plain imports.
func (f *File) cands() []names.Cand {
	out := names.BuiltinCands()
	if f.Prog == nil {
		return out
	}
	out = append(out, declCands(f.Prog, "", true, func(n string, _ bool) (string, bool) { return f.Written(n), true })...)
	for _, g := range f.PlainImports() {
		for _, h := range g.ExportFiles() {
			out = append(out, declCands(h.Prog, h.module(), true, func(n string, _ bool) (string, bool) {
				n = h.Written(n)
				return n, g.Exports(n)
			})...)
		}
	}
	return out
}

// module is the name of the std module f is, "" for another file.
func (f *File) module() string {
	if !f.Std {
		return ""
	}
	return strings.TrimSuffix(strings.TrimPrefix(f.Path, StdPath+"/"), Ext)
}

// declCands lists the declarations of prog, which module mod holds, as
// candidates. keep gives the name to write for one, or false to leave it
// out.
func declCands(prog *syntax.Program, mod string, near bool, keep func(n string, pub bool) (string, bool)) []names.Cand {
	var out []names.Cand
	add := func(n string, pub bool, kind names.Kind, sig string) *names.Cand {
		n, ok := keep(n, pub)
		if !ok {
			return &names.Cand{}
		}
		out = append(out, names.Cand{Name: n, Kind: kind, Module: mod, Near: near, Sig: sig, Params: -1})
		return &out[len(out)-1]
	}
	fn := func(d *syntax.FnDecl, pub bool) {
		if d.Test || d.Bench || d.Name == "main" {
			return
		}
		kind := names.Func
		if d.Kind != syntax.KFn {
			kind = names.Proof
		}
		c := add(d.Name, pub, kind, format.Usage(d))
		c.Params = len(d.Params)
		c.Recv = receiver(d)
	}
	for _, d := range prog.Decls {
		if d.For == nil { // an impl's methods are called by their trait's
			fn(d, d.Pub)
		}
	}
	for _, td := range prog.Traits {
		add(td.Name, td.Pub, names.Trait, "")
		for _, d := range td.Methods {
			fn(d, td.Pub)
		}
	}
	for _, td := range prog.Types {
		add(td.Name, td.Pub, names.Type, format.TypeHead(td.Name, td.TypeParams, td.Params))
	}
	for _, ed := range prog.Enums {
		add(ed.Name, ed.Pub, names.Type, format.TypeHead(ed.Name, ed.TypeParams, ed.Params))
		for _, v := range ed.Variants {
			add(v.Name, ed.Pub, names.Variant, format.Variant(v))
		}
	}
	for _, xd := range prog.Externs {
		add(xd.Name, xd.Pub, names.Type, "")
	}
	for _, cd := range prog.Consts {
		add(cd.Name, cd.Pub, names.Const, "")
	}
	return out
}

// receiver is the head of the type of d's first parameter: the trait for
// a type parameter bounded by one, none for any other type parameter.
func receiver(d *syntax.FnDecl) []string {
	if len(d.Params) == 0 {
		return nil
	}
	h := names.Head(syntax.TypeString(d.Params[0].Ty))
	if d.Trait != "" && h == "Self" {
		return nil
	}
	for _, sps := range [][]syntax.StaticParam{d.TypeParams, d.StaticParams, d.ImplParams} {
		for _, sp := range sps {
			if sp.Name != h {
				continue
			}
			for _, b := range append([]string{sp.Sort}, sp.Bounds...) {
				switch b {
				case "type", "", "Eq", "Ord", "Copy", "Show", "Default", "Hash":
				default:
					return []string{b}
				}
			}
			return nil
		}
	}
	return []string{h}
}
