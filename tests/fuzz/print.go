package main

import "strings"

// claim is the statement that the state at a probe is never the one that
// was observed there: false, so the checker must not prove it.
type claim struct {
	probe int
	words string
}

// printer writes a program out.
type printer struct {
	b    strings.Builder
	line int
	// With claims nil a probe prints its state; else it makes those of
	// the claims that are about it.
	claims []claim
	at     map[int]claim // the claims by line
}

func (w *printer) put(s string) {
	w.b.WriteString(s)
	w.b.WriteByte('\n')
	w.line += 1 + strings.Count(s, "\n")
}

func (w *printer) nodes(ns []*node) {
	for _, n := range ns {
		if n.probe != nil {
			w.probe(n.probe)
			continue
		}
		for i, s := range n.segs {
			w.put(s)
			if i < len(n.kids) {
				w.nodes(n.kids[i])
			}
		}
	}
}

func (w *printer) probe(p *probe) {
	if len(p.places) == 0 {
		return
	}
	if w.claims == nil {
		w.put(sf("print(\"@%d\");", p.id))
		for _, pl := range p.places {
			w.put("print(\" \");")
			w.put(pl.show)
		}
		w.put("println(\"\");")
		return
	}
	for _, c := range w.claims {
		if c.probe != p.id {
			continue
		}
		var all []string
		before, after := "", ""
		for i, word := range strings.Fields(c.words) {
			pl := p.places[i]
			if pl.around != nil {
				b, a := pl.around(word)
				before, after = before+b, a+after
			}
			all = append(all, "("+pl.claim(word)+")")
		}
		w.at[w.line+1] = c
		w.put(before + "assert !(" + strings.Join(all, " && ") + ");" + after)
	}
}

// source is the program's text: one that prints its state when claims is
// nil, else one with those claims, by line.
func (p *program) source(claims []claim) (string, map[int]claim) {
	w := &printer{claims: claims, at: map[int]claim{}}
	w.put(strings.TrimSuffix(prelude, "\n"))
	ret, done := "option[int]", "Some(0)"
	if p.result {
		ret, done = "result[int, large]", "Ok(0)"
	}
	var decls, frees, scalars, linear, params, args []string
	var own, all []place
	for _, k := range p.state {
		kd := kinds[k]
		decls = append(decls, p.decls[k])
		all = append(all, kd.places...)
		if kd.free == "" {
			scalars = append(scalars, p.decls[k])
			own = append(own, kd.places...)
		} else {
			linear = append(linear, p.decls[k])
			frees = append(frees, kd.free)
		}
		params = append(params, k+": "+kd.param)
		args = append(args, k)
	}
	lines := func(ss []string) {
		for _, s := range ss {
			w.put(s)
		}
	}
	kw := "fn"
	if p.checked {
		kw = "checked fn"
	}
	id := p.probes
	show := func(places []place) { id++; w.probe(&probe{id, places}) }
	closure := func(kind string) {
		w.put(sf("let f1: %s fn(int) -> %s = |c: int| -> %s {", kind, ret, ret))
		w.put("if c == 99 {") // capture all the state, whatever the body uses
		w.put("abort(\"no\");")
		for _, pl := range all {
			w.put(pl.show)
		}
		for _, k := range p.state {
			if kinds[k].touch != "" {
				w.put(kinds[k].touch)
			}
		}
		w.put("}")
		w.nodes(p.body)
		if kind == "once" {
			lines(frees)
		}
		w.put(done)
		w.put("};")
	}
	main := "for c in 0..4 { let z1 = t(c); }"
	switch p.mode {
	case "plain", "task":
		w.put(sf("%s t(c: int) -> %s {", kw, ret))
		lines(decls)
		for _, f := range frees {
			w.put("defer { " + f + " };")
		}
		w.nodes(p.body)
		w.put(done)
		w.put("}")
		if p.mode == "task" {
			main = "for c in 0..4 { let j1 = spawn t(c); let z1 = join(j1); }"
		}
	case "param":
		w.put(sf("%s t(%s) -> %s {", kw, strings.Join(append([]string{"c: int"}, params...), ", "), ret))
		w.nodes(p.body)
		w.put(done)
		w.put("}")
		w.put("fn u(c: int) {")
		lines(decls)
		show(all)
		w.put(sf("let z1 = t(%s);", strings.Join(append([]string{"c"}, args...), ", ")))
		show(all)
		w.put(sf("for j1 in 0..2 { let z2 = t(%s); }", strings.Join(append([]string{"c + j1"}, args...), ", ")))
		show(all)
		lines(frees)
		w.put("}")
		main = "for c in 0..4 { u(c); }"
	case "own":
		w.put("fn t(d1: int) {")
		lines(decls)
		closure("own")
		w.put("for j1 in 0..4 { let z1 = f1(d1 + j1); }")
		show(own)
		w.put("free(f1);")
		w.put("}")
	case "once":
		w.put("fn t(d1: int) {")
		lines(decls)
		closure("once")
		w.put("let z1 = f1(d1);")
		show(own)
		w.put("}")
	case "nest":
		w.put("fn t(d1: int) {")
		lines(scalars)
		w.put("let f0: own fn(int) -> int = |d2: int| -> int {")
		lines(linear)
		closure("own")
		w.put("for j1 in 0..3 { let z1 = f1(d2 + j1); }")
		show(own)
		w.put("free(f1);")
		w.put("0")
		w.put("};")
		w.put("let z1 = f0(d1); let z2 = f0(1);")
		show(own)
		w.put("free(f0);")
		w.put("}")
	}
	w.put("fn main() {")
	w.put(main)
	w.put("}")
	return w.b.String(), w.at
}
