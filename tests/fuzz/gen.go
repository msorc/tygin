package main

import (
	_ "embed"
	"fmt"
	"math/rand"
	"slices"
	"strings"
)

//go:embed prelude.tgn
var prelude string

// node is a statement: text around nested blocks. segs[0] comes before
// kids[0], and so on; a leaf has one seg. The shrinker removes nodes and
// replaces them by their kids.
type node struct {
	segs  []string
	kids  [][]*node
	probe *probe // a probe point instead of text
}

// probe is a point where the program shows its state. Its places are the
// vars in scope there.
type probe struct {
	id     int
	places []place
}

// place is something a contract can say about the state.
type place struct {
	of string // the var it belongs to
	// show prints one word, the observed value, with run-time code.
	show string
	// claim is the static expression that holds exactly when the value is
	// the word w.
	claim func(w string) string
	// around, if not nil, is code that must surround the claim.
	around func(w string) (before, after string)
}

// intPlace is the int expression e, which means something where guard
// (empty: everywhere) holds.
func intPlace(of, e, guard string) place {
	if guard == "" {
		return place{of: of, show: "print(" + e + ");", claim: func(w string) string { return e + " == " + w }}
	}
	return place{of: of,
		show: "if " + guard + " { print(" + e + "); } else { print(\"_\"); }",
		claim: func(w string) string {
			if w == "_" {
				return "!(" + guard + ")"
			}
			return guard + " && " + e + " == " + w
		}}
}

func arrPlaces(of, a, guard string) []place {
	g := guard
	if g != "" {
		g += " && "
	}
	return []place{intPlace(of, "len("+a+")", guard),
		intPlace(of, a+"[0]", g+"len("+a+") > 0"), intPlace(of, a+"[1]", g+"len("+a+") > 1")}
}

func rowPlaces(of, g string) []place {
	return []place{intPlace(of, "len("+g+")", ""),
		intPlace(of, "len("+g+"[0])", "len("+g+") > 0"),
		intPlace(of, "len("+g+"[1])", "len("+g+") > 1"),
		intPlace(of, g+"[0][0]", "len("+g+") > 0 && len("+g+"[0]) > 0"),
		intPlace(of, g+"[1][1]", "len("+g+") > 1 && len("+g+"[1]) > 1")}
}

// holdPlaces are what there is to see of an array of records that own things:
// half of it in each element, for every probe repeats it all.
func holdPlaces(of, a string) []place {
	one, two := "len("+a+") > 0", "len("+a+") > 1"
	x, y := a+"[0]", a+"[1]"
	return []place{intPlace(of, "len("+a+")", ""),
		intPlace(of, x+".id", one), intPlace(of, "len("+x+".s)", one), intPlace(of, x+".s[0]", one+" && len("+x+".s) > 0"),
		intPlace(of, x+".g[0]", one+" && len("+x+".g) > 0"),
		intPlace(of, y+".j.k", two), intPlace(of, "len("+y+".j.s)", two), intPlace(of, "len("+y+".g)", two),
		intPlace(of, y+".g[1]", two+" && len("+y+".g) > 1")}
}

// kind is a var that a program may have as state.
type kind struct {
	decl   func(g *gen) string
	free   string // how it is used up ("" for copyable values)
	touch  string // a use of it, if it has no places
	param  string // its type as a '&' parameter ("" if it cannot be one)
	places []place
	writes func(g *gen, v int) []string
	// only, if not nil, tells which modes have it.
	only func(mode string) bool
}

// notCaptured are the modes whose state is not captured by a closure.
func notCaptured(mode string) bool { return mode == "plain" || mode == "task" }

func lit(format string) func(g *gen) string {
	return func(g *gen) string { return fmt.Sprintf(format, g.val()) }
}

var tags = []string{"Ea", "Eb", "Ec"}

// kindNames are the vars a program may have, in a fixed order: what a seed
// gives depends on it.
var kindNames = []string{"n", "n2", "a", "b", "e", "r", "w", "t", "t2", "q", "ps", "os", "g", "gb", "gr", "gc", "tg", "x", "l", "it", "tr",
	"h", "o", "oe", "rs", "sg", "bg", "j", "v", "bx", "d", "tx", "tw", "on", "hs", "cr", "mx", "vm", "vg"}

var kinds map[string]*kind

func init() {
	ints := func(k string) *kind {
		return &kind{decl: lit("var " + k + " = %d;"), places: []place{intPlace(k, k, "")},
			writes: func(g *gen, v int) []string {
				o := []string{sf("%s = %d;", k, v), sf("%s = %s + 1;", k, k), sf("%s = c;", k)}
				return append(o, g.tempWrites(k, v)...)
			}}
	}
	arrs := func(k string, n int) *kind {
		return &kind{decl: lit(fmt.Sprintf("var %s = arr_new(%d, %%d);", k, n)), free: "free(" + k + ");", param: "&arr(int, n" + k + ")",
			places: arrPlaces(k, k, ""),
			writes: func(g *gen, v int) []string {
				i := g.r.Intn(2)
				o := []string{
					sf("if len(%s) > %d { %s[%d] = %d; }", k, i, k, i, v),
					sf("if len(%s) > 0 { set0(%s, %d); }", k, k, v),
					sf("{ let z1 = try_set(%s, %d, %d); }", k, i, v),
					sf("if len(%s) > %d { let z1 = replace(%s, %d, %d); }", k, i, k, i, v),
					sf("{ let z1 = c == %d || { if len(%s) > 0 { %s[0] = %d; } true }; }", g.val(), k, k, v),
				}
				o = append(o, g.arrWrites(k, v)...)
				if g.has("d") {
					o = append(o, sf("zarr(d, %s, %d);", k, v), sf("dyn_arr(d, %s, %d);", k, v), sf("d.zarr(%s, %d);", k, v))
				}
				if g.owns {
					o = append(o, sf("free(%s); %s = arr_new(%d, %d);", k, k, g.val(), v), sf("free(%s); %s = arr_new(%d, %d);", k, k, g.val(), v))
					if g.has("a") && g.has("b") && !slices.Contains(g.held, "a") && !slices.Contains(g.held, "b") {
						o = append(o, "{ let z1 = a; a = b; b = z1; }", "{ let z1 = a; a = b; b = z1; }")
					}
				}
				if g.checked {
					o = append(o, sf("%s[%d] = %d;", k, i, v), sf("%s[c] = %d;", k, v))
				}
				return o
			}}
	}
	kinds = map[string]*kind{
		"n": ints("n"), "n2": ints("n2"), "a": arrs("a", 2), "b": arrs("b", 1),
		"e": {decl: func(g *gen) string { return "var e = " + g.pick(tags) + ";" },
			places: []place{{of: "e", show: "print(e);", claim: func(w string) string { return "e == " + w }}},
			writes: func(g *gen, v int) []string { return []string{"e = " + g.pick(tags) + ";"} }},
		"r": {decl: lit("var r = mkrec(1, %d);"), free: "free(r);", param: "&rec",
			places: append([]place{intPlace("r", "r.x", ""), intPlace("r", "r.k", "")}, arrPlaces("r", "r.g", "")...),
			writes: func(g *gen, v int) []string {
				o := append(append(recWrites("r", v), sf("r.poke(%d);", v)), g.arrWrites("r.g", v)...)
				if g.owns {
					o = append(o, sf("r.x = %d;", v), sf("free(r); r = mkrec(%d, %d);", v, g.val()), sf("free(r); r = mkrec(%d, %d);", v, g.val()))
				}
				return o
			}},
		"w": {decl: lit("var w = mktwo(%d);"), free: "free(w);", param: "&two", places: []place{intPlace("w", "w.z", "")},
			writes: func(g *gen, v int) []string {
				o := []string{sf("w.z = %d;", v), sf("w.poke(%d);", v), sf("zap(w, %d);", v), sf("zap2(w, %d);", v)}
				if g.owns {
					o = append(o, sf("free(w); w = mktwo(%d);", v))
				}
				return o
			}},
		"t": {decl: lit("var t = (arr_new(2, %d), 1);"), free: "{ let (w1, w2) = t; free(w1); }", param: "&(arr(int, nt), int)",
			places: append([]place{intPlace("t", "t.1", "")}, arrPlaces("t", "t.0", "")...),
			writes: func(g *gen, v int) []string {
				o := []string{sf("tup_arr(t, %d);", v), sf("if len(t.0) > 0 { let z1 = replace(t.0, 0, %d); }", v), sf("if len(t.0) > 1 { t.0[1] = %d; }", v)}
				o = append(o, g.arrWrites("t.0", v)...)
				if !g.captured { // a captured tuple is written through its arrays only
					o = append(o, sf("t.1 = %d;", v), sf("tup_int(t, %d);", v))
				}
				if g.owns && !g.captured {
					o = append(o, sf("{ let (u1, u2) = t; free(u1); t = (arr_new(%d, %d), u2); }", g.val(), v))
				}
				return o
			}},
		"t2": {decl: lit("var t2 = (1, %d);"), only: notCaptured, places: []place{intPlace("t2", "t2.0", ""), intPlace("t2", "t2.1", "")},
			writes: func(g *gen, v int) []string {
				return []string{sf("t2.0 = %d;", v), sf("t2.1 = %d;", v), sf("t2 = (t2.1, %d);", v)}
			}},
		"q": {decl: lit("var q = p2 { x: %d, y: 1 };"), only: notCaptured, places: []place{intPlace("q", "q.x", ""), intPlace("q", "q.y", "")},
			writes: func(g *gen, v int) []string {
				return []string{sf("q.x = %d;", v), sf("q = p2 { x: %d, y: q.x };", v)}
			}},
		"ps": {decl: lit("var ps = arr_new(2, p2 { x: %d, y: 1 });"), free: "free(ps);", param: "&arr(p2, nps)",
			places: []place{intPlace("ps", "ps[0].x", "len(ps) > 0"), intPlace("ps", "ps[1].y", "len(ps) > 1"), intPlace("ps", "ps[1].x", "len(ps) > 1")},
			writes: func(g *gen, v int) []string {
				i := g.r.Intn(2)
				o := []string{sf("if len(ps) > %d { ps[%d].x = %d; }", i, i, v), sf("if len(ps) > 1 { ps[1] = p2 { x: 1, y: %d }; }", v), sf("put2(ps, p2 { x: %d, y: 2 });", v),
					sf("if len(ps) > %d { put2(ps[%d..len(ps)], p2 { x: %d, y: 3 }); }", i, i, v)}
				return g.parallel(o, "ps", sf("ps[i].x = %d;", v))
			}},
		// Records of scalars: elements are linear, known field by field, and
		// have an invariant (check/structarr.go).
		"os": {decl: lit("var os = ords(%d);"), free: "free(os);", param: "&arr(ord, nos)",
			places: []place{intPlace("os", "len(os)", ""), intPlace("os", "os[0].id", "len(os) > 0"), intPlace("os", "os[0].price", "len(os) > 0"),
				intPlace("os", "os[1].id", "len(os) > 1"), intPlace("os", "os[1].price", "len(os) > 1")},
			writes: func(g *gen, v int) []string {
				i := g.r.Intn(2)
				in := sf("if len(os) > %d", i)
				o := []string{sf("%s { os[%d].id = %d; }", in, i, v), sf("%s { os[%d].price = %d; }", in, i, v*v), sf("%s { ordid(os[%d], %d); }", in, i, v),
					sf("%s { ordpay(os[%d], %d); }", in, i, v), sf("%s { free(replace(os, %d, mkord(%d, 3))); }", in, i, v),
					sf("ordlast(os, %d);", v), sf("ordnew(os, %d);", v), sf("%s { ordlast(os[%d..len(os)], %d); }", in, i, v),
					sf("%s { let z1 = replace(os, %d, mkord(%d, 4)); ordid(z1, 5); free(replace(os, 0, z1)); }", in, i, v)}
				if g.owns {
					o = append(o, sf("os = arr_push(os, mkord(%d, 6));", v), "if len(os) > 0 { let (z1, z2) = arr_pop(os); free(z1); os = z2; }",
						sf("free(os); os = ords(%d);", v))
				}
				return g.parallel(o, "os", sf("os[i].id = %d;", v))
			}},
		// Records that own a text, an array and a record: what a write into one
		// part leaves of the others, and of the other element.
		"hs": {decl: lit("var hs = holds(%d);"), free: "free(hs);", param: "&arr(hold, nhs)", places: holdPlaces("hs", "hs"),
			writes: func(g *gen, v int) []string {
				o := g.holdWrites("hs", v)
				if g.owns {
					o = append(o, sf("hs = arr_push(hs, mkhold(%d, 6));", v), "if len(hs) > 0 { let (z1, z2) = arr_pop(hs); free(z1); hs = z2; }",
						sf("free(hs); hs = holds(%d);", v))
				}
				return o
			}},
		"cr": {decl: lit("var cr = mkcrate(%d);"), free: "free(cr);", param: "&crate",
			places: append(holdPlaces("cr", "cr.items"), intPlace("cr", "cr.k", "")),
			writes: func(g *gen, v int) []string {
				o := append(g.holdWrites("cr.items", v), sf("cr.k = %d;", v), sf("cratew(cr, %d);", v))
				if g.owns {
					o = append(o, sf("free(cr); cr = mkcrate(%d);", v))
				}
				return o
			}},
		// Records with parts that have no static value, payloads and tuples.
		"mx": {decl: lit("var mx = mixes(%d);"), free: "free(mx);", param: "&arr(mix, nmx)",
			places: []place{intPlace("mx", "len(mx)", ""), intPlace("mx", "mx[0].id", "len(mx) > 0"), intPlace("mx", "mx[0].t.0", "len(mx) > 0"),
				intPlace("mx", "mx[1].t.1", "len(mx) > 1"), intPlace("mx", "mx[0].c.xs[0]", "len(mx) > 0 && len(mx[0].c.xs) > 0"),
				intPlace("mx", "len(mx[1].c.xs)", "len(mx) > 1"),
				{of: "mx", show: "if len(mx) > 0 && mx[0].st == Mone { print(code_of(mx[0])); } else { print(\"-\"); }", claim: func(w string) string {
					if w == "-" {
						return "len(mx) == 0 || mx[0].st != Mone"
					}
					return "len(mx) > 0 && mx[0].st == Mone && mx[0].st.code == " + w
				}}},
			writes: func(g *gen, v int) []string {
				i := g.r.Intn(2)
				in, at := sf("if len(mx) > %d", i), sf("mx[%d]", i)
				cell := sf("%s && len(%s.c.xs) > %d", in, at, i)
				o := []string{sf("%s { %s.id = %d; }", in, at, v), sf("%s { %s.tag = \"c\"; }", in, at), sf("%s { %s.st = Mone(%d); }", in, at, v),
					sf("%s { %s.st = Mtwo(%d, 2); }", in, at, v), sf("%s { %s.st = Mnone; }", in, at), sf("%s { %s.t.0 = %d; }", in, at, v),
					sf("%s { %s.t = (%d, 3); }", in, at, v), sf("%s { %s.c.xs[%d] = %d; }", cell, at, i, v), sf("%s { write_first(%s.c.xs, %d); }", in, at, v),
					sf("%s { mixst(%s, %d); }", in, at, v), sf("%s { mixt(%s, %d); }", in, at, v), sf("mixall(mx, %d);", v), sf("mixcells(mx, %d);", v),
					sf("%s { mixall(mx[%d..len(mx)], %d); }", in, i, v), sf("%s { free(replace(mx, %d, mkmix(%d, 3))); }", in, i, v),
					sf("%s { %s.id = { %s.t.0 = %d; 5 }; }", in, at, at, v)}
				if g.owns {
					o = append(o, sf("mx = arr_push(mx, mkmix(%d, 6));", v), "if len(mx) > 0 { let (z1, z2) = arr_pop(mx); free(z1); mx = z2; }",
						sf("free(mx); mx = mixes(%d);", v))
				}
				return g.parallel(o, "mx", sf("mx[i].t.0 = %d;", v))
			}},
		// The same records in a vec, moved by generic code.
		"vm": {decl: lit("var vm = vec_push(vec_push(vec_empty[T = mix](), mkmix(1, 2)), mkmix(%d, 1));"), free: "free(vm);", param: "&vec[mix]",
			places: []place{intPlace("vm", "len(vm.data)", ""), intPlace("vm", "vm.data[0].id", "len(vm.data) > 0"), intPlace("vm", "vm.data[0].t.0", "len(vm.data) > 0"),
				intPlace("vm", "vm.data[1].id", "len(vm.data) > 1"), intPlace("vm", "vm.data[1].t.1", "len(vm.data) > 1"),
				intPlace("vm", "len(vm.data[1].c.xs)", "len(vm.data) > 1")},
			writes: func(g *gen, v int) []string {
				i := g.r.Intn(2)
				in, at := sf("if len(vm.data) > %d", i), sf("vm.data[%d]", i)
				o := []string{sf("%s { %s.id = %d; }", in, at, v), sf("%s { mixt(%s, %d); }", in, at, v), sf("mixall(vm.data, %d);", v),
					sf("%s { free(vec_replace(vm, %d, mkmix(%d, 3))); }", in, i, v),
					sf("%s { let z1 = vec_replace(vm, %d, mkmix(%d, 4)); mixt(z1, 5); free(vec_replace(vm, 0, z1)); }", in, i, v)}
				if g.owns {
					o = append(o, sf("vm = vec_push(vm, mkmix(%d, 6));", v), "if vec_len(vm) > 0 { let (z1, z2) = vec_pop(vm); free(z1); vm = z2; }",
						"if vec_len(vm) > 0 { let (z1, z2) = vec_pop(vm); vm = vec_push(z2, z1); }")
				}
				return o
			}},
		// Rows in a vec, moved by generic code.
		"vg": {decl: lit("var vg = vec_push(vec_push(vec_empty[T = arr(int)](), arr_new(2, %d)), arr_new(3, 1));"), free: "free(vg);", param: "&vec[arr(int)]",
			places: rowPlaces("vg", "vg.data"),
			writes: func(g *gen, v int) []string {
				i := g.r.Intn(2)
				in := sf("if len(vg.data) > %d", i)
				o := []string{sf("%s && len(vg.data[%d]) > 1 { vg.data[%d][1] = %d; }", in, i, i, v), sf("write_row(vg.data, %d);", v),
					sf("%s { free(vec_replace(vg, %d, arr_new(%d, %d))); }", in, i, 1+v*v%3, v),
					sf("%s { let z1 = vec_replace(vg, %d, arr_new(2, %d)); free(vec_replace(vg, 0, z1)); }", in, i, v)}
				if g.owns {
					o = append(o, sf("vg = vec_push(vg, arr_new(2, %d));", v), "if vec_len(vg) > 0 { let (z1, z2) = vec_pop(vg); free(z1); vg = z2; }",
						"if vec_len(vg) > 0 { let (z1, z2) = vec_pop(vg); vg = vec_push(z2, z1); }")
				}
				return o
			}},
		"g": {decl: lit("var g = rows(%d);"), free: "free(g);", param: "&arr(arr(int), ng)", places: rowPlaces("g", "g"),
			writes: func(g *gen, v int) []string {
				o := g.rowWrites("g", v)
				if g.owns {
					o = append(o, sf("free(g); g = rows(%d);", v))
				}
				return o
			}},
		// Rows whose cells cannot hold their length (static/rowsort.go): of
		// bools, of records of scalars, and of rows.
		"gb": {decl: lit("var gb = brows(%d);"), free: "free(gb);", param: "&arr(arr(bool), ngb)", places: rowPlaces("gb", "gb"),
			writes: func(g *gen, v int) []string {
				i, on := g.r.Intn(2), v%2 == 0
				in := sf("if len(gb) > %d && len(gb[%d]) > %d", i, i, i)
				o := []string{sf("%s { gb[%d][%d] = %t; }", in, i, i, on), sf("%s { bset(gb[%d], %t); }", in, i, on),
					sf("%s { bset(gb[%d][%d..len(gb[%d])], %t); }", in, i, i, i, on), sf("bwrite(gb, %t);", on),
					sf("%s { let z1 = replace(gb[%d], %d, %t); }", in, i, i, on),
					sf("if len(gb) > %d { free(replace(gb, %d, arr_new(%d, %t))); }", i, i, 1+v*v%3, on)}
				if g.owns {
					o = append(o, sf("gb = arr_push(gb, arr_new(2, %t));", on), sf("free(gb); gb = brows(%d);", v))
				}
				return o
			}},
		"gr": {decl: lit("var gr = orows(%d);"), free: "free(gr);", param: "&arr(arr(ord), ngr)",
			places: []place{intPlace("gr", "len(gr)", ""), intPlace("gr", "len(gr[0])", "len(gr) > 0"),
				intPlace("gr", "gr[0][0].id", "len(gr) > 0 && len(gr[0]) > 0"), intPlace("gr", "gr[1][1].price", "len(gr) > 1 && len(gr[1]) > 1"),
				intPlace("gr", "gr[1][0].id", "len(gr) > 1 && len(gr[1]) > 0")},
			writes: func(g *gen, v int) []string {
				i, j := g.r.Intn(2), g.r.Intn(2)
				in, at := sf("if len(gr) > %d && len(gr[%d]) > %d", i, i, j), sf("gr[%d][%d]", i, j)
				o := []string{sf("%s { %s.id = %d; }", in, at, v), sf("%s { %s.price = %d; }", in, at, v*v), sf("%s { ordid(%s, %d); }", in, at, v),
					sf("%s { ordpay(%s, %d); }", in, at, v), sf("%s { free(replace(gr[%d], %d, mkord(%d, 3))); }", in, i, j, v),
					sf("%s { ordlast(gr[%d], %d); }", in, i, v), sf("%s { ordnew(gr[%d][%d..len(gr[%d])], %d); }", in, i, j, i, v),
					sf("orowid(gr, %d);", v), sf("if len(gr) > %d { free(replace(gr, %d, ords(%d))); }", i, i, v)}
				if g.owns {
					o = append(o, sf("gr = arr_push(gr, ords(%d));", v), sf("free(gr); gr = orows(%d);", v))
				}
				return o
			}},
		"gc": {decl: lit("var gc = cube(%d);"), free: "free(gc);", param: "&arr(arr(arr(int)), ngc)",
			places: []place{intPlace("gc", "len(gc[0])", "len(gc) > 0"), intPlace("gc", "len(gc[0][0])", "len(gc) > 0 && len(gc[0]) > 0"),
				intPlace("gc", "gc[0][0][0]", "len(gc) > 0 && len(gc[0]) > 0 && len(gc[0][0]) > 0"),
				intPlace("gc", "gc[0][1][1]", "len(gc) > 0 && len(gc[0]) > 1 && len(gc[0][1]) > 1")},
			writes: func(g *gen, v int) []string {
				i := g.r.Intn(2)
				in := sf("if len(gc) > 0 && len(gc[0]) > %d && len(gc[0][%d]) > %d", i, i, i)
				o := []string{sf("%s { gc[0][%d][%d] = %d; }", in, i, i, v), sf("%s { write_first(gc[0][%d], %d); }", in, i, v),
					sf("%s { write_first(gc[0][%d][%d..len(gc[0][%d])], %d); }", in, i, i, i, v),
					sf("%s { write_row(gc[0], %d); }", in, v), sf("%s { swap_row(gc[0], %d, %d); }", in, 1+v*v%3, v),
					sf("%s { free(replace(gc[0], %d, arr_new(%d, %d))); }", in, i, 1+v*v%3, v), sf("cubew(gc, %d);", v),
					sf("cubeswap(gc, %d);", v), sf("if len(gc) > 0 { free(replace(gc, 0, rows(%d))); }", v)}
				if g.owns {
					o = append(o, sf("gc = arr_push(gc, rows(%d));", v), sf("free(gc); gc = cube(%d);", v))
				}
				return o
			}},
		"tg": {decl: lit("let tg = (rows(%d), 1);"), free: "{ let (w1, w2) = tg; free(w1); }", only: func(m string) bool { return m != "own" && m != "nest" }, places: rowPlaces("tg", "tg.0"),
			writes: func(g *gen, v int) []string { return g.rowWrites("tg.0", v) }},
		"x": {decl: lit("var x = mktext(%d);"), free: "free(x);", places: arrPlaces("x", "x", ""),
			writes: func(g *gen, v int) []string {
				return []string{sf("free(x); x = mktext(%d);", v), sf("free(x); x = copied(%q);", strings.Repeat("z", v%5)),
					"if len(x) > 0 { let z1 = copied(x[1..len(x)]); free(x); x = z1; }",
					"{ let z1 = { let y = &x; copied(y) }; free(x); x = z1; }"}
			}},
		"l": {decl: func(*gen) string { return "var l = Nil;" }, free: "free(l);",
			places: []place{{of: "l", show: "if l == Nil { print(\"Nil\"); } else { print(\"Cons\"); }", claim: func(w string) string {
				if w == "Nil" {
					return "l == Nil"
				}
				return "l != Nil"
			}}},
			writes: func(g *gen, v int) []string {
				return []string{sf("l = Cons(%d, l);", v), "free(l); l = Nil;", "for y in l {}"}
			}},
		"it": {decl: lit("var it = iter_range(0, %d);"), free: "free(it);", param: "&range_iter", places: []place{intPlace("it", "it.pos", ""), intPlace("it", "it.hi", "")},
			writes: func(g *gen, v int) []string {
				o := []string{"eat(it);", "eat1(it);", "for y in it {}", "{ let z1 = iter_count(it); }"}
				if !g.deferred {
					o = append(o, sf("for y in it { if y == %d { break; } }", v))
				}
				if g.owns {
					o = append(o, sf("free(it); it = iter_range(%d, 3);", v))
				}
				return o
			}},
		"tr": {decl: lit("let tr = (mkrec(2, %d), 1);"), free: "{ let (w1, w2) = tr; free(w1); }", param: "&(rec, int)",
			places: append([]place{intPlace("tr", "tr.0.x", ""), intPlace("tr", "tr.0.k", "")}, arrPlaces("tr", "tr.0.g", "")...),
			writes: func(g *gen, v int) []string {
				return append(append(recWrites("tr.0", v), g.arrWrites("tr.0.g", v)...), sf("tup_rec(tr, %d);", v))
			}},
		"h": {decl: func(*gen) string { return "ghost var h = 1; var hm = 1;" }, only: notCaptured,
			places: []place{{of: "h", show: "print(hm);", claim: func(w string) string { return "h == " + w }}},
			writes: func(g *gen, v int) []string {
				return []string{sf("ghost h = %d; hm = %d;", v, v), "ghost h = h + 1; hm = hm + 1;"}
			}},
		"o": {decl: lit("var o = opt(%d, 1);"), only: notCaptured,
			places: []place{{of: "o", show: "match o { None => print(\"None\"), Some(y) => print(y) }", claim: func(w string) string {
				if w == "None" {
					return "o == None"
				}
				return "o != None && o.value == " + w
			}}},
			writes: func(g *gen, v int) []string {
				return []string{sf("o = Some(%d);", v), "o = None;", sf("o = opt(c, %d);", v), sf("o = match o { Some(y) => None, None => Some(%d) };", v)}
			}},
		"oe": {decl: lit("var oe = orec(%d, 2);"), free: "free(oe);",
			places: []place{{of: "oe", show: "show_orec(oe);", claim: func(w string) string {
				p := strings.Split(w, ":")
				if p[0] == "None" {
					return "oe == None"
				}
				c := "oe != None && oe.value.k == " + p[1]
				if p[2] == "_" {
					return c + " && len(oe.value.g) == 0"
				}
				return c + " && len(oe.value.g) > 0 && oe.value.g[0] == " + p[2]
			}}},
			writes: func(g *gen, v int) []string {
				return []string{sf("free(oe); oe = Some(mkrec(1, %d));", v), "free(oe); oe = None;", sf("free(oe); oe = orec(c, %d);", v),
					sf("match oe { Some(y) => { y.k = %d; oe = Some(y); } None => { oe = None; } }", v),
					sf("match oe { Some(y) => { pokeg(y, %d); oe = Some(y); } None => { oe = None; } }", v)}
			}},
		"rs": {decl: lit("var rs = res(%d, 1);"), only: notCaptured,
			places: []place{{of: "rs", show: "match rs { Ok(y) => { print(\"Ok:\"); print(y); } Err(y) => match y { Small(y2) => { print(\"Err:\"); print(y2); } } }",
				claim: func(w string) string {
					if v, ok := strings.CutPrefix(w, "Ok:"); ok {
						return "y == " + v
					}
					return "y.code == " + strings.TrimPrefix(w, "Err:")
				},
				around: func(w string) (string, string) {
					if strings.HasPrefix(w, "Ok:") {
						return "match rs { Ok(y) => { ", " } Err(y) => {} }"
					}
					return "match rs { Err(y) => { ", " } Ok(y) => {} }"
				}}},
			writes: func(g *gen, v int) []string {
				return []string{sf("rs = Ok(%d);", v), sf("rs = Err(Small(%d));", v), sf("rs = res(c, %d);", v)}
			}},
		"sg": {decl: func(g *gen) string { return sf("var sg = sign(%d);", g.val()-1) }, only: notCaptured,
			places: []place{{of: "sg", show: "match sg { Pos(y) => print(y), Neg(y) => print(y), Zero => print(0) }",
				claim: func(w string) string { return "sg.n == " + w }}},
			writes: func(g *gen, v int) []string {
				return []string{sf("sg = sign(%d);", v-1), sf("sg = sign(c - %d);", v), sf("sg = Pos(%d);", v+1), sf("sg = Neg(%d);", -1-v), "sg = Zero;"}
			}},
		"bg": {decl: lit("var bg = mkbig(%d);"), free: "free(bg);", param: "&big",
			places: append(append(append(rowPlaces("bg", "bg.g"), arrPlaces("bg", "bg.t.0", "")...),
				append(arrPlaces("bg", "bg.s", ""), intPlace("bg", "bg.t.1", ""), intPlace("bg", "bg.k", ""))...),
				place{of: "bg", show: "match bg.o { None => print(\"None\"), Some(y) => print(y) }", claim: func(w string) string {
					if w == "None" {
						return "bg.o == None"
					}
					return "bg.o != None && bg.o.value == " + w
				}}),
			writes: func(g *gen, v int) []string {
				o := []string{sf("bg.k = %d;", v), sf("bg.t.1 = %d;", v), sf("bg.o = Some(%d);", v), "bg.o = None;", sf("bg.o = opt(c, %d);", v),
					sf("big_parts(bg, c, %d);", v), sf("big_parts(bg, %d, c);", v), sf("big_swap(bg, %d, %d);", g.val(), v)}
				o = append(append(o, g.rowWrites("bg.g", v)...), g.arrWrites("bg.t.0", v)...)
				if g.owns {
					o = append(o, sf("free(bg); bg = mkbig(%d);", v))
				}
				return o
			}},
		"j": {decl: lit("var j = mknote(%d, 1);"), free: "free(j);", param: "&note", places: append(arrPlaces("j", "j.s", ""), intPlace("j", "j.k", "")),
			writes: func(g *gen, v int) []string {
				o := []string{sf("j.k = %d;", v), sf("j.poke(%d);", v), sf("if len(j.s) > 1 && j.s[1] == %d { j.k = %d; }", 97+v, g.val())}
				if g.owns {
					o = append(o, sf("j = renote(j, %d);", v), sf("free(j); j = mknote(%d, c);", v))
				}
				return o
			}},
		"v": {decl: lit("var v = vec_push(vec_new(0), %d);"), free: "free(v);", places: arrPlaces("v", "v.data", "")[1:],
			writes: func(g *gen, v int) []string {
				return []string{sf("v = vec_push(v, %d);", v), sf("v = vec_push(v, %d);", v), "{ let (y, y2) = vec_try_pop(v); v = y2; }",
					sf("if len(v.data) > 0 { v.data[0] = %d; }", v), sf("write_first(v.data, %d);", v)}
			}},
		"bx": {decl: lit("var bx = mkboxes(%d);"), free: "free(bx);", param: "&box[box[two]]",
			places: []place{intPlace("bx", "bx.k", ""), intPlace("bx", "bx.v.k", ""), intPlace("bx", "bx.v.v.z", "")},
			writes: func(g *gen, v int) []string {
				o := []string{sf("bx.k = %d;", v), sf("bx.v.k = %d;", v), sf("bx.v.v.z = %d;", v), sf("boxk(bx, %d);", v), sf("boxk(bx.v, %d);", v),
					sf("boxk2(bx, %d);", v), sf("zap2(bx.v.v, %d);", v), sf("bx.v.v.poke(%d);", v)}
				if g.owns {
					o = append(o, sf("free(bx); bx = mkboxes(%d);", v))
				}
				return o
			}},
		"d": {decl: func(g *gen) string {
			return sf("let d: dyn Zap = dyn Zap(%s);", g.pick([]string{"mkrec(1, 2)", "mktwo(3)"}))
		}, free: "free(d);", touch: "zap(d, 0);", param: "&dyn Zap",
			writes: func(g *gen, v int) []string { return []string{sf("zap(d, %d);", v), sf("dyn_zap(d, %d);", v)} }},
		// Texts in records in a record: one of any bytes, one with an
		// invariant about them.
		"tw": {decl: lit("var tw = mktwin(%d);"), free: "free(tw);", param: "&twin",
			places: slices.Concat(arrPlaces("tw", "tw.a.s", ""), arrPlaces("tw", "tw.b.s", ""), []place{intPlace("tw", "tw.b.k", ""), intPlace("tw", "tw.k", "")}),
			writes: func(g *gen, v int) []string {
				o := []string{sf("tw.k = %d;", v), sf("tw.a.k = %d;", v), sf("tw.b.k = %d;", v), sf("tw.a.poke(%d);", v), sf("twin_poke(tw, %d);", v),
					sf("if tw.a.s == tw.b.s { tw.k = %d; }", v), sf("tw.k = first_byte(tw.b) - %d;", v)}
				if g.owns {
					o = append(o, sf("free(tw); tw = mktwin(%d);", v), sf("tw = twin_a(tw, %d);", v), sf("tw = twin_b(tw, %d);", v), sf("tw = twin_b(tw, %d);", v),
						"tw = twin_turn(tw);", sf("if len(tw.a.s) > 0 { if tw.a.s[0] == %d { tw = twin_turn(tw); } }", 97+v))
				}
				return o
			}},
		"on": {decl: lit("var on = onote(%d, 2);"), free: "free(on);",
			places: []place{{of: "on", show: "show_onote(on);", claim: func(w string) string {
				p := strings.Split(w, ":")
				if p[0] == "None" {
					return "on == None"
				}
				return "on != None && on.value.k == " + p[1] + " && len(on.value.s) > 0 && on.value.s[0] == " + p[2]
			}}},
			writes: func(g *gen, v int) []string {
				return []string{sf("free(on); on = Some(mknote(%d, %d));", v, g.val()), "free(on); on = None;", sf("free(on); on = onote(c, %d);", v),
					sf("match on { Some(y) => { y.k = %d; on = Some(y); } None => { on = None; } }", v),
					sf("match on { Some(y) => { on = Some(renote(y, %d)); } None => { on = None; } }", v)}
			}},
		// A counted endpoint, with its count mirrored by cm: every loop
		// says so in its invariant (and that rx still has its messages:
		// a '?' in the loop holds a copy of the 'defer' that takes them).
		"tx": {decl: func(*gen) string { return "let (tx, rx) = channel[T = int, n = 4](8); var cm = 4;" }, only: notCaptured,
			free:   "{ while cm > 0 invariant len(tx) == cm && len(rx) == 4 { send(tx, 0); cm = cm - 1; } close(tx); for i in 0..4 invariant len(rx) == 4 - i { let z1 = recv(rx); } close(rx); }",
			places: []place{{of: "tx", show: "print(cm);", claim: func(w string) string { return "len(tx) == " + w }}},
			writes: func(g *gen, v int) []string {
				return []string{sf("if cm > 0 { send(tx, %d); cm = cm - 1; }", v),
					sf("{ var w1 = 0; while w1 < 2 && cm > 0 && { send(tx, %d); true } invariant len(tx) == cm && len(rx) == 4 { w1 = w1 + 1; cm = cm - 1; } }", v)}
			}},
	}
}

// tempWrites are the ways to set the int k from a value that is made on the
// spot, only borrowed, and freed after that.
func (g *gen) tempWrites(k string, v int) []string {
	return []string{sf("%s = len(mktext(%d));", k, v), sf("%s = mkrec(c, %d).k;", k, v), sf("%s = write_ret(arr_new(2, c), %d);", k, v),
		sf("if orec(c, %d) == None { %s = %d; }", v, k, v), sf("if mktext(c) == mktext(%d) { %s = %d; }", v, k, v),
		sf("%s = first_byte(mkcoded(%d, 1)) + len(copied(mktext(c)));", k, v), sf("%s = mktwin(%d).b.s[0];", k, v),
		sf("%s = arrs2(arr_new(2, { %s = %s + 1; %s }), %s, arr_new(1, %d));", k, k, k, k, k, v),
		sf("%s = len(copied(mktwin(%d).a.s)) + write_ret(rows(c)[0], %d);", k, v, v)}
}

func sf(format string, args ...any) string { return fmt.Sprintf(format, args...) }

func recWrites(r string, v int) []string {
	return []string{sf("%s.k = %d;", r, v), sf("pokeg(%s, %d);", r, v), sf("zap(%s, %d);", r, v), sf("zap2(%s, %d);", r, v),
		sf("if len(%s.g) > 0 { %s.g[0] = %d; }", r, r, v), sf("{ let z1 = c == %d && { %s.k = %d; true }; }", v, r, v),
		sf("{ let z1 = %s.k == %d <==> { %s.k = %d; true }; }", r, v, r, v+1)}
}

// holdWrites are the ways to write into an array of records that own things.
func (g *gen) holdWrites(a string, v int) []string {
	i, j := g.r.Intn(2), g.r.Intn(2)
	in, at := sf("if len(%s) > %d", a, i), sf("%s[%d]", a, i)
	cell := sf("%s && len(%s.g) > %d", in, at, j)
	o := []string{sf("%s { %s.id = %d; }", in, at, v), sf("%s { %s.j.k = %d; }", in, at, v), sf("%s { %s.g[%d] = %d; }", cell, at, j, v),
		sf("%s { holdid(%s, %d); }", in, at, v), sf("%s { holdj(%s, %d); }", in, at, v), sf("%s { %s.j.poke(%d); }", in, at, v),
		sf("%s { write_first(%s.g, %d); }", in, at, v), sf("%s { write_first(%s.g[%d..len(%s.g)], %d); }", cell, at, j, at, v),
		sf("%s { holdtwo(%s.g, %s.j, %d); }", in, at, at, v), sf("holdall(%s, %d);", a, v), sf("holdcells(%s, %d);", a, v),
		sf("%s { holdcells(%s[%d..len(%s)], %d); }", in, a, i, a, v), sf("holdnew(%s, %d);", a, v),
		sf("%s { free(replace(%s, %d, mkhold(%d, 3))); }", in, a, i, v),
		sf("%s { let z1 = replace(%s, %d, mkhold(%d, 4)); holdj(z1, 5); free(replace(%s, 0, z1)); }", in, a, i, v, a),
		sf("%s { if %s.s == %s[0].j.s { %s.id = %d; } }", in, at, a, at, v)}
	return g.parallel(o, a, sf("%s[i].j.k = %d;", a, v))
}

// arrWrites are the ways to write into the array at a place.
func (g *gen) arrWrites(a string, v int) []string {
	o := []string{sf("write_first(%s, %d);", a, v), sf("put2(%s, %d);", a, v),
		sf("{ let k1: fn(&arr(int), int) -> int = write_ret; let z1 = k1(%s, %d); }", a, v),
		sf("{ let k1 = |y: &arr(int, m), y2: int| -> int { if len(y) > 0 { y[0] = y2; } 0 }; let z1 = k1(%s, %d); }", a, v),
		sf("{ let z1 = c == %d && { write_first(%s, %d); true }; }", g.val(), a, v),
		sf("{ let z1 = { write_first(%s, %d); true } <==> c == %d; }", a, v, g.val())}
	o = append(o, g.viewWrites(a, v)...)
	if strings.Contains(a, ".0") {
		return o // a parallel loop owns arrays in vars and records
	}
	return g.parallel(o, a, sf("%s[i] = %d + i;", a, v))
}

// viewWrites are the ways to write into parts of the array at a place.
func (g *gen) viewWrites(a string, v int) []string {
	i := g.r.Intn(2)
	return []string{
		sf("if len(%s) > %d { write_first(%s[%d..len(%s)], %d); }", a, i, a, i, a, v),
		sf("if len(%s) > %d { set0(%s[%d..%d], %d); }", a, i, a, i, i+1, v),
		sf("if len(%s) > 1 { set_two(%s[%d..%d], %s[%d..%d], %d); }", a, a, i, i+1, a, 1-i, 2-i, v),
		sf("if len(%s) > 1 { copy_first(%s[%d..%d], %s[%d..%d]); }", a, a, i, i+1, a, 1-i, 2-i),
		sf("if 0 <= c && c <= len(%s) { write_first(%s[c..len(%s)], %d); put2(%s[0..c], %d); }", a, a, a, v, a, v+1),
		sf("{ let k1: fn(&arr(int), int) -> int = write_ret; if len(%s) > %d { let z1 = k1(%s[%d..len(%s)], %d); } }", a, i, a, i, a, v),
		sf("if len(%s) > %d { write_first(%s[%d..len(%s)][0..1], %d); }", a, i, a, i, a, v),
	}
}

// rowWrites are the ways to write into the rows of the array at a place.
func (g *gen) rowWrites(a string, v int) []string {
	i := g.r.Intn(2)
	o := []string{sf("if len(%s) > 0 { write_first(%s[0], %d); }", a, a, v), sf("write_row(%s, %d);", a, v), sf("swap_row(%s, %d, %d);", a, g.val(), v),
		sf("if len(%s) > %d { write_row(%s[%d..len(%s)], %d); }", a, i, a, i, a, v),
		sf("if len(%s) > %d { swap_row(%s[%d..%d], %d, %d); }", a, i, a, i, i+1, g.val(), v),
		sf("if len(%s) > %d { if len(%s[%d]) > 1 { write_first(%s[%d][1..len(%s[%d])], %d); } }", a, i, a, i, a, i, a, i, v),
		sf("if len(%s) > 1 { if len(%s[0]) > 0 && len(%s[1]) > 0 { set_two(%s[0][0..1], %s[1][1..len(%s[1])], %d); } }", a, a, a, a, a, a, v)}
	if !g.captured || g.mode == "once" { // an 'own fn' writes the rows it captured through calls only
		o = append(o, sf("if len(%s) > %d { if len(%s[%d]) > %d { %s[%d][%d] = %d; } }", a, i, a, i, i, a, i, i, v),
			sf("if len(%s) > %d { let z1 = replace(%s, %d, arr_new(%d, %d)); free(z1); }", a, i, a, i, g.val(), v),
			sf("if len(%s) > 0 { if len(%s[0]) > 0 { let z1 = replace(%s[0], 0, %d); } }", a, a, a, v))
	}
	if strings.Contains(a, ".0") {
		return o
	}
	return g.parallel(g.parallel(o, a, sf("write_first(%s[i], %d);", a, v)),
		a, sf("if i == c { let z1 = replace(%s, i, arr_new(%d, i)); free(z1); }", a, g.val()))
}

// parallel adds to o a parallel loop over the array a, where one may stand.
func (g *gen) parallel(o []string, a, body string) []string {
	if g.captured {
		return o
	}
	reduce := ""
	if g.has("n") && g.r.Intn(2) == 0 {
		reduce = " reduce n with +"
		body += " if i == c { n += 2; }"
	}
	return append(o, sf("parallel for i in 0..len(%s) owns %s[i]%s { %s }", a, a, reduce, body))
}

// modes are the places the generated code stands in.
var modes = []string{
	"plain", // a function's own state
	"param", // '&' parameters, shown by the caller too
	"own",   // an 'own fn' closure's captured state, called several times
	"once",  // a 'once fn' closure's
	"nest",  // an 'own fn' built in another one
	"task",  // a spawned task's
}

// gen makes one program; every choice comes from r.
type gen struct {
	r        *rand.Rand
	mode     string
	checked  bool
	owns     bool // the code may free and replace the state
	captured bool // it stands in a closure
	result   bool // it returns a result, not an option
	state    []string
	// forms are the ways the program writes each var, as indices into
	// what kind.writes gives: three only, for with all of them in use
	// one that the checker sees hides one that it misses.
	forms    map[string][3]int
	extra    []place   // the loop counters in scope
	counters []counter // of the bare loops around
	nprobes  int
	depth    int
	loops    int // how many loops are around
	inLoop   bool
	deferred bool // inside a 'defer'
	noTry    int  // inside code that owns something a '?' would leak
	uid      int
	held     []string // the vars a borrowed local points into
}

// counter is a var of a loop without an invariant (bareLoop).
type counter struct {
	name, clock string
	tight       bool // it moves by constants, at the top level of its loop only
	loops       int  // where that is
}

func (g *gen) val() int { return g.r.Intn(4) }

func (g *gen) pick(s []string) string { return s[g.r.Intn(len(s))] }

func (g *gen) has(k string) bool {
	for _, s := range g.state {
		if s == k {
			return true
		}
	}
	return false
}

func (g *gen) id() int { g.uid++; return g.uid }

func text(s string) *node { return &node{segs: []string{s}} }

// program is a generated program: the skeleton around its body is made
// when it is printed, from what is left of the state.
type program struct {
	seed    int64
	mode    string
	checked bool
	result  bool
	state   []string
	decls   map[string]string
	body    []*node
	probes  int
}

// generate makes the program of a seed.
func generate(seed int64) *program {
	g := &gen{r: rand.New(rand.NewSource(seed))}
	g.mode = modes[int(uint64(seed)%uint64(len(modes)))]
	g.captured = g.mode == "own" || g.mode == "once" || g.mode == "nest"
	g.owns = g.mode != "param"
	g.checked = !g.captured && g.r.Intn(4) == 0
	g.result = g.r.Intn(3) == 0
	names := append([]string(nil), kindNames...)
	g.r.Shuffle(len(names), func(i, j int) { names[i], names[j] = names[j], names[i] })
	want := 3 + g.r.Intn(4)
	for _, k := range names {
		kd := kinds[k]
		if len(g.state) < want && (kd.only == nil || kd.only(g.mode)) && (g.mode != "param" || kd.param != "") {
			g.state = append(g.state, k)
		}
	}
	p := &program{seed: seed, mode: g.mode, checked: g.checked, result: g.result, state: g.state, decls: map[string]string{}}
	g.forms = map[string][3]int{}
	for _, k := range g.state {
		g.forms[k] = [3]int{g.r.Intn(100), g.r.Intn(100), g.r.Intn(100)}
		p.decls[k] = kinds[k].decl(g)
	}
	p.body = append(p.body, g.probe(g.state))
	for i := 2 + g.r.Intn(3); i > 0; i-- {
		p.body = append(p.body, g.stmt()...)
	}
	p.body = append(p.body, g.probe(g.state))
	p.probes = g.nprobes
	return p
}

// probe shows the state in vars.
func (g *gen) probe(vars []string) *node {
	g.nprobes++
	pr := &probe{id: g.nprobes}
	for _, k := range vars {
		pr.places = append(pr.places, kinds[k].places...)
	}
	pr.places = append(pr.places, g.extra...)
	return &node{probe: pr}
}

// some is a probe of up to three of the vars.
func (g *gen) some() *node {
	s := append([]string(nil), g.state...)
	g.r.Shuffle(len(s), func(i, j int) { s[i], s[j] = s[j], s[i] })
	return g.probe(s[:min(3, len(s))])
}

func (g *gen) write() *node {
	if n := len(g.counters); n > 0 && g.r.Intn(3) == 0 {
		if w := g.count(g.counters[g.r.Intn(n)]); w != "" {
			return text(w)
		}
	}
	var free []string
	for _, k := range g.state {
		if !slices.Contains(g.held, k) && (len(g.held) == 0 || k != "d") {
			free = append(free, k)
		}
	}
	if len(free) == 0 {
		return text("{}")
	}
	k := g.pick(free)
	all := kinds[k].writes(g, g.val())
	return text(all[g.forms[k][g.r.Intn(3)]%len(all)])
}

// callWrite is a write that only calls something, as the condition of a loop
// may; "" if there is none.
func (g *gen) callWrite() string {
	var all []string
	for _, k := range g.state {
		if slices.Contains(g.held, k) || len(g.held) > 0 && k == "d" {
			continue
		}
		for _, w := range kinds[k].writes(g, g.val()) {
			if !strings.Contains(w, " = ") && !strings.Contains(w, "replace(") && !strings.Contains(w, "free(") && !strings.Contains(w, "for ") {
				all = append(all, w)
			}
		}
	}
	if len(all) == 0 {
		return ""
	}
	return g.pick(all)
}

// count writes a counter. Overflow would be an error if the checker did not
// find a bound: one that may move in an inner loop tests for it.
func (g *gen) count(c counter) string {
	k, d := c.name, 1+g.r.Intn(3)
	if c.tight {
		if c.loops != g.loops {
			return ""
		}
		return g.pick([]string{sf("%s = %s + %d;", k, k, d), sf("%s = %s - %d;", k, k, d), sf("%s = if c == %d { %s + %d } else { %s };", k, g.val(), k, d, k),
			sf("if yes(c, %d) { %s = %s + %d; }", g.val(), k, k, d), sf("{ var %s = %d; %s = %s + 1; }", k, d, k, k)})
	}
	return g.pick([]string{sf("if %s < 50 { %s = %s + %d; }", k, k, k, d), sf("if %s > -50 { %s = %s - %d; }", k, k, k, d), sf("%s = %d;", k, d),
		sf("%s = %s;", k, c.clock), sf("if c == %d { %s = %s; }", g.val(), k, c.clock), sf("{ let %s = %d; }", k, d)})
}

// bareLoop is a loop that counts in two vars and says nothing about them:
// what the checker then knows, it inferred.
func (g *gen) bareLoop() *node {
	i := g.id()
	clock, k, l := sf("i%d", i), sf("k%d", i), sf("l%d", i)
	from, to, step := g.r.Intn(6)-2, g.r.Intn(7), 1+g.r.Intn(2)
	head := sf("{ var %s = %d; var %s = %d; ", k, g.val()-1, l, g.val()-1)
	switch g.r.Intn(4) {
	case 0:
		head += sf("for %s in %d..%d%s", clock, from, to, g.invariant(""))
	case 1:
		head += sf("for %s in %d..%d %s%s", clock, from, to, g.pick([]string{"rev", "step 2", "rev step 3"}), g.invariant(""))
	case 2:
		head += sf("var %s = %d; while %s < %d%s %s = %s + %d;", clock, from, clock, to, g.invariant(""), clock, clock, step)
	case 3:
		head += sf("var %s = %d; while %s >= %d%s %s = %s - %d;", clock, to, clock, from, g.invariant(""), clock, clock, step)
	}
	ne, nc := len(g.extra), len(g.counters)
	g.extra = append(g.extra, intPlace(k, k, ""), intPlace(l, l, ""))
	g.counters = append(g.counters, counter{k, clock, true, g.loops + 1}, counter{l, clock, false, g.loops + 1})
	body := g.loop()
	g.counters = g.counters[:nc]
	after := g.some()
	g.extra = g.extra[:ne]
	return branch([]string{head, "}", "}"}, body, []*node{after})
}

// cleanup is what a 'defer' runs.
func (g *gen) cleanup() []*node {
	g.deferred = true
	defer func() { g.deferred = false }()
	return []*node{g.write()}
}

func (g *gen) block(n int) []*node {
	var out []*node
	for ; n > 0; n-- {
		out = append(out, g.stmt()...)
	}
	return out
}

// few is a block of one or two statements.
func (g *gen) few() []*node { return g.block(1 + g.r.Intn(2)) }

// invariant is the loop clause that every loop needs.
func (g *gen) invariant(more string) string {
	s := ""
	if g.has("tx") {
		s = " invariant len(tx) == cm && len(rx) == 4"
	}
	if more != "" {
		s += " invariant " + more
	}
	return s + " {"
}

func branch(segs []string, kids ...[]*node) *node { return &node{segs: segs, kids: kids} }

func (g *gen) stmt() []*node {
	if g.depth >= 3 || g.r.Intn(2) == 0 {
		return []*node{g.write()}
	}
	g.depth++
	defer func() { g.depth-- }()
	out := []*node{g.compound()}
	if g.r.Intn(3) == 0 {
		out = append(out, g.some())
	}
	return out
}

// maybe is a probe, half of the time.
func (g *gen) maybe() []*node {
	if g.r.Intn(2) == 0 {
		return nil
	}
	return []*node{g.some()}
}

// loop is the body of a loop.
func (g *gen) loop() []*node {
	in := g.inLoop
	g.inLoop = true
	g.loops++
	defer func() { g.inLoop = in; g.loops-- }()
	return append(append(g.maybe(), g.few()...), g.maybe()...)
}

func (g *gen) compound() *node {
	v := g.val()
	switch g.r.Intn(31) {
	case 0, 1:
		return branch([]string{sf("if c == %d {", v), "}"}, g.few())
	case 2, 3:
		return branch([]string{sf("if yes(c, %d) {", v), "} else {", "}"}, g.few(), g.few())
	case 4:
		return branch([]string{"if c == 0 {", "} else if c == 1 {", "} else {", "}"}, g.block(1), append(g.block(1), g.some()), g.block(1))
	case 5:
		i := g.id()
		return branch([]string{sf("match opt(c, %d) { None => {", v), sf("} Some(s%d) => {", i), "} }"}, g.few(), g.few())
	case 6:
		if !g.captured {
			i, in := g.id(), g.inLoop
			g.noTry++
			g.inLoop = false // a jump would leak the endpoints too
			defer func() { g.noTry--; g.inLoop = in }()
			return branch([]string{sf("{ let (tx%d, rx%d) = channel[T = int](2); if c == %d { send(tx%d, 1); } select { m = recv(rx%d) => {", i, i, v, i, i),
				"} after(0) => {", sf("} } close(tx%d); close(rx%d); }", i, i)}, g.few(), g.few())
		}
	case 7, 8, 9:
		return branch([]string{sf("for i%d in 0..%d%s", g.id(), g.val(), g.invariant("")), "}"}, g.loop())
	case 10: // a counter that only the invariant keeps
		i := g.id()
		k := sf("k%d", i)
		g.extra = append(g.extra, intPlace(k, k, ""))
		body := g.loop()
		after := g.some()
		g.extra = g.extra[:len(g.extra)-1]
		return branch([]string{sf("{ var %s = 0; for i%d in 0..%d%s %s = %s + 1;", k, i, 1+g.r.Intn(3), g.invariant(k+sf(" == i%d", i)), k, k), "}", "}"},
			body, []*node{after})
	case 11:
		i := g.id()
		if g.has("tx") && g.r.Intn(2) == 0 { // the condition writes too
			return branch([]string{sf("{ var i%d = 0; while i%d < 2 && cm > 0 && { send(tx, %d); true }%s i%d = i%d + 1; cm = cm - 1;", i, i, v, g.invariant(""), i, i), "} }"}, g.loop())
		}
		if w := g.callWrite(); w != "" && g.r.Intn(3) > 0 { // it calls what writes, before its last answer too
			test := g.pick([]string{sf("i%d < 2 && { %s true }", i, w), sf("{ %s i%d < 2 }", w, i)})
			return branch([]string{sf("{ var i%d = 0; while %s%s i%d = i%d + 1;", i, test, g.invariant(""), i, i), "} }"}, g.loop())
		}
		return branch([]string{sf("{ var i%d = 0; while i%d < 2%s i%d = i%d + 1;", i, i, g.invariant(""), i, i), "} }"}, g.loop())
	case 12:
		i := g.id()
		g.noTry++
		defer func() { g.noTry-- }()
		return branch([]string{sf("{ let f%d = arr_new(2, %d); for i%d in f%d%s", i, v, i, i, g.invariant("")), sf("} free(f%d); }", i)}, g.loop())
	case 13:
		return branch([]string{"{ defer { ", " };", "}"}, g.cleanup(), append(g.few(), g.some()))
	case 14:
		if g.mode != "once" && g.noTry == 0 {
			call := sf("opt(c, %d)", v)
			if g.result {
				call = sf("res(c, %d)", v)
			}
			switch g.r.Intn(6) {
			case 0: // the value of a '?' that is only borrowed
				call = sf("len(otext(c, %d)?)", v)
				if g.result {
					call = sf("len(rtext(c, %d)?)", v)
				}
				return text(sf("let y%d = %s;", g.id(), call))
			case 1, 2, 3:
				return branch([]string{"{ errdefer { ", sf(" }; let y%d = %s?;", g.id(), call), "}"}, g.cleanup(), g.few())
			}
			return text(sf("let y%d = %s?;", g.id(), call))
		}
	case 15:
		if g.inLoop {
			return branch([]string{sf("if yes(c, %d) {", v), g.pick([]string{"break; }", "continue; }"})}, []*node{g.write()})
		}
	case 16:
		if g.has("n") {
			return g.counterClosure(v)
		}
	case 17:
		return branch([]string{sf("if c == %d { ", 70+v), " abort(\"no\"); }"}, []*node{g.write()})
	case 18, 19, 20:
		return g.bareLoop()
	case 27, 28, 29, 30:
		if n := g.variantTest(v); n != nil {
			return n
		}
	case 24, 25, 26:
		if n := g.viewLoop(); n != nil {
			return n
		}
	case 21, 22, 23:
		if n := g.borrow(); n != nil {
			return n
		}
	}
	return branch([]string{"{", "}"}, g.few())
}

// tested are the places whose variant a program tests, each with its
// variants and, if it is copied, the arms of a 'match' on it.
var tested = map[string]struct {
	at       string
	variants []string
	arms     []string
}{
	"o":  {"o", []string{"None", "Some"}, []string{"None => 0", "Some(y) => y"}},
	"oe": {"oe", []string{"None", "Some"}, nil},
	"rs": {"rs", []string{"Ok", "Err"}, []string{"Ok(y) => y", "Err(y) => 0"}},
	"sg": {"sg", []string{"Pos", "Neg", "Zero"}, []string{"Pos(y) => y", "Neg(y) => y", "Zero => 0"}},
	"l":  {"l", []string{"Nil", "Cons"}, nil},
	"bg": {"bg.o", []string{"None", "Some"}, []string{"None => 0", "Some(y) => y"}},
}

// variantTest is an 'if' or a 'while' on the variant of a part of the state.
// Right after the test a 'match' leaves out the arms that cannot run.
func (g *gen) variantTest(v int) *node {
	var of []string
	for _, k := range g.state {
		if tested[k].at != "" {
			of = append(of, k)
		}
	}
	if len(of) == 0 {
		return nil
	}
	t := tested[g.pick(of)]
	i := g.r.Intn(len(t.variants))
	is, not := "", ""
	if t.arms != nil {
		is = sf(" { let z1 = match %s { %s }; }", t.at, t.arms[i])
		not = sf(" { let z1 = match %s { %s }; }", t.at, strings.Join(slices.Delete(slices.Clone(t.arms), i, i+1), ", "))
	}
	w := t.variants[i]
	yes := g.pick([]string{sf("%s == %s", t.at, w), sf("%s == %s", w, t.at), sf("!(%s != %s)", t.at, w)})
	switch g.r.Intn(5) {
	case 0: // what the right side of '&&' knows, and neither branch of '||'
		return branch([]string{sf("if c != %d && %s {%s", v, yes, is), sf("} else if c == %d || %s {", v, yes), "} else {" + not, "}"},
			g.few(), append(g.few(), g.some()), append(g.few(), g.some()))
	case 1:
		k := g.id()
		return branch([]string{sf("{ var i%d = 0; while i%d < 2 && %s%s i%d = i%d + 1;%s", k, k, yes, g.invariant(""), k, k, is), "}", "}"},
			g.loop(), []*node{g.some()})
	case 2:
		return branch([]string{sf("if %s != %s {%s", t.at, w, not), "} else {" + is, "}"}, append(g.few(), g.some()), append(g.few(), g.some()))
	case 3: // a test whose value outlives what it tested
		k := g.id()
		return branch([]string{sf("{ let b%d = %s;", k, yes), sf(" if b%d {", k), "} }"}, g.few(), append(g.few(), g.some()))
	}
	return branch([]string{sf("if %s {%s", yes, is), "} else {" + not, "}"}, append(g.few(), g.some()), append(g.few(), g.some()))
}

// borrow is a block where a local names a part of the state, which
// nothing writes before its end.
func (g *gen) borrow() *node {
	parts := map[string][]string{"a": {"a", "a[0..len(a)]"}, "b": {"b"}, "r": {"r.g", "r"}, "t": {"t.0"}, "tr": {"tr.0.g"}, "g": {"g"},
		"bg": {"bg.g", "bg.t.0", "bg"}, "j": {"j", "j.s"}, "tw": {"tw", "tw.a", "tw.b.s"}, "v": {"v.data"}, "bx": {"bx.v.v", "bx"}}
	var of []string
	for _, k := range g.state {
		if parts[k] != nil && !slices.Contains(g.held, k) {
			of = append(of, k)
		}
	}
	if len(of) == 0 {
		return nil
	}
	k := g.pick(of)
	part, y := g.pick(parts[k]), sf("p%d", g.id())
	var see []place
	switch part {
	case "g", "bg.g":
		see = rowPlaces(y, y)
	case "r":
		see = append([]place{intPlace(y, y+".k", "")}, arrPlaces(y, y+".g", "")...)
	case "bg":
		see = append([]place{intPlace(y, y+".k", "")}, rowPlaces(y, y+".g")...)
	case "j":
		see = append(arrPlaces(y, y+".s", ""), intPlace(y, y+".k", ""))
	case "tw":
		see = append(arrPlaces(y, y+".a.s", ""), arrPlaces(y, y+".b.s", "")...)
	case "tw.a":
		see = append(arrPlaces(y, y+".s", ""), intPlace(y, y+".k", ""))
	case "bx.v.v":
		see = []place{intPlace(y, y+".z", "")}
	case "bx":
		see = []place{intPlace(y, y+".v.v.z", "")}
	default:
		see = arrPlaces(y, y, "")
	}
	extra, held := g.extra, g.held
	g.extra = append(append([]place(nil), extra...), see...)
	g.held = append(append([]string(nil), held...), k)
	defer func() { g.extra, g.held = extra, held }()
	return branch([]string{sf("{ let %s = &%s;", y, part), "}"}, append(g.few(), g.some()))
}

// viewLoop is a loop that lends parts of an array, from or up to a var it
// counts in. That they are ranges needs bounds of the var that the checker
// has to infer.
func (g *gen) viewLoop() *node {
	arrays := map[string]string{"a": "a", "b": "b", "r": "r.g", "t": "t.0", "tr": "tr.0.g", "bg": "bg.t.0"}
	var of []string
	for _, k := range g.state {
		if arrays[k] != "" && !slices.Contains(g.held, k) {
			of = append(of, k)
		}
	}
	if len(of) == 0 {
		return nil
	}
	a, v, i := arrays[g.pick(of)], g.val(), g.id()
	k, b := sf("k%d", i), sf("i%d", i)
	var head, tail string
	switch g.r.Intn(4) {
	case 0: // the rest of the array
		head = sf("{ var %s = 0; while %s < %d%s if %s <= len(%s) { write_first(%s[%s..len(%s)], %d); }", k, k, 1+g.r.Intn(3), g.invariant(""), k, a, a, k, a, v)
		tail = sf("%s = %s + 1; }", k, k)
	case 1: // what is in front, backwards
		head = sf("{ var %s = %d; while %s > 0%s if %s < len(%s) { write_first(%s[%s..%s + 1], %d); }", k, 1+g.r.Intn(3), k, g.invariant(""), k, a, a, k, k, v)
		tail = sf("%s = %s - 1; }", k, k)
	case 2: // two parts, where a slower var and the counter are
		head = sf("{ var %s = 0; for %s in 0..%d%s if %s < len(%s) { set_two(%s[%s..%s + 1], %s[%s + 1..%s + 1], %d); if c == %s { %s = %s + 1; } }",
			k, b, 1+g.r.Intn(3), g.invariant(""), b, a, a, k, k, a, k, b, v, b, k, k)
		tail = "}"
	case 3: // read through a name for the part
		head = sf("{ var %s = 0; for %s in 0..%d%s { if %s < len(%s) { let p%d = &%s[%s..%s + 1]; if len(p%d) > 0 && p%d[0] == %d { %s = %s + 1; } } }",
			k, b, 1+g.r.Intn(3), g.invariant(""), b, a, i, a, k, b, i, i, v, k, k)
		tail = "}"
	}
	extra := g.extra
	g.extra = append(append([]place(nil), extra...), intPlace(k, k, ""))
	in := g.inLoop
	g.inLoop = false // a 'continue' would skip the step
	body := append(g.maybe(), g.few()...)
	g.inLoop = in
	after := g.some()
	g.extra = extra
	return branch([]string{head, tail, "}"}, body, []*node{after})
}

// counterClosure is a closure with a copy of n as its state, sometimes
// around another one with state of its own.
func (g *gen) counterClosure(v int) *node {
	i, w := g.id(), g.val()
	body := sf("if u == %d { n = %d; } n", v, w)
	if g.r.Intn(2) == 0 {
		body = sf("var m = arr_new(2, u); let g%d: own fn(int) -> int = |y: int| -> int { if y == %d { free(m); m = arr_new(1, %d); n = n + 1; } if len(m) > 1 { m[1] } else { n } };"+
			" let y1 = g%d(u); let y2 = g%d(%d); free(g%d); if u == %d { n = %d; } y1 + y2 + n", i, v, w, i, i, v, i, w, v)
	}
	return branch([]string{sf("{ let f%d: own fn(int) -> int = |u: int| -> int { %s }; let z1 = f%d(c);", i, body, i),
		sf("let z2 = f%d(%d); free(f%d); }", i, v, i)}, []*node{g.write()})
}
