// Package names finds what a wrong name was meant to be: the function
// 'vec_push' for 'vec_append', 'append' or 'v.push', 'map_size' for
// 'len(m)'. Edit distance finds typing mistakes; the rest are names of
// other languages' libraries, found by the words a name is made of, by
// synonyms of those words, and by the type of the first argument.
//
// The package only ranks candidates. internal/load collects them (the
// file, its imports, std, the built-ins) and words the note.
package names

import (
	"slices"
	"sort"
	"strings"
	"unicode"
)

// Kind is what a name stands for.
type Kind int

const (
	Func  Kind = iota
	Proof      // a lemma, axiom or spec fn: suggested for a typing mistake only
	Type
	Trait
	Variant
	Const
	Var    // a local variable
	Module // a std module
)

// Cand is a name that exists.
type Cand struct {
	Name   string
	Kind   Kind
	Module string   // the module that declares it ("vec"), "" for the file's own names and built-ins
	Near   bool     // usable as it is: a built-in, declared in the file, or imported by it
	Sig    string   // its declaration, for the note
	Params int      // how many parameters a function has, -1: any number
	Recv   []string // heads of the types its first parameter takes; none: any type
}

// Want is a name that does not exist, with what its use tells.
type Want struct {
	Name   string
	Kinds  []Kind
	Recv   string // head of the first argument's type ("" if not known)
	Method bool   // written x.Name(..): the function takes x
	Args   int    // how many arguments the call has, x included; -1: not a call
	// Wrong marks a name that does exist, and does not fit its argument:
	// 'len(m)' of a map.
	Wrong bool
}

// Max is how many suggestions Rank gives at most.
const Max = 3

// Rank lists the candidates the wrong name may stand for, the best
// first: at most Max, and none when nothing is close.
func Rank(w Want, cs []Cand) []Cand {
	type hit struct {
		Cand
		score float64
	}
	var hits []hit
	seen := map[string]bool{}
	for _, c := range cs {
		if !slices.Contains(w.Kinds, c.Kind) || c.Name == w.Name && c.Near || seen[c.Module+"."+c.Name] {
			continue
		}
		if s := score(w, c); s >= cutoff && (!w.Wrong || s >= sure) {
			seen[c.Module+"."+c.Name] = true
			hits = append(hits, hit{c, s})
		}
	}
	sort.SliceStable(hits, func(i, j int) bool {
		a, b := hits[i], hits[j]
		if a.score != b.score {
			return a.score > b.score
		}
		if len(a.Name) != len(b.Name) {
			return len(a.Name) < len(b.Name)
		}
		return a.Name < b.Name
	})
	var out []Cand
	for _, h := range hits {
		if len(out) == Max || h.score < hits[0].score-spread {
			break
		}
		out = append(out, h.Cand)
	}
	return out
}

const (
	cutoff = 0.7  // the least score of a suggestion
	sure   = 0.95 // the same when the wrong name is a function that exists
	spread = 0.12 // how far below the best one the others may be
)

// score is how well c fits w, about 0 to 1.2.
func score(w Want, c Cand) float64 {
	if c.Kind == Type || c.Kind == Trait {
		return typeScore(w, c)
	}
	if c.Kind == Func && !fits(w, c) {
		if !w.Method && !w.Wrong && typo(w.Name, c.Name) {
			return 0.9 // two mistakes in one call
		}
		return 0
	}
	if c.Kind == Variant && !unicode.IsUpper(rune(w.Name[0])) {
		return 0
	}
	bonus := 0.0
	if c.Near {
		bonus += 0.04
	}
	if c.Kind == Func && w.Args >= 0 && c.Params == w.Args {
		bonus += 0.08
	}
	if w.Recv != "" && slices.Contains(c.Recv, w.Recv) {
		bonus += 0.04
	}
	if c.Kind == Func {
		if i := slices.Index(direct[flat(w.Name)], c.Name); i >= 0 {
			return 1.1 - 0.05*float64(i) + bonus
		}
		// 'map_is_empty' is the "isempty" of a map.
		if wn, wv := split(w); len(wn) > 0 {
			if i, m := slices.Index(direct[strings.Join(wv, "")], c.Name), rank(wn, about(c)); i >= 0 && m >= 0 {
				return 1.05 - 0.05*float64(i) - 0.12*float64(m) + bonus
			}
		}
	}
	if typo(w.Name, c.Name) {
		return 1 + bonus
	}
	if c.Kind != Func {
		if c.Near && c.Kind != Proof && near(w.Name, c.Name) {
			return 0.9 + bonus
		}
		return 0
	}
	s := words(w, c)
	if s == 0 {
		return 0
	}
	return s + bonus
}

// fits tells whether c can take the arguments of w's call, as far as
// that is known: its first parameter takes the receiver.
func fits(w Want, c Cand) bool {
	if w.Method && c.Params == 0 {
		return false
	}
	if w.Recv == "" || len(c.Recv) == 0 {
		return !w.Wrong
	}
	if slices.Contains(c.Recv, w.Recv) {
		return true
	}
	// A str is not a text, but the function that is meant takes one.
	return w.Recv == "str" && slices.Contains(c.Recv, "text") && !w.Wrong
}

// typo tells whether a and b are the same word up to case, underscores
// and a slip of the fingers.
func typo(a, b string) bool {
	if flat(a) == flat(b) {
		return true
	}
	x, y := Tokens(a), Tokens(b)
	if len(x) != len(y) {
		return false
	}
	// Words must match one by one: 'map_len' is not 'map_get'. A short
	// word may differ only when the rest is the same ('vc_push').
	same, off := 0, 0
	for i := range x {
		switch {
		case x[i] == y[i]:
			same += len(x[i])
		case nounOf(x[i]) != nil || strings.ContainsAny(x[i]+y[i], "0123456789"):
			return false // 'vec' is not a slip for 'vec2'
		case slip(x[i], y[i]):
			off++
		case short(x[i], y[i]):
			off += 2
		default:
			return false
		}
	}
	return off <= 1 || off == 2 && same >= 3
}

// short tells whether one of two short words lacks a letter of the
// other ('psh'), or has two swapped ('lne'): a typing mistake when the
// rest of the name is right.
func short(a, b string) bool {
	if min(len(a), len(b)) < 2 || a[0] != b[0] || distance(a, b) != 1 {
		return false
	}
	return len(a) != len(b) || len(a) == 3 && a[1] == b[2] && a[2] == b[1]
}

// slip tells whether a is b with a typing mistake: one letter in a word
// of at least 4, two in one of at least 7. Another letter in one of 4 is
// another word ('sort', 'sqrt').
func slip(a, b string) bool {
	n := min(len(a), len(b))
	d := distance(a, b)
	if n == 4 && len(a) == len(b) && d == 1 {
		x, y := []byte(a), []byte(b)
		slices.Sort(x)
		slices.Sort(y)
		return slices.Equal(x, y)
	}
	return n >= 4 && d <= 1 || n >= 7 && d <= 2
}

// near is slip for the small sets of names of one place (fields,
// variants, locals): a short name may lack a letter or have one too many.
func near(a, b string) bool {
	a, b = flat(a), flat(b)
	return slip(a, b) || len(a) != len(b) && min(len(a), len(b)) >= 3 && distance(a, b) == 1
}

// words compares the words of the names: every word of w must have a
// counterpart in c (the same word or a synonym). The nouns ('vec' in
// 'vec_push') say what it is about and must agree; they count for
// nothing by themselves.
func words(w Want, c Cand) float64 {
	wn, wv := split(w)
	s := 0.0
	if len(wn) > 0 {
		i := rank(wn, about(c))
		if i < 0 {
			return 0
		}
		s -= 0.06 * float64(i)
	} else if w.Recv == "" && len(about(Cand{Name: c.Name, Module: c.Module})) > 0 {
		return 0 // 'insert(x)' of an unknown x: any collection has one
	}
	if len(wn) == 0 && w.Recv != "" {
		// A module nothing speaks of: 'encode(t)' is not hex_encode.
		for _, n := range about(Cand{Name: c.Name, Module: c.Module}) {
			if rank([][]string{append(nounOf(w.Recv), w.Recv)}, []string{n}) < 0 {
				s -= 0.3
				break
			}
		}
	}
	if len(wv) == 0 { // 'vec()', 'HashMap::new'
		if w.Method || len(wn) == 0 {
			return 0
		}
		wv = []string{"empty"}
	}
	_, cv := split(Want{Name: c.Name})
	used := make([]bool, len(cv))
	sum, weight := 0.0, 0.0
	for _, x := range wv {
		wt := 1.0
		if filler[x] {
			wt = 0.25
		}
		best, at := 0.0, -1
		for i, y := range cv {
			if m := match(x, y); m > best && !used[i] {
				best, at = m, i
			}
		}
		if at >= 0 {
			used[at] = true
		}
		sum += wt * best
		weight += wt
	}
	s += sum / weight
	head := true // before the first word of w: 'update' is not 'open_update'
	for i, y := range cv {
		switch {
		case used[i]:
			head = false
		case filler[y]:
			s -= 0.13
		case head:
			s -= 0.45
		case len(wn) == 0 && w.Recv == "":
			s -= 0.4 // nothing but the word speaks for it
		default:
			s -= 0.16
		}
	}
	return s
}

// match is how alike two words are.
func match(a, b string) float64 {
	if a == b || stem(a) == stem(b) {
		return 1
	}
	best := 0.0
	for _, g := range synonyms {
		i, j := slices.Index(g, a), slices.Index(g, b)
		if i >= 0 && j >= 0 {
			best = max(best, 0.95-0.01*float64(i+j))
		}
	}
	if best == 0 && slip(a, b) {
		return 0.85
	}
	return best
}

func stem(s string) string {
	if len(s) > 4 {
		for _, e := range []string{"ing", "ed", "s"} {
			if r, ok := strings.CutSuffix(s, e); ok {
				return r
			}
		}
	}
	return s
}

// split is the nouns of w's name and its other words. 'map' and 'set'
// are verbs too, except at the start.
func split(w Want) (ns [][]string, verbs []string) {
	for i, t := range Tokens(w.Name) {
		if n := nounOf(t); n != nil && (t != "map" && t != "set" || i == 0 && !w.Method) {
			ns = append(ns, n)
		} else {
			verbs = append(verbs, t)
		}
	}
	return ns, verbs
}

// about is what a candidate works on: the first meaning of each noun in
// its name, module and first parameter (a 'hashmap' is wanted by
// "hashmap" and "dict", not by "map").
func about(c Cand) []string {
	var out []string
	for _, t := range append(append(Tokens(c.Name), c.Module), c.Recv...) {
		if n := nounOf(t); n != nil {
			out = append(out, n[0])
		}
	}
	return out
}

// rank tells which meaning of the first noun wanted is among what a
// candidate is about: 0 the usual one, -1 none.
func rank(want [][]string, about []string) int {
	return slices.IndexFunc(want[0], func(m string) bool { return slices.Contains(about, m) })
}

// IsNoun tells whether a word names a type or a module.
func IsNoun(word string) bool { return nounOf(strings.ToLower(word)) != nil }

// Tokens are the words of a name in lower case: 'StartsWith',
// 'starts_with' and 'startswith' are "starts", "with".
func Tokens(name string) []string {
	var out []string
	cur := ""
	flush := func() {
		if cur == "" {
			return
		}
		if parts, ok := compounds[cur]; ok {
			out = append(out, strings.Fields(parts)...)
		} else {
			out = append(out, cur)
		}
		cur = ""
	}
	prev := ' '
	for _, r := range name {
		if r == '_' || r == '.' || r == ':' {
			flush()
		} else {
			if unicode.IsUpper(r) && !unicode.IsUpper(prev) {
				flush()
			}
			cur += string(unicode.ToLower(r))
		}
		prev = r
	}
	flush()
	return out
}

// flat is a name without case and underscores.
func flat(s string) string { return strings.ToLower(strings.ReplaceAll(s, "_", "")) }

// typeScore compares the names of types and traits: a typing mistake or
// another language's name.
func typeScore(w Want, c Cand) float64 {
	if ts := foreignTypes[flat(w.Name)]; ts != nil {
		if i := slices.Index(ts, c.Name); i >= 0 {
			return 1.1 - 0.02*float64(i)
		}
		return 0
	}
	if typo(w.Name, c.Name) {
		return 1
	}
	return 0
}

// BuiltinType is the Tygin type another language calls name, when it is
// a built-in one, with a word about it; "" if there is none.
func BuiltinType(name string) string { return builtinTypes[flat(name)] }

// RankModule finds the std modules that a wrong module name means.
func RankModule(name string, mods []string) []string {
	if ms := foreignModules[flat(name)]; ms != nil {
		var out []string
		for _, m := range ms {
			if slices.Contains(mods, m) {
				out = append(out, m)
			}
		}
		return out
	}
	var out []string
	for _, m := range mods {
		if flat(m) == flat(name) || stem(m) == stem(name) || slip(m, name) || short(m, name) {
			out = append(out, m)
		}
	}
	return out[:min(len(out), Max)]
}

// Closest is the name of names that want was meant to be, "" if none is
// close: a typing mistake, or else a synonym ('size' for 'len'). For
// small closed sets: fields, variants, locals.
func Closest(names []string, want string) string {
	best, bestD := "", 0
	for _, n := range names {
		if n == want || !typo(want, n) && !near(want, n) {
			continue
		}
		if d := distance(flat(want), flat(n)); best == "" || d < bestD || d == bestD && n < best {
			best, bestD = n, d
		}
	}
	if best != "" {
		return best
	}
	bestM := 0.0
	for _, n := range names {
		if m := match(strings.ToLower(want), strings.ToLower(n)); m > bestM {
			best, bestM = n, m
		}
	}
	return best
}

// distance is the number of letters to insert, delete, change or swap
// with the next one.
func distance(a, b string) int {
	var before []int
	prev := make([]int, len(b)+1)
	for j := range prev {
		prev[j] = j
	}
	for i := 1; i <= len(a); i++ {
		cur := make([]int, len(b)+1)
		cur[0] = i
		for j := 1; j <= len(b); j++ {
			c := 1
			if a[i-1] == b[j-1] {
				c = 0
			}
			cur[j] = min(prev[j]+1, cur[j-1]+1, prev[j-1]+c)
			if i > 1 && j > 1 && a[i-1] == b[j-2] && a[i-2] == b[j-1] {
				cur[j] = min(cur[j], before[j-2]+1)
			}
		}
		before, prev = prev, cur
	}
	return prev[len(b)]
}
