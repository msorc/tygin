package check

import (
	"fmt"
	"sort"
	"strings"
	"unicode/utf8"

	"github.com/msorc/tygin/internal/static"
)

// How a failed goal is printed: calls of spec fns as calls, the values
// one name had at different places told apart, and nothing too long.

// maxNote caps a note that prints terms, maxOpened the goal with the
// spec fns' bodies, which is left out when it is longer.
const (
	maxNote   = 800
	maxOpened = 300
)

// shorten cuts a note that is too long to read, and says so.
func shorten(s string) string {
	if len(s) <= maxNote+maxNote/4 {
		return s
	}
	cut := maxNote
	for !utf8.RuneStart(s[cut]) {
		cut--
	}
	if i := strings.LastIndexByte(s[:cut], ' '); i > maxNote/2 {
		cut = i
	}
	return fmt.Sprintf("%s ... [cut here: %d characters in all]", s[:cut], len(s))
}

// openedNote gives what the spec fn calls in goal stand for, if that is
// short.
func openedNote(goal static.Term) string {
	t, ok := static.Opened(goal)
	if !ok {
		return ""
	}
	if s := t.String(); len(s) <= maxOpened {
		return "that is: " + s
	}
	return ""
}

// birth says where the variables from index from on (in fs.vars) were
// made, up to the next birth.
type birth struct {
	from, line int
	when       string // a format for the line
}

const (
	bornAt    = "after line %d"
	bornLoop  = "when an iteration of the loop on line %d starts"
	bornAfter = "after the loop on line %d"
)

// born notes where the variables made from now on come from.
func (fs *fstate) born(line int, when string) {
	b := birth{len(fs.vars), line, when}
	if n := len(fs.births); n > 0 && fs.births[n-1].from == b.from {
		fs.births[n-1] = b
		return
	}
	fs.births = append(fs.births, b)
}

// lastBirth is where the variables made now come from.
func (fs *fstate) lastBirth() birth {
	if n := len(fs.births); n > 0 {
		return fs.births[n-1]
	}
	return birth{line: fs.sig.Decl.Pos.Line, when: bornAt}
}

// madeWhen tells which value of its name fs.vars[i] is.
func (fs *fstate) madeWhen(i int) string {
	k := sort.Search(len(fs.births), func(k int) bool { return fs.births[k].from > i }) - 1
	if k < 0 {
		return "on entry to the function"
	}
	return fmt.Sprintf(fs.births[k].when, fs.births[k].line)
}

// apart makes the names in a failed goal the program's own here, and
// tells variables that print alike apart. One named after a place that
// is not in scope (a callee's 'result.value.n') is shown as the part of
// a local that holds it ('row.n'). Of several with one name, those that
// are not the value the name has here are numbered, 'b.n#1', and the
// notes say which value each is. The result renames them in a term.
func (fs *fstate) apart(goal static.Term) (map[string]static.Term, []string) {
	vs := map[string]*static.Var{}
	static.FreeVars(goal, vs)
	shown := map[string]string{}
	inScope := map[string]bool{"old": true}
	for n := range fs.sig.Names {
		inScope[n] = true
	}
	var locals []*binding
	for s := fs.scope; s != nil; s = s.up {
		if !inScope[s.name] || fs.sig.Names[s.name] != nil && !bound(locals, s.name) {
			locals = append(locals, s.b) // not shadowed
		}
		inScope[s.name] = true
	}
	parts := map[string]string{}
	for _, b := range locals {
		fs.partNames(b.name, b.ty, parts)
	}
	ren := map[string]static.Term{}
	show := func(id, name string) {
		v := *vs[id]
		v.Display = name
		ren[id], shown[id] = &v, name
	}
	byName := map[string][]string{}
	for id, v := range vs {
		if v.Display == "" {
			continue
		}
		shown[id] = v.Display
		if p := parts[id]; p != "" && !inScope[shownRoot(v.Display)] {
			show(id, p)
		}
		byName[shown[id]] = append(byName[shown[id]], id)
	}
	clash := false
	for _, ids := range byName {
		clash = clash || len(ids) > 1
	}
	if !clash {
		return ren, nil
	}
	made := map[string]int{}
	for i, v := range fs.vars {
		made[v.ID] = i
	}
	now := map[string]bool{}     // the variables that a name in scope shows as itself
	alias := map[string]string{} // a later name of the value: 'let before = x;'
	for _, b := range locals {
		at := map[string]*static.Var{}
		for _, t := range fieldTerms(b.ty) {
			static.FreeVars(t, at)
		}
		for id := range at {
			if vs[id] != nil && shownRoot(shown[id]) == b.name {
				now[id] = true
			}
		}
		if v, ok := scalarOf(b.ty).(*static.Var); ok && byName[b.name] == nil {
			alias[v.ID] = b.name
		}
	}
	var notes []string
	for name, ids := range byName {
		if len(ids) < 2 {
			continue
		}
		sort.Slice(ids, func(i, j int) bool {
			if a, b := made[ids[i]], made[ids[j]]; a != b {
				return a < b
			}
			return ids[i] < ids[j]
		})
		current := ""
		for _, id := range ids {
			if now[id] {
				if current != "" {
					current = ""
					break
				}
				current = id
			}
		}
		var says []string
		from := map[string]bool{}
		n := 0
		for _, id := range ids {
			if id == current {
				continue
			}
			if a := alias[id]; a != "" {
				show(id, a)
				continue
			}
			n++
			show(id, fmt.Sprintf("%s#%d", name, n))
			if i, ok := made[id]; ok {
				when := fs.madeWhen(i)
				from[when] = true
				says = append(says, fmt.Sprintf("%s is the value %s", shown[id], when))
			}
		}
		if n == 0 {
			continue // each has a name of its own
		}
		note := fmt.Sprintf("'%s' stands for more than one value here", name)
		if len(says) > 1 && len(from) == 1 {
			note += ", each read separately"
		} else if len(says) > 0 {
			note += ": " + strings.Join(says, ", ")
		}
		if current != "" {
			note += fmt.Sprintf("; %s is its value at this point", name)
		}
		notes = append(notes, note)
	}
	sort.Strings(notes)
	return ren, notes
}

func bound(bs []*binding, name string) bool {
	for _, b := range bs {
		if b.name == name {
			return true
		}
	}
	return false
}

// partNames adds how each variable that is an index of the value name,
// of type t, is written: 'name', 'len(name)', 'name.n'.
func (fs *fstate) partNames(name string, t Ty, out map[string]string) {
	add := func(t static.Term, as string) {
		if v, ok := t.(*static.Var); ok && out[v.ID] == "" {
			out[v.ID] = as
		}
	}
	switch t := t.(type) {
	case TyArr:
		add(t.Len, "len("+name+")")
		add(t.Data, name)
	case TyRec:
		for i, p := range fs.c.recs.at(t.Name).Params {
			if i < len(t.Idx) {
				add(t.Idx[i], subDisplay(name, p.Display))
			}
		}
	case TyEnum:
		def := fs.c.enums.at(t.Name)
		for i, p := range def.Params {
			if i == 0 && def.Tagged {
				add(t.Idx[i], name)
			} else if i < len(t.Idx) {
				add(t.Idx[i], subDisplay(name, p.Display))
			}
		}
	case TyTup:
		for i, x := range t.Elems {
			fs.partNames(fmt.Sprintf("%s.%d", name, i), x, out)
		}
	default:
		add(scalarOf(t), name)
	}
}

// shownRoot is the name at the start of a variable's display: 'b' of
// 'b.rest.n' and of 'len(b.xs)'.
func shownRoot(display string) string {
	display = strings.TrimPrefix(display, "len(")
	if i := strings.IndexAny(display, ".[()"); i >= 0 {
		return display[:i]
	}
	return display
}

// shownIn is t as a failed goal prints it.
func (fs *fstate) shownIn(goal, t static.Term) static.Term {
	if ren, _ := fs.apart(goal); len(ren) > 0 {
		return static.Subst(t, ren)
	}
	return t
}
