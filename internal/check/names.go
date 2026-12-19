package check

import (
	"regexp"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/names"
	"github.com/msorc/tygin/internal/syntax"
)

// Help with names: what an unknown function was called with, so that
// internal/load can find the one that was meant; the signature of a
// function whose call has the wrong arguments; and the nearest field or
// variant, which only the checker knows.

// askCall describes the call e of a name that does not exist, or (wrong)
// one that does not take its first argument.
func (fs *fstate) askCall(e *syntax.CallE, wrong bool) *diag.Ask {
	a := &diag.Ask{Name: e.Name, Kind: "function", Method: e.Method != "" && e.Field == nil, Args: len(e.Args), Wrong: wrong}
	args := e.Args
	if m := fs.foreignModule(e); m != "" {
		// 'strings.Split(t, ",")' says what it is about and passes t.
		args = args[1:]
		a.Method, a.Args = false, len(args)
		if names.IsNoun(m) {
			a.Name = m + "_" + a.Name
		}
	}
	if len(args) > 0 {
		a.Recv = typeHead(fs.receiverType(args[0], 0))
		if at := strings.Index(a.Recv, "@"); at >= 0 {
			a.Recv = "" // the archetype of a type parameter
		}
	}
	return a
}

// foreignModule is the name before the '.' of a method call when there is
// no such value: the module of another language, as in 'math.sqrt(x)'.
func (fs *fstate) foreignModule(e *syntax.CallE) string {
	if e.Method == "" || e.Field != nil || len(e.Args) == 0 {
		return ""
	}
	v, ok := e.Args[0].(*syntax.VarE)
	if !ok || fs.lookupBinding(v.Name) != nil || fs.sig.Names[v.Name] != nil || fs.c.variants[v.Name] != nil || fs.c.isFunctionName(v.Name) {
		return ""
	}
	return v.Name
}

// moduleNote explains a call like 'math.sqrt(x)'.
func moduleNote(err *diag.Error, m, f string) {
	err.Note("nothing is named '%s' here: a function of an import or a built-in is called by its name alone, %s(...)", m, f)
}

// localNames lists the local variables in scope.
func (fs *fstate) localNames() []string {
	var out []string
	for s := fs.scope; s != nil; s = s.up {
		if s.b != nil && !strings.ContainsAny(s.name, "$@") {
			out = append(out, s.name)
		}
	}
	return out
}

// usage is the signature of the function a call names, "" if it is not
// known here.
func (c *checker) usage(name string) string {
	if d := c.overloadDecl(name); d != nil {
		return format.Usage(d)
	}
	return names.Builtins[name]
}

// argErrRe matches the errors about the arguments of a call: their
// number, or the type of one.
var argErrRe = regexp.MustCompile(`^argument '|takes \d+( or \d+)? arguments?(\(s\))?, (got|found)|^'[^']+' (expects|takes) (a|an|the) |^expected .*, found |^cannot infer `)

// call checks a call; an error about its arguments shows the function's
// signature.
func (fs *fstate) call(e *syntax.CallE) Ty {
	name, done := e.Name, false
	defer func() {
		if done {
			return
		}
		r := recover()
		if r == nil {
			return
		}
		f, ok := r.(fail)
		if !ok {
			panic(r)
		}
		if e.Field == nil && fs.lookupBinding(name) == nil {
			fs.explainArgs(e, f.err)
		}
		panic(r)
	}()
	t := fs.callOf(e)
	done = true
	return t
}

// explainArgs adds the signature of e's function to an error about e's
// arguments, unless a call inside them did.
func (fs *fstate) explainArgs(e *syntax.CallE, err *diag.Error) {
	if err.Sig || !argErrRe.MatchString(err.Msg) {
		return
	}
	first := len(e.Args) > 0 && err.Pos == e.Args[0].Info().Pos
	at := first || err.Pos == e.Pos
	for _, a := range e.Args {
		at = at || err.Pos == a.Info().Pos
	}
	if !at {
		return
	}
	sig := fs.c.usage(e.Name)
	if sig == "" {
		return
	}
	err.Sig = true
	if m := fs.foreignModule(e); m != "" {
		moduleNote(err, m, e.Method)
	}
	err.Note("signature: %s", sig)
	if builtins[e.Name] && first && !strings.Contains(err.Msg, ", got ") { // len(m) of a map: map_size
		err.Ask = fs.askCall(e, true)
	}
}

// didYouMean adds the name of names nearest to want to err.
func didYouMean(err *diag.Error, all []string, want string) *diag.Error {
	if c := names.Closest(all, want); c != "" {
		err.Note("did you mean '%s'?", c)
	}
	return err
}

// noField is the error for a field that the record def, shown as name,
// does not have. call tells that the place may read a function's result
// instead ('v.size' for vec_len(v)).
func (c *checker) noField(pos diag.Pos, name, field string, def *RecDef, call bool) *diag.Error {
	err := diag.Errorf(pos, "%s has no field '%s'", name, field)
	var all []string
	for _, f := range def.Fields {
		if def.Decl == nil || c.privateField(def.Decl.Name, f.Name, pos, "") == nil {
			all = append(all, f.Name)
		}
	}
	if near := names.Closest(all, field); near != "" {
		return err.Note("did you mean '%s'?", near)
	}
	if call {
		err.Ask = askField(field, name)
	}
	return err
}

// askField asks for a function that gives what x.field would be, for an
// x of type ty.
func askField(field, ty string) *diag.Ask {
	return &diag.Ask{Name: field, Kind: "function", Recv: ty, Args: 1}
}

// noVariant is the error for a name that is no variant of def.
func noVariant(pos diag.Pos, name string, def *EnumDef) *diag.Error {
	return didYouMean(diag.Errorf(pos, "'%s' is not a variant of %s", name, def.Name), def.names(), name)
}
