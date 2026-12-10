package check

import (
	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Green threads: 'spawn f(x)' runs a call as a new task, and tasks talk
// over channels. Both channel endpoints are linear, and a spawned call
// may take no borrows, so every array or record a task touches is owned
// by that task alone: there is no shared mutable state, hence no data
// races. Messages are scalars (int, bool, str, enums), which are copied.

// TyChan is one end of a channel of Elem values.
type TyChan struct {
	Elem Elem
	Send bool // sender[T] if true, receiver[T] otherwise
}

func (t TyChan) String() string {
	if t.Send {
		return "sender[" + elemName(t.Elem) + "]"
	}
	return "receiver[" + elemName(t.Elem) + "]"
}

func (c *checker) chanType(t *syntax.TNamed) Ty {
	if len(t.TypeArgs) != 1 || len(t.Args) != 0 {
		errf(t.Pos, "'%s' takes one type argument, the message type: %s[int]", t.Name, t.Name)
	}
	return TyChan{Elem: c.elemOf(t.TypeArgs[0]), Send: t.Name == "sender"}
}

// endpoint borrows a channel endpoint argument of the right direction.
func (fs *fstate) endpoint(e syntax.Expr, send bool, fn string) TyChan {
	if _, ok := e.(*syntax.VarE); !ok {
		errf(e.Info().Pos, "'%s' needs a channel endpoint bound to a name", fn)
	}
	t, ok := fs.borrowAny(e).(TyChan)
	if !ok || t.Send != send {
		want := "a receiver"
		if send {
			want = "a sender"
		}
		errf(e.Info().Pos, "'%s' needs %s, found %s", fn, want, shape(fs.lookupBinding(e.(*syntax.VarE).Name).ty))
	}
	return t
}

func (fs *fstate) chanBuiltin(e *syntax.CallE) Ty {
	fs.noGhost(e)
	switch e.Name {
	case "channel":
		// channel[T = int](cap) -> (sender[int], receiver[int])
		var el *Elem
		for _, sa := range e.StaticArgs {
			if sa.Name != "T" {
				errf(sa.Pos, "'channel' takes one type argument, T")
			}
			k := fs.c.elemOf(fs.c.resolveType(fs.c.explicitTypeArg(sa)))
			el = &k
		}
		if el == nil {
			throw(diag.Errorf(e.Pos, "say what the channel carries: channel[T = int](capacity)").
				Note("messages are int, bool, str or an enum"))
		}
		e.StaticArgs = nil
		fs.arity(e, 1)
		n := fs.wantInt(e.Args[0], fs.infer(e.Args[0]))
		fs.prove(static.Bin(">=", n, static.Int(1)), e.Args[0].Info().Pos, "a channel's capacity must be at least 1")
		return TyTup{[]Ty{TyChan{*el, true}, TyChan{*el, false}}}
	case "send":
		fs.arity(e, 2)
		ch := fs.endpoint(e.Args[0], true, "send")
		vt := fs.inferWant(e.Args[1], enumName(ch.Elem))
		if el, ok := elemOfRT(rtOf(vt)); !ok || el != ch.Elem {
			errf(e.Args[1].Info().Pos, "cannot send %s on a channel of %s", shape(vt), elemName(ch.Elem))
		}
		return TyUnit{}
	case "recv":
		fs.arity(e, 1)
		ch := fs.endpoint(e.Args[0], false, "recv")
		return fs.elemValue(ch.Elem, "recv(...)")
	case "clone":
		fs.arity(e, 1)
		return fs.endpoint(e.Args[0], true, "clone")
	case "close":
		fs.arity(e, 1)
		t := fs.infer(e.Args[0])
		if _, ok := t.(TyChan); !ok {
			errf(e.Args[0].Info().Pos, "'close' takes a sender or receiver, found %s", shape(t))
		}
		return TyUnit{}
	}
	return nil
}

func enumName(e Elem) string {
	if e.Kind == syntax.REnum {
		return e.Name
	}
	return ""
}

// spawn checks 'spawn f(args);': an ordinary call (so preconditions are
// proved and arguments are moved), to a function that takes no borrows
// and returns nothing, since the caller does not wait for it.
func (fs *fstate) spawn(s *syntax.SpawnS) {
	if fs.ghost {
		errf(s.Pos, "lemmas cannot spawn tasks")
	}
	if builtins[s.Call.Name] || fs.c.variants[s.Call.Name] != nil || fs.c.genVariants[s.Call.Name] != nil || fs.c.specs[s.Call.Name] != nil {
		errf(s.Call.Pos, "'spawn' runs a function of yours; '%s' is not one", s.Call.Name)
	}
	fs.spawning = true
	t := fs.infer(s.Call)
	if _, ok := t.(TyUnit); !ok {
		errf(s.Call.Pos, "a spawned function must return nothing, but '%s' returns %s", s.Call.Name, shape(t))
	}
}

// checkSpawned is called from call() once the callee is known.
func (fs *fstate) checkSpawned(e *syntax.CallE, callee *Sig) {
	if callee.Decl.Kind != syntax.KFn {
		errf(e.Pos, "'%s' is a %s; only functions can be spawned", e.Name, callee.Decl.Kind)
	}
	for _, p := range callee.Params {
		if p.Borrow {
			throw(diag.Errorf(e.Pos, "'%s' borrows '%s', so it cannot be spawned", e.Name, p.Name).
				Note("a task may outlive the caller's values; pass ownership instead (take '%s' by value and use it up)", p.Name))
		}
	}
}
