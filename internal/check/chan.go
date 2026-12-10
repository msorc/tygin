package check

import (
	"fmt"

	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Green threads: 'spawn f(x)' runs a call as a new task, and tasks talk
// over channels. Both channel endpoints are linear, and a spawned call
// may take no borrows, so every array or record a task touches is owned
// by that task alone: there is no shared mutable state, hence no data
// races. Messages are scalars (int, bool, str, enums), which are copied,
// or arrays of scalars ('sender[arr(int)]'), which are moved: send
// consumes the array and recv gives an owned one of some length.

// TyChan is one end of a channel of Elem values, or of arrays of Elem
// when Arr is set.
type TyChan struct {
	Elem Elem
	Arr  bool
	Send bool // sender[T] if true, receiver[T] otherwise
}

func (t TyChan) msgName() string {
	if t.Arr {
		return "arr(" + elemName(t.Elem) + ")"
	}
	return elemName(t.Elem)
}

func (t TyChan) String() string {
	if t.Send {
		return "sender[" + t.msgName() + "]"
	}
	return "receiver[" + t.msgName() + "]"
}

// msgRT is the runtime type of one message.
func (t TyChan) msgRT() *syntax.RType {
	el := &syntax.RType{Kind: t.Elem.Kind, Name: t.Elem.Name}
	if t.Arr {
		return &syntax.RType{Kind: syntax.RArr, Elem: el}
	}
	return el
}

func msgTypeArg(t TyChan) syntax.TypeExpr {
	if t.Arr {
		return &syntax.TArr{Elem: elemTypeArg(t.Elem)}
	}
	return elemTypeArg(t.Elem)
}

// msgOf elaborates a message type: a scalar, or 'arr(T)', an array of
// any length (the length is not part of the message type).
func (c *checker) msgOf(t syntax.TypeExpr) (Elem, bool) {
	if a, ok := t.(*syntax.TArr); ok {
		if a.Len != nil {
			throw(diag.Errorf(a.Pos, "a channel of arrays is written without the length: arr(%s)", syntax.TypeString(a.Elem)).
				Note("each message is an array of its own length; 'recv' gives it back with a fresh length"))
		}
		return c.elemOf(a.Elem), true
	}
	return c.elemOf(t), false
}

func (c *checker) chanType(t *syntax.TNamed) Ty {
	if len(t.TypeArgs) != 1 || len(t.Args) != 0 {
		errf(t.Pos, "'%s' takes one type argument, the message type: %s[int]", t.Name, t.Name)
	}
	el, arr := c.msgOf(t.TypeArgs[0])
	return TyChan{Elem: el, Arr: arr, Send: t.Name == "sender"}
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

// sendValue checks the message of a send on ch. A scalar is copied; an
// array is moved into the channel.
func (fs *fstate) sendValue(ch TyChan, e syntax.Expr) {
	vt := fs.inferWant(e, enumName(ch.Elem))
	if ch.Arr {
		if a, ok := vt.(TyArr); ok && a.Elem == ch.Elem {
			return
		}
	} else if el, ok := elemOfRT(rtOf(vt)); ok && el == ch.Elem {
		return
	}
	errf(e.Info().Pos, "cannot send %s on a channel of %s", shape(vt), ch.msgName())
}

// received is the type of a message taken from ch: a scalar or an owned
// array, with fresh indices (a length >= 0 and unknown contents).
func (fs *fstate) received(ch TyChan, display string) Ty {
	if !ch.Arr {
		return fs.elemValue(ch.Elem, display)
	}
	n := fs.fresh("len("+display+")", static.SInt)
	fs.assume(static.Bin(">=", n, static.Int(0)))
	var data static.Term
	if s, ok := dataSort(ch.Elem); ok {
		data = fs.fresh(display, s)
	}
	return TyArr{ch.Elem, n, data}
}

func (fs *fstate) chanBuiltin(e *syntax.CallE) Ty {
	fs.noGhost(e)
	switch e.Name {
	case "channel":
		// channel[T = int](cap) -> (sender[int], receiver[int])
		var msg *TyChan
		for _, sa := range e.StaticArgs {
			if sa.Name != "T" {
				errf(sa.Pos, "'channel' takes one type argument, T")
			}
			var k TyChan
			if a, ok := sa.Ty.(*syntax.TArr); ok {
				k.Elem, k.Arr = fs.c.msgOf(fs.c.resolveType(a))
			} else {
				k.Elem = fs.c.elemOf(fs.c.resolveType(fs.c.explicitTypeArg(sa)))
			}
			msg = &k
		}
		if msg == nil {
			throw(diag.Errorf(e.Pos, "say what the channel carries: channel[T = int](capacity)").
				Note("messages are int, bool, str, an enum, or arrays of those: arr(int)"))
		}
		e.StaticArgs = nil
		fs.arity(e, 1)
		n := fs.wantInt(e.Args[0], fs.infer(e.Args[0]))
		fs.prove(static.Bin(">=", n, static.Int(1)), e.Args[0].Info().Pos, "a channel's capacity must be at least 1")
		tx, rx := *msg, *msg
		tx.Send = true
		return TyTup{[]Ty{tx, rx}}
	case "send":
		fs.arity(e, 2)
		ch := fs.endpoint(e.Args[0], true, "send")
		fs.sendValue(ch, e.Args[1])
		return TyUnit{}
	case "recv":
		fs.arity(e, 1)
		ch := fs.endpoint(e.Args[0], false, "recv")
		return fs.received(ch, "recv("+describe(e.Args[0])+")")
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
	case "sleep_ms":
		fs.arity(e, 1)
		n := fs.wantInt(e.Args[0], fs.infer(e.Args[0]))
		fs.prove(static.Bin(">=", n, static.Int(0)), e.Args[0].Info().Pos, "'sleep_ms' needs a number of milliseconds >= 0")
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

// selectE checks 'select { x = recv(rx) => a, send(tx, v) => b, closed(rx) => c, after(ms) => d }'.
// The operations are evaluated first, in order: endpoints are borrowed,
// scalar messages and the timeout are computed. Then one arm runs, and
// the arms are joined like the arms of a 'match': a fresh index names
// the arm that ran, and every arm must use up the same linear values.
// An array sent by an arm is moved only if that arm runs, so the other
// arms must use it up themselves.
func (fs *fstate) selectE(e *syntax.SelectE) Ty {
	if fs.ghost {
		errf(e.Pos, "lemmas cannot wait on channels")
	}
	want := fs.want
	if len(e.Arms) == 0 {
		errf(e.Pos, "'select' needs at least one arm")
	}
	chans := make([]TyChan, len(e.Arms))
	timeout := false
	for i, arm := range e.Arms {
		op := arm.Op
		if len(op.StaticArgs) > 0 {
			errf(op.Pos, "'%s' takes no static arguments here", op.Name)
		}
		args := func(n int) {
			if len(op.Args) != n {
				errf(op.Pos, "'%s' takes %d argument(s), got %d", op.Name, n, len(op.Args))
			}
		}
		if arm.Bind != "" && op.Name != "recv" {
			errf(arm.BindPos, "only a 'recv' arm receives a value to name")
		}
		switch op.Name {
		case "recv":
			args(1)
			chans[i] = fs.endpoint(op.Args[0], false, "recv")
			if chans[i].Arr && (arm.Bind == "" || arm.Bind == "_") {
				throw(diag.Errorf(op.Pos, "the array received here must be named").
					Note("write 'a = recv(%s) => ...' and use 'a' up in the arm", describe(op.Args[0])))
			}
		case "send":
			args(2)
			chans[i] = fs.endpoint(op.Args[0], true, "send")
			if !chans[i].Arr {
				fs.sendValue(chans[i], op.Args[1])
				break
			}
			v, ok := op.Args[1].(*syntax.VarE)
			if !ok {
				throw(diag.Errorf(op.Args[1].Info().Pos, "an array sent in a 'select' must be a named array").
					Note("bind it with 'let' first: it is moved only if this arm runs"))
			}
			if a, ok := fs.borrowAny(v).(TyArr); !ok || a.Elem != chans[i].Elem {
				errf(v.Pos, "cannot send %s on a channel of %s", shape(fs.lookupBinding(v.Name).ty), chans[i].msgName())
			}
		case "closed":
			// Ready once the other side is gone for good: for a receiver,
			// no sender is left and no message is buffered; for a sender,
			// the receiver was closed. Nothing is received or sent.
			args(1)
			v, ok := op.Args[0].(*syntax.VarE)
			if !ok {
				errf(op.Args[0].Info().Pos, "'closed' needs a channel endpoint bound to a name")
			}
			if b := fs.lookupBinding(v.Name); b != nil {
				if _, ok := b.ty.(TyChan); !ok {
					errf(v.Pos, "'closed' needs a sender or a receiver, found %s", shape(b.ty))
				}
			}
			chans[i] = fs.borrowAny(v).(TyChan)
		case "after":
			args(1)
			if timeout {
				errf(op.Pos, "a 'select' has at most one 'after' arm")
			}
			timeout = true
			n := fs.wantInt(op.Args[0], fs.infer(op.Args[0]))
			fs.prove(static.Bin(">=", n, static.Int(0)), op.Args[0].Info().Pos, "a timeout needs a number of milliseconds >= 0")
		default:
			throw(diag.Errorf(op.Pos, "a 'select' arm waits on recv(rx), send(tx, v), closed(rx), closed(tx) or after(ms), not '%s'", op.Name).
				Note("for example: select { x = recv(rx) => x, closed(rx) => 0, after(100) => -1 }"))
		}
	}

	which := fs.fresh("select arm", static.SInt)
	fs.assume(static.Bin(">=", which, static.Int(0)))
	fs.assume(static.Bin("<", which, static.Int(int64(len(e.Arms)))))
	var bs []branch
	var conds []static.Term
	for i, arm := range e.Arms {
		ch := chans[i]
		cond := static.Eq(which, static.Int(int64(i)))
		conds = append(conds, cond)
		label := "the 'after' arm"
		switch arm.Op.Name {
		case "recv":
			label = fmt.Sprintf("the 'recv(%s)' arm", describe(arm.Op.Args[0]))
		case "send":
			label = fmt.Sprintf("the 'send(%s, ...)' arm", describe(arm.Op.Args[0]))
		case "closed":
			label = fmt.Sprintf("the 'closed(%s)' arm", describe(arm.Op.Args[0]))
		}
		bs = append(bs, branch{cond: cond, label: label, run: func() Ty {
			saved := fs.scope
			switch arm.Op.Name {
			case "recv":
				if arm.Bind != "" && arm.Bind != "_" {
					mark := len(fs.vars)
					fs.letBind(arm.Bind, fs.received(ch, arm.Bind), arm.BindPos, mark)
				}
			case "send":
				if ch.Arr {
					fs.infer(arm.Op.Args[1]) // moved into the channel by this arm only
				}
			}
			t := fs.inferWant(arm.Body, want)
			for s := fs.scope; s != saved; s = s.up {
				if b := s.b; b.linear() {
					if _, ok := fs.consumed[b]; !ok {
						throw(leakErr(b))
					}
				}
			}
			fs.scope = saved
			return t
		}})
	}
	tys := fs.branches(bs, "every arm must use up the same linear values")
	t := tys[len(tys)-1]
	for j := len(tys) - 2; j >= 0; j-- {
		joined := joinTy(conds[j], tys[j], t)
		if joined == nil {
			errf(e.Arms[j].Pos, "'select' arms have different types: %s and %s", shape(tys[j]), shape(t))
		}
		t = joined
	}
	return t
}
