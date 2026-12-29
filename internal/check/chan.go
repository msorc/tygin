package check

import (
	"fmt"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Green threads: 'spawn f(x)' runs a call as a new task, and tasks talk
// over channels. Both channel endpoints are linear, and a spawned call
// may take no borrows, so every array or record a task touches is owned
// by that task alone: there is no shared mutable state, hence no data
// races. Messages are scalars (int, bool, str, enums), which are copied,
// or linear values, which are moved: arrays of scalars and texts
// ('sender[arr(int)]', 'sender[text]'), records ('sender[part]') and
// linear enums ('sender[list]'). send consumes the value and recv gives
// an owned one with fresh indices: an array of some length, a record or
// enum with "some indices" and its invariant.
//
// A counted channel, channel[T = int, n = k](cap), gives endpoints with
// an index: sender[int](k) owes exactly k sends and receiver[int](k) may
// receive k messages. Every operation proves the count allows it and
// rebinds the endpoint to its new count in place (like an array's
// contents after a write), so 'let' is enough and loops havoc it. A
// sender may close only at count 0, so the n messages a receiver is
// promised are all sent unless a task never gets that far: a 'recv' on
// a counted receiver never finds the channel empty with no sender left.

// TyChan is one end of a channel of Elem values, or of arrays of Elem
// when Arr is set. Elem may also be a record (Kind RRec) or a linear
// enum, which only channels hold (arrays cannot): then Lin is set.
type TyChan struct {
	Elem Elem
	Arr  bool
	Lin  bool // messages are records or linear enums, moved like arrays
	Send bool // sender[T] if true, receiver[T] otherwise
	// Count is the number of messages a counted endpoint has left: a
	// sender owes exactly that many sends, a receiver may receive that
	// many. It is nil for an uncounted endpoint.
	Count static.Term
	// Task marks a task[T] handle (task.go): the receiving end of a
	// one-shot channel that the spawned call sends its result on. It
	// takes no channel operations; join(t) receives and closes it. Elem
	// is unitElem for a task[unit]. Res is the spawned call's result
	// type, with what its 'ensures' says assumed, while the handle is
	// the one 'spawn' made; nil once that is not known (a parameter,
	// a var after a loop, a join of branches).
	Task bool
	Res  *taskRes
}

// moves reports whether messages are moved (arrays, texts, records,
// linear enums) rather than copied (scalars).
func (t TyChan) moves() bool { return t.Arr || t.Lin }

// msgKind names what kind of value a moved message is, for errors.
func (t TyChan) msgKind() string {
	switch {
	case t.Arr && t.Elem == textElem:
		return "text"
	case t.Arr:
		return "array"
	case t.Elem.Kind == syntax.RRec:
		return "record"
	case t.Elem.Kind == syntax.RFn:
		return "function value"
	}
	return "enum"
}

func (t TyChan) msgName() string {
	if t.Elem == unitElem {
		return "unit"
	}
	if t.Arr && t.Elem == textElem {
		return "text"
	}
	if t.Arr {
		return "arr(" + elemName(t.Elem) + ")"
	}
	return elemName(t.Elem)
}

// base is the type without its count: sender[int].
func (t TyChan) base() string {
	if t.Task {
		return "task[" + t.msgName() + "]"
	}
	if t.Send {
		return "sender[" + t.msgName() + "]"
	}
	return "receiver[" + t.msgName() + "]"
}

func (t TyChan) String() string {
	if t.Count != nil {
		return t.base() + "(" + t.Count.String() + ")"
	}
	return t.base()
}

// shape names the type without its count.
func (t TyChan) shape() string {
	if t.Count != nil {
		return t.base() + "(_)"
	}
	return t.base()
}

// sameChan reports whether two endpoint types agree up to their counts.
// Counted and uncounted endpoints never mix: an uncounted sender may
// close with messages still owed.
func sameChan(a, b TyChan) bool {
	return a.Elem == b.Elem && a.Arr == b.Arr && a.Send == b.Send && a.Task == b.Task && (a.Count == nil) == (b.Count == nil)
}

// msgRT is the runtime type of one message.
func (t TyChan) msgRT() *syntax.RType {
	if t.Elem == unitElem {
		return &syntax.RType{Kind: syntax.RUnit}
	}
	el := elemRT(t.Elem)
	if t.Arr {
		return &syntax.RType{Kind: syntax.RArr, Elem: el}
	}
	return el
}

func msgTypeArg(t TyChan) syntax.TypeExpr {
	if t.Arr && t.Elem == textElem {
		return &syntax.TNamed{Name: "text"}
	}
	if t.Arr {
		return &syntax.TArr{Elem: elemTypeArg(t.Elem)}
	}
	return elemTypeArg(t.Elem)
}

// msgOf elaborates a message type: a scalar, 'arr(T)', an array of any
// length (the length is not part of the message type), a text, or a
// record or linear enum written without its indices.
func (c *checker) msgOf(t syntax.TypeExpr) TyChan {
	if a, ok := t.(*syntax.TArr); ok {
		if a.Len != nil {
			throw(diag.Errorf(a.Pos, "a channel of arrays is written without the length: arr(%s)", syntax.TypeString(a.Elem)).
				Note("each message is an array of its own length; 'recv' gives it back with a fresh length"))
		}
		return TyChan{Elem: c.elemOf(a.Elem), Arr: true}
	}
	if isTextType(t) { // text.go: a text is moved like an array
		return TyChan{Elem: textElem, Arr: true}
	}
	if f, ok := t.(*syntax.TFn); ok { // copied, or moved if linear
		ft := c.fnType(f)
		return TyChan{Elem: Elem{Kind: syntax.RFn, Name: ft.key}, Lin: ft.lin()}
	}
	if tt, ok := t.(*syntax.TTuple); ok { // moved whole, linear if a part is (tuparr.go)
		c.msgTupParts(tt)
		el := c.tupElemOf(tt)
		return TyChan{Elem: el, Lin: c.tupLinElem(el)}
	}
	if n, ok := t.(*syntax.TNamed); ok && syntax.IsDyn(n.Name) {
		throw(diag.Errorf(n.Pos, "channels cannot carry '%s' values in this version", n.Name).
			Note("messages are int, bool, str, enums, arrays of those (arr(int)), texts, records, tuples, function values and linear enums"))
	}
	if n, ok := t.(*syntax.TNamed); ok {
		_, isRec := c.recs.get(n.Name)
		ed, isEnum := c.enums.get(n.Name)
		if isRec || (isEnum && ed.Linear) {
			what := "record"
			if !isRec {
				what = "enum"
			}
			if len(n.Args) > 0 {
				throw(diag.Errorf(n.Pos, "a channel of the %s '%s' is written without its indices: %s", what, n.Name, n.Name).
					Note("each message has indices of its own: 'recv' gives it back with fresh ones and the %s's invariant", what))
			}
			if isRec {
				return TyChan{Elem: Elem{Kind: syntax.RRec, Name: n.Name}, Lin: true}
			}
			return TyChan{Elem: Elem{Kind: syntax.REnum, Name: n.Name}, Lin: true}
		}
		switch {
		case isHandleName(n.Name) || n.Name == "sender" || n.Name == "receiver" || n.Name == "task" || c.externs[n.Name] != nil:
			throw(diag.Errorf(n.Pos, "channels cannot carry %s", syntax.TypeString(n)).
				Note("messages are int, bool, str, enums, arrays of those (arr(int)), texts, records, tuples, function values and linear enums"))
		case !isEnum && c.declared[n.Name] == "":
			errf(n.Pos, "unknown type '%s'", n.Name)
		}
	}
	return TyChan{Elem: c.elemOf(t)}
}

// chanType elaborates sender[T] or receiver[T], or a counted endpoint
// sender[T](k) whose count is an index expression (unbound names in it
// are introduced by implicit, as for arr(int, n)). Written without the
// count, an endpoint is uncounted, not "some count".
func (c *checker) chanType(t *syntax.TNamed, look lookupFn, implicit implicitFn) Ty {
	if len(t.TypeArgs) != 1 || len(t.Args) > 1 {
		throw(diag.Errorf(t.Pos, "'%s' takes one type argument, the message type, and optionally a count: %s[int] or %s[int](k)", t.Name, t.Name, t.Name).
			Note("a counted %s[int](k) has exactly k messages left", t.Name))
	}
	ch := c.msgOf(t.TypeArgs[0])
	ch.Send = t.Name == "sender"
	if len(t.Args) == 1 {
		if look == nil {
			errf(t.Pos, "a counted endpoint type is not allowed here")
		}
		ch.Count = convAt(t.Args[0], look, implicit, static.SInt)
	}
	return ch
}

// endpoint borrows a channel endpoint argument of the right direction.
// It also returns the binding, whose count an operation changes.
func (fs *fstate) endpoint(e syntax.Expr, send bool, fn string) (TyChan, *binding) {
	v, ok := e.(*syntax.VarE)
	if !ok {
		errf(e.Info().Pos, "'%s' needs a channel endpoint bound to a name", fn)
	}
	t, ok := fs.borrowAny(e).(TyChan)
	if ok && t.Task {
		throw(diag.Errorf(e.Info().Pos, "'%s' needs a channel endpoint, but '%s' is a %s", fn, v.Name, t).
			Note("a task takes no channel operations: join(%s) waits for its result and uses it up", v.Name))
	}
	if !ok || t.Send != send {
		want := "a receiver"
		if send {
			want = "a sender"
		}
		errf(e.Info().Pos, "'%s' needs %s, found %s", fn, want, shape(fs.lookupBinding(v.Name).ty))
	}
	return t, fs.lookupBinding(v.Name)
}

// setCount gives a counted endpoint its count after an operation, as a
// fresh variable 'len(tx)'. The binding stays alive: like an array
// after a write, the same name now has a new index.
func (fs *fstate) setCount(b *binding, count static.Term) {
	ch := b.ty.(TyChan)
	nv := fs.fresh("len("+b.name+")", static.SInt)
	fs.assume(static.Eq(nv, count))
	ch.Count = nv
	b.ty = ch
}

// countNotes explain a count that may not allow an operation.
func (fs *fstate) countNotes(name string, ch TyChan) []string {
	what := "it may receive exactly as many messages as its senders owe"
	if ch.Send {
		what = "it must send exactly that many before it is closed"
	}
	notes := []string{fmt.Sprintf("'%s' is a counted %s: len(%s) is the number of messages it has left, and %s", name, ch.base(), name, what)}
	if fs.loop != nil {
		notes = append(notes, fmt.Sprintf("a loop forgets len(%s) unless its invariant states it, e.g. 'invariant len(%s) == n - i'", name, name))
	}
	return notes
}

// countOne proves a counted endpoint has a message left for one send or
// recv, and decrements its count. An uncounted endpoint is unchanged.
func (fs *fstate) countOne(b *binding, pos diag.Pos, op string) {
	ch, ok := b.ty.(TyChan)
	if !ok || ch.Count == nil {
		return
	}
	verb := "receive"
	if ch.Send {
		verb = "send"
	}
	if !fs.prove(static.Bin(">", ch.Count, static.Int(0)), pos,
		fmt.Sprintf("%s on '%s', which may have no message left to %s", op, b.name, verb), fs.countNotes(b.name, ch)...) {
		fs.poisonCount(b)
		return
	}
	fs.setCount(b, static.Bin("-", ch.Count, static.Int(1)))
}

// poisonCount forgets the count of an endpoint after an operation whose
// count was wrong (reported already), so 'close' does not report it again.
func (fs *fstate) poisonCount(b *binding) {
	ch := b.ty.(TyChan)
	ch.Count = fs.poisonVar(static.SInt)
	b.ty = ch
}

// chanLen checks len(tx) on a channel endpoint: the count of a counted
// one, in erased code only ('assert'), since the running program keeps
// no count. ok is false when e is not an endpoint.
func (fs *fstate) chanLen(e syntax.Expr) (Ty, bool) {
	v, ok := e.(*syntax.VarE)
	if !ok {
		return nil, false
	}
	b := fs.lookupBinding(v.Name)
	if b == nil {
		return nil, false
	}
	ch, isChan := b.ty.(TyChan)
	if !isChan || ch.Task {
		return nil, false
	}
	if ch.Count == nil || (fs.erased == 0 && !fs.ghost) {
		throw(diag.Errorf(v.Pos, "len(%s) is the number of messages a counted endpoint has left, which is known only statically", v.Name).
			Note("use it in invariants, 'assert', 'requires' and 'ensures' of a counted endpoint; the running program keeps no count"))
	}
	fs.use(v) // still alive
	return TyInt{Idx: ch.Count}, true
}

// chanOpTarget names the endpoint whose count a channel operation may
// change ('send', 'recv' or 'clone' on a named endpoint), for loops.
func chanOpTarget(x *syntax.CallE) string {
	switch x.Name {
	case "send", "recv", "clone":
		if len(x.Args) > 0 {
			if v, ok := x.Args[0].(*syntax.VarE); ok {
				return v.Name
			}
		}
	}
	return ""
}

// sendValue checks the message of a send on ch. A scalar is copied; an
// array, record or linear enum is moved into the channel.
func (fs *fstate) sendValue(ch TyChan, e syntax.Expr) {
	want := expect{name: enumName(ch.Elem)}
	if !ch.Arr {
		want = fs.wantElem(ch.Elem)
	}
	vt := fs.inferExpect(e, want)
	// A u8, i32, ... message (fixed.go), or a u64 or an i128, which a
	// constant int fits.
	if !ch.Arr && (fixedElem(ch.Elem) != "" || ch.Elem == u64Elem || ch.Elem == i128Elem) {
		if !fs.fitsElem(vt, ch.Elem, nil, e.Info().Pos, "the message") {
			errf(e.Info().Pos, "cannot send %s on a channel of %s", shape(vt), ch.msgName())
		}
		return
	}
	if !msgFits(ch, vt) {
		errf(e.Info().Pos, "cannot send %s on a channel of %s", shape(vt), ch.msgName())
	}
}

// msgFits reports whether a value of type vt is a message of ch.
func msgFits(ch TyChan, vt Ty) bool {
	switch {
	case ch.Arr:
		a, ok := vt.(TyArr)
		return ok && a.Elem == ch.Elem
	case ch.Elem.Kind == syntax.RRec:
		r, ok := vt.(TyRec)
		return ok && r.Name == ch.Elem.Name
	}
	el, ok := elemOfTy(vt)
	return ok && el == ch.Elem
}

// received is the type of a message taken from ch: a scalar or an owned
// array, record or enum, with fresh indices (a length >= 0 and unknown
// contents; a record's or enum's indices with its invariant, and fresh
// contents for the arrays inside a record).
func (fs *fstate) received(ch TyChan, display string) Ty {
	if ch.Elem.Kind == syntax.RRec {
		return fs.elemValue(ch.Elem, display)
	}
	if !ch.Arr {
		return fs.elemValue(ch.Elem, display) // a linear enum gets fresh indices too
	}
	n := fs.fresh("len("+display+")", static.SInt)
	fs.assume(static.Bin(">=", n, static.Int(0)))
	var data static.Term
	if s, ok := fs.c.dataSort(ch.Elem); ok {
		data = fs.fresh(display, s)
	}
	return TyArr{ch.Elem, n, data}
}

func (fs *fstate) chanBuiltin(e *syntax.CallE) Ty {
	fs.noGhost(e)
	switch e.Name {
	case "channel":
		// channel[T = int](cap) -> (sender[int], receiver[int])
		// channel[T = int, n = k](cap) -> (sender[int](k), receiver[int](k))
		var msg *TyChan
		var count static.Term
		for _, sa := range e.StaticArgs {
			if sa.Name == "n" {
				if sa.Val == nil {
					errf(sa.Pos, "'n' is the number of messages the channel carries, like n = 10")
				}
				count = conv(sa.Val, fs.look, nil)
				wantSort(sa.Val, count, static.SInt)
				fs.prove(static.Bin(">=", count, static.Int(0)), sa.Val.Info().Pos, "a counted channel carries n >= 0 messages")
				continue
			}
			if sa.Name != "T" {
				errf(sa.Pos, "'channel' takes a type argument T and, for a counted channel, the number of messages n")
			}
			var k TyChan
			if a, ok := sa.Ty.(*syntax.TArr); ok {
				k = fs.c.msgOf(fs.c.resolveType(a))
			} else if textTypeArg(sa) { // text.go
				k = TyChan{Elem: textElem, Arr: true}
			} else if n, ok := sa.Ty.(*syntax.TNamed); ok && len(n.Args) > 0 {
				k = fs.c.msgOf(fs.c.resolveType(n)) // an indexed record or enum: rejected
			} else {
				k = fs.c.msgOf(fs.c.resolveType(fs.c.elemTypeArgOf(sa)))
			}
			msg = &k
		}
		if msg == nil {
			throw(diag.Errorf(e.Pos, "say what the channel carries: channel[T = int](capacity)").
				Note("messages are int, bool, str, an enum, arrays of those (arr(int)), texts, records, tuples, function values or linear enums"))
		}
		e.StaticArgs = nil
		fs.arity(e, 1)
		n := fs.wantInt(e.Args[0], fs.infer(e.Args[0]))
		fs.prove(static.Bin(">=", n, static.Int(1)), e.Args[0].Info().Pos, "a channel's capacity must be at least 1")
		tx, rx := *msg, *msg
		tx.Send = true
		tx.Count, rx.Count = count, count
		return TyTup{[]Ty{tx, rx}}
	case "send":
		fs.arity(e, 2)
		ch, b := fs.endpoint(e.Args[0], true, "send")
		fs.sendValue(ch, e.Args[1])
		fs.countOne(b, e.Pos, "send")
		return TyUnit{}
	case "recv":
		fs.arity(e, 1)
		ch, b := fs.endpoint(e.Args[0], false, "recv")
		fs.countOne(b, e.Pos, "recv")
		return fs.received(ch, "recv("+describe(e.Args[0])+")")
	case "clone":
		// clone(tx) for an uncounted sender; clone[n = j](tx) splits a
		// counted one: the clone owes j of its messages, tx the rest.
		sargs := e.StaticArgs
		e.StaticArgs = nil
		fs.arity(e, 1)
		ch, b := fs.endpoint(e.Args[0], true, "clone")
		if ch.Count == nil {
			if len(sargs) > 0 {
				errf(sargs[0].Pos, "'%s' is an uncounted sender, so its clone takes no count", describe(e.Args[0]))
			}
			return ch
		}
		name := b.name
		if len(sargs) != 1 || sargs[0].Name != "n" || sargs[0].Val == nil {
			throw(diag.Errorf(e.Pos, "say how many of the messages '%s' owes the clone takes over: clone[n = j](%s)", name, name).
				Note("'%s' is a counted %s and keeps the rest; j may be 0", name, ch.base()))
		}
		j := conv(sargs[0].Val, fs.look, nil)
		wantSort(sargs[0].Val, j, static.SInt)
		if fs.prove(static.And(static.Bin(">=", j, static.Int(0)), static.Bin("<=", j, ch.Count)), sargs[0].Val.Info().Pos,
			fmt.Sprintf("'clone' may split off more messages than '%s' has left", name),
			append([]string{fmt.Sprintf("clone[n = j](%s) needs 0 <= j <= len(%s); '%s' keeps len(%s) - j", name, name, name, name)}, fs.countNotes(name, ch)...)...) {
			fs.setCount(b, static.Bin("-", ch.Count, j))
		} else {
			fs.poisonCount(b)
		}
		out := ch
		out.Count = j
		return out
	case "close":
		fs.arity(e, 1)
		t := fs.infer(e.Args[0])
		ch, ok := t.(TyChan)
		if !ok {
			errf(e.Args[0].Info().Pos, "'close' takes a sender or receiver, found %s", shape(t))
		}
		if ch.Task {
			throw(diag.Errorf(e.Args[0].Info().Pos, "a task is not closed: '%s' is a %s", describe(e.Args[0]), ch).
				Note("join(%s) waits for the task's result and uses the handle up", describe(e.Args[0])))
		}
		if ch.Send && ch.Count != nil {
			// A receiver may stop early (later sends are dropped), but a
			// sender must deliver what it owes: that is what makes every
			// 'recv' of a counted receiver find a message or a sender.
			name := describe(e.Args[0])
			fs.prove(static.Eq(ch.Count, static.Int(0)), e.Args[0].Info().Pos,
				fmt.Sprintf("'%s' may still owe messages when it is closed", name),
				fmt.Sprintf("a counted sender must send exactly its count before 'close': len(%s) must be 0 here", name))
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
	if e.Kind == syntax.REnum || e.Kind == syntax.RFn { // a closure sent gets the message type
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
		throw(diag.Errorf(s.Call.Pos, "a spawned function must return nothing, but '%s' returns %s, which this 'spawn' statement would lose", s.Call.Name, shape(t)).
			Note("keep a handle and take the result later: 'let t = spawn %s(...);', then 'join(t)'", s.Call.Name))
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
	want := fs.expected()
	if len(e.Arms) == 0 {
		errf(e.Pos, "'select' needs at least one arm")
	}
	chans := make([]TyChan, len(e.Arms))
	ends := make([]*binding, len(e.Arms))
	badCount := make([]bool, len(e.Arms)) // a send arm whose count failed (reported)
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
			chans[i], ends[i] = fs.endpoint(op.Args[0], false, "recv")
			if chans[i].moves() && (arm.Bind == "" || arm.Bind == "_") {
				throw(diag.Errorf(op.Pos, "the %s received here must be named", chans[i].msgKind()).
					Note("write 'a = recv(%s) => ...' and use 'a' up in the arm", describe(op.Args[0])))
			}
		case "send":
			args(2)
			chans[i], ends[i] = fs.endpoint(op.Args[0], true, "send")
			if ch := chans[i]; ch.Count != nil {
				// The message goes out if this arm runs, so the sender
				// must have one left whichever arm runs.
				name := ends[i].name
				badCount[i] = !fs.prove(static.Bin(">", ch.Count, static.Int(0)), op.Pos,
					fmt.Sprintf("a 'send' arm on '%s', which may have no message left to send", name), fs.countNotes(name, ch)...)
			}
			if !chans[i].moves() {
				fs.sendValue(chans[i], op.Args[1])
				break
			}
			v, ok := op.Args[1].(*syntax.VarE)
			if !ok {
				throw(diag.Errorf(op.Args[1].Info().Pos, "the %s sent in a 'select' must be bound to a name", chans[i].msgKind()).
					Note("bind it with 'let' first: it is moved only if this arm runs"))
			}
			if !msgFits(chans[i], fs.borrowAny(v)) {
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
			ends[i] = fs.lookupBinding(v.Name)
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
		bs = append(bs, branch{cond: cond, label: label, path: fmt.Sprintf("through %s of the select on line %d", label, arm.Pos.Line), body: arm.Body, run: func(want expect) Ty {
			saved := fs.scope
			b := ends[i] // nil for 'after'
			var cur TyChan
			if b != nil {
				cur, _ = b.ty.(TyChan)
			}
			switch arm.Op.Name {
			case "recv":
				if cur.Count != nil {
					// A message came, so one was sent, so the count (what
					// was promised minus what was received) was > 0.
					fs.assume(static.Bin(">", cur.Count, static.Int(0)))
					fs.setCount(b, static.Bin("-", cur.Count, static.Int(1)))
				}
				if arm.Bind != "" && arm.Bind != "_" {
					mark := len(fs.vars)
					fs.letBind(arm.Bind, fs.received(ch, arm.Bind), arm.BindPos, mark)
				}
			case "send":
				if cur.Count != nil && badCount[i] {
					fs.poisonCount(b)
				} else if cur.Count != nil {
					fs.setCount(b, static.Bin("-", cur.Count, static.Int(1)))
				}
				if ch.moves() {
					fs.infer(arm.Op.Args[1]) // moved into the channel by this arm only
				}
			case "closed":
				if !cur.Send && cur.Count != nil {
					// Every sender closed, each at count 0, so all n
					// messages were sent; none is left, so all were taken.
					fs.assume(static.Eq(cur.Count, static.Int(0)))
				}
			}
			t := fs.inferExpect(arm.Body, want)
			for s := fs.scope; s != saved && fs.dead == alive; s = s.up {
				if b := s.b; b.linear() {
					if _, ok := fs.consumed[b]; !ok {
						throw(fs.c.archLinear(leakErr(b), b.ty))
					}
				}
			}
			fs.scope = saved
			return t
		}})
	}
	tys, dead := fs.branches(bs, want, "every arm must use up the same linear values")
	bodies := make([]syntax.Expr, len(e.Arms))
	for i, arm := range e.Arms {
		bodies[i] = arm.Body
	}
	t, bad := joinArms(conds, tys, dead, bodies)
	if t == nil {
		errf(e.Arms[bad].Pos, "'select' arms have different types: %s and %s", shape(tys[bad]), shape(tys[bad+1]))
	}
	return t
}
