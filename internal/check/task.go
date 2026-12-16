package check

import (
	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/syntax"
)

// Join handles. 'spawn f(args)' as an expression starts the call as a
// task, like the statement 'spawn f(args);', and gives a linear task[T]
// handle (T is f's result type); join(t) waits for the task, uses the
// handle up and gives the result. At run time a task is a one-shot
// channel of capacity 1: the spawned call sends its result and closes
// the sender, join receives and closes the receiver. A task waiting in
// join is therefore blocked on a channel, and the deadlock check counts
// it like any other.
//
// The type is a TyChan with Task set, so a handle is linear, lives in a
// 'let' or 'var', and is passed and returned like a channel endpoint;
// it takes none of the channel operations.
//
// What join knows. The spawned call is checked as an ordinary call at
// the spawn: preconditions are proved, arguments are moved or copied,
// and the result gets fresh indices with the callee's 'ensures'
// assumed about them, in terms of the arguments' values at that point.
// Those are the values the task runs with (a spawned function takes no
// borrows and there is no shared mutable state), so they are still true
// when the task ends. The handle carries that result type (Res), and
// join gives it back. Where the handle's origin is not known (a
// task[T] parameter or result, a 'var' after a loop, a join of
// branches that spawned different calls) join gives what a 'recv'
// gives: fresh indices and the type's invariant.

// taskRes is the result type of the call a task handle was made by.
type taskRes struct{ ty Ty }

// unitElem is the message of a task[unit].
var unitElem = Elem{Kind: syntax.RUnit, Name: "unit"}

// spawnExpr checks 'spawn f(args)' as a value.
func (fs *fstate) spawnExpr(e *syntax.CallE) Ty {
	if fs.ghost || fs.erased > 0 {
		errf(e.Pos, "'spawn' starts a task when the program runs; proofs cannot")
	}
	if e.Name != "" && (builtins[e.Name] || fs.c.variants[e.Name] != nil || fs.c.genVariants[e.Name] != nil || fs.c.specs[e.Name] != nil) {
		errf(e.Pos, "'spawn' runs a function of yours; '%s' is not one", e.Name)
	}
	saved := fs.spawnCall
	fs.spawnCall = e
	defer func() { fs.spawnCall = saved }()
	fs.spawning = true
	t := fs.infer(e)
	if _, bad := t.(TyErr); bad {
		return t
	}
	ch := fs.taskOf(t, e)
	ch.Res = &taskRes{t}
	return ch
}

// taskOf is the handle type for a task whose call has result type t.
func (fs *fstate) taskOf(t Ty, e *syntax.CallE) TyChan {
	switch t := t.(type) {
	case TyUnit:
		return TyChan{Elem: unitElem, Task: true}
	case TyArr:
		if t.Elem == textElem {
			return TyChan{Elem: textElem, Arr: true, Task: true}
		}
		_, dyn := syntax.DynTrait(t.Elem.Name)
		if t.Elem.Kind != syntax.RRec && !dyn && !fs.c.linElem(t.Elem) { // what a channel of arrays carries
			return TyChan{Elem: t.Elem, Arr: true, Task: true}
		}
	case TyRec:
		return TyChan{Elem: Elem{Kind: syntax.RRec, Name: t.Name}, Lin: true, Task: true}
	case TyEnum:
		if _, dyn := syntax.DynTrait(t.Name); !dyn {
			return TyChan{Elem: Elem{Kind: syntax.REnum, Name: t.Name}, Lin: t.Lin, Task: true}
		}
	case TyFn:
		return TyChan{Elem: Elem{Kind: syntax.RFn, Name: t.key}, Lin: t.lin(), Task: true}
	case TyTup: // what a channel of tuples carries (tuparr.go)
		if el, ok := elemOfTy(t); ok && fs.c.msgTupOK(el) {
			return TyChan{Elem: el, Lin: fs.c.tupLinElem(el), Task: true}
		}
	case TyInt, TyBool, TyStr, TyFloat, TyU64, TyI128:
		if el, ok := elemOfTy(t); ok {
			return TyChan{Elem: el, Task: true}
		}
	}
	throw(diag.Errorf(e.Pos, "a task cannot return %s in this version", shape(t)).
		Note("a task's result is what a channel carries (a scalar, an enum, an array of scalars, a text, a record, a linear enum or a tuple of those) or unit"))
	return TyChan{}
}

// taskType elaborates task[T] in a type: T is unit or a message type.
func (c *checker) taskType(t *syntax.TNamed) Ty {
	if len(t.TypeArgs) != 1 || len(t.Args) > 0 {
		throw(diag.Errorf(t.Pos, "'task' takes one type argument, the result type: task[int], task[unit]").
			Note("a task[T] is the handle of 'spawn f(x)' for an f that returns T"))
	}
	if _, ok := t.TypeArgs[0].(*syntax.TUnit); ok {
		return TyChan{Elem: unitElem, Task: true}
	}
	ch := c.msgOf(t.TypeArgs[0])
	ch.Task = true
	return ch
}

// taskBuiltin checks join(t) and yield_now().
func (fs *fstate) taskBuiltin(e *syntax.CallE) Ty {
	fs.noGhost(e)
	if fs.erased > 0 {
		errf(e.Pos, "'%s' runs when the program runs; proofs cannot call it", e.Name)
	}
	switch e.Name {
	case "join":
		fs.arity(e, 1)
		t := fs.infer(e.Args[0])
		if _, bad := t.(TyErr); bad {
			return t
		}
		ch, ok := t.(TyChan)
		if !ok || !ch.Task {
			throw(diag.Errorf(e.Args[0].Info().Pos, "'join' takes a task handle, found %s", shape(t)).
				Note("a handle comes from 'let t = spawn f(x);'"))
		}
		if ch.Res != nil {
			return ch.Res.ty
		}
		if ch.Elem == unitElem {
			return TyUnit{}
		}
		return fs.received(ch, "join("+describe(e.Args[0])+")")
	case "yield_now":
		fs.arity(e, 0)
		return TyUnit{}
	}
	panic("check: unknown task built-in " + e.Name)
}
