package check

// Owned texts and files.
//
// A text(n) is an owned, immutable byte string of length n. It is an
// array of bytes (TyArr with Elem RByte), so it is linear, borrowed with
// '&text(n)', held in 'var's, records and payloads, and sent over
// channels exactly like an array; its contents are tracked as an int
// array whose elements are in 0..255. A str stays what it was: a
// copyable literal.
//
// A file is a linear handle (TyFile) that must be closed. Operations
// that can fail return enums the program has to match on: open_read and
// open_write (open_append, open_update, open_new) give 'opened', read_line and read_line_from give 'line',
// parse_int gives 'maybe_int'. These enums are declared in Tygin source
// (textPrelude) and added to a program that uses them.

import (
	"fmt"
	"sort"
	"strconv"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// textElem is the element of a text.
var textElem = Elem{Kind: syntax.RByte}

// TyFile is an open file, or a socket (net.go): linear, borrowed by
// reads and writes, used up by close_file (close_conn, close_listener).
// Kind is "" for a file, "conn" for a TCP connection, "listener" for
// a listening TCP socket, "udp" for a UDP socket and "process" for a
// child process (process.go); all are a tl_file in C.
type TyFile struct{ Kind string }

func (TyFile) isTy() {}

// Name is the type's name: file, conn, listener or udp.
func (t TyFile) Name() string {
	if t.Kind == "" {
		return "file"
	}
	return t.Kind
}

// handleNames are the built-in handle types and their TyFile kinds.
var handleNames = map[string]string{"file": "", "conn": "conn", "listener": "listener", "udp": "udp", "process": "process"}

// isHandleName tells whether name is file, conn, listener, udp or process.
func isHandleName(name string) bool {
	_, ok := handleNames[name]
	return ok
}

// sameHandle tells whether got is the handle type want.
func sameHandle(want TyFile, got Ty) bool {
	g, ok := got.(TyFile)
	return ok && g.Kind == want.Kind
}

func isText(t Ty) bool {
	a, ok := t.(TyArr)
	return ok && a.Elem.Kind == syntax.RByte
}

// isTextType tells whether t is the type 'text' (without a length), as
// a message type: sender[text].
func isTextType(t syntax.TypeExpr) bool {
	n, ok := t.(*syntax.TNamed)
	return ok && n.Name == "text" && len(n.Args) == 0 && len(n.TypeArgs) == 0
}

// textTypeArg tells whether a type argument is 'text': channel[T = text].
func textTypeArg(sa syntax.StaticArg) bool {
	if sa.Ty != nil {
		return isTextType(sa.Ty)
	}
	v, ok := sa.Val.(*syntax.VarE)
	return ok && v.Name == "text"
}

var textBuiltins = map[string]bool{
	"text_of": true, "concat": true, "append_text": true, "append_byte": true, "slice": true,
	"byte_at": true, "text_eq": true, "text_cmp": true, "int_to_text": true, "parse_int": true,
	"parse_u64": true, "u64_to_text": true, "read_line": true, "open_read": true, "open_write": true, "open_append": true, "open_update": true, "open_new": true, "read_line_from": true,
	"write_text": true, "close_file": true, "remove_file": true, "process_id": true,
	"arg_count": true, "arg": true, "get_env": true, syntax.FmtName: true,
}

func init() {
	for n := range textBuiltins {
		builtins[n] = true
	}
}

// textType elaborates 'text(n)', 'text' (some length) and 'file'.
func (c *checker) textType(t *syntax.TNamed, look lookupFn, implicit implicitFn, bare bareFn) Ty {
	if len(t.TypeArgs) > 0 {
		errf(t.Pos, "'%s' takes no type arguments", t.Name)
	}
	if kind, ok := handleNames[t.Name]; ok {
		if len(t.Args) > 0 {
			errf(t.Pos, "'%s' has no indices", t.Name)
		}
		return TyFile{Kind: kind}
	}
	var n static.Term
	switch {
	case len(t.Args) > 1:
		errf(t.Pos, "'text' takes one index, its length: text(n)")
	case len(t.Args) == 1:
		n = convAt(t.Args[0], look, implicit, static.SInt)
	case bare != nil:
		n = bare("len", static.SInt)
	default:
		errf(t.Pos, "write the length of this text: text(n)")
	}
	var data static.Term
	if bare != nil {
		data = bare("text", static.SArrInt)
	}
	return TyArr{textElem, n, data}
}

// textSym is what a text or file parameter or result names in
// 'requires' and 'ensures': len(t) and t[i] work as for arrays.
func textSym(t Ty) sym {
	if a, ok := t.(TyArr); ok {
		return sym{arrLen: a.Len, arrData: a.Data}
	}
	if f, ok := t.(TyFile); ok {
		return sym{other: article(f.Name()) + " " + f.Name()}
	}
	return sym{other: "a file"}
}

// textLeak explains a text or file that is never used up (nil for
// other types).
func textLeak(b *binding) *diag.Error {
	if isText(b.ty) {
		return diag.Errorf(b.pos, "text '%s' is never freed", b.name).
			Note("texts are linear: call free(%s), return it, or pass it on before it goes out of scope", b.name)
	}
	if f, ok := b.ty.(TyFile); ok && f.Kind == "process" {
		return diag.Errorf(b.pos, "process '%s' is never waited for", b.name).
			Note("child processes are linear: call wait_process(%s), return it, or pass it on before it goes out of scope", b.name)
	}
	if f, ok := b.ty.(TyFile); ok {
		closer := map[string]string{"": "close_file", "conn": "close_conn", "listener": "close_listener", "udp": "close_udp"}[f.Kind]
		what := map[string]string{"": "files", "conn": "connections", "listener": "listeners", "udp": "UDP sockets"}[f.Kind]
		return diag.Errorf(b.pos, "%s '%s' is never closed", f.Name(), b.name).
			Note("%s are linear: call %s(%s), return it, or pass it on before it goes out of scope", what, closer, b.name)
	}
	return nil
}

// textByte is the type of byte i of a: its contents at i, in 0..255.
func (fs *fstate) textByte(a TyArr, i static.Term) Ty {
	var v static.Term
	if a.Data != nil {
		v = static.Select(a.Data, i)
	} else {
		v = fs.fresh("byte", static.SInt)
	}
	fs.assume(static.Bin(">=", v, static.Int(0)))
	fs.assume(static.Bin("<=", v, static.Int(255)))
	return TyInt{Idx: v}
}

// newText is a new owned text of length n (fresh if nil) with the given
// contents (fresh if nil).
func (fs *fstate) newText(n, data static.Term) TyArr {
	if n == nil {
		v := fs.fresh("len", static.SInt)
		fs.assume(static.Bin(">=", v, static.Int(0)))
		n = v
	}
	if data == nil {
		data = fs.fresh("text", static.SArrInt)
	}
	return TyArr{textElem, n, data}
}

// argcVar is the number of command-line arguments, program name
// included: one unknown value, shared by every call of arg_count.
var argcVar = &static.Var{ID: "argc", Display: "arg_count()", S: static.SInt}

// maxLiteralFacts bounds the bytes of a literal that text_of states as
// contents; longer literals give their length only.
const maxLiteralFacts = 256

// printArg infers the argument of print or of a call that takes a str
// or a text: a text variable or field is borrowed, not moved.
func (fs *fstate) printArg(e syntax.Expr) Ty { return fs.placeArg(e) }

// outArg infers an argument that is written out (print, write_text,
// send_to): printArg, but a text that a call returns (f"...",
// bytes_to_text(b)) may be passed as it is. Nobody else can own it, so
// the generated C frees it after the call (cgen.isTempText).
func (fs *fstate) outArg(e syntax.Expr) Ty { return fs.placeOrText(e, true) }

// fmtText checks an interpolated text f"...": each hole is an int, bool,
// float, str, a borrowed text or a simple enum. The result is a new
// owned text of unknown length.
func (fs *fstate) fmtText(e *syntax.CallE) Ty {
	k := 0
	for _, part := range e.Fmt {
		if !part.Hole {
			continue
		}
		arg := e.Args[k]
		k++
		t := fs.printArg(arg) // a text variable or field is borrowed
		pos := arg.Info().Pos
		switch t := t.(type) {
		case TyInt, TyBool, TyStr, TyErr, TyU64, TyI128:
		case TyFloat:
		case TyArr:
			if t.Elem.Kind != syntax.RByte {
				throw(diag.Errorf(pos, "an f-text cannot show %s", shape(t)).Note("holes take int, bool, float, str, text, a record or an enum"))
			}
		case TyEnum:
			if arch := fs.c.archOf(t); arch != nil {
				fs.needCap(arch, "Show", pos, "an f-text")
			} else if !fs.c.enums.at(t.Name).Simple {
				fs.needStruct(t, "Show", pos, "an f-text")
			}
		case TyRec, TyTup:
			fs.needStruct(t, "Show", pos, "an f-text")
		default:
			throw(diag.Errorf(pos, "an f-text cannot show %s", shape(t)).Note("holes take int, bool, float, str, text, a record or an enum"))
		}
		if strings.Contains(part.Spec, ".") {
			if _, ok := t.(TyFloat); !ok && !hasErr(t) {
				errf(pos, "a precision like ':%s' applies only to floats, not %s", part.Spec, shape(t))
			}
			if p, _ := strconv.Atoi(part.Spec[strings.Index(part.Spec, ".")+1:]); p > 100 {
				errf(pos, "the precision of ':%s' is too large (at most 100)", part.Spec)
			}
		}
		if w := strings.TrimPrefix(strings.SplitN(part.Spec, ".", 2)[0], "<"); len(w) > 6 {
			errf(pos, "the width of ':%s' is too large", part.Spec)
		}
	}
	return fs.newText(nil, nil)
}

// strOrTextOut is strOrText for an argument that is written out (outArg).
func (fs *fstate) strOrTextOut(e syntax.Expr, fn string) {
	fs.wantStrOrText(e, fs.outArg(e), fn)
}

// textRef borrows a text argument of fn.
func (fs *fstate) textRef(e syntax.Expr, fn string) TyArr {
	notText := func(what string) {
		throw(diag.Errorf(e.Info().Pos, "'%s' expects a text, found %s", fn, what).
			Note("%s", fs.strAsText(e)))
	}
	switch x := e.(type) {
	case *syntax.StrE:
		notText("a str literal")
	case *syntax.VarE:
		if b := fs.lookupBinding(x.Name); b != nil {
			if _, isStr := b.ty.(TyStr); isStr {
				notText("the str '" + x.Name + "'")
			}
		}
	}
	t := fs.borrowAny(e)
	if hasErr(t) {
		return fs.newText(nil, nil)
	}
	a, ok := t.(TyArr)
	if !ok || !isText(a) {
		errf(e.Info().Pos, "'%s' expects a text, found %s", fn, shape(t))
	}
	return a
}

// sliceRef borrows the array or text that 'slice' copies from; false if
// it is poisoned.
func (fs *fstate) sliceRef(e syntax.Expr) (TyArr, bool) {
	notArr := func(what string) {
		throw(diag.Errorf(e.Info().Pos, "'slice' expects an array or a text, found %s", what).
			Note("%s", fs.strAsText(e)))
	}
	switch x := e.(type) {
	case *syntax.StrE:
		notArr("a str literal")
	case *syntax.VarE:
		if b := fs.lookupBinding(x.Name); b != nil {
			if _, isStr := b.ty.(TyStr); isStr {
				notArr("the str '" + x.Name + "'")
			}
		}
	}
	t := fs.borrowAny(e)
	if hasErr(t) {
		return TyArr{}, false
	}
	a, ok := t.(TyArr)
	if !ok {
		errf(e.Info().Pos, "'slice' expects an array or a text, found %s", shape(t))
	}
	if fs.c.linElem(a.Elem) {
		throw(diag.Errorf(e.Info().Pos, "'slice' cannot copy the elements of '%s': they are linear (%s)", describe(e), elemName(a.Elem)).
			Note("move elements out one by one with arr_pop or replace(a, i, v), and push them onto a new array"))
	}
	return a, true
}

// sliceData is the contents of slice(a, i, j), of length l = j - i: a
// fresh array r with r[k] == a[i + k] for 0 <= k < l (nil if a's
// elements are not tracked). A slice from 0 simply has a's contents.
//
// The fact is one guarded quantifier, 'forall k :: 0 <= k && k < l ==>
// r[k] == a[i + k]'. Its trigger is the read r[k], so each read of the
// slice brings in the matching read of a and queries that never read the
// slice do not pay for it. The guard matters for failing proofs: with it
// Z3's model-based instantiation finds counterexamples at once, while the
// unguarded form (or a lambda) makes the incremental solver answer
// 'unknown' after the timeout.
func (fs *fstate) sliceData(a TyArr, i, l static.Term) static.Term {
	sort, ok := fs.c.dataSort(a.Elem)
	if !ok {
		return nil
	}
	r := fs.fresh("slice", sort)
	if c, ok := i.(static.IntC); ok && c.V == 0 && a.Data != nil {
		fs.assume(static.Eq(r, a.Data)) // r[k] == a[k] for every k
	} else if a.Data != nil {
		k := &static.Var{ID: boundID(), Display: "k", S: static.SInt}
		fs.assume(&static.Quant{All: true, Vars: []*static.Var{k}, Body: static.Implies(
			static.And(static.Bin("<=", static.Int(0), k), static.Bin("<", k, l)),
			static.Eq(static.Select(r, k), static.Select(a.Data, static.Bin("+", i, k))))})
	}
	return r
}

// ownedText checks a text argument that fn uses up.
func (fs *fstate) ownedText(e syntax.Expr, fn string) TyArr {
	t := fs.infer(e)
	if hasErr(t) {
		return fs.newText(nil, nil)
	}
	a, ok := t.(TyArr)
	if !ok || !isText(a) {
		errf(e.Info().Pos, "'%s' expects a text, found %s", fn, shape(t))
	}
	return a
}

// strOrText checks an argument that may be a str or a (borrowed) text.
func (fs *fstate) strOrText(e syntax.Expr, fn string) {
	fs.wantStrOrText(e, fs.printArg(e), fn)
}

func (fs *fstate) wantStrOrText(e syntax.Expr, t Ty, fn string) {
	if _, ok := t.(TyStr); ok || isText(t) || hasErr(t) {
		return
	}
	errf(e.Info().Pos, "'%s' expects a str or a text, found %s", fn, shape(t))
}

// fileRef borrows a file argument of fn (or a conn, when conn is set).
func (fs *fstate) fileRef(e syntax.Expr, fn string) {
	fs.handleArg(e, fn, false, "", "conn")
}

// handleArg checks a handle argument of fn whose kind is one of kinds
// (TyFile.Kind): borrowed, or used up when owned is set.
func (fs *fstate) handleArg(e syntax.Expr, fn string, owned bool, kinds ...string) {
	var t Ty
	if owned {
		t = fs.infer(e)
	} else {
		t = fs.borrowAny(e)
	}
	if hasErr(t) {
		return
	}
	if f, ok := t.(TyFile); ok {
		for _, k := range kinds {
			if f.Kind == k {
				return
			}
		}
	}
	var names []string
	for _, k := range kinds {
		w := TyFile{Kind: k}.Name()
		names = append(names, article(w)+" "+w)
	}
	errf(e.Info().Pos, "'%s' expects %s, found %s", fn, strings.Join(names, " or "), shape(t))
}

func (fs *fstate) intArg(e syntax.Expr) static.Term {
	return fs.wantInt(e, fs.infer(e))
}

// someValue is a value of the built-in enum name with unknown variant.
func (fs *fstate) someValue(name string) Ty {
	if fs.c.enums.at(name) == nil {
		errf(diag.Pos{}, "internal error: built-in enum '%s' is missing", name)
	}
	return fs.elemValue(Elem{Kind: syntax.REnum, Name: name}, name)
}

func (fs *fstate) freshBool(display string) static.Term { return fs.fresh(display, static.SBool) }

func (fs *fstate) textBuiltin(e *syntax.CallE) Ty {
	fs.noGhost(e)
	switch e.Name {
	case syntax.FmtName:
		return fs.fmtText(e)
	case "text_of":
		// text_of("abc") is a text(3) whose bytes are known.
		fs.arity(e, 1)
		if s, ok := e.Args[0].(*syntax.StrE); ok {
			fs.infer(s)
			var data static.Term
			if len(s.Val) <= maxLiteralFacts {
				data = static.Const(static.Int(0))
				for i := 0; i < len(s.Val); i++ {
					data = static.Store(data, static.Int(int64(i)), static.Int(int64(s.Val[i])))
				}
			}
			return fs.newText(static.Int(int64(len(s.Val))), data)
		}
		if t := fs.infer(e.Args[0]); !hasErr(t) {
			if _, ok := t.(TyStr); !ok {
				errf(e.Args[0].Info().Pos, "'text_of' expects a str, found %s", shape(t))
			}
		}
		return fs.newText(nil, nil)
	case "concat":
		fs.arity(e, 2)
		a := fs.textRef(e.Args[0], e.Name)
		b := fs.textRef(e.Args[1], e.Name)
		return fs.newText(static.Bin("+", a.Len, b.Len), nil)
	case "append_text":
		// Uses up the first text (its buffer grows in place) and borrows
		// the second: s = append_text(s, piece).
		fs.arity(e, 2)
		a := fs.ownedText(e.Args[0], e.Name)
		b := fs.textRef(e.Args[1], e.Name)
		return fs.newText(static.Bin("+", a.Len, b.Len), nil)
	case "append_byte":
		fs.arity(e, 2)
		a := fs.ownedText(e.Args[0], e.Name)
		v := fs.intArg(e.Args[1])
		fs.builtinCheck(e, static.And(static.Bin(">=", v, static.Int(0)), static.Bin("<=", v, static.Int(255))),
			e.Args[1].Info().Pos, "a byte must be in 0..255",
			ctRange(ctInt(0), ctArg(1, "val"), ctInt(255), false), "the byte is outside 0..255", // callcheck.go
			fmt.Sprintf("the value is %s", v))
		var data static.Term
		if a.Data != nil {
			data = static.Store(a.Data, a.Len, v)
		}
		return fs.newText(static.Bin("+", a.Len, static.Int(1)), data)
	case "slice":
		// slice(a, i, j) copies elements (or bytes) i..j-1 of a borrowed
		// array or text into a new owned one.
		fs.arity(e, 3)
		a, ok := fs.sliceRef(e.Args[0])
		i := fs.intArg(e.Args[1])
		j := fs.intArg(e.Args[2])
		if !ok {
			return TyErr{}
		}
		what, name := "t", "len(t)"
		if !isText(a) {
			what, name = "a", "len(a)"
		}
		goal := static.And(static.Bin("<=", static.Int(0), i), static.Bin("<=", i, j), static.Bin("<=", j, a.Len))
		fs.builtinCheck(e, goal,
			e.Pos, "slice bounds may be out of range",
			ctBin("&&", ctRange(ctInt(0), ctArg(1, "val"), ctArg(2, "val"), false), ctBin("<=", ctArg(2, "val"), ctArg(0, "len"))),
			fmt.Sprintf("the bounds of slice(%s, i, j) are out of range: 0 <= i <= j <= %s is false", what, name),
			fmt.Sprintf("slice(%s, i, j) needs 0 <= i <= j <= %s; '%s' has length %s", what, name, exprName(e.Args[0]), fs.shownIn(goal, a.Len)))
		l := static.Bin("-", j, i)
		return TyArr{a.Elem, l, fs.sliceData(a, i, l)}
	case "byte_at":
		fs.arity(e, 2)
		a := fs.textRef(e.Args[0], e.Name)
		i := fs.intArg(e.Args[1])
		goal := static.And(static.Bin("<=", static.Int(0), i), static.Bin("<", i, a.Len))
		fs.builtinCheck(e, goal, e.Args[1].Info().Pos, "byte index may be out of bounds",
			ctRange(ctInt(0), ctArg(1, "val"), ctArg(0, "len"), true), "the byte index is out of bounds",
			fmt.Sprintf("'%s' has length %s", exprName(e.Args[0]), fs.shownIn(goal, a.Len)))
		return fs.textByte(a, i)
	case "text_eq":
		fs.arity(e, 2)
		a := fs.textRef(e.Args[0], e.Name)
		b := fs.textRef(e.Args[1], e.Name)
		r := fs.freshBool("text_eq(...)")
		fs.assume(static.Implies(r, static.Eq(a.Len, b.Len)))
		return TyBool{r}
	case "text_cmp":
		// -1, 0 or 1: byte-wise order, a shorter prefix first.
		fs.arity(e, 2)
		a := fs.textRef(e.Args[0], e.Name)
		b := fs.textRef(e.Args[1], e.Name)
		r := fs.fresh("text_cmp(...)", static.SInt)
		fs.assume(static.And(static.Bin(">=", r, static.Int(-1)), static.Bin("<=", r, static.Int(1))))
		fs.assume(static.Implies(static.Eq(r, static.Int(0)), static.Eq(a.Len, b.Len)))
		return TyInt{Idx: r}
	case "int_to_text":
		fs.arity(e, 1)
		fs.intArg(e.Args[0])
		t := fs.newText(nil, nil)
		fs.assume(static.And(static.Bin(">=", t.Len, static.Int(1)), static.Bin("<=", t.Len, static.Int(20))))
		return t
	case "parse_int":
		fs.arity(e, 1)
		fs.textRef(e.Args[0], e.Name)
		return fs.someValue("maybe_int")
	case "parse_u64":
		fs.arity(e, 1)
		fs.textRef(e.Args[0], e.Name)
		return fs.someValue("maybe_u64")
	case "u64_to_text":
		fs.arity(e, 1)
		t := fs.infer(e.Args[0])
		fs.wantU64(e.Args[0], t)
		e.Args[0].Info().RT = &syntax.RType{Kind: syntax.RU64}
		r := fs.newText(nil, nil)
		fs.assume(static.And(static.Bin(">=", r.Len, static.Int(1)), static.Bin("<=", r.Len, static.Int(20))))
		return r
	case "read_line":
		fs.arity(e, 0)
		return fs.someValue("line")
	case "read_line_from":
		fs.arity(e, 1)
		fs.fileRef(e.Args[0], e.Name)
		return fs.someValue("line")
	case "open_read", "open_write", "open_append", "open_update", "open_new":
		fs.arity(e, 1)
		fs.strOrText(e.Args[0], e.Name)
		return fs.someValue("opened")
	case "write_text":
		fs.arity(e, 2)
		fs.fileRef(e.Args[0], e.Name)
		fs.strOrTextOut(e.Args[1], e.Name)
		return TyBool{fs.freshBool("write_text(...)")}
	case "close_file":
		fs.arity(e, 1)
		fs.handleArg(e.Args[0], e.Name, true, "")
		return TyBool{fs.freshBool("close_file(...)")}
	case "remove_file":
		fs.arity(e, 1)
		fs.strOrText(e.Args[0], e.Name)
		return TyBool{fs.freshBool("remove_file(...)")}
	case "arg_count":
		// The same static value in every call: loops over 0..arg_count()
		// and 'if i < arg_count() { arg(i) }' verify.
		fs.arity(e, 0)
		fs.assume(static.Bin(">=", argcVar, static.Int(1)))
		return TyInt{Idx: argcVar}
	case "arg":
		fs.arity(e, 1)
		i := fs.intArg(e.Args[0])
		fs.assume(static.Bin(">=", argcVar, static.Int(1)))
		fs.builtinCheck(e, static.And(static.Bin("<=", static.Int(0), i), static.Bin("<", i, argcVar)),
			e.Args[0].Info().Pos, "argument index may be out of range",
			ctRange(ctInt(0), ctArg(0, "val"), &syntax.CheckTerm{Op: "argc"}, true), "the argument index is out of range (0..arg_count() - 1)",
			fmt.Sprintf("arg(i) needs 0 <= i < arg_count(); the index is %s", i),
			"compare with arg_count() first: if i < arg_count() { arg(i) ... }")
		return fs.newText(nil, nil)
	case "get_env":
		fs.arity(e, 1)
		fs.strOrText(e.Args[0], e.Name)
		return fs.someValue("env")
	case "process_id":
		fs.arity(e, 0)
		v := fs.fresh("pid", static.SInt)
		fs.assume(static.Bin(">=", v, static.Int(1)))
		return TyInt{Idx: v}
	}
	errf(e.Pos, "unknown built-in %s", e.Name)
	return nil
}

// ---- built-in result enums ----

// PreludeFile is the file name of the built-in declarations.
const PreludeFile = "<builtin>"

// textPrelude declares the enums the I/O built-ins return. Each is
// added to a program that uses it (see addTextPrelude), so programs that
// do not are free to use these names.
var textPrelude = map[string]string{
	"line":        "enum line { Eof, Line(t: text) }",
	"opened":      "enum opened { OpenFailed(code: int), Opened(f: file) }",
	"maybe_int":   "enum maybe_int { NotInt, IsInt(value: int) }",
	"maybe_float": "enum maybe_float { NotFloat, IsFloat(value: float) }",
	"maybe_u64":   "enum maybe_u64 { NotU64, IsU64(value: u64) }",
	"maybe_f32":   "enum maybe_f32 { NotF32, IsF32(value: f32) }",
	"env":         "enum env { Unset, Set(value: text) }",
	"maybe":       "enum maybe[T: type] { Nothing, Just(value: T) }", // gradual.go
	// The standard generic enums (errors.md): added only to programs
	// that use them and do not declare a type of the same name.
	"result": "enum result[T: type, E: type] { Ok(value: T), Err(error: E) }",
	"option": "enum option[T: type] { None, Some(value: T) }",
}

// preludeUsers maps each built-in to the enum it returns.
var preludeUsers = map[string]string{
	"read_line": "line", "read_line_from": "line",
	"open_read": "opened", "open_write": "opened", "open_append": "opened", "open_update": "opened", "open_new": "opened",
	"parse_int": "maybe_int", "get_env": "env", "parse_float": "maybe_float", "parse_u64": "maybe_u64",
	"parse_f32": "maybe_f32", "try_get": "maybe", "try_div": "maybe",
}

var preludeVariants = map[string]string{
	"Eof": "line", "Line": "line",
	"OpenFailed": "opened", "Opened": "opened",
	"NotInt": "maybe_int", "IsInt": "maybe_int", "NotFloat": "maybe_float", "IsFloat": "maybe_float", "NotU64": "maybe_u64", "IsU64": "maybe_u64",
	"NotF32": "maybe_f32", "IsF32": "maybe_f32",
	"Unset": "env", "Set": "env",
	"Nothing": "maybe", "Just": "maybe",
	"Ok": "result", "Err": "result", "None": "option", "Some": "option",
}

// usedBy says why a built-in enum is part of the program.
func usedBy(at diag.Pos) string {
	if at.Line == 0 {
		return "which this program uses"
	}
	return fmt.Sprintf("used by the call at line %d", at.Line)
}

// addTextPrelude adds the built-in enums that prog uses: those returned
// by the built-ins it calls, and those whose type or variant names it
// mentions without declaring them itself.
func addTextPrelude(prog *syntax.Program) *diag.Error {
	userType := map[string]diag.Pos{}
	userVariant := map[string]diag.Pos{}
	have := map[string]bool{}
	for _, ed := range prog.Enums {
		if ed.Pos.File == PreludeFile {
			have[ed.Name] = true
			continue
		}
		userType[ed.Name] = ed.Pos
		for _, v := range ed.Variants {
			userVariant[v.Name] = v.Pos
		}
	}
	for _, td := range prog.Types {
		userType[td.Name] = td.Pos
	}
	need := map[string]diag.Pos{} // enum -> where a built-in needs it
	mention := func(name string) {
		if _, user := userType[name]; textPrelude[name] != "" && !user {
			need[name] = diag.Pos{}
		}
	}
	types := func(t syntax.TypeExpr) {
		if t == nil {
			return
		}
		syntax.MapTypes(t, func(x syntax.TypeExpr) syntax.TypeExpr {
			if n, ok := x.(*syntax.TNamed); ok {
				mention(n.Name)
			}
			return x
		})
	}
	for _, d := range withTraitMethods(prog) {
		for _, p := range d.Params {
			types(p.Ty)
		}
		if d.Ret != nil {
			for _, t := range d.Ret.Tys {
				types(t)
			}
		}
		walkExpr(d.Body, func(x syntax.Expr) {
			var name string
			var pos diag.Pos
			switch x := x.(type) {
			case *syntax.BlockE:
				for _, s := range x.Stmts {
					switch s := s.(type) {
					case *syntax.LetS:
						types(s.Ty)
					case *syntax.VarS:
						types(s.Ty)
					}
				}
				return
			case *syntax.ClosureE:
				for _, p := range x.Params {
					types(p.Ty)
				}
				if x.Ret != nil {
					for _, t := range x.Ret.Tys {
						types(t)
					}
				}
				return
			case *syntax.CallE:
				for _, a := range x.StaticArgs {
					types(a.Ty)
				}
				name, pos = x.Name, x.Pos
			case *syntax.VarE:
				name, pos = x.Name, x.Pos
			case *syntax.MatchE:
				for _, a := range x.Arms {
					if en := preludeVariants[a.Variant]; en != "" {
						if _, user := userVariant[a.Variant]; !user {
							need[en] = diag.Pos{}
						}
					}
				}
				return
			default:
				return
			}
			if en := preludeUsers[name]; en != "" {
				need[en] = pos
			} else if en := preludeVariants[name]; en != "" {
				if _, user := userVariant[name]; !user {
					need[en] = diag.Pos{}
				}
			}
		})
	}
	for _, td := range prog.Types {
		for _, f := range td.Fields {
			types(f.Ty)
		}
	}
	for _, ed := range prog.Enums {
		for _, v := range ed.Variants {
			for _, f := range v.Fields {
				types(f.Ty)
			}
		}
	}
	for n, at := range need {
		for _, d := range preludeDeps[n] {
			if _, ok := need[d]; !ok {
				need[d] = at
			}
		}
	}
	names := make([]string, 0, len(need))
	for n := range need {
		names = append(names, n)
	}
	sort.Strings(names)
	var add []*syntax.EnumDecl
	for _, name := range names {
		if have[name] {
			continue
		}
		at := need[name]
		if pos, clash := userType[name]; clash {
			return diag.Errorf(pos, "'%s' is the name of a built-in type, %s", name, usedBy(at)).
				Note("rename this type")
		}
		p, err := syntax.ParseFile(PreludeFile, textPrelude[name])
		if err != nil {
			panic("tygin: bad built-in declaration: " + err.Msg)
		}
		ed := p.Enums[0]
		for _, v := range ed.Variants {
			if pos, clash := userVariant[v.Name]; clash {
				return diag.Errorf(pos, "'%s' is a variant of the built-in enum '%s', %s", v.Name, name, usedBy(at)).
					Note("rename this variant")
			}
		}
		add = append(add, ed)
	}
	prog.Enums = append(add, prog.Enums...)
	return nil
}

// PreludeFields maps the payload field names of the built-in generic
// enums (option's 'value', result's 'error', maybe's 'value') to the variants declaring
// them, for tools: a static 'o.value' reads one (enum.go: payloadIdx).
func PreludeFields() map[string][]string {
	out := map[string][]string{}
	for name, src := range textPrelude {
		p, err := syntax.ParseFile(PreludeFile, src)
		if err != nil || len(p.Enums) == 0 || len(p.Enums[0].TypeParams) == 0 {
			continue // only a generic enum's payload has a static name
		}
		for _, v := range p.Enums[0].Variants {
			for _, f := range v.Fields {
				out[f.Name] = append(out[f.Name], name+"."+v.Name)
			}
		}
	}
	return out
}
