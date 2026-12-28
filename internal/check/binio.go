package check

import (
	"fmt"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Binary files: bytes between a file (or conn) and an arr(u8) without a
// text in between, and positions in a file.
//
//	write_bytes(f, a)        -> bool        all of a; like write_text
//	write_bytes(f, a, i, j)  -> bool        a[i..j]
//	read_bytes(f, a, i, j)   -> bytes_read  one read into a[i..j]
//	seek_file(f, pos)        -> bool        pos bytes from the start
//	file_pos(f)              -> int         -1 if f has no position
//	file_size(f)             -> int         -1 if f is not a regular file
//	lock_file(f, exclusive)  -> bool        flock(2), waits for the lock
//	try_lock_file(f, excl.)  -> bool        false if another holds it
//	unlock_file(f)           -> bool        writes the buffer out first
//
// read_bytes is the only built-in of files that changes a value of the
// program. It writes its array the way a function with a '&arr(u8, n)'
// parameter does: builtinWrites seeds the write analysis (computeWrites),
// so loops, closures and callers forget the contents, and the call itself
// goes through writtenArgs, which re-proves the invariants of the records
// holding the array. The bytes outside a[i..j] are known to stay.

var binBuiltins = map[string]bool{
	"write_bytes": true, "read_bytes": true, "seek_file": true, "file_pos": true, "file_size": true,
	"lock_file": true, "try_lock_file": true, "unlock_file": true,
}

// builtinWrites names the built-ins that write an array they borrow
// (replace and try_set, which may write rows, have rules of their own).
var builtinWrites = map[string][]bool{"read_bytes": {false, true, false, false}}

func init() {
	for n := range binBuiltins {
		builtins[n] = true
	}
	textPrelude["bytes_read"] = "enum bytes_read(max: int) { ReadFailed(code: int), ReadEnd, ReadSome(count: int(n)) where 1 <= n && n <= max }"
	preludeUsers["read_bytes"] = "bytes_read"
	for _, v := range []string{"ReadFailed", "ReadEnd", "ReadSome"} {
		preludeVariants[v] = "bytes_read"
	}
}

func (fs *fstate) binBuiltin(e *syntax.CallE) Ty {
	fs.noGhost(e)
	switch e.Name {
	case "write_bytes":
		ranged := len(e.Args) == 4
		if !ranged && len(e.Args) != 2 {
			throw(diag.Errorf(e.Pos, "'write_bytes' takes 2 or 4 arguments, got %d", len(e.Args)).
				Note("write_bytes(f, a) writes the whole array, write_bytes(f, a, i, j) its elements i..j-1"))
		}
		fs.arity(e, len(e.Args))
		fs.fileRef(e.Args[0], e.Name)
		a, ok := fs.byteArr(e.Args[1], e.Name)
		if ranged {
			i, j := fs.intArg(e.Args[2]), fs.intArg(e.Args[3])
			if ok {
				fs.prove(static.And(static.Bin("<=", static.Int(0), i), static.Bin("<=", i, j), static.Bin("<=", j, a.Len)),
					e.Pos, "write_bytes may go outside the array",
					fmt.Sprintf("write_bytes(f, a, i, j) needs 0 <= i <= j <= len(a); '%s' has length %s", exprName(e.Args[1]), a.Len))
			}
		}
		return TyBool{fs.freshBool("write_bytes(...)")}
	case "read_bytes":
		return fs.readBytes(e)
	case "seek_file":
		fs.arity(e, 2)
		fs.handleArg(e.Args[0], e.Name, false, "")
		p := fs.intArg(e.Args[1])
		fs.prove(static.Bin(">=", p, static.Int(0)), e.Args[1].Info().Pos,
			"a file position must be >= 0", "seek_file(f, pos) counts from the start of the file; pos is "+p.String(),
			"for the end, or a place before it, start from file_size(f) and test that it is not -1")
		return TyBool{fs.freshBool("seek_file(...)")}
	case "lock_file", "try_lock_file":
		fs.arity(e, 2)
		fs.handleArg(e.Args[0], e.Name, false, "")
		fs.wantBool(e.Args[1], fs.infer(e.Args[1]))
		return TyBool{fs.freshBool(e.Name + "(...)")}
	case "unlock_file":
		fs.arity(e, 1)
		fs.handleArg(e.Args[0], e.Name, false, "")
		return TyBool{fs.freshBool("unlock_file(...)")}
	}
	// file_pos(f), file_size(f): -1 if there is none.
	fs.arity(e, 1)
	fs.handleArg(e.Args[0], e.Name, false, "")
	v := fs.fresh(e.Name+"(...)", static.SInt)
	fs.assume(static.And(static.Bin(">=", v, static.Int(-1)), inInt64(v)))
	return TyInt{Idx: v}
}

// byteArr borrows the arr(u8) argument of fn; false if it is poisoned.
func (fs *fstate) byteArr(e syntax.Expr, fn string) (TyArr, bool) {
	wrong := func(what string) *diag.Error {
		return diag.Errorf(e.Info().Pos, "'%s' expects an arr(u8), found %s", fn, what)
	}
	if _, ok := e.(*syntax.StrE); ok {
		err := wrong("a str literal")
		if fn == "write_bytes" {
			err.Note("write_text(f, x) writes a str or a text")
		}
		throw(err)
	}
	if _, ok := fs.viewPlace(e); ok && fn == "read_bytes" {
		throw(diag.Errorf(e.Info().Pos, "'read_bytes' takes the range itself, not a view").
			Note("write read_bytes(f, a, i, j) to read into a[i..j]"))
	}
	t := fs.borrowIn(e, lendView|lendTemp)
	if hasErr(t) {
		return TyArr{}, false
	}
	a, ok := t.(TyArr)
	switch {
	case ok && a.Elem == u8Elem:
		return a, true
	case isText(t) && fn == "read_bytes":
		throw(wrong(shape(t)).Note("a text does not change in place: read into an arr_new[T = u8](n, 0), or get a new text with read_text(f, max)"))
	case isText(t):
		throw(wrong(shape(t)).Note("write_text(f, t) writes a text"))
	}
	throw(wrong(shape(t)).Note("a file holds bytes: make the array with arr_new[T = u8](n, 0); std/bytes puts wider numbers into it"))
	return TyArr{}, false
}

// readBytes checks read_bytes(f, a, i, j).
func (fs *fstate) readBytes(e *syntax.CallE) Ty {
	fs.arity(e, 4)
	fs.fileRef(e.Args[0], e.Name)
	arg := e.Args[1]
	a, ok := fs.byteArr(arg, e.Name)
	var root *binding
	if v, _ := placePath(arg); v != nil {
		root = fs.lookupBinding(v.Name)
	}
	wrote := len(fs.wrote)
	_, gone := fs.consumed[root]
	i, j := fs.intArg(e.Args[2]), fs.intArg(e.Args[3])
	fs.notUsedUpBy(root, gone, describe(arg))
	for _, w := range fs.wrote[wrote:] {
		if w == root {
			throw(diag.Errorf(e.Pos, "an argument of 'read_bytes' writes into '%s' after another argument borrowed it", root.name).
				Note("compute the value with 'let' before the call"))
		}
	}
	n := static.Bin("-", j, i)
	if !ok {
		return fs.indexedEnum("bytes_read", n, e)
	}
	fs.prove(static.And(static.Bin("<=", static.Int(0), i), static.Bin("<", i, j), static.Bin("<=", j, a.Len)),
		e.Pos, "read_bytes may go outside the array",
		fmt.Sprintf("read_bytes(f, a, i, j) reads into a[i..j] and needs 0 <= i < j <= len(a) (room for at least one byte); '%s' has length %s", exprName(arg), a.Len))
	// From here on it is a call of a function that writes its parameter.
	p := ParamSig{Name: "a", Ty: a, Borrow: true}
	if a.Data != nil {
		p.Post = &static.Var{ID: "post", Display: "a", S: a.Data.Sort()}
	}
	fs.writableArg(arg, p, e.Name)
	m := map[string]static.Term{}
	reprove := fs.writtenArgs(e, &Sig{Params: []ParamSig{{}, p, {}, {}}}, m)
	if p.Post != nil {
		now := m[p.Post.ID]
		k := &static.Var{ID: boundID(), Display: "k", S: static.SInt}
		fs.assume(&static.Quant{All: true, Vars: []*static.Var{k}, Body: static.Implies(
			static.And(static.Bin("<=", static.Int(0), k), static.Bin("<", k, a.Len), static.Or(static.Bin("<", k, i), static.Bin("<=", j, k))),
			static.Eq(static.Select(now, k), static.Select(a.Data, k)))})
	}
	reprove()
	if root != nil {
		fs.wrote = append(fs.wrote, root)
	}
	return fs.indexedEnum("bytes_read", n, e)
}
