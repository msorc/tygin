package check

import (
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Tests (docs/tooling.md, "Testing"). 'test fn name() { ... }' is
// checked like any fn (proofs, linearity), but it is not part of the
// program: 'tygin run' and 'tygin build' do not emit it, and 'tygin
// test' runs each test in its own process. A test takes nothing and
// cannot be called. It returns unit, or a result or an option (so that
// its body can use '?'): then Err and None fail it, and the runner
// shows the error, if it can be shown, and frees it (cgen/testing.go).
//
// expect(cond) and expect_eq(a, b) test at run time what the solver
// cannot know (results of extern fns, floats, input). A failed one
// stops the test. They prove nothing and assume nothing.

// black_box(x) (benchmarks, docs/tooling.md) is x as far as the checker
// knows, except that nothing is known about its value (a fresh int or
// bool); the C compiler cannot see through it either, so work feeding
// into it is not optimized away.
var testBuiltins = map[string]bool{"expect": true, "expect_eq": true, "black_box": true}

func init() {
	for n := range testBuiltins {
		builtins[n] = true
	}
}

// testWord is the keyword that makes d a test.
func testWord(d *syntax.FnDecl) string {
	if d.Bench {
		return "bench"
	}
	return "test"
}

// checkTestDecl checks the shape of a 'test fn'.
func (c *checker) checkTestDecl(d *syntax.FnDecl) {
	word := testWord(d)
	runner := "tygin " + word
	if d.Kind != syntax.KFn || d.Extern {
		errf(d.Pos, "only a plain 'fn' can be a %s", word)
	}
	if d.Name == "main" {
		errf(d.Pos, "'main' cannot be a %s", word)
	}
	if len(d.Params) > 0 || len(d.TypeParams) > 0 || len(d.StaticParams) > 0 {
		throw(diag.Errorf(d.Pos, "%s '%s' cannot take parameters", word, d.Name).
			Note("a %s is run by '%s' with no arguments; build its inputs in the body", word, runner))
	}
	if d.Ret != nil && tryKind(d) == "" {
		err := diag.Errorf(d.Pos, "%s '%s' cannot return a value", word, d.Name).
			Note("a %s returns unit, or a result[T, E] or option[T], so that it can use '?': an Err (or None) fails it", word)
		if d.Bench {
			err = err.Note("pass a result to black_box(x) to keep the work it did")
		}
		throw(err)
	}
	if len(d.Requires) > 0 || len(d.Ensures) > 0 || len(d.Decreases) > 0 {
		throw(diag.Errorf(d.Pos, "%s '%s' has no contract", word, d.Name).
			Note("a %s is not called, so 'requires', 'ensures' and 'decreases' have no use; use 'assert' in the body", word))
	}
}

// testShows tells the C generator whether the error a test returns can
// be printed (FnDecl.ShowErr).
func (c *checker) testShows(sig *Sig) {
	te, ok := sig.Decl.Ret.Tys[0].(*syntax.TNamed)
	if !ok || !strings.HasPrefix(te.Name, "result[") {
		return
	}
	if def, ok := c.enums.get(te.Name); ok {
		for _, v := range def.Decl.Variants {
			if len(v.Fields) == 1 && baseName(v.Name) == "Err" {
				sig.Decl.ShowErr, _ = c.satisfies(v.Fields[0].Ty, "Show")
			}
		}
	}
}

// testNotCallable is the error for a call (or spawn) of a test.
func (fs *fstate) testNotCallable(pos diag.Pos, name string) {
	throw(diag.Errorf(pos, "test '%s' cannot be called", name).
		Note("tests and benchmarks are run only by 'tygin test' / 'tygin bench'; move shared code into an ordinary fn and call that"))
}

// testBuiltin checks expect and expect_eq.
func (fs *fstate) testBuiltin(e *syntax.CallE) Ty {
	fs.noGhost(e)
	if e.Name == "black_box" {
		fs.arity(e, 1)
		arg := e.Args[0]
		switch t := fs.infer(arg).(type) {
		case TyInt:
			v := fs.fresh("black_box("+srcText(arg)+")", static.SInt)
			fs.assume(inInt64(v))
			return TyInt{Idx: v}
		case TyBool:
			return TyBool{Idx: fs.freshBool("black_box(" + srcText(arg) + ")")}
		case TyFloat:
			return t
		case TyU64:
			v := fs.fresh("black_box("+srcText(arg)+")", static.SInt)
			fs.assume(u64Range(v))
			return TyU64{v}
		case TyI128:
			v := fs.fresh("black_box("+srcText(arg)+")", static.SInt)
			fs.assume(i128Range(v))
			return TyI128{v}
		default:
			throw(diag.Errorf(arg.Info().Pos, "black_box takes an int, bool or float (or a u64 or an i128), not %s", shape(t)).
				Note("reduce the result to a scalar first (for example the length or one element) and pass that"))
		}
	}
	if e.Name == "expect" {
		fs.arity(e, 1)
		fs.wantBool(e.Args[0], fs.infer(e.Args[0]))
		return TyUnit{}
	}
	fs.arity(e, 2)
	lt := fs.placeArg(e.Args[0])
	want := ""
	if en, ok := lt.(TyEnum); ok {
		want = en.Name // expect_eq(parse(t), Err(Bad))
	}
	rt := fs.placeWant(e.Args[1], want)
	bad := func(t Ty) {
		throw(diag.Errorf(e.Pos, "expect_eq compares ints, bools, floats, strs, records and enums, not %s", shape(t)).
			Note("compare the parts: expect_eq(p.x, 3); for texts, use expect(text_eq(a, b))"))
	}
	mismatch := func() {
		errf(e.Args[1].Info().Pos, "expect_eq compares values of one type, found %s and %s", shape(lt), shape(rt))
	}
	lt = coerceWide(rt, e.Args[0], lt) // expect_eq(5, x) of a u64 (u64.go)
	switch l := lt.(type) {
	case TyInt:
		fs.wantInt(e.Args[0], lt)
		if _, ok := rt.(TyInt); !ok {
			mismatch()
		}
	case TyBool:
		fs.wantBool(e.Args[0], lt)
		if _, ok := rt.(TyBool); !ok {
			mismatch()
		}
	case TyFloat:
		if r, ok := rt.(TyFloat); !ok || r.W32 != l.W32 {
			mismatch()
		}
	case TyU64:
		if _, ok := asU64(rt); !ok {
			mismatch()
		}
	case TyI128:
		if _, ok := asI128(rt); !ok {
			mismatch()
		}
	case TyStr:
		if _, ok := rt.(TyStr); !ok {
			mismatch()
		}
	case TyEnum:
		r, ok := rt.(TyEnum)
		if !ok || r.Name != l.Name {
			mismatch()
		}
		if fs.c.archOf(l) != nil {
			bad(lt)
		}
		if !fs.c.enums.at(l.Name).Simple {
			fs.needStruct(lt, "Eq", e.Pos, "expect_eq")
			fs.needStruct(lt, "Show", e.Pos, "expect_eq")
		}
	case TyRec:
		if r, ok := rt.(TyRec); !ok || r.Name != l.Name {
			mismatch()
		}
		fs.needStruct(lt, "Eq", e.Pos, "expect_eq")
		fs.needStruct(lt, "Show", e.Pos, "expect_eq")
	case TyTup:
		if !sameTupShape(l, rt) {
			mismatch()
		}
		fs.needStruct(lt, "Eq", e.Pos, "expect_eq")
		fs.needStruct(lt, "Show", e.Pos, "expect_eq")
	default:
		bad(lt)
	}
	return TyUnit{}
}
