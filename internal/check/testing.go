package check

import (
	"github.com/misha/tygin/internal/diag"
	"github.com/misha/tygin/internal/syntax"
)

// Tests (docs/tooling.md, "Testing"). 'test fn name() { ... }' is
// checked like any fn (proofs, linearity), but it is not part of the
// program: 'tygin run' and 'tygin build' do not emit it, and 'tygin
// test' runs each test in its own process. A test takes nothing,
// returns unit and cannot be called.
//
// expect(cond) and expect_eq(a, b) test at run time what the solver
// cannot know (results of extern fns, floats, input). A failed one
// stops the test. They prove nothing and assume nothing.

var testBuiltins = map[string]bool{"expect": true, "expect_eq": true}

func init() {
	for n := range testBuiltins {
		builtins[n] = true
	}
}

// checkTestDecl checks the shape of a 'test fn'.
func (c *checker) checkTestDecl(d *syntax.FnDecl) {
	if d.Kind != syntax.KFn || d.Extern {
		errf(d.Pos, "only a plain 'fn' can be a test")
	}
	if d.Name == "main" {
		errf(d.Pos, "'main' cannot be a test")
	}
	if len(d.Params) > 0 || len(d.TypeParams) > 0 || len(d.StaticParams) > 0 {
		throw(diag.Errorf(d.Pos, "test '%s' cannot take parameters", d.Name).
			Note("a test is run by 'tygin test' with no arguments; build its inputs in the body"))
	}
	if d.Ret != nil {
		throw(diag.Errorf(d.Pos, "test '%s' cannot return a value", d.Name).
			Note("a test returns unit; report failures with expect(cond) or expect_eq(a, b)"))
	}
	if len(d.Requires) > 0 || len(d.Ensures) > 0 || len(d.Decreases) > 0 {
		throw(diag.Errorf(d.Pos, "test '%s' has no contract", d.Name).
			Note("a test is not called, so 'requires', 'ensures' and 'decreases' have no use; use 'assert' in the body"))
	}
}

// testNotCallable is the error for a call (or spawn) of a test.
func (fs *fstate) testNotCallable(pos diag.Pos, name string) {
	throw(diag.Errorf(pos, "test '%s' cannot be called", name).
		Note("tests are run only by 'tygin test'; move shared code into an ordinary fn and call that from the tests"))
}

// testBuiltin checks expect and expect_eq.
func (fs *fstate) testBuiltin(e *syntax.CallE) Ty {
	fs.noGhost(e)
	if e.Name == "expect" {
		fs.arity(e, 1)
		fs.wantBool(e.Args[0], fs.infer(e.Args[0]))
		return TyUnit{}
	}
	fs.arity(e, 2)
	lt, rt := fs.placeArg(e.Args[0]), fs.placeArg(e.Args[1])
	bad := func(t Ty) {
		throw(diag.Errorf(e.Pos, "expect_eq compares ints, bools, floats, strs, records and enums, not %s", shape(t)).
			Note("compare the parts: expect_eq(p.x, 3); for texts, use expect(text_eq(a, b))"))
	}
	mismatch := func() {
		errf(e.Args[1].Info().Pos, "expect_eq compares values of one type, found %s and %s", shape(lt), shape(rt))
	}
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
		if _, ok := rt.(TyFloat); !ok {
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
	default:
		bad(lt)
	}
	return TyUnit{}
}
