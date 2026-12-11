package check

import (
	"fmt"

	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Clocks and randomness. Time and random values are read at run time
// and known only through their stated bounds: now_ms() >= 0, and
// random_int(lo, hi) is in [lo, hi) (proved lo < hi at each call).

var stdBuiltins = map[string]bool{
	"now_ms": true, "wall_time_s": true, "random_int": true, "random_float": true, "seed_random": true,
}

func init() {
	for n := range stdBuiltins {
		builtins[n] = true
	}
}

// stdBuiltin checks the time and random built-ins.
func (fs *fstate) stdBuiltin(e *syntax.CallE) Ty {
	fs.noGhost(e)
	switch e.Name {
	case "now_ms":
		fs.arity(e, 0)
		v := fs.fresh("now_ms()", static.SInt)
		fs.assume(static.And(static.Bin(">=", v, static.Int(0)), inInt64(v)))
		return TyInt{v}
	case "wall_time_s":
		fs.arity(e, 0)
		v := fs.fresh("wall_time_s()", static.SInt)
		fs.assume(inInt64(v))
		return TyInt{v}
	case "random_float":
		fs.arity(e, 0)
		return TyFloat{}
	case "seed_random":
		fs.arity(e, 1)
		fs.intArg(e.Args[0])
		return TyUnit{}
	}
	// random_int(lo, hi)
	fs.arity(e, 2)
	lo := fs.intArg(e.Args[0])
	hi := fs.intArg(e.Args[1])
	fs.prove(static.Bin("<", lo, hi), e.Pos, "random_int needs lo < hi",
		fmt.Sprintf("the range [%s, %s) may be empty", lo, hi),
		"prove lo < hi before the call (an 'if' or a 'requires')")
	r := fs.fresh("random_int(...)", static.SInt)
	fs.assume(static.And(static.Bin("<=", lo, r), static.Bin("<", r, hi)))
	return TyInt{r}
}
