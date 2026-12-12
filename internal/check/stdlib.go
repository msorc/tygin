package check

import (
	"fmt"

	"github.com/misha/tygin/internal/static"
	"github.com/misha/tygin/internal/syntax"
)

// Clocks and randomness. Time and random values are read at run time
// and known only through their stated bounds: now_ms() >= 0, now_ns() >= 0, and
// random_int(lo, hi) is in [lo, hi) (proved lo < hi at each call).

var stdBuiltins = map[string]bool{
	"now_ms": true, "now_ns": true, "wall_time_s": true, "random_int": true, "random_float": true, "seed_random": true, "abort": true,
	"file_info": true, "file_exists": true,
}

// File metadata: file_info(path) returns the built-in enum file_stat
// (Info(size, kind, mtime_s) or InfoFailed(code)); file_exists(path) is
// a plain bool. Nothing about the file is known statically but size >= 0.
func init() {
	for n := range stdBuiltins {
		builtins[n] = true
	}
	textPrelude["file_kind"] = "enum file_kind { RegularFile, Directory, OtherFile }"
	textPrelude["file_stat"] = "enum file_stat { InfoFailed(code: int), Info(size: nat, kind: file_kind, mtime_s: int) }"
	preludeUsers["file_info"] = "file_stat"
	for v, en := range map[string]string{"RegularFile": "file_kind", "Directory": "file_kind", "OtherFile": "file_kind",
		"InfoFailed": "file_stat", "Info": "file_stat"} {
		preludeVariants[v] = en
	}
	preludeDeps["file_stat"] = []string{"file_kind"}
}

// stdBuiltin checks the time and random built-ins.
func (fs *fstate) stdBuiltin(e *syntax.CallE) Ty {
	fs.noGhost(e)
	switch e.Name {
	case "now_ms", "now_ns":
		fs.arity(e, 0)
		v := fs.fresh(e.Name+"()", static.SInt)
		fs.assume(static.And(static.Bin(">=", v, static.Int(0)), inInt64(v)))
		return TyInt{Idx: v}
	case "wall_time_s":
		fs.arity(e, 0)
		v := fs.fresh("wall_time_s()", static.SInt)
		fs.assume(inInt64(v))
		return TyInt{Idx: v}
	case "file_info":
		fs.arity(e, 1)
		fs.strOrText(e.Args[0], e.Name)
		return fs.someValue("file_stat")
	case "file_exists":
		fs.arity(e, 1)
		fs.strOrText(e.Args[0], e.Name)
		return TyBool{fs.freshBool("file_exists(...)")}
	case "random_float":
		fs.arity(e, 0)
		r := fs.someFloat("random_float()", false) // (k >> 11) * 2^-53: in [0, 1)
		fs.assume(static.FBin("<=", static.Float(0, ""), r.Idx, nil))
		fs.assume(static.FBin("<", r.Idx, static.Float(1, ""), nil))
		return r
	case "abort":
		// The program stops here (exit status 4), so what follows is
		// unreachable: assume false, which proves anything after it.
		fs.arity(e, 1)
		fs.strOrText(e.Args[0], e.Name)
		fs.assume(static.BoolC{V: false})
		return TyUnit{}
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
	return TyInt{Idx: r}
}
