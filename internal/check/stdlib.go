package check

import (
	"fmt"

	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

// Clocks and randomness. Time and random values are read at run time
// and known only through their stated bounds: now_ms() >= 0, now_ns() >= 0, and
// random_int(lo, hi) is in [lo, hi) (proved lo < hi at each call).
// random_bytes(n) is a text(n) of the system's secure random bytes, and
// hash_seed() a u64 that is drawn once and stays the same until the
// program ends, so a Hash impl may use it (hashagree.go).

var stdBuiltins = map[string]bool{
	"now_ms": true, "now_ns": true, "wall_time_s": true, "random_int": true, "random_float": true, "seed_random": true, "random_bytes": true, "hash_seed": true,
	"abort": true, "todo": true, "exit": true, // stop.go
	"file_info": true, "file_exists": true, "file_perms": true, "chmod": true,
}

// File metadata: file_info(path) returns the built-in enum file_stat
// (Info(size, kind, mtime_s) or InfoFailed(code)); file_exists(path) is
// a plain bool. Nothing about the file is known statically but size >= 0.
// file_perms(path) gives the permission bits and owner (Perms(mode, uid,
// gid) or PermsFailed(code)), the mode in 0..0o7777 at run time; chmod(path, mode)
// needs that range proved and returns a bool like remove_file.
func init() {
	for n := range stdBuiltins {
		builtins[n] = true
	}
	textPrelude["file_kind"] = "enum file_kind { RegularFile, Directory, OtherFile }"
	textPrelude["file_stat"] = "enum file_stat { InfoFailed(code: int), Info(size: nat, kind: file_kind, mtime_s: int) }"
	preludeUsers["file_info"] = "file_stat"
	textPrelude["perms"] = "enum perms { PermsFailed(code: int), Perms(mode: nat, uid: nat, gid: nat) }"
	preludeUsers["file_perms"] = "perms"
	preludeVariants["PermsFailed"] = "perms"
	preludeVariants["Perms"] = "perms"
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
	case "file_perms":
		fs.arity(e, 1)
		fs.strOrText(e.Args[0], e.Name)
		return fs.someValue("perms")
	case "chmod":
		fs.arity(e, 2)
		fs.strOrText(e.Args[0], e.Name)
		m := fs.intArg(e.Args[1])
		fs.prove(static.And(static.Bin(">=", m, static.Int(0)), static.Bin("<=", m, static.Int(4095))), e.Args[1].Info().Pos,
			"chmod needs a mode in 0..0o7777", "chmod(path, mode) sets permission bits only; the mode is "+m.String(),
			"write the bits as an octal literal, such as 0o644, or test the mode first")
		return TyBool{fs.freshBool("chmod(...)")}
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
	case "random_bytes":
		fs.arity(e, 1)
		n := fs.intArg(e.Args[0])
		fs.builtinCheck(e, static.Bin(">=", n, static.Int(0)), e.Args[0].Info().Pos,
			"random_bytes needs a length that is not negative", ctBin("<=", ctInt(0), ctArg(0, "val")), "random_bytes needs a length that is not negative",
			"the length is "+n.String())
		return fs.newText(n, nil)
	case "hash_seed":
		fs.arity(e, 0)
		v := fs.fresh("hash_seed()", static.SInt)
		fs.assume(u64Range(v))
		return TyU64{v}
	case "abort", "todo", "exit":
		return fs.stop(e) // stop.go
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
