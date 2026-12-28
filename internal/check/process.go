package check

// Child processes and signals.
//
// A process is a linear handle (TyFile with Kind "process") that only
// wait_process uses up, so every child the program starts is waited
// for (reaped) exactly once. Its pipes are plain files: a pipe_end(on)
// holds one when the stream was asked for with Piped, and the index on
// makes the other variant unreachable, so a match needs one arm. The
// modes are the simple enum stdio, whose tag is a static term: on is
// 'tag == Piped'.
//
// watch_signals(s, ...) returns a receiver[signal], an ordinary
// channel endpoint, so a select can wait on it beside other channels.

import (
	"github.com/msorc/tygin/internal/static"
	"github.com/msorc/tygin/internal/syntax"
)

var procBuiltins = map[string]bool{
	"spawn_process": true, "spawn_process_with": true, "wait_process": true, "kill_process": true,
	"watch_signals": true,
}

// The tags of the prelude enums below, as the C code uses them.
const (
	stdioPiped = 2 // Inherit, Discard, Piped
	sigKillTag = 3 // SigHup, SigInt, SigQuit, SigKill, ...
)

var procPrelude = map[string]string{
	"stdio":    "enum stdio { Inherit, Discard, Piped }",
	"signal":   "enum signal { SigHup, SigInt, SigQuit, SigKill, SigTerm, SigUsr1, SigUsr2 }",
	"pipe_end": "enum pipe_end(on: bool) { NoPipe where !on, PipeEnd(f: file) where on }",
	"spawned": "enum spawned(pi: bool, po: bool, pe: bool) { SpawnFailed(code: int), " +
		"Spawned(proc: process, stdin: pipe_end(pi), stdout: pipe_end(po), stderr: pipe_end(pe)) }",
}

func init() {
	for n := range procBuiltins {
		builtins[n] = true
	}
	for k, v := range procPrelude {
		textPrelude[k] = v
	}
	for k, v := range map[string]string{
		"spawn_process": "spawned", "spawn_process_with": "spawned", "kill_process": "signal", "watch_signals": "signal",
	} {
		preludeUsers[k] = v
	}
	for v, en := range map[string]string{
		"Inherit": "stdio", "Discard": "stdio", "Piped": "stdio",
		"SigHup": "signal", "SigInt": "signal", "SigQuit": "signal", "SigKill": "signal", "SigTerm": "signal",
		"SigUsr1": "signal", "SigUsr2": "signal",
		"NoPipe": "pipe_end", "PipeEnd": "pipe_end", "SpawnFailed": "spawned", "Spawned": "spawned",
	} {
		preludeVariants[v] = en
	}
	preludeDeps["spawned"] = []string{"pipe_end", "stdio"}
}

// enumArg infers an argument that must be a value of the built-in
// simple enum name and returns its tag.
func (fs *fstate) enumArg(e syntax.Expr, fn, name string) static.Term {
	t := fs.infer(e)
	if hasErr(t) {
		return fs.fresh(name, static.SInt)
	}
	if en, ok := t.(TyEnum); ok && en.Name == name && len(en.Idx) == 1 {
		return en.Idx[0]
	}
	errf(e.Info().Pos, "'%s' expects %s %s, found %s", fn, article(name), name, shape(t))
	return nil
}

// argvArg borrows an array of strs or texts (an argv or an environment)
// and returns its length.
func (fs *fstate) argvArg(e syntax.Expr, fn string) static.Term {
	t := fs.borrowIn(e, lendView|lendTemp)
	if hasErr(t) {
		return fs.fresh("len", static.SInt)
	}
	if a, ok := t.(TyArr); ok && (a.Elem.Kind == syntax.RStr || a.Elem == textItem) {
		return a.Len
	}
	errf(e.Info().Pos, "'%s' expects an array of strs or texts (arr(str) or arr(text)), found %s", fn, shape(t))
	return nil
}

func (fs *fstate) procBuiltin(e *syntax.CallE) Ty {
	fs.noGhost(e)
	switch e.Name {
	case "spawn_process", "spawn_process_with":
		// spawn_process(argv, stdin, stdout, stderr);
		// spawn_process_with(argv, env, dir, stdin, stdout, stderr).
		modes := e.Args
		if e.Name == "spawn_process" {
			fs.arity(e, 4)
		} else {
			fs.arity(e, 6)
		}
		n := fs.argvArg(e.Args[0], e.Name)
		fs.prove(static.Bin(">=", n, static.Int(1)), e.Args[0].Info().Pos,
			"'"+e.Name+"' needs the program's name in argv[0]: len(argv) >= 1", "the length is "+n.String())
		modes = modes[1:]
		if e.Name == "spawn_process_with" {
			fs.argvArg(e.Args[1], e.Name)
			fs.strOrText(e.Args[2], e.Name)
			modes = modes[2:]
		}
		var idx []static.Term
		for _, m := range modes {
			tag := fs.enumArg(m, e.Name, "stdio")
			idx = append(idx, static.Eq(tag, static.Int(stdioPiped)))
		}
		return fs.indexedEnumN("spawned", idx, e)
	case "wait_process":
		// The exit status 0..255, or -s after death by signal s.
		fs.arity(e, 1)
		fs.handleArg(e.Args[0], e.Name, true, "process")
		v := fs.fresh("wait_process(...)", static.SInt)
		fs.assume(static.And(static.Bin(">=", v, static.Int(-128)), static.Bin("<=", v, static.Int(255))))
		return TyInt{Idx: v}
	case "kill_process":
		fs.arity(e, 2)
		fs.handleArg(e.Args[0], e.Name, false, "process")
		fs.enumArg(e.Args[1], e.Name, "signal")
		return TyBool{fs.freshBool("kill_process(...)")}
	case "watch_signals":
		if len(e.Args) < 1 || len(e.Args) > 6 {
			errf(e.Pos, "'watch_signals' takes the signals to watch: one to six of SigHup, SigInt, SigQuit, SigTerm, SigUsr1, SigUsr2")
		}
		for _, a := range e.Args {
			tag := fs.enumArg(a, e.Name, "signal")
			fs.prove(static.Not(static.Eq(tag, static.Int(sigKillTag))), a.Info().Pos,
				"SigKill cannot be watched: the system never lets a program catch it", "the signal may be SigKill")
		}
		return TyChan{Elem: Elem{Kind: syntax.REnum, Name: "signal"}}
	}
	errf(e.Pos, "unknown built-in %s", e.Name)
	return nil
}

// indexedEnumN is indexedEnum with several leading indices.
func (fs *fstate) indexedEnumN(name string, lead []static.Term, e *syntax.CallE) Ty {
	def := fs.c.enums.at(name)
	if def == nil {
		errf(e.Pos, "internal error: built-in enum '%s' is missing", name)
	}
	idx := append([]static.Term(nil), lead...)
	for _, p := range def.Params[len(lead):] {
		v := fs.fresh(p.Display, p.S)
		v.Names = p.Names
		idx = append(idx, v)
	}
	t := TyEnum{name, idx, def.Linear}
	for _, h := range fs.c.tyInvariants(t) {
		fs.assume(h)
	}
	return t
}
