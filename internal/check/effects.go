package check

import (
	"fmt"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/syntax"
)

// What a parallel loop runs (parallel.go) may only compute: its
// iterations run at once and in any order, and must leave the bits of the
// sequential loop. Once every body is checked, the calls in the program
// are resolved as the C generator sees them (instances, impls picked by
// type, operators), so this walks from the loop through every function it
// can reach and rejects what is not on the list below. A call whose
// target is not known (a function value, a trait object) is rejected.

// parallelBuiltins are the built-ins a parallel loop may run: they
// depend on their arguments alone, wait for nothing and share no state in
// C. A new built-in is rejected until it is added here.
var parallelBuiltins = map[string]bool{
	"len": true, "arr_new": true, "replace": true, "free": true, "slice": true,
	"arr_empty": true, "arr_push": true, "arr_pop": true,
	"try_get": true, "try_set": true, "try_div": true, "black_box": true,
	"abort":   true, // stops the program, as a failed runtime check does: std's collections call it when they cannot grow
	"todo":    true,
	"text_of": true, "concat": true, "append_text": true, "append_byte": true, "byte_at": true,
	"text_eq": true, "text_cmp": true, "int_to_text": true, "parse_int": true, "parse_u64": true, "u64_to_text": true,
	"text_to_bytes": true, "bytes_to_text": true, "bytes_to_ints": true, "ints_to_bytes": true,
	"to_i128": true, syntax.FmtName: true,
	"hash_seed": true, // the same in every iteration
}

func parallelBuiltin(name string) bool {
	return parallelBuiltins[name] || floatBuiltins[name] || fixedBuiltins[name] || u64Builtins[name]
}

// builtinEffect says what a rejected built-in does.
func builtinEffect(name string) string {
	switch name {
	case "print", "println":
		return "prints"
	case "read_int", "read_byte", "read_line":
		return "reads the input"
	case "now_ms", "now_ns", "wall_time_s":
		return "reads a clock"
	case "random_int", "random_float", "random_bytes", "seed_random":
		return "uses the program's random numbers"
	case "channel", "send", "recv", "clone", "close", "watch_signals":
		return "uses a channel"
	case "sleep_ms", "join":
		return "waits"
	case "yield_now":
		return "lets other tasks run"
	case "exit":
		return "ends the program"
	case "expect", "expect_eq":
		return "may stop the program"
	case "arg", "arg_count", "get_env", "process_id":
		return "reads what the program was started with"
	case "accept", "bind_udp", "close_conn", "close_file", "close_listener", "close_udp", "connect_tcp", "connect_tcp_within", "connect_tls",
		"connect_tls_ca", "connect_tls_with", "connect_unix", "file_exists", "file_info", "file_pos", "file_size", "flush", "list_dir", "listen_tcp", "listen_tls",
		"listen_tls_with", "listen_unix", "listen_inherited", "set_keepalive", "set_nodelay", "start_tls", "tls_alpn", "tls_peer_verified",
		"local_port", "make_dir", "open_read", "open_write", "open_append", "open_update", "open_new", "file_perms", "chmod",
		"lock_file", "try_lock_file", "unlock_file", "read_bytes", "read_line_from", "read_text", "read_text_within",
		"recv_from", "remove_dir", "remove_file", "seek_file", "send_to", "wait_readable", "write_bytes", "write_text", "write_text_within",
		"spawn_process", "spawn_process_with", "wait_process", "kill_process":
		return "does input or output"
	case "real", "same_value":
		return "exists only in proofs"
	}
	return "is not known to only compute"
}

// effect is something a parallel loop must not do, found at pos in the
// function via ends with (empty: in the loop itself).
type effect struct {
	pos  diag.Pos
	what string
	via  []string
}

type effects struct {
	fns  map[string]*syntax.FnDecl // as the C generator finds them
	seen map[*syntax.FnDecl]bool   // by the loop being checked
}

// parallelEffects checks every parallel loop of a program whose bodies
// have no errors.
func (c *checker) parallelEffects(prog *syntax.Program) []*diag.Error {
	ef := &effects{fns: map[string]*syntax.FnDecl{}}
	for _, d := range prog.Decls {
		if d.Kind == syntax.KFn && len(d.TypeParams) == 0 {
			ef.fns[d.Name] = d
			if d.CName != "" {
				ef.fns[d.CName] = d
			}
		}
	}
	var errs []*diag.Error
	for _, d := range prog.Decls {
		if d.Kind != syntax.KFn || len(d.TypeParams) > 0 || d.Body == nil {
			continue
		}
		walkExpr(d.Body, func(x syntax.Expr) {
			b, ok := x.(*syntax.BlockE)
			if !ok {
				return
			}
			for _, s := range b.Stmts {
				f, ok := s.(*syntax.ForS)
				if !ok || f.Par == nil {
					continue
				}
				ef.seen = map[*syntax.FnDecl]bool{}
				e := ef.in(f.Body)
				if e == nil {
					continue
				}
				pos := e.pos
				err := diag.Errorf(pos, "a parallel loop may only compute, but this %s", e.what)
				if len(e.via) > 0 {
					err = diag.Errorf(pos, "a parallel loop may only compute, but it calls '%s', which %s", e.via[0], e.what)
					if len(e.via) > 1 {
						err.Note("through %s", strings.Join(e.via, " -> "))
					}
				}
				err.Note("the iterations run at once and in any order; do this before or after the loop")
				if d.InstPos != (diag.Pos{}) {
					noteInstance(d, err)
				}
				if !hasDiag(errs, err) {
					errs = append(errs, err)
				}
			}
		})
	}
	return errs
}

// in finds the first effect of running e.
func (ef *effects) in(e syntax.Expr) *effect {
	var found *effect
	walkRun(e, func(pos diag.Pos, what string, call *syntax.CallE) {
		if found != nil {
			return
		}
		if call == nil {
			found = &effect{pos: pos, what: what}
			return
		}
		found = ef.call(call)
	})
	return found
}

func (ef *effects) call(e *syntax.CallE) *effect {
	bad := func(what string) *effect { return &effect{pos: e.Pos, what: what} }
	switch {
	case e.Indirect != nil || e.Field != nil:
		return bad("calls a function value, which may do anything")
	case e.Dyn != nil:
		return bad("calls a method of a trait object, which may do anything")
	case e.Ctor != nil || e.FnValue || e.DynPack != nil:
		return nil
	case e.Spawn:
		return bad("starts a task")
	}
	name := e.CName
	if name == "" {
		name = e.Name
	}
	d := ef.fns[name]
	if d == nil {
		if parallelBuiltin(e.Name) {
			return nil
		}
		return bad(fmt.Sprintf("%s ('%s')", builtinEffect(e.Name), e.Name))
	}
	if d.Extern {
		if d.Parallel {
			return nil
		}
		return bad(fmt.Sprintf("calls the extern fn '%s', and C code may do anything (if it only computes, end its declaration with 'parallel')", d.Name))
	}
	if ef.seen[d] {
		return nil // looked at already, or being looked at (recursion)
	}
	ef.seen[d] = true
	if inner := ef.in(d.Body); inner != nil {
		return &effect{pos: e.Pos, what: inner.what, via: append([]string{d.Name}, inner.via...)}
	}
	return nil
}

// walkRun calls f for every call that code e makes when it runs, and
// for everything else a parallel loop must not do (call nil). What is
// erased is skipped. It names every kind of expression and statement, so
// that a new one is not taken for harmless.
func walkRun(e syntax.Expr, f func(pos diag.Pos, what string, call *syntax.CallE)) {
	go1 := func(es ...syntax.Expr) {
		for _, x := range es {
			walkRun(x, f)
		}
	}
	switch e := e.(type) {
	case nil, *syntax.IntE, *syntax.BoolE, *syntax.StrE, *syntax.FloatE, *syntax.UnitE, *syntax.VarE,
		*syntax.QuantE, *syntax.UpdE, *syntax.ClosureE:
	case *syntax.UnE:
		if e.Call != nil {
			go1(e.Call)
			return
		}
		go1(e.X)
	case *syntax.BinE:
		if e.Call != nil {
			go1(e.Call)
			return
		}
		go1(e.L, e.R)
	case *syntax.IndexE:
		go1(e.Arr, e.Idx)
	case *syntax.SliceE: // a view (view.go); elsewhere it is erased code
		go1(e.Arr, e.Lo, e.Hi)
	case *syntax.FieldE:
		go1(e.X)
	case *syntax.TupleE:
		go1(e.Elems...)
	case *syntax.RecE:
		for _, x := range e.Fields {
			go1(x.Val)
		}
	case *syntax.IfE:
		go1(e.Cond, e.Then, e.Else)
	case *syntax.MatchE:
		go1(e.Scrut)
		for _, a := range e.Arms {
			go1(a.Body)
		}
	case *syntax.SelectE:
		f(e.Pos, "waits for a channel", nil)
	case *syntax.CallE:
		if e.Erased {
			return
		}
		go1(e.Args...)
		f(e.Pos, "", e)
	case *syntax.BlockE:
		for _, s := range e.Stmts {
			switch s := s.(type) {
			case *syntax.AssertS, *syntax.RevealS, *syntax.BreakS, *syntax.ContinueS:
			case *syntax.LetS:
				if !s.Ghost {
					go1(s.Val)
				}
			case *syntax.VarS:
				if !s.Ghost {
					go1(s.Val)
				}
			case *syntax.AssignS:
				if c, ok := s.Val.(*syntax.CallE); ok && s.Reduce != "" {
					go1(c.Args[1]) // 's = max(s, e)': no call (reduce.go)
				} else if !s.Ghost {
					go1(s.Val)
				}
			case *syntax.LetTupS:
				go1(s.Val)
			case *syntax.LetRecS:
				go1(s.Val)
			case *syntax.AssignIdxS:
				go1(s.Arr, s.Idx, s.Val)
			case *syntax.AssignFieldS:
				go1(s.Place, s.Val)
			case *syntax.ExprS:
				go1(s.X)
			case *syntax.ReturnS:
				go1(s.Val)
			case *syntax.WhileS:
				go1(s.Cond, s.Body)
			case *syntax.ForS:
				go1(s.Iter, s.Lo, s.Hi, s.Step, s.Body)
			case *syntax.SpawnS:
				f(s.Pos, "starts a task", nil)
			default:
				f(s.StmtPos(), "is not known to only compute", nil)
			}
		}
		go1(e.Result)
	default:
		f(e.Info().Pos, "is not known to only compute", nil)
	}
}
