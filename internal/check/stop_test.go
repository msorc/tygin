package check_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// An abort, todo or exit ends its own path only: what follows a
// conditional one is checked as if it were not there, and the paths that
// go on must agree. Each body is of
//
//	fn f(n: int, a: &arr(int, m)) -> result[int, str]
//
// and has exactly the error want ("" for none).
func TestStopPaths(t *testing.T) {
	const pre = "overflow off\nfn get(n: int) -> result[int, str] { if n == 7 { Err(\"seven\") } else { Ok(n) } }\n" +
		"enum abc { A, B, C }\nfn pick(n: int) -> abc { if n > 3 { A } else if n > 1 { B } else { C } }\n" +
		"fn fst(x: int, y: int) -> int = x\nfn main() { }\nfn f(n: int, a: &arr(int, m)) -> result[int, str] {\n"
	const bounds, assertion = "array index may be out of bounds", "assertion may not hold"
	for _, c := range []struct{ name, body, want string }{
		// Reached after a conditional stop.
		{"value branch", `let x = if n > 3 { todo("x") } else { get(n)? }; Ok(a[0])`, bounds},
		{"value branch, what it leaves", `let x = if n > 3 { todo("x") } else { get(n)? }; assert n <= 3; Ok(x)`, ""},
		{"right of &&", `let b = n > 3 && todo("x"); let c = get(n)?; Ok(a[0])`, bounds},
		{"right of ||", `let b = n > 3 || todo("x"); let c = get(n)?; assert n > 4; Ok(1)`, assertion},
		{"right of ||, what it leaves", `let b = n > 3 || exit(1); let c = get(n)?; assert n > 3; Ok(1)`, ""},
		{"beside a ? right of &&", `let b = n > 3 && (get(n)? > 0 || todo("x")); Ok(a[0])`, bounds},
		{"after a ? right of &&", `let b = n > 3 && { let k = get(n)?; abort("x") }; Ok(a[0])`, bounds},
		{"while condition", `var i = 0; while i < 3 && get(i)? > 0 && (i < 2 || todo("x")) { i = i + 1; } assert false; Ok(i)`, assertion},
		{"while condition, its body", `var i = 0; while get(i)? > 0 && (n > 2 || todo("x")) { let y = a[0]; i = i + 1; } Ok(i)`, bounds},
		{"loop body", `for i in 0..3 { if i == n { exit(1); } let y = get(i)?; } assert n > 3; Ok(1)`, assertion},
		{"break or exit", `for i in 0..3 { if i == n { break; } else { exit(1); } } assert n == 1; Ok(1)`, assertion},
		{"closure", `let g = |x: int| -> int { if x > 3 { exit(1) } else { x } }; let y = g(n); assert false; Ok(y)`, assertion},
		{"types after it", `abort("x"); let y: bool = 3; Ok(1)`, "expected bool, found int"},
		// Owned values: the paths that go on must agree.
		{"owned beside a todo", `let b = arr_new(3, 0); if n > 3 { todo("x") } else { } Ok(1)`, "array 'b' is never freed"},
		{"freed beside a todo, used after", `let b = arr_new(3, 0); if n > 3 { todo("x") } else { free(b); } free(b); Ok(1)`, "'b' was already used up"},
		{"three arms", `let b = arr_new(3, 0); match pick(n) { A => abort("x"), B => { free(b); }, C => { } } Ok(1)`, "'b' is used up in the 'B' arm but not in the 'C' arm"},
		{"conditional abort, then ?", `let b = arr_new(3, 0); if n > 3 { todo("x") } let y = get(n)?; free(b); Ok(y)`, "'b' would leak if this '?' returns early"},
		{"? in a condition with a todo", `let b = arr_new(3, 0); while n > 0 && { let z = get(n)?; todo("x") } { } free(b); Ok(1)`, "'b' would leak if this '?' returns early"},
		{"consumed right of &&", `let b = arr_new(3, 0); let r = n > 3 && { free(b); todo("x") }; Ok(1)`, "the right side of '&&' may not run"},
		{"consumed where it aborts", `var b = arr_new(3, 0); if n > 3 { free(b); abort("x"); } b[0] = 1; free(b); Ok(1)`, ""},
		{"a ? after an abort", `let b = arr_new(3, 0); if n > 3 { abort("x"); let y = get(n)?; } free(b); Ok(1)`, ""},
		// defer and errdefer.
		{"defer", `let b = arr_new(3, 0); defer free(b); if n > 3 { abort("x"); } let k = get(n)?; if k > 1 { todo("x") } else { Ok(b[0]) }`, ""},
		{"defer, the other branch", `defer println(1); if n > 3 { todo("x") } else { Ok(a[0]) }`, bounds},
		{"errdefer", `let b = arr_new(3, 0); errdefer free(b); if n > 3 { abort("x"); } let k = get(n)?; free(b); Ok(k)`, ""},
		{"errdefer, still owned", `let b = arr_new(3, 0); errdefer free(b); if n > 3 { abort("x"); } let k = get(n)?; Ok(k)`, "'b' is used up by this 'errdefer' when a '?' returns early, but it is still owned when no '?' does"},
		{"a closure named exit", `let b = arr_new(3, 0); defer free(b); let exit = |x: int| -> result[int, str] { Ok(x) }; exit(300)`, ""},
		// No type.
		{"? of a todo", `let x: int = todo("x")?; Ok(x)`, "'todo' never gives a value"},
		{"in an operand", `Ok(fst(get(n)?, { let k = get(n)?; todo("x") }))`, "the type of this value is not known: 'todo' never gives one"},
	} {
		t.Run(c.name, func(t *testing.T) {
			path := filepath.Join(t.TempDir(), "p.tgn")
			if err := os.WriteFile(path, []byte(pre+c.body+"\n}\n"), 0o644); err != nil {
				t.Fatal(err)
			}
			msgs := run(t, path)
			if c.want == "" && len(msgs) > 0 || c.want != "" && (len(msgs) != 1 || !strings.Contains(msgs[0], c.want)) {
				t.Errorf("got %q, want %q", msgs, c.want)
			}
		})
	}
}
