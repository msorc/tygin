package names

import (
	"strings"

	"github.com/msorc/tygin/internal/syntax"
)

// Builtins gives the signature of every built-in function, as a
// declaration would write it. A built-in that takes values of several
// types names them: T is any type, 'str | text' either one.
var Builtins = map[string]string{}

// builtinSigs is the source of Builtins, one signature a line.
const builtinSigs = `
arr_new(n: int, v: T) -> arr(T, n)
arr_empty[T = E](cap: int) -> arr(E, 0)
arr_push(a: arr(T, n), x: T) -> arr(T, n + 1)
arr_pop(a: arr(T, n)) -> (T, arr(T, n - 1))
len(a: &arr(T, n) | &text(n)) -> int(n)
free(x: T)
slice(a: &arr(T, n) | &text(n), i: int, j: int) -> arr(T, j - i) | text(j - i)
replace(a: &arr(T, n), i: int, v: T) -> T
try_get(a: &arr(T, n), i: int) -> maybe[T]
try_set(a: &arr(T, n), i: int, v: T) -> bool
try_div(a: int, b: int) -> maybe[int]
print(x: T)
println(x: T)
read_int() -> int
read_byte() -> int
read_line() -> line
read_line_from(f: &file | &conn) -> line
arg_count() -> int
arg(i: int) -> text
get_env(name: str | &text) -> env
process_id() -> int
sleep_ms(ms: int)
now_ms() -> int
now_ns() -> int
wall_time_s() -> int
float_bits(x: float) -> u64
float_from_bits(b: u64) -> float
f32_bits(x: f32) -> u32
f32_from_bits(b: u32) -> f32
abort(msg: str | &text)
todo(why: str)
exit(code: int)
random_int(lo: int, hi: int) -> int
random_float() -> float
seed_random(s: int)
random_bytes(n: int) -> text(n)
hash_seed() -> u64
text_of(s: str) -> text
concat(a: &text(n), b: &text(m)) -> text(n + m)
append_text(a: text(n), b: &text(m)) -> text(n + m)
append_byte(a: text(n), b: int) -> text(n + 1)
byte_at(t: &text(n), i: int) -> int
text_eq(a: &text, b: &text) -> bool
text_cmp(a: &text, b: &text) -> int
int_to_text(x: int) -> text
u64_to_text(x: u64) -> text
float_to_text(x: float) -> text
f32_to_text(x: f32) -> text
parse_int(t: &text) -> maybe_int
parse_u64(t: &text) -> maybe_u64
parse_float(t: &text) -> maybe_float
parse_f32(t: &text) -> maybe_f32
text_to_bytes(t: &text(n)) -> arr(u8, n)
bytes_to_text(a: &arr(u8, n)) -> text(n)
bytes_to_ints(a: &arr(u8, n)) -> arr(int, n)
ints_to_bytes(a: &arr(int, n)) -> arr(u8, n)
open_read(path: str | &text) -> opened
open_write(path: str | &text) -> opened
open_append(path: str | &text) -> opened
open_update(path: str | &text) -> opened
open_new(path: str | &text) -> opened
write_text(f: &file | &conn, x: str | &text) -> bool
write_bytes(f: &file | &conn, a: &arr(u8, n), i: int, j: int) -> bool
read_bytes(f: &file | &conn, a: &arr(u8, n), i: int, j: int) -> bytes_read(j - i)
seek_file(f: &file, pos: int) -> bool
file_pos(f: &file) -> int
file_size(f: &file) -> int
flush(f: &file | &conn) -> bool
close_file(f: file) -> bool
remove_file(path: str | &text) -> bool
list_dir(path: str | &text) -> listing
make_dir(path: str | &text) -> bool
remove_dir(path: str | &text) -> bool
file_info(path: str | &text) -> file_stat
file_exists(path: str | &text) -> bool
file_perms(path: str | &text) -> perms
chmod(path: str | &text, mode: int) -> bool
lock_file(f: &file, exclusive: bool) -> bool
try_lock_file(f: &file, exclusive: bool) -> bool
unlock_file(f: &file) -> bool
listen_tcp(host: str | &text, port: int) -> listened
accept(l: &listener) -> accepted
connect_tcp(host: str | &text, port: int) -> connected
connect_tcp_within(host: str | &text, port: int, ms: int) -> connected
write_text_within(c: &conn, x: str | &text, ms: int) -> bool
local_port(x: &listener | &conn | &udp) -> int
read_text(c: &conn | &file, max: int) -> chunk(max)
read_text_within(c: &conn, max: int, ms: int) -> timed_chunk(max)
wait_readable(h: &conn | &listener | &udp, ms: int) -> bool
bind_udp(host: str | &text, port: int) -> bound
send_to(u: &udp, host: str | &text, port: int, x: str | &text) -> bool
recv_from(u: &udp, max: int) -> datagram(max)
close_conn(c: conn) -> bool
close_listener(l: listener) -> bool
close_udp(u: udp) -> bool
connect_tls(host: str | &text, port: int) -> connected(true)
connect_tls_ca(host: str | &text, port: int, ca: str | &text) -> connected(true)
connect_tls_with(host, port, ca, cert, key, alpn, ms) -> connected(true)
start_tls(c: conn, host, ca, cert, key, alpn, ms) -> connected(true)
listen_tls(host: str | &text, port: int, cert: str | &text, key: str | &text) -> listened(true)
listen_tls_with(host, port, cert, key, client_ca, require: bool, alpn) -> listened(true)
tls_alpn(c: &conn) -> negotiated
tls_peer_verified(c: &conn) -> bool
connect_unix(path: str | &text) -> connected(false)
listen_unix(path: str | &text) -> listened(false)
listen_inherited() -> listened(false)
set_nodelay(c: &conn, on: bool) -> bool
set_keepalive(c: &conn, on: bool) -> bool
spawn_process(argv: &arr(str, n) | &arr(text, n), stdin: stdio, stdout: stdio, stderr: stdio) -> spawned
spawn_process_with(argv, env, dir, stdin: stdio, stdout: stdio, stderr: stdio) -> spawned
wait_process(p: process) -> int
kill_process(p: &process, sig: signal) -> bool
watch_signals(s: signal, ...) -> receiver[signal]
to_float(x: int | f32 | u64 | i128) -> float
to_int(x: float | f32 | u64 | i128) -> int
to_f32(x: float | int) -> f32
to_u64(x: int | i128) -> u64
wrap_u64(x: int) -> u64
to_i128(x: int | u64) -> i128
real(x: int | float)
same_value(a: T, b: T)
sqrt(x: float) -> float
floor(x: float) -> float
ceil(x: float) -> float
fabs(x: float) -> float
round(x: float) -> float
pow(x: float, y: float) -> float
exp(x: float) -> float
log(x: float) -> float
sin(x: float) -> float
cos(x: float) -> float
tan(x: float) -> float
atan2(y: float, x: float) -> float
pi() -> float
inf() -> float
nan() -> float
inf_f32() -> f32
nan_f32() -> f32
is_nan(x: float | f32) -> bool
is_finite(x: float | f32) -> bool
channel[T = E](capacity: int) -> (sender[E], receiver[E])
send(tx: &sender[T], v: T)
recv(rx: &receiver[T]) -> T
clone(tx: &sender[T]) -> sender[T]
close(e: sender[T] | receiver[T])
join(t: task[T]) -> T
yield_now()
expect(cond: bool)
expect_eq(got: T, want: T)
black_box(x: T) -> T
`

func init() {
	for _, l := range strings.Split(strings.TrimSpace(builtinSigs), "\n") {
		Builtins[l[:strings.IndexAny(l, "([")]] = l
	}
	for _, w := range syntax.FixedTypes { // to_u8(x), wrap_u8(x), ...
		Builtins["to_"+w] = "to_" + w + "(x: int) -> " + w
		Builtins["wrap_"+w] = "wrap_" + w + "(x: int) -> " + w
	}
}

// builtinCand is the built-in n as a candidate.
func builtinCand(n string) Cand {
	sig := Builtins[n]
	c := Cand{Name: n, Kind: Func, Sig: sig, Near: true}
	open := strings.Index(sig, "(")
	end, depth := open, 0
	for i := open; i < len(sig); i++ {
		switch sig[i] {
		case '(', '[':
			depth++
		case ')', ']':
			depth--
		case ',':
			if depth == 1 {
				c.Params++
			}
		}
		if depth == 0 {
			end = i
			break
		}
	}
	list := sig[open+1 : end]
	if list == "" {
		c.Params = 0
		return c
	}
	c.Params++
	if strings.Contains(list, "...") {
		c.Params = -1
	}
	if _, ty, ok := strings.Cut(list, ": "); ok {
		depth = 0
		for i, r := range ty {
			if r == '(' || r == '[' {
				depth++
			} else if r == ')' || r == ']' {
				depth--
			} else if r == ',' && depth == 0 {
				ty = ty[:i]
				break
			}
		}
		for _, alt := range strings.Split(ty, " | ") {
			c.Recv = append(c.Recv, Head(alt))
		}
		if c.Recv[0] == "T" {
			c.Recv = nil
		}
	}
	return c
}

// Head is the head of a type's text: 'vec' for '&vec[T](n, c)', without
// the prefix of an import.
func Head(ty string) string {
	ty = strings.TrimLeft(ty, "&")
	if i := strings.IndexAny(ty, "([ "); i >= 0 {
		ty = ty[:i]
	}
	return ty[strings.LastIndex(ty, ".")+1:]
}

// BuiltinCands lists the built-in functions, types and variants as
// candidates.
func BuiltinCands() []Cand {
	out := make([]Cand, 0, len(Builtins))
	for n := range Builtins {
		out = append(out, builtinCand(n))
	}
	for _, n := range []string{"option", "result", "maybe", "text", "file", "conn", "listener", "udp", "process", "sender", "receiver", "task", "signal"} {
		out = append(out, Cand{Name: n, Kind: Type, Near: true})
	}
	for _, v := range []string{"None", "Some(value: T)", "Ok(value: T)", "Err(error: E)", "Nothing", "Just(value: T)", "Eof", "Line(t: text)",
		"OpenFailed(code: int)", "Opened(f: file)", "NotInt", "IsInt(value: int)", "NotFloat", "IsFloat(value: float)", "Unset", "Set(value: text)"} {
		n, _, _ := strings.Cut(v, "(")
		out = append(out, Cand{Name: n, Kind: Variant, Near: true, Sig: v})
	}
	return out
}
