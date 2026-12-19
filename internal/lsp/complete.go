package lsp

import (
	"encoding/json"
	"sort"
	"strings"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/format"
	"github.com/msorc/tygin/internal/load"
	"github.com/msorc/tygin/internal/syntax"
)

// ---- incremental sync ----

// change is one entry of didChange's contentChanges: a range edit, or
// the whole text when Range is nil.
type change struct {
	Range *lspRange `json:"range"`
	Text  string    `json:"text"`
}

// edit applies changes, in order, to an open document.
func (s *Server) edit(uri string, changes []change, version int) {
	s.mu.Lock()
	d := s.docs[uri]
	if d == nil {
		d = &document{uri: uri, path: uriToPath(uri)}
		s.docs[uri] = d
	}
	for _, c := range changes {
		d.text = applyChange(d.text, c)
	}
	d.version = version
	s.mu.Unlock()
	s.schedule(uri)
}

func applyChange(text string, c change) string {
	if c.Range == nil {
		return c.Text
	}
	start, end := offset(text, c.Range.Start), offset(text, c.Range.End)
	if end < start {
		start, end = end, start
	}
	return text[:start] + c.Text + text[end:]
}

// offset converts an LSP position (0-based line, UTF-16 column) to a
// byte offset in text, clamped to the text and to the line.
func offset(text string, p lspPos) int {
	off := 0
	for line := 0; line < p.Line; line++ {
		i := strings.IndexByte(text[off:], '\n')
		if i < 0 {
			return len(text)
		}
		off += i + 1
	}
	l := text[off:]
	if i := strings.IndexByte(l, '\n'); i >= 0 {
		l = l[:i]
	}
	return off + byteCol(l, p.Character)
}

// ---- completion ----

// LSP CompletionItemKind values.
const (
	kindFunction   = 3
	kindVariable   = 6
	kindField      = 5
	kindModule     = 9
	kindEnum       = 13
	kindKeyword    = 14
	kindInterface  = 8
	kindEnumMember = 20
	kindConstant   = 21
	kindStruct     = 22
)

var completionKeywords = []string{
	"fn", "lemma", "axiom", "spec", "let", "var", "if", "else", "match", "while", "for", "in", "parallel", "owns", "reduce",
	"invariant", "decreases", "requires", "ensures", "writes", "assert", "assume", "ghost", "checked", "trusted", "test", "bench", "convert", "forall", "exists", "opaque", "reveal", "by", "defer", "errdefer",
	"type", "enum", "impl", "trait", "const", "operator", "Self", "where", "import", "pub", "spawn", "true", "false", "extern", "link", "drop",
	"int", "bool", "nat", "u8", "u16", "u32", "i8", "i16", "i32", "u64", "i128", "str", "float", "f32", "real", "unit", "arr", "seq", "text", "file", "conn", "listener", "udp", "process",
}

var completionBuiltins = map[string]string{
	"arr_new": "arr_new(n, v)", "arr_empty": "arr_empty[T = int](cap)", "arr_push": "arr_push(a, x)", "arr_pop": "arr_pop(a)", "try_get": "try_get(a, i)", "try_set": "try_set(a, i, v)", "try_div": "try_div(a, b)", "replace": "replace(a, i, v)", "free": "free(a)", "len": "len(a)", "print": "print(x)", "expect": "expect(cond)", "expect_eq": "expect_eq(a, b)",
	"println": "println(x)", "read_int": "read_int()", "read_byte": "read_byte()", "channel": "channel[T, n?](capacity)",
	"send": "send(ch, v)", "recv": "recv(ch)", "clone": "clone[n?](ch)", "close": "close(ch)",
	"text_of": "text_of(s)", "concat": "concat(a, b)", "append_text": "append_text(t, u)",
	"append_byte": "append_byte(t, b)", "slice": "slice(a, i, j)", "byte_at": "byte_at(t, i)",
	"text_to_bytes": "text_to_bytes(t)", "bytes_to_text": "bytes_to_text(a)", "bytes_to_ints": "bytes_to_ints(a)", "ints_to_bytes": "ints_to_bytes(a)",
	"text_eq": "text_eq(a, b)", "text_cmp": "text_cmp(a, b)", "int_to_text": "int_to_text(x)", "u64_to_text": "u64_to_text(x)", "parse_u64": "parse_u64(t)",
	"parse_int": "parse_int(t)", "read_line": "read_line()", "read_line_from": "read_line_from(f)",
	"open_read": "open_read(path)", "open_write": "open_write(path)", "open_append": "open_append(path)",
	"open_update": "open_update(path)", "open_new": "open_new(path)", "file_perms": "file_perms(path)", "chmod": "chmod(path, mode)",
	"lock_file": "lock_file(f, exclusive)", "try_lock_file": "try_lock_file(f, exclusive)", "unlock_file": "unlock_file(f)", "write_text": "write_text(f, t)",
	"close_file": "close_file(f)", "remove_file": "remove_file(path)", "process_id": "process_id()",
	"arg_count": "arg_count()", "arg": "arg(i)", "get_env": "get_env(name)",
	"flush": "flush(f)", "listen_tcp": "listen_tcp(host, port)", "accept": "accept(l)",
	"connect_tcp": "connect_tcp(host, port)", "local_port": "local_port(l)", "read_text": "read_text(c, max)",
	"close_conn": "close_conn(c)", "close_listener": "close_listener(l)", "close_udp": "close_udp(u)",
	"spawn_process": "spawn_process(argv, stdin, stdout, stderr)", "spawn_process_with": "spawn_process_with(argv, env, dir, stdin, stdout, stderr)",
	"wait_process": "wait_process(p)", "kill_process": "kill_process(p, sig)", "watch_signals": "watch_signals(SigInt, SigTerm)",
	"read_text_within": "read_text_within(c, max, ms)", "write_text_within": "write_text_within(c, x, ms)", "connect_tcp_within": "connect_tcp_within(host, port, ms)", "wait_readable": "wait_readable(h, ms)", "bind_udp": "bind_udp(host, port)",
	"send_to": "send_to(u, host, port, x)", "recv_from": "recv_from(u, max)", "list_dir": "list_dir(path)", "file_info": "file_info(path)", "file_exists": "file_exists(path)",
	"write_bytes": "write_bytes(f, a, i, j)", "read_bytes": "read_bytes(f, a, i, j)",
	"seek_file": "seek_file(f, pos)", "file_pos": "file_pos(f)", "file_size": "file_size(f)",
	"make_dir": "make_dir(path)", "remove_dir": "remove_dir(path)",
	"connect_tls": "connect_tls(host, port)", "connect_tls_ca": "connect_tls_ca(host, port, ca)",
	"listen_tls":       "listen_tls(host, port, cert, key)",
	"connect_tls_with": "connect_tls_with(host, port, ca, cert, key, alpn, ms)",
	"listen_tls_with":  "listen_tls_with(host, port, cert, key, client_ca, require, alpn)",
	"tls_alpn":         "tls_alpn(c)", "tls_peer_verified": "tls_peer_verified(c)",
	"connect_unix": "connect_unix(path)", "listen_unix": "listen_unix(path)",
	"set_nodelay": "set_nodelay(c, on)", "set_keepalive": "set_keepalive(c, on)",
	"sleep_ms": "sleep_ms(ms)", "join": "join(t)", "yield_now": "yield_now()", "to_float": "to_float(i)", "to_int": "to_int(x)", "to_u64": "to_u64(x)", "wrap_u64": "wrap_u64(x)", "to_i128": "to_i128(x)", "real": "real(x)", "same_value": "same_value(a, b)", "sqrt": "sqrt(x)",
	"floor": "floor(x)", "ceil": "ceil(x)", "fabs": "fabs(x)",
	"pow": "pow(x, y)", "exp": "exp(x)", "log": "log(x)", "sin": "sin(x)", "cos": "cos(x)", "tan": "tan(x)",
	"atan2": "atan2(y, x)", "round": "round(x)", "pi": "pi()", "inf": "inf()", "nan": "nan()", "inf_f32": "inf_f32()", "nan_f32": "nan_f32()", "is_nan": "is_nan(x)", "is_finite": "is_finite(x)", "parse_float": "parse_float(t)",
	"float_to_text": "float_to_text(x)", "to_f32": "to_f32(x)", "parse_f32": "parse_f32(t)", "f32_to_text": "f32_to_text(x)", "now_ms": "now_ms()", "now_ns": "now_ns()",
	"float_bits": "float_bits(x)", "float_from_bits": "float_from_bits(b)", "f32_bits": "f32_bits(x)", "f32_from_bits": "f32_from_bits(b)", "wall_time_s": "wall_time_s()",
	"random_int": "random_int(lo, hi)", "random_float": "random_float()", "seed_random": "seed_random(s)", "abort": "abort(msg)", "todo": "todo(why)", "exit": "exit(code)",
}

func init() {
	for _, w := range syntax.FixedTypes { // to_u8(x), wrap_u8(x), ...
		completionBuiltins["to_"+w] = "to_" + w + "(x)"
		completionBuiltins["wrap_"+w] = "wrap_" + w + "(x)"
	}
}

type completionItem struct {
	Label  string `json:"label"`
	Kind   int    `json:"kind"`
	Detail string `json:"detail,omitempty"`
}

func (s *Server) completion(req request) {
	var p textDocPos
	json.Unmarshal(req.Params, &p)
	d := s.doc(p.TextDocument.URI)
	if d == nil {
		s.reply(req.ID, nil)
		return
	}
	res := s.program(d)
	items := complete(res, d, p.Position)
	if items == nil {
		items = []completionItem{}
	}
	s.reply(req.ID, map[string]any{"isIncomplete": false, "items": items})
}

// complete lists what may be written at pos. After 'm.' with m an import
// name it lists that file's declarations; after 'v.' with v a local
// record, v's fields. Otherwise: locals bound earlier in the enclosing
// function, top-level declarations, built-ins and keywords.
func complete(res *load.Result, d *document, pos lspPos) []completionItem {
	l := lineText(d.text, pos.Line+1)
	i := byteCol(l, pos.Character)
	start := i
	for start > 0 && isWord(l[start-1]) {
		start--
	}
	var items []completionItem
	seen := map[string]bool{}
	add := func(label string, kind int, detail string) {
		if !seen[label] {
			seen[label] = true
			items = append(items, completionItem{label, kind, detail})
		}
	}
	at := diag.Pos{Line: pos.Line + 1, Col: start + 1}
	if start > 0 && l[start-1] == '.' {
		q := start - 1
		for q > 0 && isWord(l[q-1]) {
			q--
		}
		before := l[q : start-1]
		if res != nil && res.Root != nil {
			if g := res.Root.Aliases[before]; g != nil {
				for _, h := range g.ExportFiles() {
					declItems(h, add, g.Exports)
				}
				return items
			}
		}
		// v.field: the fields of a local record, from its inferred type
		if res != nil {
			for _, b := range localsBefore(res, d, at) {
				if b.name == before {
					for _, f := range fieldsOf(res, b.ty) {
						add(f.Name, kindField, format.TypeString(f.Ty))
					}
				}
			}
		}
		return items
	}
	if res != nil {
		for _, b := range localsBefore(res, d, at) {
			add(b.name, kindVariable, b.ty)
		}
		if res.Root != nil && res.Root.Prog != nil {
			// the file's own names and the pub ones of its plain imports
			declItems(res.Root, add, nil)
			for _, g := range res.Root.PlainImports() {
				for _, h := range g.ExportFiles() {
					declItems(h, add, g.Exports)
				}
			}
		}
		if res.Root != nil {
			for alias, g := range res.Root.Aliases {
				add(alias, kindModule, "import \""+g.Path+"\" as "+alias)
			}
		}
	}
	names := make([]string, 0, len(completionBuiltins))
	for n := range completionBuiltins {
		names = append(names, n)
	}
	sort.Strings(names)
	for _, n := range names {
		add(n, kindFunction, completionBuiltins[n])
	}
	for _, k := range completionKeywords {
		add(k, kindKeyword, "")
	}
	return items
}

// declItems adds the top-level declarations of f (those keep accepts,
// when keep is not nil), without the prefix the loader gave them.
func declItems(f *load.File, add0 func(string, int, string), keep func(string) bool) {
	short := f.Written
	add := func(n string, kind int, detail string) {
		if keep == nil || keep(n) {
			add0(n, kind, detail)
		}
	}
	for _, it := range f.Prog.Items {
		switch {
		case it.Fn != nil:
			add(short(it.Fn.Name), kindFunction, format.Signature(it.Fn))
		case it.Impl != nil && it.Impl.Trait == "":
			for _, fd := range it.Impl.Fns {
				add(short(fd.Name), kindFunction, format.Signature(fd))
			}
		case it.Trait != nil:
			add(short(it.Trait.Name), kindInterface, "trait "+it.Trait.Name)
			for _, fd := range it.Trait.Methods {
				add(short(fd.Name), kindFunction, format.Signature(fd))
			}
		case it.Type != nil:
			add(short(it.Type.Name), kindStruct, "type "+it.Type.Name)
		case it.Const != nil:
			add(short(it.Const.Name), kindConstant, format.Const(it.Const))
		case it.Extern != nil:
			add(short(it.Extern.Name), kindStruct, format.ExternType(it.Extern))
		case it.Enum != nil:
			add(short(it.Enum.Name), kindEnum, "enum "+it.Enum.Name)
			for _, v := range it.Enum.Variants {
				add(short(v.Name), kindEnumMember, it.Enum.Name+"."+short(v.Name))
			}
		}
	}
}

type local struct {
	name, ty string
}

// localsBefore lists the locals of the root-file function around at
// that are bound before it, from the last check (latest binding first),
// or the function's parameters when there is no check yet.
func localsBefore(res *load.Result, d *document, at diag.Pos) []local {
	root := res.Root.Prog
	if root == nil {
		return nil
	}
	var fn *syntax.FnDecl
	for _, decl := range root.Decls {
		if end := root.Layout.Ends[decl]; !at.Before(decl.Pos) && !end.Before(at) {
			fn = decl
		}
	}
	if fn == nil {
		return nil
	}
	var out []local
	for _, b := range d.info.Bindings("") {
		if !b.Pos.Before(at) || b.Pos.Before(fn.Pos) || root.Layout.Ends[fn].Before(b.Pos) {
			continue
		}
		out = append([]local{{b.Name, b.Type}}, out...)
	}
	for _, p := range fn.Params {
		out = append(out, local{p.Name, format.TypeString(p.Ty)})
	}
	return out
}

// fieldsOf finds the record type named by a type string such as
// "&order(s, 30)" and returns its fields.
func fieldsOf(res *load.Result, ty string) []syntax.FieldDecl {
	name := strings.TrimPrefix(ty, "&")
	if i := strings.IndexAny(name, "(["); i >= 0 {
		name = name[:i]
	}
	for _, f := range res.Files {
		if f.Prog == nil {
			continue
		}
		for _, td := range f.Prog.Types {
			if td.Name == name {
				return td.Fields
			}
		}
	}
	return nil
}
