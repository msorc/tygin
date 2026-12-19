package load_test

import (
	"regexp"
	"strings"
	"testing"

	"github.com/msorc/tygin/internal/diag"
	"github.com/msorc/tygin/internal/load"
)

// TestGuesses: the names that people and models guess, from what they
// know of other libraries, and what the note must suggest first ("" for
// no suggestion). recv is the type of the first argument ("": unknown);
// a name that starts with '.' is a method call.
func TestGuesses(t *testing.T) {
	t.Setenv("TYGIN_STD", "")
	const all = "import \"std/vec\"\nimport \"std/map\"\nimport \"std/text\"\n"
	for _, c := range []struct {
		name, recv string
		args       int
		want       string
	}{
		// Real ones from the eval sessions.
		{"vec_append", "vec", 2, "vec_push"},
		{"text_get", "text", 2, "byte_at"},
		{"json_nosuch", "json", 1, ""},
		{"parallel_sum", "arr", 1, ""},
		{"serve_kv", "conn", 1, ""},
		{"is_arr", "json", 1, ""},
		// vec and arrays
		{"vec_append", "", 2, "vec_push"},
		{"vec_add", "", 2, "vec_push"},
		{"vec_length", "", 1, "vec_len"},
		{"vec_size", "", 1, "vec_len"},
		{"vec_count", "", 1, "vec_len"},
		{"vec_create", "", 0, "vec_empty"},
		{"vec_at", "", 2, "vec_get"},
		{"vec_contains", "", 2, ""},
		{"vec_index_of", "", 2, "vec_find"},
		{"vec_sort", "", 2, "vec_sort_by"},
		{"vec_remove_last", "", 1, "vec_pop"},
		{"vec_top", "", 1, "vec_last"},
		{"vec_free", "", 1, "free"},
		{"vec_with_capacity", "", 1, "vec_empty_with"},
		{"vec_is_empty", "", 1, "vec_len"},
		{"vector_push", "", 2, "vec_push"},
		{"list_append", "", 2, "vec_push"},
		{".push", "vec", 2, "vec_push"},
		{".append", "vec", 2, "vec_push"},
		{".len", "vec", 1, "vec_len"},
		{".size", "vec", 1, "vec_len"},
		{".get", "vec", 2, "vec_get"},
		{".pop", "vec", 1, "vec_pop"},
		{".sort", "vec", 1, "vec_sort_by"},
		{".push", "arr", 2, "arr_push"},
		{".append", "arr", 2, "arr_push"},
		{".length", "arr", 1, "len"},
		{".size", "arr", 1, "len"},
		{".frobnicate", "vec", 1, ""},
		{"arr_len", "arr", 1, "len"},
		{"array_new", "", 2, "arr_new"},
		{"push", "arr", 2, "arr_push"},
		{"append", "vec", 2, "vec_push"},
		{"append", "text", 2, "append_text"},
		// maps
		{"map_set", "", 3, "map_insert"},
		{"map_add", "", 3, "map_insert"},
		{"map_delete", "", 2, "map_remove"},
		{"map_contains", "", 2, "map_has"},
		{"map_contains_key", "", 2, "map_has"},
		{"map_len", "", 1, "map_size"},
		{"map_length", "", 1, "map_size"},
		{"map_count", "", 1, "map_size"},
		{"map_create", "", 0, "map_empty"},
		{"map_get_or_default", "", 3, "map_get_or"},
		{"map_update", "", 3, "map_insert"},
		{"dict_get", "", 2, "map_get"},
		{".get", "map", 2, "map_get"},
		{".insert", "map", 3, "map_insert"},
		{".set", "map", 3, "map_insert"},
		{".contains_key", "map", 2, "map_has"},
		{".contains", "map", 2, "map_has"},
		{".has", "map", 2, "map_has"},
		{".remove", "map", 2, "map_remove"},
		{".delete", "map", 2, "map_remove"},
		{".len", "map", 1, "map_size"},
		{"hashmap_set", "", 3, "hashmap_insert"},
		{"hashmap_len", "", 1, "hashmap_size"},
		{"set_contains", "", 2, "set_has"},
		{"set_insert", "", 2, "set_add"},
		{"set_len", "", 1, "set_size"},
		{"deque_pop", "", 1, "deque_pop_back"},
		{"deque_size", "", 1, "deque_len"},
		// texts
		{".split", "text", 2, "text_split"},
		{".trim", "text", 1, "text_trim"},
		{".strip", "text", 1, "text_trim"},
		{".starts_with", "text", 2, "text_starts_with"},
		{".startswith", "text", 2, "text_starts_with"},
		{".contains", "text", 2, "text_contains"},
		{".to_upper", "text", 1, "text_upper_ascii"},
		{".find", "text", 2, "text_find"},
		{".index_of", "text", 2, "text_find"},
		{"text_len", "text", 1, "len"},
		{"text_length", "", 1, "len"},
		{"text_split_lines", "", 1, "text_lines"},
		{"text_split_whitespace", "", 1, "text_words"},
		{"text_split_on", "", 2, "text_split"},
		{"text_has_prefix", "", 2, "text_starts_with"},
		{"text_ends", "", 2, "text_ends_with"},
		{"text_index_of", "", 2, "text_find"},
		{"text_to_lower", "", 1, "text_lower_ascii"},
		{"text_strip", "", 1, "text_trim"},
		{"text_substring", "", 3, "slice"},
		{"text_slice", "", 3, "slice"},
		{"text_clone", "", 1, "text_copy"},
		{"text_concat", "", 2, "concat"},
		{"text_append", "", 2, "append_text"},
		{"text_push", "", 2, "append_byte"},
		{"text_equals", "", 2, "text_eq"},
		{"text_to_int", "", 1, "parse_int"},
		{"text_from_int", "", 1, "int_to_text"},
		{"text_free", "", 1, "free"},
		{"textis", "", 2, "text_eq"},
		{"string_split", "", 2, "text_split"},
		{"str_split", "", 2, "text_split"},
		{"substring", "text", 3, "slice"},
		{"atoi", "", 1, "parse_int"},
		{"to_string", "int", 1, "int_to_text"},
		{"to_string", "float", 1, "float_to_text"},
		{"to_text", "str", 1, "text_of"},
		{"int_to_string", "", 1, "int_to_text"},
		{"int_to_str", "", 1, "int_to_text"},
		{"float_to_string", "", 1, "float_to_text"},
		// input, output, files
		{"input", "", 0, "read_line"},
		{"readline", "", 0, "read_line"},
		{"printf", "str", 2, "println"},
		{"print_line", "", 1, "println"},
		{"write_line", "str", 1, "println"},
		{"panic", "str", 1, "abort"},
		{"assert_eq", "", 2, "expect_eq"},
		{"getenv", "str", 1, "get_env"},
		{"args_count", "", 0, "arg_count"},
		{"open", "str", 1, "open_read"},
		{"open_file", "str", 1, "open_read"},
		{"file_open", "str", 1, "open_read"},
		{"file_close", "file", 1, "close_file"},
		{"delete_file", "str", 1, "remove_file"},
		{"read_to_string", "str", 1, "read_file"},
		{"file_read", "str", 1, "read_file"},
		{".close", "file", 1, "close_file"},
		{".write", "file", 2, "write_text"},
		{"sleep", "int", 1, "sleep_ms"},
		{"rand_int", "int", 2, "random_int"},
		{"time_now", "", 0, "now_ms"},
		// other modules
		{"json_stringify", "json", 1, "json_to_text"},
		{"json_unmarshal", "", 1, "json_parse"},
		{"json_get_text", "", 2, "json_get_string"},
		{"json_set", "", 3, "json_with"},
		{"json_object_new", "", 0, "json_object"},
		{"sort_by", "arr", 2, "sort"},
		{"sort_by", "vec", 2, "vec_sort_by"},
		{"maximum", "", 2, "max"},
		{"abs", "int", 1, ""},
		{"abs", "float", 1, "fabs"},
		{"base64_to_text", "", 1, ""},
		{"sha256_hash", "", 1, ""},
		{"hex_to_bytes", "", 1, ""},
		{"url_parse_query", "", 1, "url_query_parse"},
		{"csv_parse", "", 1, ""},
		{"log_warning", "", 1, "log_warn"},
		{"iter_len", "", 1, "iter_count"},
		{"sql_execute", "", 2, "sql_exec"},
		{"sql_close", "", 1, ""},
		{"http_get_body", "", 1, ""},
		// the programmer's own, not written yet
		{"handle_request", "conn", 1, ""},
		{"compute", "int", 1, ""},
		{"process_line", "text", 1, ""},
		{"count_words", "text", 1, ""},
		{"is_digit", "int", 1, ""},
		{"find_max", "arr", 1, ""},
		{"add_item", "", 2, ""},
		{"parse_line", "text", 1, ""},
		{"helper", "", 0, ""},
		{"update", "", 1, ""},
		{"map_is_empty", "map", 1, "map_size"},
		{"text_is_empty", "", 1, "len"},
		{".is_empty", "vec", 1, "vec_len"},
		{"dict", "", 0, "map_empty"},
		{"json_to_string", "", 1, "json_to_text"},
		{"get_value", "", 1, ""},
		{"print_all", "arr", 1, ""},
		{"read_input", "", 0, ""},
		{"swap", "arr", 3, ""},
		{"insert", "", 2, ""},
	} {
		res, err := load.LoadSource("a.tgn", all+"fn main() { }\n", load.Options{})
		if err != nil {
			t.Fatal(err)
		}
		e := diag.Errorf(diag.Pos{Line: 1, Col: 1}, "unknown function '%s'", c.name)
		n, method := strings.CutPrefix(c.name, ".")
		e.Ask = &diag.Ask{Name: n, Kind: "function", Recv: c.recv, Method: method, Args: c.args}
		got := first(res.Hinted(e).Notes)
		if got != c.want {
			t.Errorf("%s of %q, %d argument(s): want %q, got %s", c.name, c.recv, c.args, c.want, got)
		}
	}
}

var suggestedRe = regexp.MustCompile(`^did you mean (?:'(?:\w+\.)?(\w+)'|one of these\?\n(?:fn )?(\w+))`)

// first is the first name that the notes suggest.
func first(notes []string) string {
	for _, n := range notes {
		if m := suggestedRe.FindStringSubmatch(n); m != nil {
			return m[1] + m[2]
		}
	}
	return ""
}
