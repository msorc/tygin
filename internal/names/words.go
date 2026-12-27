package names

import "strings"

// nouns gives the types and modules a word of a name is about. A word
// may mean several: a 'list' is a vec or an array.
var nouns = map[string][]string{
	"vec": {"vec"}, "vector": {"vec"}, "vectors": {"vec"}, "list": {"vec", "arr", "jlist"}, "arraylist": {"vec"},
	"arr": {"arr"}, "array": {"arr", "vec"},
	"text": {"text"}, "string": {"text"}, "strings": {"text"}, "str": {"text", "str"},
	"map": {"map"}, "dict": {"map", "hashmap"}, "dictionary": {"map", "hashmap"}, "btreemap": {"map"}, "treemap": {"map"}, "maps": {"map", "hashmap"},
	"hashmap": {"hashmap", "map"},
	"set":     {"set"}, "hashset": {"set"}, "btreeset": {"set"},
	"deque": {"deque"}, "vecdeque": {"deque"}, "queue": {"deque"},
	"slotmap": {"slotmap"}, "arena": {"slotmap"},
	"json": {"json"}, "csv": {"csv"}, "hex": {"hex"}, "base64": {"base64"}, "b64": {"base64"}, "url": {"url"}, "uri": {"url"},
	"utf8": {"utf8"}, "rune": {"utf8"}, "runes": {"utf8"},
	"path": {"path"}, "filepath": {"path"},
	"http": {"http", "http_server", "http_client", "http_request", "http_response"},
	"sql":  {"sql", "sqlite"}, "sqlite": {"sql", "sqlite"}, "db": {"sql", "sqlite"}, "stmt": {"sql_stmt"},
	"sha256": {"sha256"}, "hmac": {"sha256"},
	"file": {"file", "files"}, "files": {"file", "files"}, "dir": {"dir"}, "directory": {"dir"}, "folder": {"dir"},
	"conn": {"conn"}, "socket": {"conn"}, "connection": {"conn"}, "listener": {"listener"}, "udp": {"udp"}, "tcp": {"tcp"}, "tls": {"tls"},
	"process": {"process"}, "subprocess": {"process"},
	"date": {"date", "time"}, "datetime": {"date", "time"},
	"iter": {"iter"}, "iterator": {"iter"},
	"option": {"option"}, "result": {"result"},
}

func nounOf(word string) []string { return nouns[word] }

// filler words say little.
var filler = map[string]bool{
	"to": true, "of": true, "by": true, "with": true, "from": true, "as": true, "into": true, "the": true, "a": true, "in": true,
	"on": true, "at": true, "ascii": true, "int": true, "value": true, "val": true, "item": true, "elem": true, "element": true,
}

// synonyms are groups of words that libraries use for one thing, the
// usual ones first. A word may be in several groups.
var synonyms = [][]string{
	{"push", "append", "add", "put", "insert", "enqueue", "pushback", "emplace"},
	{"insert", "put", "set", "add", "store", "upsert", "update"},
	{"set", "write", "assign", "store", "update"},
	{"remove", "delete", "del", "erase", "discard", "drop", "rm", "unset"},
	{"pop", "dequeue", "shift"},
	{"len", "size", "length", "count", "cardinality"},
	{"cap", "capacity"},
	{"has", "contains", "exists", "includes", "member", "include"},
	{"get", "at", "lookup", "fetch", "nth", "elem", "read"},
	{"find", "index", "search", "position", "locate", "indexof"},
	{"empty", "new", "create", "make", "init"},
	{"new", "empty", "create", "make", "init", "open"},
	{"is", "eq", "equals", "equal", "same", "matches"},
	{"cmp", "compare", "strcmp"},
	{"split", "fields", "tokenize", "explode"},
	{"words", "fields", "tokens"},
	{"trim", "strip", "chomp"},
	{"starts", "prefix", "begins", "start"},
	{"ends", "suffix", "end"},
	{"lower", "lowercase", "downcase", "casefold"},
	{"upper", "uppercase", "upcase"},
	{"copy", "clone", "dup", "duplicate", "cloned", "copied"},
	{"last", "back", "top", "peek", "tail"},
	{"front", "first", "head", "peek"},
	{"clear", "reset", "truncate"},
	{"read", "load", "slurp"},
	{"write", "save", "print", "fprintf", "fputs"},
	{"sort", "sorted"},
	{"replace", "sub", "gsub", "substitute"},
	{"join", "concat", "combine", "cat", "merge"},
	{"parse", "decode", "loads", "unmarshal", "deserialize"},
	{"text", "stringify", "dumps", "marshal", "serialize", "encode", "format"},
	{"encode", "escape", "quote", "dump"},
	{"decode", "unescape", "unquote"},
	{"free", "drop", "destroy", "delete", "dispose", "release", "dealloc"},
	{"remove", "unlink"},
	{"make", "create", "mk", "mkdir"},
	{"repeat", "times"},
	{"lines", "splitlines", "line"},
	{"base", "basename", "filename", "name"},
	{"ext", "extension", "extname", "suffix"},
	{"exec", "execute", "run"},
	{"open", "connect"},
	{"sum", "total"},
	{"any", "some"},
	{"all", "every"},
	{"fold", "reduce", "inject"},
	{"max", "maximum"},
	{"min", "minimum"},
	{"keys", "key"},
	{"hash", "digest"},
	{"clamp", "bound", "limit"},
	{"wait", "waitpid"},
	{"kill", "terminate"},
}

// compounds are words that other libraries write as one.
var compounds = map[string]string{
	"startswith": "starts with", "hasprefix": "has prefix", "endswith": "ends with", "hassuffix": "has suffix",
	"tolower": "to lower", "toupper": "to upper", "isempty": "is empty", "trimspace": "trim", "trimstart": "trim start", "trimend": "trim end",
	"strlen": "string len", "strcat": "string concat", "strdup": "string copy", "strstr": "string find", "strcmp": "string cmp",
	"readfile": "read file", "writefile": "write file", "openfile": "open file", "closefile": "close file",
	"pushback": "push back", "pushfront": "push front", "popback": "pop back", "popfront": "pop front",
	"popleft": "pop front", "appendleft": "push front",
	"getordefault": "get or", "haskey": "has", "containskey": "contains", "sortby": "sort by", "indexof": "index of", "indexbyte": "index",
	"listdir": "list dir", "readdir": "list dir", "rmdir": "remove dir", "mkdir": "make dir", "mkdirall": "make dir",
	"tostring": "to string", "tostr": "to string", "tojson": "to json", "fromjson": "parse json",
}

// direct gives the functions of well-known names that their words do not
// lead to. Those that do not take the first argument's type are skipped,
// so 'to_string(x)' of a float is float_to_text. The keys have no case
// and no underscores.
var direct = map[string][]string{
	"atoi": {"parse_int"}, "parseint": {"parse_int"}, "strtol": {"parse_int"}, "stoi": {"parse_int"}, "toint": {"parse_int", "to_int"},
	"toi64": {"parse_int", "to_int"}, "parsei64": {"parse_int"}, "strtoint": {"parse_int"}, "stringtoint": {"parse_int"}, "texttoint": {"parse_int"}, "intparse": {"parse_int"},
	"atof": {"parse_float"}, "parsefloat": {"parse_float"}, "parsef64": {"parse_float"}, "strtod": {"parse_float"}, "texttofloat": {"parse_float"}, "tofloat": {"parse_float", "to_float"},
	"itoa": {"int_to_text"}, "inttostr": {"int_to_text"}, "inttostring": {"int_to_text"}, "formatint": {"int_to_text"}, "textofint": {"int_to_text"}, "textfromint": {"int_to_text"},
	"tostring": toText, "tostr": toText, "totext": toText, "string": toText, "stringify": {"json_to_text"}, "floattostring": {"float_to_text"}, "floattostr": {"float_to_text"},
	"toowned": {"text_of", "text_copy"}, "newtext": {"text_of"}, "textnew": {"text_of"}, "textfrom": {"text_of"}, "textfromstr": {"text_of"}, "strtotext": {"text_of"}, "fromstr": {"text_of"}, "maketext": {"text_of"},
	"input": {"read_line"}, "readline": {"read_line", "read_line_from"}, "getline": {"read_line"}, "gets": {"read_line"}, "scanln": {"read_line"}, "readtextline": {"read_line"}, "nextline": {"read_line", "read_line_from"},
	"scanint": {"read_int"}, "readint64": {"read_int"}, "getint": {"read_int"}, "nextint": {"read_int"},
	"printf": {"println", "print"}, "printline": {"println"}, "puts": {"println"}, "echo": {"println"}, "writeline": {"println"}, "sprint": {"print"},
	"asserteq": {"expect_eq"}, "assertequal": {"expect_eq"}, "expectequal": {"expect_eq"}, "asserttrue": {"expect"}, "expecttrue": {"expect"},
	"panic": {"abort"}, "fatal": {"abort"}, "die": {"abort"}, "unreachable": {"abort"}, "raise": {"abort"}, "throw": {"abort"}, "quit": {"exit"}, "sysexit": {"exit"},
	"unimplemented": {"todo"},
	"substring":     {"slice"}, "substr": {"slice"}, "subtext": {"slice"}, "textslice": {"slice"}, "textsub": {"slice"}, "textsubstring": {"slice"}, "subslice": {"slice"}, "subarray": {"slice"}, "arrslice": {"slice"}, "arrcopy": {"slice"},
	"textget": {"byte_at"}, "textat": {"byte_at"}, "textbyte": {"byte_at"}, "textbyteat": {"byte_at"}, "charat": {"byte_at"}, "charcodeat": {"byte_at"}, "ord": {"byte_at"},
	"len": sizes, "length": sizes, "size": sizes, "count": sizes, "textlen": {"len"}, "textlength": {"len"}, "textsize": {"len"}, "strlen": {"len"}, "arrlen": {"len"}, "arrlength": {"len"}, "arrsize": {"len"},
	"textappend": {"append_text", "append_byte"}, "textpush": {"append_byte", "append_text"}, "pushstr": {"append_text"}, "pushtext": {"append_text"}, "pushbyte": {"append_byte"}, "textpushbyte": {"append_byte"}, "textappendbyte": {"append_byte"}, "textadd": {"append_text"}, "textconcat": {"concat", "append_text"}, "concattext": {"concat"}, "textcat": {"concat"}, "pushchar": {"append_byte"}, "appendchar": {"append_byte"},
	"append": {"arr_push", "vec_push", "append_text", "deque_push_back"}, "push": {"arr_push", "vec_push", "append_byte", "deque_push_back"}, "add": {"vec_push", "set_add"},
	"textequal": {"text_eq"}, "textequals": {"text_eq"}, "equals": {"text_eq"}, "streq": {"text_eq"}, "textis": {"text_eq"}, "texteqstr": {"text_eq"}, "strcmp": {"text_cmp"}, "textcompare": {"text_cmp"},
	"textfree": {"free"}, "freetext": {"free"}, "vecfree": {"free"}, "freevec": {"free"}, "mapfree": {"free"}, "freemap": {"free"}, "arrfree": {"free"}, "freearr": {"free"}, "jsonfree": {"free"}, "setfree": {"free"}, "dequefree": {"free"}, "drop": {"free"}, "dealloc": {"free"}, "destroy": {"free"},
	"makearray": {"arr_new"}, "newarray": {"arr_new"}, "arrayof": {"arr_new"}, "arrmake": {"arr_new"}, "arrcreate": {"arr_new"}, "arrwithcapacity": {"arr_empty"}, "vecwithcapacity": {"vec_empty_with"}, "arrfill": {"arr_new"}, "make": {"arr_new"}, "zeros": {"arr_new"},
	"arrappend": {"arr_push"}, "arradd": {"arr_push"},
	"getenv": {"get_env"}, "lookupenv": {"get_env"}, "envget": {"get_env"}, "argv": {"arg"}, "getarg": {"arg"}, "args": {"arg", "arg_count"}, "argc": {"arg_count"}, "argscount": {"arg_count"}, "numargs": {"arg_count"}, "getargs": {"arg", "arg_count"}, "argcount": {"arg_count"}, "argslen": {"arg_count"}, "arglen": {"arg_count"},
	"open": {"open_read", "open_write"}, "fopen": {"open_read", "open_write"}, "openfile": {"open_read", "open_write"}, "fileopen": {"open_read", "open_write"}, "create": {"open_write"}, "createfile": {"open_write"}, "filecreate": {"open_write"}, "fclose": {"close_file"}, "fileclose": {"close_file"}, "close": {"close_file", "close_conn", "close_listener", "close_udp"},
	"readtostring": {"read_file"}, "readalltext": {"read_file"}, "readall": {"read_file"}, "fileread": {"read_file"}, "slurp": {"read_file"}, "loadfile": {"read_file"}, "readtextfile": {"read_file"}, "readfiletext": {"read_file"},
	"write": {"write_text"}, "fwrite": {"write_text"}, "fprintf": {"write_text"}, "writestr": {"write_text"}, "writestring": {"write_text"}, "filewrite": {"write_text"}, "writefile": {"open_write", "write_text"},
	"unlink": {"remove_file"}, "deletefile": {"remove_file"}, "rm": {"remove_file"}, "mkdir": {"make_dir"}, "createdir": {"make_dir"}, "readdir": {"list_dir"}, "ls": {"list_dir"}, "stat": {"file_info"}, "fileinfo": {"file_info"}, "pathexists": {"file_exists"}, "exists": {"file_exists"}, "isfile": {"file_exists", "file_info"}, "isdir": {"file_info"},
	"sleep": {"sleep_ms"}, "sleepms": {"sleep_ms"}, "millis": {"now_ms"}, "timems": {"now_ms"}, "now": {"now_ms", "wall_time_s"}, "timenow": {"now_ms", "wall_time_s"}, "currenttime": {"wall_time_s"}, "unixtime": {"wall_time_s"}, "time": {"now_ms", "wall_time_s"}, "nowunix": {"wall_time_s"}, "nows": {"wall_time_s"}, "clock": {"now_ms"}, "monotonic": {"now_ms"}, "nanotime": {"now_ns"},
	"rand": {"random_int"}, "randint": {"random_int"}, "random": {"random_float", "random_int"}, "randrange": {"random_int"}, "randint64": {"random_int"}, "randfloat": {"random_float"}, "srand": {"seed_random"}, "seed": {"seed_random"}, "randseed": {"seed_random"}, "getrandom": {"random_bytes"}, "randombytes": {"random_bytes"}, "randbytes": {"random_bytes"}, "urandom": {"random_bytes"}, "tokenbytes": {"random_bytes"}, "securerandom": {"random_bytes"}, "getpid": {"process_id"}, "pid": {"process_id"},
	"abs": {"fabs"}, "power": {"pow"}, "fmax": {"max"}, "fmin": {"min"}, "isnan": {"is_nan"}, "isfinite": {"is_finite"}, "ln": {"log"}, "trunc": {"to_int"}, "int": {"parse_int", "to_int"}, "float": {"parse_float", "to_float"},
	"memcpy": {"slice"}, "textsplitwhitespace": {"text_words"}, "splitwhitespace": {"text_words"}, "splitfields": {"text_words"}, "fields": {"text_words"}, "splitn": {"text_split"}, "textsplitlines": {"text_lines"}, "splitlines": {"text_lines"}, "lines": {"text_lines"}, "indexof": {"text_find", "index_of", "vec_find"}, "textindex": {"text_find"}, "textindexof": {"text_find"}, "join": {"text_join"}, "replace": {"text_replace"},
	"tolower": {"text_lower"}, "lower": {"text_lower"}, "toupper": {"text_upper"}, "upper": {"text_upper"}, "textcontainsbyte": {"text_find"},
	"mapcontains": {"map_has"}, "mapcontainskey": {"map_has"}, "mapgetordefault": {"map_get_or"}, "veciter": {"iter_vec"},
	"jsonstringify": {"json_to_text"}, "jsondumps": {"json_to_text"}, "jsonencode": {"json_to_text"}, "jsonmarshal": {"json_to_text"}, "jsonserialize": {"json_to_text"}, "jsonwrite": {"json_to_text"}, "jsontostring": {"json_to_text"}, "jsontostr": {"json_to_text"}, "jsontext": {"json_to_text"}, "jsonset": {"json_with"}, "jsonput": {"json_with"}, "jsonadd": {"json_with"}, "jsonnewobject": {"json_object"}, "jsonnew": {"json_object"}, "jsonempty": {"json_object"}, "jsonobj": {"json_object"}, "jsongetstr": {"json_get_string"}, "jsongettext": {"json_get_string"}, "jsonclone": {"json_clone"}, "jsoncopy": {"json_clone"},
	"send": {"write_text", "send_to"}, "listen": {"listen_tcp"}, "bind": {"listen_tcp", "bind_udp"}, "connect": {"connect_tcp"}, "dial": {"connect_tcp"}, "netdial": {"connect_tcp"}, "netlisten": {"listen_tcp"}, "serve": {"http_serve"}, "listenandserve": {"http_serve"},
	"isempty": sizes, "empty": {"vec_empty", "map_empty", "hashmap_empty", "set_empty", "deque_empty", "slotmap_empty"}, "removelast": {"vec_pop", "arr_pop", "deque_pop_back"}, "containskey": {"map_has", "hashmap_has"}, "haskey": {"map_has", "hashmap_has"},
	"hasprefix": {"text_starts_with"}, "hassuffix": {"text_ends_with"}, "jsonobjectnew": {"json_object"},
	"unlock": {"unlock_file"}, "lock": {"lock_file"}, "system": {"spawn_process"}, "popen": {"spawn_process"}, "execve": {"spawn_process"},
}

var (
	toText = []string{"int_to_text", "float_to_text", "json_to_text", "text_of", "u64_to_text", "f32_to_text", "bytes_to_text"}
	sizes  = []string{"len", "vec_len", "map_size", "hashmap_size", "set_size", "deque_len", "slotmap_len", "json_len", "jlist_len"}
)

// foreignTypes are the std types that other languages' names mean.
var foreignTypes = map[string][]string{
	"list": {"vec"}, "vector": {"vec"}, "arraylist": {"vec"}, "array": {"vec"}, "slice": {"vec"},
	"dict": {"map", "hashmap"}, "dictionary": {"map", "hashmap"}, "btreemap": {"map"}, "treemap": {"map"}, "orderedmap": {"map"}, "sortedmap": {"map"}, "unorderedmap": {"hashmap"},
	"hashset": {"set"}, "btreeset": {"set"}, "treeset": {"set"}, "vecdeque": {"deque"}, "queue": {"deque"}, "stack": {"vec"},
	"jsonvalue": {"json"}, "value": {"json"}, "jvalue": {"json"}, "datetime": {"date"}, "instant": {"date"}, "iterator": {"Iter"}, "hashable": {"Hash"},
	"database": {"sql_db"}, "db": {"sql_db"}, "sqlitedb": {"sql_db"}, "connection": {"sql_db"}, "statement": {"sql_stmt"}, "stmt": {"sql_stmt"}, "transaction": {"sql_tx"}, "request": {"http_request"}, "response": {"http_response"},
	"arena": {"slotmap"}, "slab": {"slotmap"},
}

// builtinTypes are the built-in types that other languages' names mean.
var builtinTypes = map[string]string{
	"i64": "int (64 bits)", "int64": "int (64 bits)", "long": "int (64 bits)", "integer": "int", "isize": "int (64 bits)", "ssizet": "int (64 bits)", "longlong": "int (64 bits)",
	"usize": "nat (an int proved >= 0) or int", "uint": "nat (an int proved >= 0) or u64", "sizet": "nat (an int proved >= 0) or int", "natural": "nat",
	"int32": "i32", "int16": "i16", "int8": "i8", "uint32": "u32", "uint16": "u16", "uint8": "u8", "uint64": "u64", "byte": "u8 (a byte of a text is an int in 0..255)", "char": "int (a byte of a text is an int in 0..255)", "rune": "int (a code point; see std/utf8)", "int128": "i128",
	"f64": "float (64 bits)", "float64": "float (64 bits)", "double": "float (64 bits)", "float32": "f32", "boolean": "bool",
	"string": "text (owned; a parameter borrows it with '&text', and a literal is a str)", "bytes": "arr(u8, n) or text",
	"void": "unit (a function that returns nothing has no '->')", "none": "unit (a function that returns nothing has no '->')", "nil": "unit",
	"array": "arr(T, n)", "optional": "option[T]", "either": "result[T, E]", "chan": "sender[T] and receiver[T]", "channel": "sender[T] and receiver[T]", "filehandle": "file", "socket": "conn", "tcpstream": "conn", "tcplistener": "listener", "udpsocket": "udp", "any": "a type parameter: fn f[T: type](x: T)", "object": "a record of your own, declared with 'type'",
	"equal": "Eq", "ordered": "Ord", "order": "Ord", "comparable": "Eq or Ord", "display": "Show", "debug": "Show", "clone": "Copy", "partialeq": "Eq", "partialord": "Ord", "stringer": "Show",
}

// foreignModules are the std modules that other languages' modules mean.
var foreignModules = map[string][]string{
	"vector": {"vec"}, "vectors": {"vec"}, "list": {"vec"}, "lists": {"vec"}, "array": {"vec"}, "arrays": {"vec"}, "slices": {"vec", "order"}, "arr": {"vec"}, "collections": {"vec", "map", "set"}, "stack": {"vec"},
	"string": {"text"}, "strings": {"text"}, "str": {"text"}, "texts": {"text"}, "unicode": {"utf8"},
	"dict": {"map", "hashmap"}, "maps": {"map", "hashmap"}, "btreemap": {"map"}, "sets": {"set"}, "hashset": {"set"}, "queue": {"deque"}, "vecdeque": {"deque"},
	"io": {"files"}, "os": {"files"}, "fs": {"files"}, "file": {"files"}, "ioutil": {"files"}, "filepath": {"path"},
	"sort": {"order"}, "sorting": {"order"}, "cmp": {"order"}, "algorithm": {"order"}, "functional": {"iter"}, "iterator": {"iter"}, "iterators": {"iter"}, "itertools": {"iter"},
	"datetime": {"time"}, "date": {"time"}, "timezone": {"tz"}, "zoneinfo": {"tz"}, "crypto": {"sha256"}, "hashlib": {"sha256"}, "sha": {"sha256"}, "sha2": {"sha256"}, "hmac": {"sha256"},
	"flag": {"args"}, "flags": {"args"}, "argparse": {"args"}, "cli": {"args"}, "getopt": {"args"}, "logging": {"log"}, "logger": {"log"}, "slog": {"log"},
	"sql": {"sqlite"}, "sqlite3": {"sqlite"}, "database": {"sqlite"}, "db": {"sqlite"}, "urllib": {"url"}, "uri": {"url"}, "net": {"http_server", "http_client"}, "nethttp": {"http_server", "http_client"}, "web": {"http_server"}, "server": {"http_server"}, "httpserver": {"http_server"}, "httpclient": {"http_client"}, "requests": {"http_client"},
	"error": {"errors"}, "anyhow": {"errors"}, "encoding": {"json", "hex", "base64"}, "binary": {"bytes"}, "struct": {"bytes"}, "mathfloat": {"math"}, "matrix": {"mat3", "mat4"}, "quaternion": {"quat"}, "geometry": {"geom"}, "arena": {"slotmap"}, "slab": {"slotmap"},
	// Those of built-in functions: no import needed (see BuiltinModule).
	"fmt": {}, "print": {}, "prelude": {}, "stdio": {}, "input": {}, "random": {}, "rand": {}, "strconv": {}, "testing": {}, "test": {}, "result": {}, "option": {}, "channel": {}, "sync": {}, "thread": {}, "process": {}, "env": {}, "builtin": {}, "core": {}, "tcp": {}, "parse": {}, "int": {}, "float": {}, "bool": {},
}

// BuiltinModule says what is built in and needs no import, for a module
// name of another language ("fmt"); "" if name is none of those.
func BuiltinModule(name string) string { return builtinModules[flat(name)] }

var builtinModules = map[string]string{
	"fmt": "print, println and f\"{x}\"", "print": "print and println", "stdio": "println, read_line and the file functions", "io": "read_line, println, open_read, open_write and write_text", "input": "read_line and read_int",
	"os": "arg, get_env, exit, open_read and open_write", "random": "random_int, random_float, seed_random and random_bytes", "rand": "random_int, random_float and seed_random",
	"strconv": "parse_int, parse_float, int_to_text and float_to_text", "parse": "parse_int and parse_float", "testing": "test fn, expect and expect_eq", "test": "test fn, expect and expect_eq",
	"result": "result[T, E] with Ok and Err", "option": "option[T] with Some and None", "channel": "channel, send, recv and select", "sync": "channel, spawn and join", "thread": "spawn and join", "process": "spawn_process and wait_process", "env": "get_env and arg",
	"net": "listen_tcp, accept and connect_tcp", "tcp": "listen_tcp, accept and connect_tcp", "socket": "listen_tcp, accept and connect_tcp",
}

// Tip says what to write for a function of another language that is no
// function here, "" if there is nothing to say.
func Tip(name string) string {
	_, rest := split(Want{Name: name})
	if t := tips[flat(name)]; t != "" {
		return t
	}
	return tips[strings.Join(rest, "")]
}

const matchIt = "take an option or a result apart with 'match', or pass the failure on with '?'"

var tips = map[string]string{
	"format": "a text is put together with f\"{x} and {y}\"", "sprintf": "a text is put together with f\"{x} and {y}\"",
	"unwrap": matchIt, "unwrapor": matchIt, "isok": matchIt, "iserr": matchIt, "issome": matchIt, "isnone": matchIt, "maperr": matchIt, "okor": matchIt,
	"range": "a range is written in the loop: for i in 0..n", "chars": "read the bytes in place: t[i] for i in 0..len(t), each an int in 0..255",
	"swap": "swap elements with: let x = a[i]; a[i] = a[j]; a[j] = x;",
}
