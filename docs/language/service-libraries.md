# Service libraries: encodings, hashing, URLs, CSV, logs and metrics

Seven modules of the standard library for programs that talk to other
programs: `std/hex` and `std/base64` write bytes as text, `std/sha256`
hashes and authenticates them, `std/url` takes URLs apart, `std/csv` reads
and writes tables, `std/log` writes structured log lines, and `std/metrics`
counts for Prometheus. They are
written in Tygin and verified like any other code, and none of them needs
a C library.

They share a few rules. Arguments are borrowed, results are owned by the
caller, who frees them. Bytes are a `text`, also when they are no
characters (a digest). Input that is wrong is an error value with the
position of the mistake, never a guess at what was meant, and each error
type has a function that puts it into words (`base64_error_text(e)`).

## Hexadecimal: `std/hex`

| Function | Result | Known to the caller |
|---|---|---|
| `hex_encode(t)` | two digits for each byte, in small letters | `len(r) == 2 * n`; the digits are those of the bytes |
| `hex_decode(t)` | `result[text, hex_error]`; reads both cases | `Ok` gives `n == 2 * len(r.value)`, the bytes those of the digits; `Ok` for every even number of digits |
| `hex_digit(x)` | the digit of `x`; needs `0 <= x && x < 16` | `hex_value(r) == x` |
| `hex_digit_value(b)` | the value of the digit `b`, or `-1` | `== hex_value(b)` |

`hex_error` is `HexOddLength` or `HexBadDigit(at)`. Decoding what
`hex_encode` wrote gives the bytes back: that follows from the two
contracts, as `hex_there_and_back` in
[`examples/encodings.tgn`](../../examples/encodings.tgn) shows.

## Base64: `std/base64`

| Function | Alphabet | Padding |
|---|---|---|
| `base64_encode(t)`, `base64_decode(t)` | `+` and `/` | `=` to a multiple of four |
| `base64_url_encode(t)`, `base64_url_decode(t)` | `-` and `_` | none (JWTs, file names, URLs) |
| `base64_encode_with(t, url, pad)`, `base64_decode_with(t, url, pad)` | `-` and `_` if `url` | `=` if `pad` |

```tygin
import "std/base64"

fn main() {
  let coded = base64_encode("Aladdin:open sesame");
  println(f"Authorization: Basic {coded}");
  match base64_decode(coded) {
    Ok(t) => {
      println(t);
      free(t);
    }
    Err(e) => println(base64_error_text(e)),
  }
  free(coded);
}
```

The length is exact: `len(r) == base64_size(n, pad)`, which is
`(n + 2) / 3 * 4` with padding. After an `Ok` of a decoder,
`n == base64_size(len(r.value), pad)`.

Decoding is strict (RFC 4648, sections 3.3 and 3.5), so one sequence of
bytes has exactly one encoding. The errors are `Base64BadLength`
(characters or padding are missing), `Base64BadByte(at)` (a byte outside
the alphabet, a line break and an early `=` too) and `Base64BadEnd(at)`
(bits that no byte uses are not zero). To read base64 that was broken into
lines, as in e-mail, take the line ends out first.

That decoding undoes encoding is proved. The contracts use three
specs: `base64_of(s, t, url)` (the characters `s` stand for the bytes
`t`), `base64_strict(s, n, url, pad)` (`s` is the one encoding of `n`
bytes) and `base64_no_encoding(t, url, pad)` (what an `Err` says). The
lemma `base64_unique(s, a, b, url, pad)` joins them; see `there_and_back`
in [`examples/encodings.tgn`](../../examples/encodings.tgn).

## SHA-256 and HMAC: `std/sha256`

| Function | Meaning |
|---|---|
| `sha256(t)` | the digest, a `text(32)` of raw bytes: `hex_encode` makes the usual 64 digits |
| `sha256_new()`, `sha256_update(s, t)`, `sha256_final(s)` | the same for data in pieces; `sha256_final` uses the state up |
| `sha256_update_part(s, t, i, j)` | adds `t[i..j]` without copying it (`0 <= i && i <= j && j <= n` proved) |
| `sha256_hmac(key, t)` | the HMAC-SHA256 of `t`, a `text(32)`; the key may have any length |
| `sha256_hmac_new(key)`, `sha256_hmac_update(m, t)`, `sha256_hmac_final(m)` | the same in pieces |
| `sha256_pbkdf2(password, salt, rounds)` | PBKDF2 with HMAC-SHA256, a `text(32)`: a key made from a password, slowly on purpose (`rounds >= 1` proved) |
| `sha256_equal(a, b)` | are the texts equal? In a time that depends on their lengths only |

A signature that comes from outside is checked with `sha256_equal`, not
`==`: `==` stops at the first byte that differs, and an attacker who can
measure that finds a valid signature byte by byte.

```tygin
import "std/hex"
import "std/sha256"

// Is this the signature of the message, as 64 hexadecimal digits?
fn signed(key: &text(n), message: &text(m), signature: &text(k)) -> bool =
  match hex_decode(signature) {
    Err(_) => false,
    Ok(given) => {
      let want = sha256_hmac(key, message);
      let r = sha256_equal(given, want);
      free(want);
      free(given);
      r
    }
  }

fn main() {
  let signature = "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843";
  println(signed("Jefe", "what do ya want for nothing?", signature));  // true
}
```

[`examples/hashing.tgn`](../../examples/hashing.tgn) hashes a file in
pieces and checks a webhook.

**Why not OpenSSL?** It is there for TLS, but a module that used it would
make every program that hashes link it. Written in Tygin, `std/sha256`
does about 200 MB/s on a desktop machine, close to plain C there; OpenSSL
with the SHA instructions of the processor reaches 1500 MB/s (`sha256sum`
uses it). That is enough for tokens, signatures and files of ordinary
size; to hash many gigabytes, bind OpenSSL's function with an
[`extern fn`](ffi.md). What is proved is that the code stays in its arrays
and that its arithmetic does not overflow by accident; that the digests
are right is tested, with the vectors of FIPS 180-4 and RFC 4231 and
against another implementation. Keys are not wiped from memory.

## Passwords over a network: `std/scram`

SCRAM-SHA-256 (RFC 7677) shows a server that the client knows a password
without sending it, and shows the client that the server knows it too.
[`std/postgres`](postgres.md) logs in with it. For another protocol, `std/scram`
makes the messages, and sending them is up to you:

```tygin
import "std/scram"

// Sends a message and gives the server's answer.
fn log_in(ask: fn(&text) -> text, user: &text(n), password: &text(m)) -> result[unit, scram_error] {
  let s = scram_new(user);
  defer free(s);
  let first = scram_first(s);
  defer free(first);
  let server_first = ask(first);
  defer free(server_first);
  let last = scram_answer(s, password, server_first)?;
  defer free(last);
  let server_final = ask(last);
  defer free(server_final);
  scram_verify(s, server_final)  // only now it is the server
}
```

The number of PBKDF2 rounds comes from the server: fewer than 4096 or more
than a million are an error (`ScramRounds`). No error holds the password.
There is no channel binding, so use it over TLS with the certificate
checked. A password that is not ASCII is taken as its bytes, without the
normalization of RFC 4013.

## URLs: `std/url`

`url_parse(t)` gives a `result[url, url_error]` by RFC 3986.
`url_parse_ref(t)` also reads references without a scheme: `/a?b` (what an
HTTP request has in its first line), `//host/a`, `../c`.

```tygin
import "std/url"
import "std/vec"

fn main() {
  match url_parse("https://example.org:8443/find?q=a+b&lang=en#top") {
    Err(e) => println(url_error_text(e)),
    Ok(u) => {
      println(f"{u.scheme} {u.host} {u.port} {u.path}");  // https example.org 8443 /find
      match u.query {
        None => {}
        Some(q) => match url_query_parse(q) {
          Err(e) => println(url_error_text(e)),
          Ok(v) => {
            for i in 0..vec_len(v) {
              println(f"{v.data[i].name} is {v.data[i].value}");  // q is a b
            }
            free(v);
          }
        }
      }
      free(u);
    }
  }
}
```

| Field of `url` | Contents |
|---|---|
| `scheme` | `text`, in small letters; empty in a reference without one |
| `authority` | `bool`: was there a `//` and a host (perhaps an empty one, as in `file:///etc/hosts`)? |
| `user` | `option[text]`: what stands before an `@`, `name` or `name:password` |
| `host` | `text`: a name, an IPv4 address, or an IPv6 address in its brackets; `url_host_name(u)` is a copy without them, for `connect_tcp` |
| `port` | `int`, proved to be `-1` (none) to `65535` |
| `path` | `text` |
| `query`, `fragment` | `option[text]`, without the `?` and the `#`; `/a?` has an empty query, `/a` none |

The parts are kept as they were written, percent-encoding included: in
`/a%2Fb/c` the first element is `a/b`, which is only visible before
decoding. Split a path first, then `url_decode` the pieces.
`url_text(u)` prints the URL: the text that was parsed, but for capitals in
the scheme, zeros in front of the port and a `:` without a port.

| Function | Result | Known to the caller |
|---|---|---|
| `url_encode(t)` | every byte but letters, digits and `-._~` as `%2F`: for one element of a path, or one name or value | `n <= len(r) && len(r) <= 3 * n`; every byte is `url_encoded(b)`: no space, no control byte, nothing above 126 |
| `url_decode(t)` | `result[text, url_error]`; a `+` stays a `+` | `Ok` gives `len(r.value) <= n` |
| `url_query_parse(t)` | `result[vec[url_param], url_error]`: `name` and `value`, decoded, in their order, repeated names too | |
| `url_query_text(v)` | `name=value&name=value`, encoded | no byte but encoded ones, `&` and `=` |
| `url_query_value(v, "name")` | `option[text]`: a copy of the first value with that name | |
| `url_param_new(name, value)` | a parameter that owns the two texts, to `vec_push` | |

The errors are `UrlNoScheme`, `UrlBadByte(part, at)`, where `part` is one
of `UrlScheme`, `UrlUser`, `UrlHost`, `UrlPort`, `UrlPath`, `UrlQuery` and
`UrlFragment`, and `UrlBadEscape(at)` from the decoders. Parsing is strict:

- A space, a quote, `<`, `\`, `|`, a byte above 126 or a `%` without two
  digits is an error everywhere. Browsers repair such URLs; encode the
  pieces before you put them together.
- An IPv6 address is checked in full (eight groups, one `::`, an IPv4
  address at the end), without a zone (`%25eth0`, which RFC 3986 does not
  have). `999.1.1.1` is a valid *name* to the RFC, not an address.
- A port above 65535 is an error, though the RFC allows any digits.
- In a query, `+` is a space to `url_query_parse`, as HTML forms write it;
  `url_query_text` writes `%20`, which everyone reads.

`url_resolve(base, u)` gives the URL that a reference `u` stands for in a
document at `base`, as RFC 3986, 5.2 says: `../c?q` at `http://h/a/b/x` is
`http://h/a/c?q`.

## CSV: `std/csv`

A `csv_reader` gives a table row by row (RFC 4180). `csv_file(f)` reads an
open file, which it owns, with one buffer, so the size of the file does not
matter; `csv_text(t)` reads a text. `csv_next(r)` gives `CsvRow(row)` with a
`vec[text]`, `CsvFailed(e)` or `CsvEnd`.

```tygin
import "std/csv"

fn main() {
  let r = csv_text("name,price\n\"nut, M8\",12\nbolt\nwasher,3\n");
  r.width = 2;
  var more = true;
  while more invariant r.width == 2 {
    match csv_next(r) {
      CsvRow(row) => {
        println(f"{row.data[0]}: {row.data[1]}");  // both proved to be there
        free(row);
      }
      CsvFailed(e) => println(csv_error_text(e)),  // line 3: 2 fields expected, 1 found
      CsvEnd => {
        more = false;
      }
    }
  }
  free(r);  // a csv_file is closed too
}
```

Every row must have `r.width` fields. It starts at 0: the first row sets
it. Set it yourself to ask for a width, and `row.data[k]` is proved for
every `k` below it, if the loop keeps `r.width` in its invariant. With
`-1` rows may have any length (at least one field). `r.sep` is the
separator, a comma (44) unless you assign another byte; a quote or a line
end is refused by the checker.

What the reader does in the cases that differ between programs:

- Rows end in `\r\n` or `\n`. A line with nothing in it is skipped.
- Spaces belong to the field, and so do the line ends inside quotes, as
  they are.
- `CsvStrayQuote(line)`: a quote in a field that did not start with one.
  `CsvAfterQuote(line)`: text after the closing quote.
  `CsvOpenQuote(line)`: a quote that is never closed (the line where it
  opened). `CsvStrayReturn(line)`: a carriage return that ends no line.
  `CsvNotRead(code)`: reading the file failed, with its errno. After one of
  these the next step is `CsvEnd`.
- `CsvWidth(line, got, want)`: a row of another width. Reading goes on with
  the next row, so count these or stop, as you like.

`csv_row_text(row)` is a row as a line with its `\r\n`, quotes put where
they are needed, so `write_text(f, csv_row_text(row))` writes a table;
`csv_row_text_with(row, sep)` uses another separator. Reading it back gives
the same fields (tested, not proved). See
[`examples/csv.tgn`](../../examples/csv.tgn).

## Logs: `std/log`

A line for each event, with a time (UTC), a level, a message and fields:

```tygin
import "std/log"

fn serve(out: log_handle, path: text) -> bool {
  let started = now_ms();
  let ok = len(path) > 0;
  let line = out.log_info("request").log_text("path", path).log_bool("ok", ok);
  line.log_int("at_ms", started).log_end();
  free(path);
  ok
}

fn main() {
  let out = log_named(log_new(LogInfo), "web");
  out.log_debug("not written").log_end();
  let t = spawn serve(out, text_of("/a b"));
  println(join(t));
}
```

```text
time=2026-12-19T10:00:00Z level=info logger=web msg=request path="/a b" ok=true at_ms=7241
```

Tygin has no global variables, so the logger is an argument. A
`log_handle` is a small value that is copied: give it to every task.

| Function | Meaning |
|---|---|
| `log_new(level)` | a logger that writes `level` and above: `LogDebug`, `LogInfo`, `LogWarn`, `LogError` |
| `log_named(l, name)`, `log_off()` | the same with `logger=name` in each line; one that writes nothing |
| `log_level_of(t)` | `option[log_level]` from `debug`, `info`, `warn`, `error` in any case |
| `log_enabled(l, level)` | would it be written? Ask before working out a costly field |
| `log_debug(l, msg)`, `log_info`, `log_warn`, `log_error`, `log_start(l, level, msg)` | start a line; `msg` is a str, what varies goes into fields |
| `log_text(line, key, t)`, `log_str`, `log_int`, `log_float`, `log_bool` | add a field |
| `log_end(line)` | writes the line |
| `log_start_at(l, level, unix_s, msg)`, `log_end_text(line)` | the same with a given time and as a text, for tests |

A line is linear: forgetting `log_end` is an error at compile time.

A value is written bare or, if it is empty or has a space, `=`, `"` or a
control byte in it, in quotes with `\"`, `\\`, `\n`, `\t`, `\r` and `\x1b`.
So a value from outside can neither start a line nor look like another
field: `log_value_onto`, which writes it, has in its contract that it adds
no control byte (`log_printable`). Bytes above 127 stay as they are.

Each line is one `write` to standard error. Lines from several tasks,
threads or processes therefore do not mix in a file opened for appending
or on a terminal, nor in a pipe up to 4096 bytes; a longer line can be
parted if the pipe is full. Nothing is buffered, so nothing is lost when a
program stops. The `write` of the C library is the one `extern fn` in
these modules; it has no contract, so nothing about it is trusted but its
signature.

## Metrics: `std/metrics`

Counters, gauges and histograms, written in the text format that Prometheus
reads (version 0.0.4):

```tygin
import "std/metrics"

fn main() {
  let m = metrics_new();
  let orders = m.counter_new("shop_orders_total", "Orders taken.");
  let wait = m.histogram_new("shop_wait_seconds", "Time in the queue.", "0.1 1 10");
  m.counter_inc(orders);
  m.counter_add_with(orders, 2, label("country", "NO").label_and("paid", "yes"));
  m.histogram_observe(wait, 0.5);
  print(metrics_text(m));
  free(m);
}
```

```text
# HELP shop_orders_total Orders taken.
# TYPE shop_orders_total counter
shop_orders_total 1
shop_orders_total{country="NO",paid="yes"} 2
# HELP shop_wait_seconds Time in the queue.
# TYPE shop_wait_seconds histogram
shop_wait_seconds_bucket{le="0.1"} 0
shop_wait_seconds_bucket{le="1.0"} 1
shop_wait_seconds_bucket{le="10.0"} 1
shop_wait_seconds_bucket{le="+Inf"} 1
shop_wait_seconds_sum 0.5
shop_wait_seconds_count 1
```

An HTTP server measures its requests and answers `GET /metrics` by itself:
[`http_run_metrics`](http.md#metrics).

| Function | Meaning |
|---|---|
| `metrics_new()`, `metrics_with(limit)` | an empty registry; `limit` series with labels for each metric instead of `METRICS_SERIES` (1000) |
| `counter_new(m, name, help)`, `gauge_new(m, name, help)` | define a metric: a small value that is copied |
| `histogram_new(m, name, help, bounds)` | the largest value of each bucket, ascending, with spaces between; `METRICS_SECONDS` has 13 from 1 ms to 10 s |
| `counter_inc(m, c)`, `counter_add(m, c, by)` | `by` is a `nat`: a counter never goes down |
| `gauge_set(m, g, x)`, `gauge_add(m, g, by)` | floats; `by` may be negative |
| `histogram_observe(m, h, x)` | counts `x` in its bucket; NaN is left out |
| `counter_add_with(m, c, by, labels)`, `gauge_set_with`, `gauge_add_with`, `histogram_observe_with` | the same for a series with labels |
| `label(name, value)`, `label_and(l, name, value)`, `no_labels()` | labels, in any order; an empty value is the same as no label |
| `metrics_text(m)`, `METRICS_TYPE` | the page, and its `Content-Type` |

**Names** are proved to be allowed (`metric_name`, `label_name`): letters,
digits and `_`, no digit first, and `:` in the names of metrics. The labels
`le` and `__...` are refused, since they belong to Prometheus. A name with a
`-` in it is an error at compile time. Values of labels may be any text: `\`,
`"` and line ends are escaped, and bytes that are not UTF-8 become U+FFFD. The
type `labels` has as its invariant that no line ends in it.

**Definitions** happen at the start of a program, so what is wrong with them
stops it (`abort`): bounds that are no numbers or do not ascend, and two
metrics whose lines would be mixed up, such as a histogram `h` and a counter
`h_count`. The same definition twice gives the same metric.

**Labels cost memory.** Each set of values is a series of its own for as long
as the registry lives, and a histogram has a number for each bucket in it. So
a label must have few values: a route, not a path; never a user. As a net,
what would be a new series beyond the limit is counted in the one with
`overflow="true"`. If you see it, a label is wrong.

### Many tasks

Tasks share nothing, so one of them owns the registry, and the others send it
what they saw:

```tygin
import "std/metrics"

fn worker(jobs: counter, tell: sender[metric_event]) {
  for i in 0..100 {
    send(tell, event_count(jobs, 1, no_labels()));
  }
  close(tell);
}

fn main() {
  let m = metrics_new();
  let jobs = m.counter_new("jobs_total", "Jobs done.");
  let (tell, events) = channel[T = metric_event](256);
  for i in 0..4 {
    spawn worker(jobs, clone(tell));
  }
  close(tell);
  metrics_collect(m, events);  // until every sender is closed
  close(events);
  print(metrics_text(m));  // jobs_total 400
  free(m);
}
```

`event_count`, `event_set`, `event_add` and `event_observe` make an event, and
`metric_apply(m, e)` applies one, for an owner that has a `select` of its own.
When the channel is full, a sender waits until the owner has taken an event:
nothing is lost, and the owner only computes, so the wait is short. An owner
must not wait for its senders in any other way, or both wait for good. Once
the receiver is closed, events are dropped.

An observation takes about 15 ns, 55 ns with a label, and 0.4 µs over a
channel.

## Limits

- These modules build their texts byte by byte, at about 50 to 150 MB/s:
  fine for headers, tokens and tables.
- No base32, no SHA-1, SHA-512 or MD5, no password hashing (use a C
  library for Argon2 or bcrypt). Random tokens are made with the built-in
  [`random_bytes`](floats.md#time-and-randomness); `random_int` is not for
  secrets.
- URLs are not resolved or normalized (`..`, default ports, international
  names).
- CSV fields are texts: `parse_int` and `parse_float` read numbers. A
  byte order mark at the start of a file becomes part of the first field.
- Log times have whole seconds, and lines go to standard error only.
- Metrics have no summaries, native histograms, exemplars or timestamps, and
  series are never removed. Counters are whole numbers up to 2^62 - 1.
