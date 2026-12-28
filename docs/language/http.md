# HTTP: servers and clients

`std/http` has the messages (requests, responses, headers, routes, errors),
`std/http_server` serves them and `std/http_client` sends them, over HTTP/1.1
and [TCP or TLS](network.md). A handler is a function from a request to a
response or an error:

```tygin
import "std/http"
import "std/http_server"
import "std/json"

fn handler(r: &http_request) -> result[http_response, http_error] =
  if http_route(r, "GET /hello/{name}") {
    let name = http_path_value(r, "name");
    Ok(http_json(200, json_object().json_with("hello", JStr(name))))
  } else if http_route(r, "POST /double") {
    double(r)
  } else {
    Err(http_no_route(r))
  }

// The body {"n": 21}, of the request and of the response.
type number {
  n: int,
}

derive Json for number;

impl number {
  fn number_new(n: int) -> number = number { n: n }
}

fn double(r: &http_request) -> result[http_response, http_error] {
  let x = http_decode[T = number](r)?;
  defer free(x);
  if x.n < 0 || x.n > 1000000 {
    Err(http_fail(422, f"n is {x.n}, not in 0..1000000"))
  } else {
    let y = number_new(2 * x.n);
    defer free(y);
    Ok(http_encode(200, y))
  }
}

fn main() {
  if arg_count() > 1 {
    match listen_tcp("127.0.0.1", 8080) {
      ListenFailed(code) => println(f"cannot listen ({code})"),
      Listening(l) => http_run(l, http_options_new(), handler),
    }
  }
}
```

`http_run` serves until SIGTERM or SIGINT, lets the requests under way end
and returns. [`examples/http_orders.tgn`](../../examples/http_orders.tgn) is
a whole service with a store in memory, its own client and tests;
[A service, from end to end](../service.md) is one in several files, over
SQLite.

## Requests and responses

A request has the fields `method`, `target` (as it was sent), `path` (still
percent-encoded), `query`, `host`, `headers` and `body`, all of them texts
but the headers; a response has `status`, `headers` and `body`.

| Function | Result |
|---|---|
| `http_encode(status, x)` | a response with `x` as JSON, of a type with a [`derive Json`](json.md#records-and-enums); `x` is borrowed |
| `http_text(status, t)`, `http_json(status, v)` | a response with a text or a `json` value, which is used up |
| `http_bytes(status, content_type, t)`, `http_empty(status)` | any other body, or none |
| `http_redirect(status, location)` | a 3xx with `Location` |
| `http_stream(status, content_type, next)` | a body in pieces: `next` is an `own fn() -> option[text]`, called until it gives `None` |
| `http_with_header(m, name, t)`, `http_add_header(m, name, t)` | the request or response with a header set, or with one more |
| `http_get_header(m, name)` | `option[text]`: a copy of the first one, in any case |
| `http_decode[T = order](r)` | `result[order, http_error]`: the body as a type with a `derive Json`, or a 400 that says what is wrong (`items[3].qty: expected an integer`) |
| `http_read_json(r)` | `result[json, http_error]`: the body, or a 400 that says where it is wrong |
| `http_query_value(r, name)`, `http_query_int(r, name, other)` | a query parameter, decoded; `other` if it is missing, a 400 if it is no number |
| `http_require(o, what)` | the value of an `option`, such as `json_get_int(doc, "n")`, or a 400 "`what` is missing or has the wrong type" |

`status` is proved to be in 200..599 where a response is made, and in
400..599 for an `http_fail`.

**Header injection.** An `http_header` exists only with a name and a value
whose bytes are proved to be allowed, so no CR, LF or NUL is ever written.
`http_with_header` tests the bytes at run time. If one is wrong, or the
header is one that the library writes itself (`Host`, `Content-Length`,
`Transfer-Encoding`, `Connection`, `TE`, `Upgrade`), it leaves the header out
and sets `refused`: the server then answers 500 and logs it, and the client
gives `Err(HttpRefused)`.

## Routes

`http_route(r, "GET /orders/{id}")` says whether method and path fit. `{id}`
stands for one part of the path that is not empty, and `{rest...}` at the end
for all that is left. A GET route takes HEAD too. After a route that fits:

- `http_path_value(r, "id")` is the part as a text, percent-decoded after the
  path was parted, so `%2F` in it does not make two parts;
- `http_path_int(r, "id")` is it as a number, or a 400.

Routes are tried in the order in which you write them. `http_no_route(r)` at
the end is a 405 with `Allow` if the path fitted with another method, a 501
for a method that HTTP does not have, or a 404.

## Errors

A handler's `Err(http_fail(status, message))` becomes
`{"error": "message"}` with that status. The message of a 5xx goes to the log
only, and the client sees the name of the status. With `?` a handler reads
from top to bottom. A failed run-time check (in a `checked fn`) or an `abort`
in a handler is not an error of that kind: it stops the whole program, with
every request under way.

So keep them out of handlers. What a `checked fn` tests, an `if` or
[`try_get`](gradual.md) can test as well and answer with `Err(http_fail(400, ..))`.
`tygin audit -deny runtime,abort,todo src/main.tgn` fails if any is left that the
program can reach, so it belongs in CI. Three things it does not see: running out of memory,
a deadlock, and recursion as deep as a request says (`decreases` proves that it
ends, not that it is shallow: put a limit on the depth).

After those, and after a bug, the system has to start the service again.
A server that takes its socket from [`listen_inherited()`](network.md#inherited-sockets)
keeps its port open meanwhile: the requests under way are lost, and new clients
wait for some milliseconds. [Running it](../service.md#running-it) has the files for
systemd, and what to do with containers. What the program wrote when it stopped says which
handler it was, and line by line how it got there ([Traces](../tooling.md#traces)). There is no way to catch a failure inside
the program, on purpose: what the handler owned would never be freed, such as a
transaction that locks the database.

## State

`http_run` and `http_serve` call the handler in many tasks at once, so it is a
plain `fn`, and tasks share nothing. `http_run_state` and `http_serve_state`
take an `own fn` that owns the state, and call it for one request after the
other:

```tygin
import "std/http"
import "std/http_server"

fn answer(hits: u32, r: &http_request) -> (u32, result[http_response, http_error]) =
  if http_route(r, "POST /hits") {
    let n = wrap_u32(hits + 1);
    (n, Ok(http_text(200, f"{n}\n")))
  } else {
    (hits, Err(http_no_route(r)))
  }

fn counter() -> own fn(&http_request) -> result[http_response, http_error] {
  var hits: u32 = 0;
  |r: &http_request| -> result[http_response, http_error] {
    let (next, a) = answer(hits, r);
    hits = next;
    a
  }
}

fn main() {
  if arg_count() > 1 {
    match listen_tcp("127.0.0.1", 8080) {
      ListenFailed(code) => println(f"cannot listen ({code})"),
      Listening(l) => http_run_state(l, http_options_new(), counter()),
    }
  }
}
```

In this shape a function takes the state and gives it back, and the closure
only keeps it, so the function can be tested without a network. If the state
is a record that handlers only borrow, such as one with a
[database](sqlite.md), the closure is `|r: &http_request| answer(a, r)`, as in
[`apps/stockroom/handlers.tgn`](../../apps/stockroom/handlers.tgn). A slow
handler holds up all the others here, while reading requests and sending
responses go on side by side.

## The server

`http_serve(l, options, stop, handler)` serves until `stop`, a
`receiver[bool]`, gets a message or loses its last sender; `http_run` does so
until a signal. Then the listener closes, idle connections end within half a
second, requests under way are answered with `Connection: close`, and the
call returns. With a listener from `listen_tls` it is an HTTPS server.

`http_options_new()` is copied; change the fields of a `var`:

| Field | Default | Meaning |
|---|---|---|
| `conns` | 1024 | connections at once; more wait in the queue of the system |
| `limits.line`, `limits.head` | 8192, 32768 | bytes of the request line, and of all headers |
| `limits.count`, `limits.body` | 100, 1 MiB | headers, and bytes of the body |
| `idle_ms` | 60000 | how long a connection may wait for its next request |
| `read_ms` | 30000 | how long a whole request may take to arrive |
| `write_ms` | 30000 | how long one write may take |
| `log` | `LogError` | a [`log_handle`](service-libraries.md#logs-stdlog); `LogInfo` logs every request |

It does persistent and pipelined connections, chunked bodies,
`Expect: 100-continue`, HEAD, `Date` and `Content-Length` by itself, and
refuses the rest before a handler sees it:

| Status | For |
|---|---|
| 400 | a malformed line, header or chunk, a folded header, a bare LF; a missing, second or wrong `Host`; both `Content-Length` and `Transfer-Encoding`, or two of either |
| 408 | a request that does not arrive in `read_ms` |
| 413, 414, 431 | a body, request line or headers over the limits |
| 417 | an `Expect` other than `100-continue` |
| 501, 505 | CONNECT or a coding other than `chunked`; a version other than 1.x |

After each of these the connection is closed, since nobody can say where the
next request would begin. That is what request smuggling needs.

### Metrics

`http_run_metrics(l, options, m, handler)` and `http_run_state_metrics` take a
[registry of metrics](service-libraries.md#metrics-stdmetrics) `m`, and answer
`GET /metrics` with it. They add what the server sees:

| Metric | |
|---|---|
| `http_requests_total{method, status}` | the class of the status, `2xx`; a method that is not a common one, and that of a malformed request, is `other` |
| `http_request_duration_seconds` | a histogram, from the end of a request to the end of its response, with the wait for the task that has the state |
| `http_requests_in_flight` | requests that are being answered |

The handler gets a sender for observations of its own:

```tygin
import "std/http"
import "std/http_server"
import "std/metrics"

fn answer(r: &http_request, orders: counter, tell: &sender[metric_event]) -> result[http_response, http_error] =
  if http_route(r, "POST /orders") {
    send(tell, event_count(orders, 1, no_labels()));
    Ok(http_empty(201))
  } else {
    Err(http_no_route(r))
  }

fn main() {
  if arg_count() > 1 {
    match listen_tcp("127.0.0.1", 8080) {
      ListenFailed(code) => println(f"cannot listen ({code})"),
      Listening(l) => {
        let m = metrics_new();
        let id = m.counter_new("shop_orders_total", "Orders taken.").id;
        // A plain fn can capture an int, but no struct.
        http_run_metrics(l, http_options_new(), m, |r, tell| answer(r, counter { id: id }, tell));
      }
    }
  }
}
```

`http_serve_metrics` and `http_serve_state_metrics` serve until `stop`. Scrapes
of `/metrics` are not counted. Whoever reaches the server can read the page,
so a proxy in front of it should keep that path to itself. A request that was
just answered may be missing in the page for a moment.

The registry belongs to a task of its own, which only computes. If more is
sent than it can take, requests wait for it and nothing is dropped. That is
at about 550,000 small requests per second on one desktop computer (700,000
without metrics).

## The client

```tygin
import "std/http"
import "std/http_client"

fn main() {
  match http_get(f"ftp://example.org/") {
    Ok(a) => {
      println(f"{a.status} {a.body}");
      free(a);
    }
    Err(e) => {
      let why = http_failure_text(e);
      println(why);  // not an http or https URL
      free(why);
    }
  }
}
```

`http_send(r, options)` sends a request made with `http_request_new("POST",
url)` and its `http_with_json`, `http_with_body` or `http_with_header`;
`http_send_stream(r, next, options)` sends a body in pieces. Every status is
an `Ok`; an `Err` is an `http_failure`, a request without an answer.

`http_client_new()` has `connect_ms` (10000), `total_ms` (30000, for all of
it), `redirects` (10), `limits` (a body of 10 MiB) and `ca` (a PEM file to
trust instead of the system's store). Redirects are followed as browsers do:
303, and 301 or 302 after a POST, go on as a GET; 307 and 308 send the
request again. `Authorization` and `Cookie` stay behind when a redirect leads
to another scheme, host or port.

### Several requests to one server

`http_get` and `http_send` open a connection for each request. A session
keeps it for the next one, which saves the connection and the TLS handshake:

```tygin
import "std/http"
import "std/http_client"

// The statuses of two pages.
fn both(base: &text) -> result[(int, int), http_failure] {
  let s = http_session_new(http_client_new());
  defer free(s);
  let a = http_session_send(s, http_request_new("GET", f"{base}/orders/1"))?;
  defer free(a);
  let b = http_session_send(s, http_request_new("GET", f"{base}/orders/2"))?;
  defer free(b);
  Ok((a.status, b.status))
}

fn main() {
  match both("ftp://example.org") {
    Ok(p) => println(f"{p.0} {p.1}"),
    Err(e) => {
      let why = http_failure_text(e);
      println(why);  // not an http or https URL
      free(why);
    }
  }
}
```

- The session holds one connection, to one scheme, host and port. A request to
  another server closes it and opens the next.
- If the server has closed it in the meantime, the session connects again.
- A server may close the connection at the moment a request goes out. A GET, HEAD, PUT,
  DELETE or OPTIONS is then sent again, once. A POST is not: the server may
  have carried it out, so you get the `Err` and decide.
- `r.close = true` ends the connection after that request.
- A session is for one task. Give each task its own, or send the requests to
  a task that owns it.

## Without a network

A handler is an ordinary function, so a test calls it:

```tygin
import "std/http"
import "std/text"

fn ping(r: &http_request) -> result[http_response, http_error] =
  if http_route(r, "GET /ping") { Ok(http_text(200, f"pong")) } else { Err(http_no_route(r)) }

test fn ping_answers() {
  let r = http_request_new("GET", f"/ping");
  match ping(r) {
    Ok(a) => {
      expect_eq(a.status, 200);
      expect(text_eq(a.body, "pong"));
      free(a);
    }
    Err(e) => {
      free(e);
      expect(false);
    }
  }
  free(r);
}
```

`std/http_wire` reads and writes the bytes. `http_parse_request(t)` and
`http_parse_response(t, head)` read a text, `http_request_text` and
`http_response_text` give one, and `http_wire_conn(c)` with
`http_read_request` is there for a server of your own.

## What is proved and what is tested

The checker proves that the code has no access out of bounds, no overflow, no
leak of a request, response or connection, and that a header has only allowed
bytes. That the parser follows RFC 9112 is tested:
[`tests/test/http_parse.tgn`](../../tests/test/http_parse.tgn) has the
examples of the RFCs and known smuggling attempts, each read whole and byte
by byte. What is missing is in
[Limitations](../limitations.md#concurrency-and-io).
