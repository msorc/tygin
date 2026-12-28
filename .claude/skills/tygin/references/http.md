# HTTP: services and clients

`std/http` (requests, responses, errors, routes), `std/http_server`,
`std/http_client`. Signatures: `tygin doc std/http`, `tygin doc std/http_server`,
`tygin doc std/http_client`.

## An HTTP service

A handler is `fn(r: &http_request) -> result[http_response, http_error]`.
Test it by calling it, without a network. The state goes through `answer`
and comes back.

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

- Routes: `if http_route(r, "GET /orders/{id}") { let id = http_path_int(r,
  "id")?; Ok(http_json(200, v)) } else { Err(http_no_route(r)) }`.
- **JSON bodies**: a record for each body, with `derive Json for new_order;`.
  `let o = http_decode[T = new_order](r)?; defer free(o);` reads one (a 400
  says which member is wrong) and `http_encode(200, o)` answers with one.
- Other answers: `http_text(200, t)`, `http_empty(204)`; an
  error is `http_fail(404, f"no order {id}")`.
- A query parameter: `http_query_int(r, "page", 1)?`. JSON without a fixed
  shape: `http_read_json(r)?` gives a `json`, `http_json(200, v)` sends one.
- Serve without state: `http_run(l, http_options_new(), handler)`; with state:
  `http_run_state(l, o, closure)`. The closure only does `let (next, a) =
  answer(s, r); s = next; a`, so that `answer` can be tested by itself.
- Metrics: `http_run_metrics(l, o, metrics_new(), |r, tell| answer(r))` (or
  `http_run_state_metrics`) counts and times requests and answers `GET
  /metrics`. Your own: define them before, capture the id (`let id =
  m.counter_new("orders_total", "Orders.").id;`), and in the handler `send(tell,
  event_count(counter { id: id }, 1, no_labels()))` (`std/metrics`).

A failed check in a `checked fn`, an `abort` or a `todo` in a handler stops the
server with all its requests. Test with `if` or `try_get` and answer
`Err(http_fail(400, ".."))`; `tygin audit -deny runtime,abort,todo main.tgn` must pass.
Limit the depth of recursion over what a request holds. For the rest (no memory,
a bug) the service is restarted from outside: `Restart=always` in systemd, with
`listen_inherited()` before `listen_tcp` so that clients wait and are not refused
(`listen` in the `main.tgn` of `tygin init -service`).

## A client

`http_get(url)`, or `http_send(http_request_new("POST",
url).http_with_json(v), http_client_new())`. For several requests to one server:
`let s = http_session_new(http_client_new()); defer free(s);`, then
`http_session_send(s, r)?` for each, which keeps the connection open (one session
per task). `url_resolve(base, u)`
(`std/url`) resolves a relative link or a redirect.

## A whole service

`tygin init -service DIR` writes one that verifies, with its tests: the
stockroom, which keeps stock and reservations. Write it into an empty
directory, read it, and make it yours or copy from it. Its shape:

- `domain.tgn`: the rules, as invariants of records and pure functions with
  contracts; input becomes one of these types at the border, or an error.
- `store.tgn`: all SQL. Each change is begin, read, decide in the domain,
  write, commit; a write takes the proved record, not loose numbers.
- `handlers.tgn`: routes, a record with `derive Json` for each body, one `convert fn` that maps errors to statuses,
  and the closure that owns the database: `|r: &http_request| answer(a, r)`.
- `config.tgn` (options, environment, defaults), `main.tgn`, `e2e_test.tgn`
  (the server on a free port, with its clients and SIGTERM).
