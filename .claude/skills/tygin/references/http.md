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
- Answers: `http_text(200, t)`, `http_json(200, v)`, `http_empty(204)`; an
  error is `http_fail(404, f"no order {id}")`.
- Input: `http_read_json(r)?`, `http_require(json_get_int(doc, "n"), "n")?`,
  `http_query_int(r, "page", 1)?`. JSON to send:
  `json_object().json_with("id", JInt(id))`.
- Serve without state: `http_run(l, http_options_new(), handler)`; with state:
  `http_run_state(l, o, closure)`. The closure only does `let (next, a) =
  answer(s, r); s = next; a`, so that `answer` can be tested by itself.

## A client

`http_get(url)`, or `http_send(http_request_new("POST",
url).http_with_json(v), http_client_new())`. `url_resolve(base, u)`
(`std/url`) resolves a relative link or a redirect.
