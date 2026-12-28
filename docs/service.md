# A service, from end to end

[`apps/stockroom`](../apps/stockroom/main.tgn) is a REST service over SQLite,
written with nothing but `std`. It is meant to be copied: `tygin init -service
DIR` writes it into a new project; change the domain, and keep the rest. This
page walks through it.

It keeps the stock of a shop. A delivery puts units on the shelf, a
reservation promises some of them to a customer, and a reservation is
later shipped or cancelled. The rule that must hold, whatever requests come
in whatever order: **no unit is promised twice.**

```sh
tygin run apps/stockroom/main.tgn -- --port 8080 --db /tmp/stock.db
curl -d '{"sku": "PEN", "name": "A pen"}' localhost:8080/items
curl -d '{"units": 10}' localhost:8080/items/PEN/receipts
curl -d '{"sku": "PEN", "units": 8}' localhost:8080/reservations
curl -d '{"sku": "PEN", "units": 3}' localhost:8080/reservations
# {"error":"3 units asked for, 2 available"}
curl -X POST localhost:8080/reservations/1/ship
```

| File | Holds | Knows about |
|---|---|---|
| [`domain.tgn`](../apps/stockroom/domain.tgn) | the rules, as types and pure functions | nothing else |
| [`store.tgn`](../apps/stockroom/store.tgn) | all SQL, and the transactions | domain |
| [`handlers.tgn`](../apps/stockroom/handlers.tgn) | routes, JSON, statuses, the server | domain, store |
| [`config.tgn`](../apps/stockroom/config.tgn) | options, environment, defaults | nothing else |
| [`main.tgn`](../apps/stockroom/main.tgn) | puts them together, exit statuses | config, store, handlers |
| [`e2e_test.tgn`](../apps/stockroom/e2e_test.tgn) | a server and its clients in one program | all but config and main |

## The domain: a rule stated once

```tygin
pub spec fn in_stock(on_hand: int, reserved: int) -> bool =
  0 <= reserved && reserved <= on_hand && on_hand <= MAX_UNITS

pub type stock
  requires in_stock(on_hand, reserved)
{
  pub on_hand: int,
  pub reserved: int,
}
```

The rule is the invariant of a type, so a `stock` that breaks it cannot be
made, in this file or in another. Each change is a function whose contract
says when it works and what it does to both numbers:

```tygin
pub fn stock_reserve(s: stock, units: int) -> (r: result[stock, refusal])
  requires is_units(units)
  ensures r == Ok <==> units <= s.on_hand - s.reserved
  ensures r == Ok ==> r.value.on_hand == s.on_hand && r.value.reserved == s.reserved + units
```

Write `units <= on_hand` in its body, which forgets what others were
promised, and it does not compile:

```text
error: this stock breaks the type's invariant
  = cannot prove: in_stock(s.on_hand, s.reserved + units)
  = that is: 0 <= s.reserved + units && s.reserved + units <= s.on_hand && s.on_hand <= 1000000000
  = counterexample: s.on_hand = 1, s.reserved = 1, units = 1
```

Two more things are left to the types:

- `s` is linear and passed by value, so it is gone after the call. Nobody can
  go on with the old count.
- `reservation(p)` has its phase in its type. `reservation_close` takes a
  `reservation(Held)`, so shipping something twice is a type error until the
  code has asked `if r.now == Held`.

What comes from outside becomes one of these types at the border, or an
error: `sku_parse` for a code, `order_new` for a number of units,
`stock_of` for a row of the database. Behind the border nothing is checked
again.

## The store: read, decide, write

```tygin
pub fn store_reserve(db: &sql_db(d), o: order) -> (r: result[reservation, store_error])
  ensures r == Ok ==> r.value.p == Held
{
  errdefer free(o);
  let tx = db.sql_begin()?;
  defer free(tx);
  let s = stock_reserve(read_stock(db, tx, o.item)?, o.units)?;
  defer free(s);
  write_stock(db, o.item, s)?;
  insert_reservation(db, o)?;
  let id = db.sql_last_id();
  tx.sql_commit(db)?;
  Ok(reservation_new(id, o))
}
```

Every change has this shape. `sql_begin` takes the write lock, so nobody
changes the count between reading and writing it; `read_stock` asks for the
open transaction as an argument. Each `?` that leaves early rolls back,
since it frees `tx`. `write_stock` takes a `stock` and not two numbers, so only
counts that keep the rule are written.

`store_error` has a variant for each case that a caller may treat
differently. `convert fn` says once how an error of SQLite and a refusal of
the domain become one, and then a plain `?` does for both.

## The handlers

```tygin
fn reserve(a: &app, r: &http_request) -> result[http_response, http_error] {
  let b = http_decode[T = new_reservation](r)?;
  defer free(b);
  let v = store_reserve(a.db, order_new(sku_parse(text_copy(b.sku))?, b.units)?)?;
  defer free(v);
  log_reservation(a, "reserved", v);
  Ok(reservation_response(201, v).http_with_header("Location", f"/reservations/{v.id}"))
}
```

A handler reads, calls the store and answers; a `?` turns any error into
its status. `status_of` is the one place that maps errors to statuses, and as a
`match` it does not compile when a new error is left out. The text of a 5xx goes
to the log, not to the client.

**JSON.** Each body is a record with a `derive Json`: `new_reservation` is what
a client sends, `reservation_view` what it gets. They are not the types of the
domain, so a change inside does not change what clients see. `http_decode`
answers a body of another shape with a 400 that names the member (`units:
missing`); whether the values are allowed, `sku_parse` and `order_new` say.

**State.** `app_run` gives the server a closure that owns the `app`, with the
one connection to the database. Requests are answered one after the other,
while reading them and sending the answers go on side by side. SQLite has one
writer at a time in any case. For slow queries, open a connection in each task
([SQLite and tasks](language/sqlite.md#tasks)).

**Shutdown.** `http_run_state` returns after SIGTERM or SIGINT, when the
requests under way are answered. Then the closure is freed, and the
connection with it.

**Metrics.** `http_run_state_metrics` is `http_run_state` with `GET /metrics`
for [Prometheus](language/http.md#metrics): requests by method and class of
status, how long they took, and how many are under way. It takes a registry,
to which a service can add numbers of its own.

## Configuration and logs

`args_value_env(a, "port", "STOCKROOM_PORT", "8080")` is the option `--port`,
else the variable, else the default. `config_load` gives a checked `config`
(a port in 0..65535, a known log level) or a text that says what is wrong.
The exit status is 2 for a wrong configuration and 1 if the service cannot
start.

The log is one line for each event on standard error, from
[`std/log`](language/service-libraries.md#logs-stdlog):

```text
time=2026-12-19T01:30:28Z level=info msg=listening port=8080 db=/tmp/stock.db
time=2026-12-19T01:30:28Z level=info msg=reserved reservation=1 sku=PEN units=8
time=2026-12-19T01:30:28Z level=info msg=request method=POST path=/reservations status=201 ms=0 sent=true
```

## Running it

Some failures end the whole process: no memory, or a bug
([Errors](language/http.md#errors)). Something outside has to start it again, and
the port should stay open meanwhile. Build it with `tygin build
apps/stockroom/main.tgn -o stockroom`.

**systemd** can do both. It opens the socket, `listen` in `main.tgn` takes it
with [`listen_inherited()`](language/network.md#inherited-sockets), and it is
still there when the process is not:

```ini
# /etc/systemd/system/stockroom.socket
[Socket]
ListenStream=127.0.0.1:8080

[Install]
WantedBy=sockets.target
```

```ini
# /etc/systemd/system/stockroom.service
[Unit]
Description=Stockroom
Requires=stockroom.socket
# Give up after 20 starts in a minute: then something is broken.
StartLimitIntervalSec=60
StartLimitBurst=20

[Service]
ExecStart=/usr/local/bin/stockroom --db /var/lib/stockroom/stock.db
Restart=always
RestartSec=100ms
DynamicUser=yes
StateDirectory=stockroom
MemoryMax=512M

[Install]
WantedBy=multi-user.target
```

```sh
systemctl enable --now stockroom.socket stockroom.service
journalctl -u stockroom        # the log, and why it stopped
```

If it stopped on an error, the journal has a line `tygin: trace ...`, and `journalctl -u
stockroom | tygin trace stockroom` names the functions and lines that led there. That
takes the very program that ran, so keep each one that you deploy
([Traces](tooling.md#traces)).

When the process ends, the requests under way are lost. Those that come
until it is back wait. The same goes for a new version: put the program in place
and `systemctl restart stockroom.service`. It gets SIGTERM, answers what is under way, and
nobody is refused. A port below 1024 needs no rights in the program either. When the limit
of starts is reached, systemd closes the port too, so a load balancer sees it.

Without a `.socket` unit nothing is passed, and the service listens at `--host` and
`--port` itself. `systemd-socket-activate -l 8080 ./stockroom --db /tmp/stock.db` tries
it without units.

**Containers.** Docker (`--restart=always`) and Kubernetes (`restartPolicy: Always`,
which is the default) start a container again, and Kubernetes waits longer each time. The port is closed
meanwhile, so the waiting is up to what is in front: run two or more, and have the load
balancer ask `/healthz` (a `readinessProbe`) and try a refused connection with another one. The stockroom itself has
its data in one file, so there can be only one of it; that takes a service whose data is in a
database server ([PostgreSQL](language/postgres.md)).

## Tests

```sh
cd apps/stockroom && tygin test
```

- The **domain** is called directly. Where a contract says that a call
  succeeds, the test needs no arm for `Err`.
- The **store** runs on a database in memory. A trigger that refuses a row
  shows that a transaction is undone, and a damaged row that it is found.
- The **handlers** are called with a request and no server.
- **End to end**, `e2e_test.tgn` starts the real server on a free port with a
  database in a file. Eight clients ask for 80 pens where there are 50, and
  exactly 50 get one; two clients ship every reservation, and each is shipped
  once. Then the program sends itself SIGTERM, waits for the server to end,
  and adds up what is in the file.

## What is proved, tested and trusted

`tygin audit apps/stockroom/*.tgn` lists what the program relies on
besides proofs. There is no run-time check, no `abort`, no `trusted fn`, no `assume`, no
axiom and no `overflow off` in it (line numbers left out; the line `std`
counts the same for the library):

```text
apps/stockroom/store.tgn: partial: store_reserve: not proved to terminate (it calls 'sql_begin', which may not return)
apps/stockroom/store.tgn: partial: store_settle: not proved to terminate (it calls 'sql_begin', which may not return)
std: 8 abort, 8 axiom, 25 extern, 3 partial, 37 dropped
2 entries: 2 partial
```

The axioms in the library are the definitions of UTF-8 in `std/utf8`, which
`std/metrics` uses for the values of labels. Its `abort`s are for collections
that grow past what memory can hold, and for two metrics that clash or a
histogram with bad bounds, which stop the service when it starts.

**Proved**

- Every `stock` in the program keeps the rule, and each change of one does
  what its contract says, without overflow.
- Only a held reservation is shipped or cancelled, and what `store_settle`
  gives has the phase that was asked for, if it returns.
- Every `sku` in the program has 1 to 32 bytes, each `A-Z`, `0-9` or `-`:
  that is the invariant of the type, proved where `sku_parse` and `sku_copy`
  make one.
- Every status is in its range, no index is out of bounds, and each
  connection, statement, transaction and text is freed once on every path.

**Tested, not proved**

- That the rows agree with each other: the reserved units of an item are the
  sum of its held reservations (`store_balanced`). Each change is proved for
  the values in hand. That the SQL writes them to the right row is not.
- Routes, JSON, statuses, configuration, concurrent clients, shutdown.

**Trusted**

- SQLite, and the C file that binds it: the 25 `extern fn`s in the audit. No
  proof rests on what they return.
- As for every program: Tygin's checker, Z3, the runtime, the C compiler.

## What a real one would add

Authentication, TLS ([`listen_tls`](language/network.md)), a key that makes a
repeated `POST /reservations` harmless, migrations of the schema (the tables
are only made if they are missing), and reservations that end by
themselves.
