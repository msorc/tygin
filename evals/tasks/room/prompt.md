Write a Tygin library in the file `room.tgn` (no `main`) for a chat room over
TCP. It declares:

```
pub fn serve_room(l: listener, max_clients: int, idle_ms: int) -> int
  requires 1 <= max_clients && max_clients <= 100
  requires 1 <= idle_ms && idle_ms <= 1_000_000
```

It serves the clients that connect to `l`, all at the same time: no client ever
has to wait for what another one does or does not do. It returns after a client
has sent `STOP`.

Clients and server send lines that end with a newline. A line can come in
pieces, and several lines can come at once. A client first has no name.

| Line from a client | What the server does |
|---|---|
| `NAME x` | gives the client the name `x`: the client gets `OK`, and everybody else who has a name gets `x joined`. A name has 1 to 16 ASCII letters and digits; any other, or a client that has a name already, gets `BAD`. If another client has the name now (upper and lower case differ), the answer is `TAKEN`, also to a client that has a name |
| `SAY words` | everybody else who has a name gets `x: words`, where `x` is the name of the client; the client gets `OK`. `words` is the rest of the line and is not empty |
| `WHO` | answers with all names, in increasing order by bytes, with a space between |
| `QUIT` | answers `BYE` and closes the connection |
| `STOP` | sends `STOPPED` to every client, with a name or not and also to this one, closes all connections and `l`, and returns |
| anything else | `BAD` |

- A client without a name gets `NAME FIRST` for everything except `NAME ...`,
  `QUIT` and `STOP`.
- When a client with a name has gone, for any reason but `STOP`, everybody else
  who has a name gets `x left`, and the name is free again.
- At most `max_clients` clients are connected. One more gets `FULL` and is
  closed. When a client has gone, there is place for another.
- A client from which no whole line has come for `idle_ms` milliseconds (since
  its last line, or since it connected) gets `TIMEOUT` and is closed, also if
  parts of a line have come. It may happen up to a second late, but not early.
- A line may have up to 200 bytes before its newline. When more have come, with
  or without a newline after them, the client gets `TOO LONG` and is closed.
- The result is the number of clients that were connected, without those that got
  `FULL`.
