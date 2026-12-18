Write a Tygin library in the file `kvserver.tgn` (no `main`) that declares:

```
pub fn serve_kv(l: listener, clients: int)
```

It is a key-value store over TCP. It accepts `clients` clients from `l`, one
after the other: it serves one until that client closes the connection or sends
`QUIT`, closes its side, and then accepts the next. The store is empty at the
start and is kept between clients. After the last client it closes `l` and
returns.

Each line from a client is one command, and each gets one line as the answer,
sent as soon as the command has come. A key has no spaces and is not empty. A
value is the rest of the line; it is not empty and may have spaces.

| Command | Answer |
|---|---|
| `SET key value` | `OK`; replaces an older value |
| `GET key` | `VALUE value`, or `NONE` if the key is not in the store |
| `DEL key` | `OK` after removing the key, or `NONE` if it is not in the store |
| `QUIT` | no answer; the server closes the connection |
| anything else | `ERROR` |
