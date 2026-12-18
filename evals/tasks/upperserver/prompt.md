Write a Tygin library in the file `upperserver.tgn` (no `main`) that declares:

```
pub fn serve_upper(l: listener) -> int
```

It accepts one TCP client from `l` and answers every line the client sends with
the same line in upper case (ASCII letters only; all other bytes stay as they
are) and a newline. It answers each line as soon as it has come, without
waiting for the next. When the client closes the connection, it closes its side
and the listener, and gives the number of lines. If `accept` fails, it closes
the listener and gives -1.
