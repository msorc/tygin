Write a Tygin library in the file `kvlog.tgn` (no `main`) for a small key-value
store that is kept in one file and survives a crash. It declares:

```
pub enum store_error { NotOpened, NotAStore }
pub type store { ... }

pub fn store_open(path: &text) -> result[store, store_error]
pub fn store_get(s: &store, key: &text) -> option[text]
pub fn store_size(s: &store) -> int
pub fn store_put(s: store, key: &text, value: &text) -> (bool, store)
pub fn store_delete(s: store, key: &text) -> (bool, store)
pub fn store_compact(s: store) -> result[store, store_error]
pub fn store_close(s: store) -> bool
```

(The fields and indices of `store` are yours to choose. The functions have no
preconditions: a caller can call them with any text.)

**The file.** It starts with the 8 bytes `TGNKV01` and a newline. Then come
records, one for each change, in the order of the changes. Numbers have their
lowest byte first. A record is:

| Bytes | What |
|---|---|
| 4 | the checksum of all the bytes of the record after these 4 |
| 1 | the kind: 1 for a put, 2 for a delete |
| 2 | the length `k` of the key, 1 to 1000 |
| 4 | the length `v` of the value, 0 to 1000000; 0 for a delete |
| `k` | the key |
| `v` | the value |

The checksum is the 32-bit FNV-1a hash: start with 2166136261 (0x811c9dc5); for
each byte, xor the byte into the hash and then multiply the hash by 16777619
(0x01000193), keeping the lowest 32 bits.

**Opening.**

- A path where there is no file makes a new file with the 8 bytes. So does an
  empty file, and one that has only the first few of the 8 bytes (a crash while
  it was made).
- A file that starts in any other way gives `NotAStore` and is not changed.
- Otherwise the records are read in order. A record is bad if the file ends
  before it does, if its checksum is wrong, or if its kind or a length is not one
  of those above. The first bad record and everything after it, also if good
  records come later, are dropped: `store_open` cuts them off the file. Good
  records before it all count.
- If the file cannot be read or written, or is larger than 100000000 bytes, the
  result is `NotOpened`.

**Using.**

- `store_get` gives a copy of the value of a key, `store_size` the number of
  keys.
- `store_put` sets the value of a key and gives `true`. A key or a value with a
  length that is not allowed gives `false` and changes nothing.
- `store_delete` removes a key and gives `true`; if the key is not there it
  gives `false` and writes nothing.
- When `store_put` or `store_delete` returns, its record is at the end of the
  file, so that another program that reads the file sees it, and the program may
  stop without calling `store_close`.
- `store_compact` writes the file again with one put record for each key, in
  increasing order of the keys (by bytes), and gives the store, ready for use.
- `store_close` gives `true` if all went well.

Everything is proved: no runtime checks are left (no `checked` functions).
