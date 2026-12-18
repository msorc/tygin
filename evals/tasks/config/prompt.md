Write a Tygin library in the file `config.tgn` (no `main`) that reads a
server's settings from JSON such as
`{"host": "localhost", "port": 8080, "workers": 8}`. It declares:

```
pub enum config_error { NotJson, Missing, OutOfRange }
pub type config { pub host: text, pub port: int, pub workers: int }
pub fn parse_config(src: &text) -> result[config, config_error]
```

(Give the types indices and conditions as you see fit, but keep these names.)

- `port` must be from 1 to 65535, `workers` from 1 to 64, and `host` must not
  be empty. `workers` is 4 if the key is absent. Other keys are ignored.
- `NotJson`: `src` is not valid JSON. `Missing`: `host` or `port` is absent,
  or any of the three has the wrong type. `OutOfRange`: all have the right
  types, but a value is not allowed.
- A `config` value always has a `port` and a `workers` in these ranges. Code in
  other files that is given a `&config` must be able to rely on this without
  testing it, for example to create an array with `c.workers` elements and use
  its first one.
