Write a Tygin program in the file `logstats.tgn` that counts the lines of a log
file by level. The file's path is its only argument: `logstats app.log`.

- A line belongs to the level `ERROR`, `WARN` or `INFO` if it starts with that
  word followed by a space. Every other line that is not empty counts as
  `other`. Empty lines are not counted.
- Print four lines, always in this order:

```
ERROR 2
WARN 0
INFO 14
other 1
```

- If the file cannot be opened, print `cannot open PATH` with the path as
  given, and nothing else.
- Without exactly one argument, print `usage: logstats FILE` and nothing
  else, and exit with status 0.
