# Dates and times

`std/time` (Tygin code, `import "std/time"`) has UTC dates in the
proleptic Gregorian calendar whose validity is proved: a
`date(y, mo, d, h, mi, s)` is a record whose invariant says the year is
1..9999, the month 1..12, the day exists in that month (leap years
included), the hour is 0..23 and the minute and second 0..59. No code can
make an invalid date: every construction proves the invariant.

```
type date(y, mo, d, h, mi, s) requires valid_date(y, mo, d, h, mi, s) {
  year: int(y), month: int(mo), day: int(d),
  hour: int(h), minute: int(mi), second: int(s),
}
enum time_error { BadFormat, BadValue }
```

A `date` is a record, so it is linear: `free(d)` it, or pass it on. Its
fields read like any record's (`d.year`) and its indices (`y`, `mo`, ...)
name them in contracts.

| Function | Notes |
|---|---|
| `date_new(y, mo, d, h, mi, s)` | `requires valid_date(...)`: the parts are proved to be a date |
| `date_check(y, mo, d, h, mi, s)` | any parts: `Ok(date)` or `Err(BadValue)` |
| `date_from_unix(t)` | `requires 0 <= t < 253402300800` (1970 up to 9999-12-31T23:59:59Z); the result is proved to be that moment: `ensures unix_of(y, mo, d, h, mi, s) == t` |
| `date_unix(&d)` | the Unix seconds; `== unix_of(y, mo, d, h, mi, s)` |
| `date_weekday(&d)` | `0..6`, 0 is Monday; `weekday_name(w)` gives the name |
| `date_add_seconds(d, n)`, `date_add_days(d, n)` | use up `d`; the result must stay in range (`requires`), and is proved `n` seconds or days later |
| `date_format(&d)` | `text(20)`: `2026-12-11T10:00:00Z` |
| `date_parse(&t)` | `result[date, time_error]`: exactly the shape `YYYY-MM-DDTHH:MM:SSZ`, else `Err(BadFormat)`; a well-formed text that is no date (`2023-02-29T...`) is `Err(BadValue)` |
| `days_in_month(y, m)`, `year_days(y)` | runtime versions of the specs `dim`, `ydays` |
| `civil_from_days(n)`, `days_from_civil(y, m, d)` | the day number (0 = 1970-01-01) and back; `civil_from_days` proves a real day and `dty(y) + before(y, m) + d - 1 == n`; `days_from_civil` requires `1 <= y <= 9999`, `1 <= m <= 12` and `1 <= d <= 31` (so its arithmetic fits in int64) |

The specs `leap`, `ydays`, `dim`, `before`, `dty` (days before a year
starts), `unix_of` and `valid_date` are plain `spec fn`s you can use in
your own contracts. The year loop in `civil_from_days` is proved
against the closed form `dty` with small lemmas (`dty_step`,
`before_step`), so `date_unix(date_from_unix(t)) == t` is a theorem, not a
test.

```tygin
import "std/time"

fn main() {
  let d = date_from_unix(1796983200);
  let t = date_format(d);
  println(f"{t}, weekday {weekday_name(date_weekday(d))}");
  free(t);
  free(d);
  let now = wall_time_s();
  if 0 <= now && now < 253402300800 {   // a clock reading is unchecked input
    let n = date_from_unix(now);
    free(n);
  }
}
```

`wall_time_s()` and the `mtime_s` of [`file_info`](text-and-files.md#file-metadata)
are Unix seconds. See [`examples/time.tgn`](../../examples/time.tgn)
(with `test fn`s, including a round trip over the whole range).

Limits: UTC only (no time zones or leap seconds), whole seconds, years
1..9999, and conversion from Unix seconds starts at 1970 (a negative
`t` is rejected by the precondition). Dates before 1970 can be built
with `date_new` and formatted, but not converted back from negative
seconds.
