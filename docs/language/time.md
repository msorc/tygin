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
| `date_from_unix(t)` | `requires -62135596800 <= t < 253402300800` (0001-01-01T00:00:00Z up to 9999-12-31T23:59:59Z, negative before 1970); the result is proved to be that moment: `ensures unix_of(y, mo, d, h, mi, s) == t` |
| `date_from_unix_at(t, off)` | the wall-clock date at a fixed offset of `off` minutes east of UTC (`requires -840 <= off <= 840` and the local time in range): `ensures unix_of(y, mo, d, h, mi, s) == t + off * 60` |
| `date_unix_at(&d, off)` | the moment of a wall-clock date at an offset: `== unix_of(...) - off * 60`, so `date_unix_at(date_from_unix_at(t, off), off) == t` is a theorem |
| `date_unix(&d)` | the Unix seconds; `== unix_of(y, mo, d, h, mi, s)` |
| `date_weekday(&d)` | `0..6`, 0 is Monday; `weekday_name(w)` gives the name |
| `date_add_seconds(d, n)`, `date_add_days(d, n)` | use up `d`; the result must stay in range (`requires`), and is proved `n` seconds or days later |
| `date_format(&d)` | `text(20)`: `2026-12-11T10:00:00Z` |
| `date_format_at(&d, off)` | `text(25)`: `2026-12-11T13:00:00+03:00` (the fields of `d`, then the offset as `+hh:mm` / `-hh:mm`; always numeric, never `Z`) |
| `time_parse_unix(&t)` | `result[int, time_error]`: `...Z`, `...+hh:mm` or `...-hh:mm` to Unix seconds (UTC); `Err(BadFormat)` for another shape, `Err(BadValue)` for a non-date, minutes over 59 or an offset beyond +-14:00 |
| `date_parse(&t)` | `result[date, time_error]`: exactly the shape `YYYY-MM-DDTHH:MM:SSZ`, else `Err(BadFormat)`; a well-formed text that is no date (`2023-02-29T...`) is `Err(BadValue)` |
| `days_in_month(y, m)`, `year_days(y)` | runtime versions of the specs `dim`, `ydays` |
| `civil_from_days(n)`, `days_from_civil(y, m, d)` | the day number (0 = 1970-01-01, negative before) and back; `civil_from_days` (`dty(1) <= n < dty(10000)`) proves a real day and `dty(y) + before(y, m) + d - 1 == n`; `days_from_civil` requires `1 <= y <= 9999`, `1 <= m <= 12` and `1 <= d <= 31` (so its arithmetic fits in int64) |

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

Time zones are fixed UTC offsets only: minutes east of UTC, proved in
`-840..840` (-14:00 to +14:00). A `date` holds the wall-clock fields; the
offset is a separate argument, so you keep it next to the date. There is
no IANA zone database and no daylight saving time: a zone like
`Europe/Berlin` is out of scope (convert to an offset yourself).
The text round trip (`time_parse_unix(date_format_at(d, off))` is
`date_unix_at(d, off)`) is tested, not proved, since text contents are
not tracked; the numeric round trips are theorems.

```tygin
import "std/time"

fn main() {
  let d = date_from_unix_at(1796983200, 180);   // 13:00 at +03:00
  let s = date_format_at(d, 180);
  println(s);                                    // 2026-12-11T13:00:00+03:00
  match time_parse_unix(s) {
    Ok(u) => println(u),                         // 1796983200
    Err(e) => println("bad"),
  }
  free(s);
  free(d);
  let old = date_from_unix(-1);                  // 1969-12-31T23:59:59Z
  free(old);
}
```

Limits: no leap seconds, whole seconds, years 1..9999 (the Unix range
`-62135596800 <= t < 253402300800`).
