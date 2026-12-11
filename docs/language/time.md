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

Fixed UTC offsets are minutes east of UTC, proved in
`-840..840` (-14:00 to +14:00). A `date` holds the wall-clock fields; the
offset is a separate argument, so you keep it next to the date. Named
zones with daylight saving come from the system's tz database, see
[Time zones](#time-zones-and-daylight-saving) below.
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

## Time zones and daylight saving

`std/tz` (`import "std/tz"`) reads TZif files, the format of the system's
tz database (`/usr/share/zoneinfo`, or the directory in `$TZDIR`), and
answers for any Unix time the UTC offset of a named zone and the
wall-clock date there. A `zone(k)` is a linear record (`free(z)` it) of
`k` transition times, the offset after each, and the footer rule.

| Function | Notes |
|---|---|
| `tz_load(name)` | `result[zone, tz_error]`: reads `$TZDIR/name`, else `/usr/share/zoneinfo/name`. The name is letters, digits and `_+-./`, not starting with `/` and with no `..`, else `Err(BadName)` |
| `tz_load_file(path)` | the same from a file path (`NoFile` if it cannot be opened, `TooBig` over 4 MiB) |
| `tz_parse(&t)` | the same from the bytes of a TZif file held in a text |
| `tz_offset(&z, t)` | the UTC offset in seconds (east is positive) at the Unix time `t`; `requires tz_time_ok(t)`; `ensures off_ok(result)` (within +-18 hours) |
| `date_in_zone(&z, t)` | the wall-clock `date` there; `ensures off_ok(unix_of(y, mo, d, h, mi, s) - t)` |
| `tz_count(&z)` | the number of listed transitions (`k`) |
| `tz_abbrev(&z, t)` | the abbreviation in use at `t` (`CET`, `CEST`, `LMT`, `+0530`) as a new `text`; `requires tz_time_ok(t)` |
| `instant_in_zone(&z, &d)` | what instants the zone's clock showed the wall-clock date `d`: a `tz_local`; `requires tz_local_ok(unix_of(..))`, which is `-62135435200 <= l < 253402135200` (18 hours inside `tz_time_ok`) |

`tz_time_ok(t)` is `-62135500000 <= t < 253402200000`, the range of
`date_from_unix` with a margin for the offset, so the local date is
always a real date in years 1..9999. `tz_error` is `NoFile`, `BadName`,
`TooBig` or `BadData`.

Everything is validated when the zone is loaded, so queries need no run
time checks: the counts in the header are sane, every transition type
index is in range, transition times strictly increase, every offset is
within +-18 hours (real ones are within +-16h: LMT of Manila is
+15:56), and the rule of the footer has months, weeks, weekdays and times
in range. A file that fails any of this is `Err(BadData)`. Version 1
files use their 32-bit times; version 2 and later use the 64-bit block
(times beyond +-2^40 seconds are clamped to that, which is how the
"beginning of time" entry some files start with is read).

After the last listed transition the footer applies, the POSIX TZ string
at the end of version 2+ files, for example
`CET-1CEST,M3.5.0,M10.5.0/3` (so slim files, which list transitions
only up to the last rule change, work too). Rules of the form `Mm.w.d[/time]`
are understood, in the northern and the southern hemisphere; a footer
with Julian-day rules (`Jn`, `n`) or daylight saving without rules is
not, and then the last transition's offset holds. The rules are
`Mm.w.d[/time]` (month, week 1..5 with 5 the last, weekday 0 = Sunday),
`Jn[/time]` (day 1..365 of the year, February 29 never counted: `J60` is
March 1 in every year) and `n[/time]` (day 0..365, February 29 counted:
`59` is March 1 in a common year, February 29 in a leap year); the time of
day defaults to 02:00 and may be negative or over 24 hours. A footer with
daylight saving but no rules is not understood, and the last transition's
offset holds. Leap seconds and the daylight-saving flag are not provided.

**Abbreviations.** Each is 1 to 7 bytes of letters, digits, `+` and `-`
(`CET`, `AEDT`, `+0530`, `-03`), checked on load (anything else in the
file is `BadData`; a footer abbreviation over 7 bytes makes the footer
ignored). `tz_abbrev(&z, t)` gives the one in use at `t`, from the
transition's type or, past the last transition, from the footer
(`CEST` when its rule says daylight saving). Before the first transition
the first type's applies, as for the offset.

**Wall clock to instant.** A local time is not always one instant.
`instant_in_zone(&z, &d)` (or `tz_resolve(&z, l)` with `l = date_unix(d)`,
the date read as if it were UTC) returns a `tz_local`:

| Result | When |
|---|---|
| `Unique(t)` | the clock showed it once |
| `Ambiguous(first, second)` | it showed twice, the clocks went back (02:30 on the last Sunday of October in Berlin: `first` is the summer-time instant, the earlier one) |
| `Skipped(before, after)` | it never showed, the clocks jumped forward: `before` is the last instant before the gap, `after` the first one after it (01:00 UTC on the last Sunday of March in Berlin: `tz_offset` differs at the two). To shift forward as most calendars do, use `l - tz_offset(z, before)` |

It tries the offset in force 18 hours before the time and the offset
after each change within +-18 hours (listed transitions and the footer's
rules), keeping those that the zone confirms (`tz_offset(z, l - o) ==
o`), so no assumption about the size of a change is made. A file with
several changes in one day may allow more than two instants; the two
earliest are reported.

```tygin
import "std/time"
import "std/tz"

fn main() {
  let name = text_of("Europe/Berlin");
  match tz_load(name) {
    Err(e) => println("no such zone (is the tz database installed?)"),
    Ok(z) => {
      let t = 1782864000;   // 2026-07-01T00:00:00Z
      let off = tz_offset(z, t);
      let d = date_in_zone(z, t);
      println(f"{off} seconds from UTC, local hour {d.hour}");   // 7200, 2
      free(d);
      free(z);
    }
  }
  free(name);
}
```

```tygin
import "std/time"
import "std/tz"

// 2026-10-25 02:30 on a Berlin clock: the clocks went back at 03:00.
fn main() {
  let name = text_of("Europe/Berlin");
  match tz_load(name) {
    Err(e) => println("no such zone"),
    Ok(z) => {
      match date_check(2026, 10, 25, 2, 30, 0) {
        Err(e) => println("bad date"),
        Ok(d) => {
          let l = date_unix(d);
          if l >= -62135435200 && l < 253402135200 {
            match instant_in_zone(z, d) {
              Unique(t) => println(t),
              Ambiguous(first, second) => {
                println(f"{first} or {second}");   // 1792888200 (CEST) or 1792891800 (CET)
                let a = tz_abbrev(z, 1792888200);
                println(a);                          // CEST
                free(a);
              }
              Skipped(before, after) => println(after),
            }
          }
          free(d);
        }
      }
      free(z);
    }
  }
  free(name);
}
```

See [`examples/tz.tgn`](../../examples/tz.tgn): its tests build small
TZif files byte by byte and use two fixtures (`examples/data/`), so they
need no tz database on the machine.
