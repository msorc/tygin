Write a room booking tool in Tygin. It reads a JSON document of booking
requests for one day from the standard input, books them one after the other
into a day of equal slots, and prints either a text report or a JSON plan. It is
split into these files, all in this directory:

| File | What is in it |
|---|---|
| `calendar.tgn` | the day of slots, free or taken, and nothing else |
| `input.tgn` | the document: reading it and checking it |
| `plan.tgn` | booking the requests into a calendar |
| `report.tgn` | the text report and the JSON of a plan |
| `main.tgn` | `fn main`: the arguments and the input and output |

Everything is proved: no runtime checks are left (no `checked` functions).

## The input

One JSON value, with white space allowed around it, for example:

```
{"room":"Aula \"B\"","date":"2025-03-14","slots":8,"requests":[{"who":"ann","len":3},{"who":"bob","len":2,"pinnedSlot":4},{"who":"cy","len":2,"pinnedSlot":5},{"who":"di","len":4},{"who":"ed","len":1},{"who":"flo","len":3,"pinnedSlot":6}]}
```

It is valid when:

- it is an object with the members `room`, `date`, `slots` and `requests`,
  and other members are ignored;
- `room` is a string of 1 to 40 bytes and `date` one of 1 to 20 bytes;
- `slots` is a whole number from 1 to 96;
- `requests` is an array of at most 100 objects, each with `who`, a string of 1
  to 30 bytes, `len`, a whole number from 1 to 255, and optionally `pinnedSlot`,
  a whole number from 0 to 255 (`null` means the same as no `pinnedSlot`).
  Other members of a request are ignored.

Strings hold no control characters other than line breaks and tabs.

A whole number is written with digits and an optional minus sign only: `8.0` is
not one. No object has the same name twice.

## Booking

The slots are numbered from 0. The requests are tried in the order of the
input, each against the slots left by the earlier ones, and each has exactly one
result:

- with `pinnedSlot` P: if P + `len` is more than `slots`, the result is
  `outside`; else if any of the slots P to P + `len` - 1 is taken, `taken`;
  otherwise they are taken now and the result is `booked` at P;
- without it: the request takes the first start S (the least) from which `len`
  slots in a row are free, and the result is `booked` at S; if there is no
  such S (also if `len` is more than `slots`), the result is `full`.

A refused request changes nothing.

## The output

The arguments of the program select the form: none, or `report`, gives the text
report, and `json` the JSON. Any other argument, or more than one, gives the
line `error: unknown mode`, and then the input is not read.

If the input is not valid JSON (also if it is empty, or has something after the
first value), the output is the line `error: invalid JSON`. If it is JSON but not
valid as above, it is the line `error: bad document`. Errors are printed to the
standard output, in both forms, and the exit status is always 0. Every output
ends with a newline.

### The text report

For the example above it is exactly this:

```
+----------------------------------------------+
| BOOKING REPORT                               |
+----------------------------------------------+
Room:  Aula "B"
Date:  2025-03-14
Slots: 8  (numbered from 0)

Requests, in the order received:
  1. ann (len 3): booked at slots 0-2
  2. bob (len 2): booked at slots 4-5
  3. cy (len 2): refused, those slots are not all free
  4. di (len 4): refused, no free run of that length
  5. ed (len 1): booked at slots 3-3
  6. flo (len 3): refused, it does not fit in the day

Day plan: [######..]  (# taken, . free)

Summary
  booked: 3 of 6 requests
  free slots: 2

Notes
  * "pinnedSlot" books exactly that slot onward; {"pinnedSlot": 4}
    means slot 4, counted from 0.
  * Without it the earliest free run is used.
  * Paths such as C:\rooms\day.json are never read.
  * To cancel, mail rooms@example.org with the subject "cancel 2025-03-14".
  * Format v2: only the <values> change; the rest is fixed text.
```

Only these parts change, and they are put in as they are, without any escaping:
`Room`, `Date` and `Slots`; the request lines; the day plan; the three numbers
of the summary; and the date in the line about cancelling. The rest of the text
is fixed, with the same spaces and indentation, blank lines and no spaces at the
ends of lines.

- A request line is `  I. WHO (len L): OUTCOME`, with `I` counting from 1, and
  the outcome one of `booked at slots S-E` (`E` is the last slot, S + `len` - 1;
  also when `len` is 1), `refused, those slots are not all free` (`taken`),
  `refused, it does not fit in the day` (`outside`) and
  `refused, no free run of that length` (`full`).
- Without requests the line `  (none)` stands where the request lines would be.
- The day plan has one character for each slot, `#` for a taken one and `.` for
  a free one. `booked` counts the requests that were booked, of all requests,
  and `free slots` the free slots at the end.

### The JSON

For the same example it is this one line:

```
{"room":"Aula \"B\"","date":"2025-03-14","slots":8,"results":[{"who":"ann","len":3,"status":"booked","start":0},{"who":"bob","len":2,"status":"booked","start":4},{"who":"cy","len":2,"status":"taken","start":null},{"who":"di","len":4,"status":"full","start":null},{"who":"ed","len":1,"status":"booked","start":3},{"who":"flo","len":3,"status":"outside","start":null}],"booked":3,"freeSlots":2,"grid":"######.."}
```

with no white space outside strings. `results` has an object for each request,
in the order of the input, with `who`, `len`, `status` (`"booked"`, `"taken"`,
`"outside"` or `"full"`) and `start`, the first slot if it was booked and `null`
otherwise. `booked` and `freeSlots` are as above and `grid` is the day plan
between the brackets. Strings are written with `\"` for `"`, `\\` for `\`, `\n`
and `\t` for those characters, and everything else as it is (UTF-8 stays
as it is).

## The calendar

`calendar.tgn` is also used by other programs. It declares at least:

```
pub type calendar(n) {
  pub taken: arr(bool, n),
}

pub fn cal_new(n: int) -> (r: calendar(n))
pub fn cal_book(c: &calendar(n), start: int, len: int) -> (r: bool)
pub fn cal_first_fit(c: &calendar(n), len: int) -> (r: int)
```

(Add conditions and contracts as needed, but keep these names.) `taken[k]` is
true if slot `k` is taken. A calendar has at most 1000 slots (the type may
require `0 <= n && n <= 1000`), and `cal_new` may require the same of its `n`.
`cal_book` takes the slots `start` to `start + len - 1` if all of them are free,
and says whether it did; it may require `0 <= start`, `1 <= len` and `start + len <= n`, no
more. `cal_first_fit` finds the least start from which `len` slots in a row are
free, or gives -1; it may require `1 <= len`, no more.

From the contracts, a caller must be able to prove:

- All slots of `cal_new(n)` are free.
- `cal_book` gives true exactly if all slots in its range were free before. Then
  the slots of the range are taken now, and every other slot is as it was.
  If it gives false, every slot is as it was.
- `cal_first_fit` changes nothing. A result that is not -1 is a start `r`
  with `0 <= r` and `r + len <= n`, from which `len` slots are free. No smaller
  start `s` with `s + len <= n` has `len` free slots from it. If the result
  is -1, no start `s` with `s + len <= n` has them.
