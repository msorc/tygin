Write a service in Tygin with which students enrol in courses. It answers JSON
over HTTP and keeps everything in an SQLite database. It is split into these
files, all in the directory you start in, not in one below it:

| File | What is in it |
|---|---|
| `roll.tgn` | the rule for the seats of one course: no SQL, no HTTP |
| `store.tgn` | all of the SQL |
| `api.tgn` | the routes, the JSON and the statuses |
| `config.tgn` | the command line |
| `main.tgn` | `fn main` |

Nothing is left to run-time checks (no `checked` functions). Write `test fn`s for
what no proof covers.

## The program

```
prog --db FILE [--port N] [--token T]
prog --version
```

- `--db` is the database file, made if it is not there. A service that is started
  again with the same file goes on where the last one stopped.
- `--port` is the port to listen on at 127.0.0.1, 0 to 65535, by default 8080.
- `--token`: see "Access" below.
- `--version` prints the line `enrol 1.0` and ends with status 0.
- Bad options, also a missing `--db` or a port that is no number in that
  range, end the program with status 2, and a database or port that cannot be
  opened with status 1, both with a line on the standard error.
- SIGTERM ends it with status 0, after the requests that are under way.

## The rules

- A course has a `code` of 2 to 12 characters `A`-`Z` and `0`-`9`, a `title` of 1 to
  100 bytes, `credits` from 1 to 30 and `seats` from 0 to 500. A code is used once.
- A student is a name of 1 to 40 characters `a`-`z`, `0`-`9`, `.` and `-`. Students are
  not registered: any such name can enrol.
- An enrolment is `enrolled` (has a seat), `waiting` (is on the waiting list of
  the course) or `dropped`. Its `id` is a number from 1 on, which grows with each
  enrolment that is made, over all courses, and is never used again.
- Whoever enrols gets a seat if one is free, and else goes to the end of the
  waiting list. A waiting list has at most 100 students; when it is full, nobody else can
  enrol.
- **No seat is free while somebody waits.** When a seat becomes free, because
  someone drops or because the course gets more seats, the one who has waited longest gets
  it at once, and so on until no seat is free or nobody waits.
- A student has at most one enrolment in a course that is not dropped. After
  dropping they can enrol again, which makes a new enrolment, at the end.
- The credits of a student are those of the courses in which they are enrolled or
  waiting, together. They are never more than 30.
- Each request happens completely or not at all, also if many come at the same
  time or the process is killed.

## The requests

| Request | Body | Answer |
|---|---|---|
| `GET /healthz` | | 200 `{"ok":true}` |
| `POST /courses` | `{"code":"CS1","title":"Logic","credits":6,"seats":2}` | 201, the course |
| `GET /courses?after=CODE&limit=N` | | 200 `{"courses":[..]}` |
| `GET /courses/{code}` | | 200, the course |
| `PUT /courses/{code}/seats` | `{"seats":3}` | 200, the course as it is then |
| `POST /courses/{code}/enrolments` | `{"student":"ann"}` | 201, the enrolment |
| `GET /courses/{code}/enrolments` | | 200, the lists of the course |
| `GET /enrolments/{id}` | | 200, the enrolment, also a dropped one |
| `DELETE /enrolments/{id}` | | 200, the enrolment, which is `dropped` now |
| `GET /students/{name}` | | 200, the student |

`GET /courses` gives the courses in the order of their codes (as bytes): at most
`limit` of them (1 to 100, by default 50), the first ones after the code `after`,
which does not have to exist, or from the beginning without it.

All answers are JSON (`Content-Type: application/json`) without white space
outside strings, with the members in the order shown here:

```
{"code":"CS1","title":"Logic","credits":6,"seats":2,"enrolled":2,"waiting":1}
{"id":3,"course":"CS1","student":"cy","state":"waiting","position":1}
{"course":"CS1","enrolled":["ann","bob"],"waiting":["cy"]}
{"student":"cy","credits":6,"enrolments":[{"id":3,"course":"CS1","student":"cy","state":"waiting","position":1}]}
```

- `position` is the place on the waiting list, from 1, and `null` for an
  enrolment that is not `waiting`.
- The two lists of a course are in the order of the ids, and so are the
  `enrolments` of a student, which leave out the dropped ones. A student who never
  enrolled has 0 credits and an empty list.
- An answer 201 has a header `Location` with the path of what was made:
  `/courses/CS1` or `/enrolments/3`.

## Errors

An error is `{"error":"..."}` with a text of your choice. The first line
that applies gives the status:

| Status | When |
|---|---|
| 401 | see "Access" |
| 404 | there is no such path |
| 405 | the path has no such method |
| 400 | the body is not a JSON object with the members shown, of the right types (others are ignored); `limit` is no number |
| 422 | a member, the student in a path, or `limit` is not what the rules above allow |
| 404 | there is no such course or enrolment (also if the code in the path could not be one) |
| 409 | the rules do not allow it now: the code is used already, there are more students enrolled than the new `seats`, the student has an enrolment in the course, would have more than 30 credits, or the waiting list is full, or the enrolment is dropped already |

What goes wrong inside is a 500 that does not say what it was.

## Access

If the program is started with `--token T`, each request with another method than GET
needs the header `Authorization: Bearer T`, and is answered with 401 without
it. Without `--token` everybody may do everything.

## The seats of a course

`roll.tgn` is also used by other programs. It declares at least:

```
pub type roll {
  pub seats: int,
  pub enrolled: int,
  pub waiting: int,
}

pub enum place { Seated, Queued, Full }

pub fn roll_new(seats: int) -> (r: roll)
pub fn roll_of(seats: int, enrolled: int, waiting: int) -> (r: option[roll])
pub fn roll_join(r: roll) -> (next: roll, got: place)
pub fn roll_leave(r: roll, seated: bool) -> (next: roll, promoted: bool)
pub fn roll_resize(r: roll, seats: int) -> (next: roll, promoted: int)
```

(Add conditions and contracts as needed, but keep these names.) The counts of a `roll`
always fit the rules above: whoever has one can prove, without testing anything, that
`seats` is in 0..500, `waiting` in 0..100, `enrolled` in 0..`seats`, and that no seat
is free if somebody waits.

- `roll_new` may require that `seats` is in 0..500. Nobody is enrolled or waiting.
- `roll_of` makes a roll of numbers from outside. It gives `Some`, with these
  numbers, exactly if they fit the rules, and requires nothing.
- The other three use up the old roll and give the `next` one. `roll_join` is for a student who comes, and requires nothing: `Seated` takes a
  free seat, `Queued` goes on the waiting list, `Full` changes nothing.
- `roll_leave` is for one who goes, from a seat if `seated`, else from the waiting
  list; it may require that there is one there, no more. It says whether someone
  from the waiting list got the seat.
- `roll_resize` may require that `seats` is in 0..500, no more. If more are enrolled
  than that, it gives -1 and changes nothing. Else it sets the seats, and gives the number
  of students who got a seat from the waiting list.

From the contracts, a caller must be able to prove all that the rules say about the
results and about the three counts afterwards, for every case.
