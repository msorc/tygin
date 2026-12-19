Write a small bank in Tygin. It reads requests from the standard input, one JSON
object in each line, and prints one line of JSON as the answer to each. It is
split into these files, all in this directory:

| File | What is in it |
|---|---|
| `amount.tgn` | reading and showing amounts of money |
| `ledger.tgn` | the balances and limits of the accounts, and nothing else |
| `request.tgn` | a line of input as a request, or everything that is wrong with it |
| `book.tgn` | names, history, and what each request does |
| `main.tgn` | `fn main`: the loop over the input |

Everything is proved: no runtime checks are left (no `checked` functions).

## Requests

Money is kept in cents, as an int. In JSON it is a string: 1 to 10 digits, a
point and 2 digits (`"12.50"`), with a `-` in front of a negative balance or
amount in an answer (`"-0.05"`). Answers have no extra zeros in front.

| `op` | Other fields | Answer, if all is well |
|---|---|---|
| `open` | `name`; `limit` (default `"0.00"`) | `{"ok":true,"account":1}`: the number of the new account. Accounts are numbered 1, 2, 3, ... and no number is used again |
| `deposit` | `account`, `amount` | `{"ok":true,"balance":"10.00"}`: the new balance |
| `withdraw` | `account`, `amount` | the same |
| `transfer` | `from`, `to`, `amount`; `note` (default `""`) | the same, with the new balance of `from` |
| `history` | `account`; `last` (default 10) | `{"ok":true,"history":[...]}`: the last changes of the account, at most `last`, the newest first |
| `close` | `account` | `{"ok":true}` |
| `accounts` | | `{"ok":true,"accounts":[{"account":1,"name":"ann","balance":"-3.50","limit":"50.00"}]}`: all open accounts by their numbers |

An entry of the history is `{"other":2,"amount":"-3.50","balance":"1.50","note":"rent"}`:
the other account (only for a transfer), what was added to the balance, the
balance after it, and the note (only if it is not empty). Both accounts of a
transfer get an entry.

The answers are in the compact form that `json_to_text` of `std/json` gives, with
the fields in the order shown here.

## Errors

If something is wrong, nothing changes and the answer is
`{"ok":false,"errors":[...]}` with a list of strings. First the request itself is
checked:

- `not JSON` (also for an empty line), `not an object`, `op: missing`,
  `op: not a string`, `op: unknown` (an `op` not in the table): then this is the
  only error.
- Otherwise the list has all errors of the fields, in the order of the fields in
  the table above, at most one for each: `FIELD: missing` (a field without a
  default), `FIELD: not a string` (`name`, `limit`, `amount`, `note`),
  `FIELD: not an integer` (`account`, `from`, `to`, `last`; 1.5 is not one),
  `FIELD: bad amount` (not an amount as above; also `0.00` for `amount`),
  `name: empty`, `name: too long` (over 20 bytes), `note: too long` (over 100
  bytes), `last: out of range` (not from 1 to 1000).
- After them, for each other field of the object, in the order of the input,
  `FIELD: unknown field`.

If there are none, the request is tried. It can fail with one of these, the first
that applies:

- `open`: `name in use`, if an open account has the name.
- All others: `no such account` (one of the accounts was never opened, or is
  closed).
- `transfer`: `same account`.
- `withdraw`, `transfer`: `insufficient funds`, if the balance would be less than
  minus the limit of the account. A balance equal to that is allowed.
- `deposit`, `transfer`: `too much money`, if a balance would be more than
  10000000000.00.
- `close`: `not empty`, if the balance is not 0. The name can then be used again.

No request has the same field twice, and there are never more than 1000000
accounts.

## The ledger

`ledger.tgn` is also used by other programs. It has amounts in cents and declares
at least:

```
pub type ledger(n) {
  pub balance: arr(int, n),
  pub limit: arr(int, n),
}

pub enum outcome { Done, TooLow, TooHigh }

pub fn ledger_new() -> ledger(0)
pub fn ledger_open(l: ledger(n), limit: int) -> (r: ledger(n + 1))
pub fn ledger_change(l: &ledger(n), i: int, cents: int) -> (r: outcome)
pub fn ledger_transfer(l: &ledger(n), from: int, to: int, cents: int) -> (r: outcome)
```

(Add conditions and contracts as needed, but keep these names.) Here accounts are
numbered from 0. `ledger_open` may require a `limit` from 0 to 999999999999,
`ledger_change` an account `i` from 0 to `n - 1` and `cents` from -999999999999 to
999999999999 (it adds them to the balance), and `ledger_transfer` two different
accounts from 0 to `n - 1` and `cents` from 0 to 999999999999; no more than that.

From the contracts, a caller must be able to prove:

- For any `l: ledger(n)` and any account `i`: `0 <= l.limit[i]`,
  `-l.limit[i] <= l.balance[i]` and `l.balance[i] <= 1000000000000`.
- `ledger_open` adds account `n` with balance 0 and the given limit, and keeps the
  other accounts as they are.
- The result of `ledger_change` and `ledger_transfer` is `TooLow` exactly if the
  balance of account `i` (or `from`) would be less than minus its limit;
  otherwise `TooHigh` exactly if the balance of account `i` (or `to`) would be
  more than 1000000000000; otherwise `Done`.
- After `Done` the balances have changed by `cents` as asked, and all others are
  as they were. After another result every balance is as it was. The limits never
  change.
