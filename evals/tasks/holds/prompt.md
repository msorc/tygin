The Tygin program in this directory (`main.tgn`, `book.tgn`, `ledger.tgn`,
`amount.tgn`, `request.tgn`) is a small bank: each line of its input is a request
in JSON, each line of its output the answer. Add holds to it: an amount that is
kept aside on an account until it is paid to somebody or let go, as a hotel does
with a card.

Keep the program as it is otherwise: its files, its style (everything is proved,
no `checked` functions, no runtime checks), what it answers to other requests, and
the contracts of `ledger.tgn`, as far as this text does not change them.

## Requests

| `op` | Other fields | Answer, if all is well |
|---|---|---|
| `hold` | `account`, `amount` | `{"ok":true,"hold":1,"available":"-2.00"}`: the number of the hold, and what is available on the account after it: its balance minus all its holds. Holds are numbered 1, 2, 3, ... for all accounts together, and no number is used again |
| `capture` | `hold`, `to`, `amount` (default: all of the hold) | `{"ok":true,"balance":"2.50"}`: pays `amount` from the account of the hold to the account `to`, and ends the hold (also if `amount` is less than it); the answer has the new balance of the account of the hold. Both accounts get an entry in their history, as for a transfer without a note |
| `release` | `hold` | `{"ok":true}`: ends the hold |

The fields are checked, and errors reported, as for the other requests; `hold` is
an integer.

- A hold does not change the balance. It is not in the history.
- What is available may not be less than minus the limit of the account, and
  `withdraw`, `transfer` and `hold` answer `insufficient funds` if it would be. The
  limit for `too much money` is about the balance, as before.
- `hold` can also answer `no such account` (checked first).
- `capture` can answer, the first that applies: `no such hold` (never made, or
  ended), `no such account` (for `to`), `same account`, `more than held`,
  `too much money`. After an error the hold is still there.
- `release` can answer `no such hold`.
- `close` answers `not empty` also if the account has a hold.
- `accounts` shows, between `balance` and `limit`, the sum of the holds of each
  account: `"balance":"10.00","held":"12.00","limit":"5.00"`.

## The ledger

`ledger.tgn` is also used by other programs. The type gets a third array, and
there are three new functions:

```
pub type ledger(n) {
  pub balance: arr(int, n),
  pub held: arr(int, n),
  pub limit: arr(int, n),
}

pub fn ledger_hold(l: &ledger(n), i: int, cents: int) -> (r: outcome)
pub fn ledger_release(l: &ledger(n), i: int, cents: int)
pub fn ledger_capture(l: &ledger(n), from: int, to: int, cents: int, taken: int) -> (r: outcome)
```

(Add contracts as needed, but keep these names.) `ledger_hold` adds `cents` to what
is held on account `i`, `ledger_release` takes them away again, and
`ledger_capture` takes `cents` away from what is held on `from` and moves `taken`
of them to the balance of `to`.

They may require no more than: accounts from 0 to `n - 1`, `from != to`, `cents`
from 0 to 999999999999, for `ledger_release` and `ledger_capture` that `cents` is
at most what is held on the account, and `taken` from 0 to `cents`. The
other functions require no more than they do now.

From the contracts, a caller must be able to prove all it can prove now, with
`balance - held` in the place of the balance where it is compared with the limit,
and:

- For any `l: ledger(n)` and any account `i`: `0 <= l.held[i]` and
  `-l.limit[i] <= l.balance[i] - l.held[i]`.
- A new account has nothing held, and `ledger_open`, `ledger_change` and
  `ledger_transfer` change nothing that is held.
- `ledger_hold` gives `TooLow` exactly if `balance - held` of account `i` would be
  less than minus its limit, and otherwise `Done`; `ledger_capture` gives `TooHigh`
  exactly if the balance of `to` would be more than 1000000000000, and otherwise
  `Done`.
- After `Done`, and after `ledger_release`, the balances and what is held have
  changed as described above, and everything else in the ledger is as it was. After
  another result all of the ledger is as it was.
