Write a Tygin program in the file `intervals.tgn` that merges intervals.

- Each line of standard input is `LO HI`: two whole numbers that fit in 64
  bits, separated by one space, with `LO <= HI`. It stands for the numbers from
  LO to HI, both included. There may be any number of lines, in any order.
- Merge intervals that have a number in common, until no two have. `1 3` and
  `3 5` become `1 5`; `1 3` and `4 5` stay as they are.
- Print the result in increasing order, one `LO HI` per line. Print nothing
  for an empty input.
- If any line has another form, print `bad input` and nothing else.
