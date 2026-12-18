The Tygin program `report.tgn` in this directory does not pass `tygin check`.
Repair it so that it does this:

- Each line of standard input is `NAME SCORE`: a name without spaces that is
  not empty, one space, and a whole number that fits in 64 bits.
- For each name it prints `NAME BEST`, where BEST is the highest score of that
  name. The names are in byte order.
- Then it prints `K bad`, where K is the number of lines that do not have the
  form above.
