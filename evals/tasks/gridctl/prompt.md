Write a Tygin program in the file `gridctl.tgn`, a command line tool that
prints a help page, a sample configuration file or an SQL query, as the
arguments say. Everything is printed to the standard output, errors too, and the
exit status is always 0. Every output ends with a newline and holds exactly what
is shown here: the same spaces, indentation and blank lines, with no spaces at
the ends of lines.

## Commands

The first argument is the command.

### `usage [NAME]`

Prints this page (30 lines), in which `gridctl` is replaced by `NAME` in every
place where it occurs. Without `NAME` it is printed as it is, with `gridctl`.

```
gridctl - a tiny grid manager (version 2.4.1)

USAGE
    gridctl usage [NAME]
    gridctl config PORT HOST
    gridctl sql TABLE LIMIT

COMMANDS
    usage    Print this page. NAME stands for the program name
             in the examples below, "gridctl" by default.
    config   Print a sample config file for PORT and HOST.
    sql      Print the query that lists the newest rows of TABLE.

PATTERNS
    Cell names match the regex ^[a-z]+\d{1,3}$ and are written
    in a config as "cell": "a1", never as 'a1'.
    A template holds {row} and {col}; write {{ and }} for braces.

PATHS
    Windows:  C:\grid\conf\site.json
    Unix:     ~/.config/grid/site.json  (or $GRID_HOME/site.json)
    A literal \n in a path is two characters, not a line break.

EXAMPLES
    $ gridctl config 8080 example.org
    $ gridctl sql cells 25
    $ gridctl usage mygrid

EXIT STATUS
    0 always; errors are printed to the standard output.
```

`NAME` is 1 to 20 characters from `A-Z`, `a-z`, `0-9`, `-` and `_`; any other
`NAME` gives the line `error: bad name`.

### `config PORT HOST`

Prints a sample configuration file with `PORT` and `HOST` in it. For
`config 8080 example.org`:

```
{
  "server": {
    "host": "example.org",
    "port": 8080,
    "paths": ["C:\\grid\\conf", "/etc/grid"]
  },
  "template": "{row}-{col}",
  "pattern": "^[a-z]+\\d{1,3}$"
}
```

`PORT` is a whole number from 1 to 65535 written with digits only: no sign, no
leading zero and nothing else, or the line `error: bad port` is printed. `HOST`
is 1 to 60 characters from `A-Z`, `a-z`, `0-9`, `-` and `.`, or the line
`error: bad host` is printed. `PORT` is checked first.

### `sql TABLE LIMIT`

Prints a query. For `sql cells 25`:

```
SELECT c.id, c.name, c."x" AS "col"
  FROM cells AS c
 WHERE c.name <> 'it''s'
   AND c.path NOT LIKE 'C:\\%' ESCAPE '\'
 ORDER BY c.created DESC, c.id DESC
 LIMIT 25;
```

`TABLE` is 1 to 30 characters from `a-z` and `_`, or the line
`error: bad table` is printed. `LIMIT` is a whole number from 1 to 1000 written
with digits only, with no sign and no leading zero, or the line
`error: bad limit` is printed. `TABLE` is checked first.

## Other cases

- With no argument the output is the line `error: no command`.
- An unknown first argument (case matters) gives `error: unknown command`.
- A known command with a wrong number of arguments (`usage` takes 0 or 1,
  `config` and `sql` take 2) gives `error: wrong arguments`. This is checked
  before the values of the arguments.
