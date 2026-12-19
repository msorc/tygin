package main

import "regexp"

// causes sorts the compiler's messages by what went wrong. The first match
// counts, so the order matters; what matches none is "types and rules".
var causes = []struct {
	name string
	re   *regexp.Regexp
}{
	{"overflow", regexp.MustCompile(`may overflow`)},
	{"invariant", regexp.MustCompile(`loop invariant|index of '.*' before and after the loop`)},
	{"unknown API", regexp.MustCompile(`^unknown |does not import|no (function|module|field|variant|method)|takes \d+ arg|is private|not found in`)},
	{"syntax", regexp.MustCompile(`^expected ('|an expression|a type,|a function body|a name)|^unexpected|at top level|^Tygin has no|array type needs a length|static expression|not allowed here|only allowed in|^unterminated|exists only in proofs`)},
	{"ownership", regexp.MustCompile(`never (freed|closed|used up|joined|released)|leak|used up|cannot move|without freeing|borrow|already (freed|moved)|would drop`)},
	{"other proof", regexp.MustCompile(`may not|may be|must be in|must be (proved|positive)|cannot (show|prove)|could not (prove|decide)|not exhaustive|gave up|timed out`)},
}

const otherCause = "types and rules"

// causeNames yields the causes in the order of the report.
func causeNames(yield func(string) bool) {
	for _, n := range []string{"unknown API", "syntax", "ownership", "overflow", "invariant", "other proof", otherCause} {
		if !yield(n) {
			return
		}
	}
}

// causeOf gives the cause of a compiler error.
func causeOf(msg string) string {
	for _, c := range causes {
		if c.re.MatchString(msg) {
			return c.name
		}
	}
	return otherCause
}

var quotedRE = regexp.MustCompile(`'[^']*'`)

// unnamed replaces the quoted names in a message, so that messages about
// different programs are one group.
func unnamed(msg string) string { return quotedRE.ReplaceAllString(msg, "'_'") }
