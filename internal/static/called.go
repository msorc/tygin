package static

import "strings"

// Called remembers that a term is the body of a spec fn put in place of
// a call the program wrote, so that messages print the call,
// 'sorted(a, n)', and not its meaning. The solver sees only the term.
type Called struct {
	name string
	args []Term
	// of and sub say that this is the call 'of' after a substitution:
	// its arguments are worked out only when a message prints them.
	of  *Called
	sub map[string]Term
}

// AsCall marks t, the body of the spec fn name for these arguments, to
// be printed as the call. Constants and variables stay as they are.
func AsCall(t Term, name string, args []Term) Term {
	return withCall(t, &Called{name: name, args: args})
}

func withCall(t Term, c *Called) Term {
	switch t := t.(type) {
	case *App:
		n := *t
		n.Call = c
		return &n
	case *Quant:
		n := *t
		n.Call = c
		return &n
	}
	return t
}

// Opened is t with the spec fn calls it was built from shown as their
// bodies, one level deep (a call inside a body stays a call). ok is
// false if t shows no call.
func Opened(t Term) (_ Term, ok bool) {
	if callOf(t) != nil {
		return withCall(t, nil), true
	}
	switch t := t.(type) {
	case *App:
		n := *t
		n.Args = make([]Term, len(t.Args))
		for i, a := range t.Args {
			x, o := Opened(a)
			n.Args[i] = x
			ok = ok || o
		}
		return &n, ok
	case *Quant:
		n := *t
		n.Body, ok = Opened(t.Body)
		return &n, ok
	}
	return t, false
}

func callOf(t Term) *Called {
	switch t := t.(type) {
	case *App:
		return t.Call
	case *Quant:
		return t.Call
	}
	return nil
}

func (c *Called) arguments() []Term {
	if c.of == nil {
		return c.args
	}
	args := c.of.arguments()
	out := make([]Term, len(args))
	for i, a := range args {
		out[i] = Subst(a, c.sub)
	}
	return out
}

func (c *Called) String() string {
	args := c.arguments()
	parts := make([]string, len(args))
	for i, a := range args {
		parts[i] = a.String()
	}
	return c.name + "(" + strings.Join(parts, ", ") + ")"
}
