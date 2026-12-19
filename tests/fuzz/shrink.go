package main

import "time"

// shrink makes p smaller while it still fails the same way, until
// nothing more can go or the time is over.
func (t *tester) shrink(p *program, name string, bug outcome, until time.Time) (*program, outcome) {
	try := func(q *program) bool {
		if time.Now().After(until) {
			return false
		}
		o := t.test(q, name)
		if o.class != bug.class {
			return false
		}
		p, bug = q, o
		return true
	}
	if bug.class == falseFact { // the probes that the false fact is not about
		q := *p
		q.body = withProbe(p.body, bug.claims[0].probe)
		try(&q)
	}
	for again := true; again && time.Now().Before(until); {
		again = false
		// Statements, the outer ones first: each goes, or its blocks take
		// its place, or it stays.
		for i := 0; i < countNodes(p.body); {
			q := *p
			q.body, _ = edit(p.body, i, false)
			if try(&q) {
				again = true
				continue // the next one is now the i-th
			}
			if hoisted, done := edit(p.body, i, true); done {
				q := *p
				q.body = hoisted
				again = try(&q) || again
			}
			i++
		}
		// Vars that no statement needs any more.
		for i := len(p.state) - 1; i >= 0; i-- {
			q := *p
			q.state = append(append([]string(nil), p.state[:i]...), p.state[i+1:]...)
			q.body = withoutPlaces(p.body, p.state[i])
			again = try(&q) || again
		}
	}
	return p, bug
}

func countNodes(ns []*node) int {
	c := 0
	for _, n := range ns {
		c++
		for _, k := range n.kids {
			c += countNodes(k)
		}
	}
	return c
}

// edit is ns without its i-th node (in the order of the text), or with
// the node's statements in its place. done is false when there are none.
func edit(ns []*node, i int, hoist bool) (out []*node, done bool) {
	for j, n := range ns {
		if i == 0 {
			out = append(out, ns[:j]...)
			if hoist {
				for _, k := range n.kids {
					out = append(out, k...)
				}
				done = len(n.kids) > 0
			} else {
				done = true
			}
			return append(out, ns[j+1:]...), done
		}
		i--
		for k, kid := range n.kids {
			c := countNodes(kid)
			if i < c {
				m := *n
				m.kids = append([][]*node(nil), n.kids...)
				m.kids[k], done = edit(kid, i, hoist)
				out = append(append(out, ns[:j]...), &m)
				return append(out, ns[j+1:]...), done
			}
			i -= c
		}
	}
	return ns, false
}

// withProbe is ns with no probe but id.
func withProbe(ns []*node, id int) []*node {
	var out []*node
	for _, n := range ns {
		if n.probe != nil && n.probe.id != id {
			continue
		}
		m := *n
		m.kids = nil
		for _, kid := range n.kids {
			m.kids = append(m.kids, withProbe(kid, id))
		}
		out = append(out, &m)
	}
	return out
}

// withoutPlaces is ns with probes that do not show the var k.
func withoutPlaces(ns []*node, k string) []*node {
	var out []*node
	for _, n := range ns {
		m := *n
		if n.probe != nil {
			pr := &probe{id: n.probe.id}
			for _, pl := range n.probe.places {
				if pl.of != k {
					pr.places = append(pr.places, pl)
				}
			}
			m.probe = pr
		}
		m.kids = nil
		for _, kid := range n.kids {
			m.kids = append(m.kids, withoutPlaces(kid, k))
		}
		out = append(out, &m)
	}
	return out
}
