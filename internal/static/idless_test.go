package static

import "testing"

// The order of two texts must not depend on where the shared variable
// counter stood when their variables were made.
func TestIDLess(t *testing.T) {
	for _, c := range [][2]string{
		{"x!9", "x!10"}, {"x!10", "x!11"}, {"x!99", "x!100"},
		{"(+ a!9 b!10)", "(+ a!10 b!9)"}, {"a!100", "b!1"}, {"x", "x!1"}, {"", "x"},
	} {
		if !IDLess(c[0], c[1]) || IDLess(c[1], c[0]) {
			t.Errorf("want %q before %q", c[0], c[1])
		}
	}
	if IDLess("x!10", "x!10") {
		t.Error("a text is before itself")
	}
}
