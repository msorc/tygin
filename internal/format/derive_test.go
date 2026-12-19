package format_test

import (
	"testing"

	"github.com/msorc/tygin/internal/format"
)

func TestDerive(t *testing.T) {
	const src = `import "std/json" as j
derive   j.Json for a ;
derive[T:j.Json+Ord]j.Json for b[T]{}
derive Json for c{x as "X",strict,}
derive Json for c { // why
 x as "X", strict // no more
 // end
}
derive Json for a_type_with_a_name { first_field as "firstField", second_field as "secondField", third_field as "a\"b" }
fn derive(strict: int) -> int = strict
fn main() { let as_ = derive(1); }
`
	const want = `import "std/json" as j
derive j.Json for a;
derive[T: j.Json + Ord] j.Json for b[T];
derive Json for c { x as "X", strict }
derive Json for c {  // why
  x as "X",
  strict,  // no more
  // end
}
derive Json for a_type_with_a_name {
  first_field as "firstField",
  second_field as "secondField",
  third_field as "a\"b",
}
fn derive(strict: int) -> int = strict
fn main() {
  let as_ = derive(1);
}
`
	got, err := format.Source("", src)
	if err != nil {
		t.Fatal(err)
	}
	if got != want {
		t.Errorf("got:\n%s", got)
	}
	if again, err := format.Source("", got); err != nil || again != got {
		t.Errorf("not stable: %v\n%s", err, again)
	}
}

// A comma between brackets shows that a static argument is a type.
func TestTypeArguments(t *testing.T) {
	const src = `fn main() {
  let a = None[T = map[text, int]];
  let b = f[T = option[(u8, text)]](x);
  let c = g[n = a[k] + 1, m = b[min(i, j)]](x);
}
`
	if got, err := format.Source("", src); err != nil || got != src {
		t.Errorf("%v\n%s", err, got)
	}
}
