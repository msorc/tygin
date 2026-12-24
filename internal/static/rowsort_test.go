package static

import (
	"strings"
	"testing"
)

func TestRowSorts(t *testing.T) {
	pt := StructSort("rowpt", []StructField{{Name: "x", Sort: SFloat}})
	for _, cells := range []Sort{SArrInt, SArrBool, SArrFloat, SArrF32, ArrayOf(pt), SArr2Int, ArrayOf(SArrBool), ArrayOf(ArrayOf(ArrayOf(pt)))} {
		g := ArrayOf(cells)
		if !g.Is2D() || g.IsArray() || g.IsStruct() || g.IsStructArray() || CellsOf(g) != cells || g.String() != "arr("+cells.String()+")" {
			t.Errorf("rows of %s have the sort %s", cells, g)
		}
		d := &Var{ID: "g", Display: "g", S: g}
		r := Select(d, Int(0))
		if r.Sort().Is2D() && cells != SArr2Int || r.Sort().IsStruct() || RowCells(r).Sort() != cells || RowLen(r).Sort() != SInt {
			t.Errorf("a row of %s has the sort %s, its cells %s", cells, r.Sort(), RowCells(r).Sort())
		}
		if RowLen(r).String() != "len(g[0])" || RowCells(r).String() != "g[0]" {
			t.Errorf("printed %s, %s", RowLen(r), RowCells(r))
		}
		if v := Row(RowCells(r), Int(3)); v.Sort() != r.Sort() || Store(d, Int(0), v).Sort() != g {
			t.Errorf("a row of %s built anew has the sort %s", cells, v.Sort())
		}
	}
}

func TestRowsSolver(t *testing.T) {
	s, err := NewSolver()
	if err != nil {
		t.Skip(err)
	}
	defer s.Close()
	pt := StructSort("rowpt", []StructField{{Name: "x", Sort: SFloat}})
	i := &Var{ID: "i", Display: "i", S: SInt}
	j := &Var{ID: "j", Display: "j", S: SInt}
	for _, cells := range []Sort{SArrInt, SArrBool, SArrFloat, SArrF32, ArrayOf(pt), ArrayOf(SArrBool), ArrayOf(ArrayOf(pt))} {
		g := &Var{ID: "g", Display: "g", S: ArrayOf(cells)}
		x := &Var{ID: "x", Display: "x", S: ElemOf(cells)}
		vars := []*Var{g, i, j, x}
		row := func(g, i Term) Term { return Select(g, i) }
		cell := func(g, i, k Term) Term { return Select(RowCells(row(g, i)), k) }
		set := Store(g, i, SetCell(row(g, i), Int(1), x))
		apart := []Term{Bin("distinct", i, j)}
		for _, c := range []struct {
			name string
			hyps []Term
			goal Term
			want Result
		}{
			{"the cell written", nil, Eq(cell(set, i, Int(1)), x), Valid},
			{"its neighbour stays", nil, Eq(cell(set, i, Int(0)), cell(g, i, Int(0))), Valid},
			{"another row stays", apart, Eq(row(set, j), row(g, j)), Valid},
			{"which may be the same one", nil, Eq(cell(set, j, Int(1)), cell(g, j, Int(1))), Invalid},
			{"the length stays", nil, Eq(RowLen(row(set, i)), RowLen(row(g, i))), Valid},
			{"a row stored has its length", nil, Eq(RowLen(row(Store(g, i, Row(RowCells(row(g, j)), Int(7))), i)), Int(7)), Valid},
			{"equal cells may differ in length", []Term{Eq(RowCells(row(g, i)), RowCells(row(g, j)))}, Eq(RowLen(row(g, i)), RowLen(row(g, j))), want(cells)},
			{"a slice of rows", nil, Eq(row(Seg(g, i, Bin("+", i, Int(2))), Int(1)), row(g, Bin("+", i, Int(1)))), Valid},
			{"past a slice", nil, Eq(RowLen(row(Seg(g, i, i), Int(1))), Int(0)), Valid},
		} {
			got, _, err := s.Check(vars, c.hyps, c.goal)
			if err != nil || got != c.want {
				t.Errorf("rows of %s: %s: got %v, %v", cells, c.name, got, err)
			}
		}
	}
}

// want is the answer to "equal cells, equal lengths?": a row of ints holds
// its length in its cells, at -1, where no source expression reads.
func want(cells Sort) Result {
	if cells == SArrInt {
		return Valid
	}
	return Invalid
}

func TestRowDecls(t *testing.T) {
	deep := ArrayOf(ArrayOf(SArrBool)) // arr(arr(arr(bool)))
	ds := structSupport(nil, map[string]*Var{"g": {ID: "g", S: deep}})
	if len(ds) != 2 || !strings.Contains(ds[0], "TgR_b ") || !strings.Contains(ds[1], "(Array Int TgR_b)") {
		t.Errorf("declared %q", ds)
	}
}

// A struct may hold rows, and rows structs: each is declared after what it
// is made of.
func TestRowsInStructs(t *testing.T) {
	inner := StructSort("inner", []StructField{{Name: "on", Sort: ArrayOf(ArrayOf(SArrBool))}})
	outer := StructSort("outer", []StructField{{Name: "rows", Sort: ArrayOf(ArrayOf(inner))}})
	ds := structSupport(nil, map[string]*Var{"a": {ID: "a", S: ArrayOf(ArrayOf(outer))}})
	seen := map[string]bool{}
	for _, d := range ds {
		name, rest, _ := strings.Cut(strings.TrimPrefix(d, "(declare-datatypes (("), " ")
		for _, w := range strings.FieldsFunc(rest, func(r rune) bool { return r == ' ' || r == '(' || r == ')' }) {
			if strings.HasPrefix(w, "Tg") && !seen[w] {
				t.Errorf("%s is declared before %s in %q", name, w, ds)
			}
		}
		seen[name] = true
	}
	if len(ds) != 6 {
		t.Errorf("declared %q", ds)
	}
}
