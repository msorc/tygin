package static

import (
	"fmt"
	"strings"
)

// Rows, the elements of arrays of arrays (check/rows.go).
//
// A row of ints (or of tags, or of lengths) is an int array that holds its
// length at entry -1, so the contents of an array of such rows are plain
// nested arrays (SArr2Int). The cells of other rows cannot hold a length: a
// row of bools, floats, structs or rows is a value of a solver datatype with
// two fields, its cells and its length. Code outside this file does not see
// the difference: it goes through Row, RowCells, RowLen and SetCell.
//
// The sort of such a row is numbered by the sort of its cells, whatever that
// is, so rows of rows need no table: rowSorts + 2*cells is a row, and the
// next number is the contents of an array of them.
const rowSorts Sort = 1 << 20

// maxRowDepth bounds how deep rows are tracked in rows, so that the numbers
// of their sorts, which double with each level, fit an int.
const maxRowDepth = 8

// RowsOf is the sort of the contents of an array whose rows have contents
// of sort cells: ok is false if that is too deep to track.
func RowsOf(cells Sort) (s Sort, ok bool) {
	if cells.depth() >= maxRowDepth {
		return 0, false
	}
	return ArrayOf(cells), true
}

// The operators of rows held in a datatype.
const (
	mkRow    = "row"    // cells, length
	rowCells = "cells"  // of a row
	rowLen   = "rowlen" // of a row
)

func isRowOp(op string) bool { return op == mkRow || op == rowCells || op == rowLen }

// isRow reports whether s is the sort of a row held in a datatype.
func (s Sort) isRow() bool { return s >= rowSorts && (s-rowSorts)%2 == 0 }

// Is2D reports whether s is the contents sort of an array of rows.
func (s Sort) Is2D() bool { return s == SArr2Int || s >= rowSorts && (s-rowSorts)%2 == 1 }

// isContents reports whether s is a contents sort, of any depth.
func (s Sort) isContents() bool { return s.IsArray() || s.Is2D() }

// CellsOf is the sort of a row's contents, for the contents sort s of an
// array of rows or for the sort of a row.
func CellsOf(s Sort) Sort {
	if s == SArr2Int || s == SArrInt {
		return SArrInt
	}
	return (s - rowSorts) / 2
}

// rowID names a sort of cells in solver symbols, the same in every run.
func rowID(cells Sort) string {
	switch {
	case cells == SArrBool:
		return "b"
	case cells == SArrFloat:
		return "f"
	case cells == SArrF32:
		return "f32"
	case cells == SArr2Int:
		return "r"
	case cells.IsStructArray():
		return cells.info().hash
	}
	return "r" + rowID(CellsOf(cells))
}

// Row is the row with these cells and this length.
func Row(cells, n Term) Term {
	if cells.Sort() == SArrInt {
		return Store(cells, Int(-1), n)
	}
	return &App{Op: mkRow, Args: []Term{cells, n}}
}

// RowCells are the cells of a row.
func RowCells(row Term) Term {
	if row.Sort() == SArrInt {
		return row
	}
	if a, ok := row.(*App); ok && a.Op == mkRow {
		return a.Args[0]
	}
	return &App{Op: rowCells, Args: []Term{row}}
}

// rowCellsOf is t, or for messages the cells of a row of ints that Row made.
func rowCellsOf(t Term) Term {
	if a, ok := t.(*App); ok && a.Op == "store" && a.Args[0].Sort() == SArrInt {
		if i, ok := a.Args[1].(IntC); ok && i.V == -1 {
			return a.Args[0]
		}
	}
	return t
}

// isRowRead reports whether t is an element of an array of rows of ints.
func isRowRead(t Term) bool {
	a, ok := t.(*App)
	return ok && a.Op == "select" && a.Args[0].Sort() == SArr2Int
}

// RowLen is the length of a row.
func RowLen(row Term) Term {
	if row.Sort() == SArrInt {
		return Select(row, Int(-1))
	}
	if a, ok := row.(*App); ok && a.Op == mkRow {
		return a.Args[1]
	}
	return &App{Op: rowLen, Args: []Term{row}}
}

// SetCell is the row with v in its cell i, which is within its length.
func SetCell(row, i, v Term) Term {
	if row.Sort() == SArrInt {
		return Store(row, i, v)
	}
	return Row(Store(RowCells(row), i, v), RowLen(row))
}

// rebuildRow makes a row term again from new arguments.
func rebuildRow(op string, args []Term) Term {
	switch op {
	case rowCells:
		return RowCells(args[0])
	case rowLen:
		return RowLen(args[0])
	}
	return Row(args[0], args[1])
}

func (a *App) rowOpSort() Sort {
	switch a.Op {
	case rowCells:
		return CellsOf(a.Args[0].Sort())
	case rowLen:
		return SInt
	}
	return rowSorts + 2*a.Args[0].Sort()
}

// rowOpSMT is the solver's name of the operator.
func (a *App) rowOpSMT() string {
	switch a.Op {
	case rowCells:
		return "tgr_cells_" + rowID(CellsOf(a.Args[0].Sort()))
	case rowLen:
		return "tgr_len_" + rowID(CellsOf(a.Args[0].Sort()))
	}
	return "tgr_" + rowID(a.Args[0].Sort())
}

func (a *App) rowOpString() string {
	if a.Op == rowLen {
		return "len(" + a.Args[0].String() + ")"
	}
	return a.Args[0].String() // a row reads as its cells
}

// under calls f for s and for the sorts of what values of s hold: the
// cells of rows, the elements of contents, the fields of structs.
func (s Sort) under(f func(Sort)) {
	f(s)
	switch {
	case s >= rowSorts:
		CellsOf(s).under(f)
	case s.IsStructArray():
		ElemOf(s).under(f)
	case s.IsStruct():
		for _, x := range s.StructFields() {
			x.Sort.under(f)
		}
	}
}

// rowDecl declares the datatype of the rows with contents of sort cells.
func rowDecl(cells Sort) string {
	id := rowID(cells)
	return fmt.Sprintf("(declare-datatypes ((TgR_%s 0)) (((tgr_%s (tgr_cells_%s %s) (tgr_len_%s Int)))))", id, id, id, cells.smt(), id)
}

// depth is how many datatypes of rows are inside contents of sort s.
func (s Sort) depth() int {
	if s < rowSorts {
		return 0
	}
	return 1 + CellsOf(s).depth()
}

// rowValue renders a row in a counterexample: its cells.
func rowValue(s *sexp) (string, bool) {
	if len(s.list) != 3 || !strings.HasPrefix(s.list[0].atom, "tgr_") {
		return "", false
	}
	return cellValue(s.list[1])
}
