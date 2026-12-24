package static

import (
	"crypto/sha256"
	"fmt"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync"
)

// Values of extern structs, as elements of arrays.
//
// A struct outside an array is its fields: one term each (check/slots.go).
// The contents of an array are one term, so an element is one value: of a
// solver datatype with a constructor and a selector per field, flat (a
// nested struct's fields are 'pos.x', ..). With one array per field
// instead, a loop that writes whole elements proves as well, but a wrong
// one timed out where this encoding gives a counterexample in
// milliseconds: the solver then has to line up the indices of several
// arrays.
//
// A struct's sort is made from its name and fields, so the same struct
// has the same sort in every program of a process, and its solver names
// (a hash of both) are the same in every run: the proof cache keys on the
// query's text.

// StructField is a field of a struct sort: its path and its sort (an int,
// a bool, a float or an f32).
type StructField struct {
	Name string
	Sort Sort
	Enum []string // for a simple enum's tag: the variants' names, for counterexamples
}

type structInfo struct {
	name   string
	hash   string
	fields []StructField
}

// The sorts from structSorts on are structs (even) and the contents of
// their arrays (odd).
const structSorts Sort = 1000

var structs struct {
	sync.RWMutex
	byHash map[string]Sort
	list   []*structInfo
}

// StructSort is the sort of the struct with this name and these fields.
func StructSort(name string, fields []StructField) Sort {
	var key strings.Builder
	key.WriteString(name)
	for _, f := range fields {
		fmt.Fprintf(&key, "\n%s: %s", f.Name, f.Sort)
		for _, v := range f.Enum {
			fmt.Fprintf(&key, " %s", v)
		}
	}
	hash := fmt.Sprintf("%x", sha256.Sum256([]byte(key.String())))[:16]
	structs.Lock()
	defer structs.Unlock()
	if s, ok := structs.byHash[hash]; ok {
		return s
	}
	if structs.byHash == nil {
		structs.byHash = map[string]Sort{}
	}
	s := structSorts + Sort(2*len(structs.list))
	if s+1 >= rowSorts {
		panic("static: too many structs") // rowsort.go
	}
	structs.list = append(structs.list, &structInfo{name, hash, append([]StructField(nil), fields...)})
	structs.byHash[hash] = s
	return s
}

// structByHash is the sort whose solver names carry the hash.
func structByHash(hash string) (Sort, bool) {
	structs.RLock()
	defer structs.RUnlock()
	s, ok := structs.byHash[hash]
	return s, ok
}

// info is the struct of s, a struct sort or the contents of its arrays.
func (s Sort) info() *structInfo {
	structs.RLock()
	defer structs.RUnlock()
	return structs.list[(s-structSorts)/2]
}

// IsStruct reports whether s is the sort of a struct's values.
func (s Sort) IsStruct() bool {
	return s >= structSorts && s < rowSorts && (s-structSorts)%2 == 0
}

// IsStructArray reports whether s is the contents of an array of structs.
func (s Sort) IsStructArray() bool {
	return s >= structSorts && s < rowSorts && (s-structSorts)%2 == 1
}

// StructName and StructFields describe a struct sort.
func (s Sort) StructName() string          { return s.info().name }
func (s Sort) StructFields() []StructField { return s.info().fields }

const (
	mkStruct  = "mk:" // the constructor: mk:HASH
	getStruct = "."   // the selector of field number N: .N
)

// Struct is the value of the struct sort s with these fields; the fields
// of a value v, all in place, make v itself.
func Struct(s Sort, fields []Term) Term {
	if v := wholeOf(s, fields); v != nil {
		return v
	}
	return &App{Op: mkStruct + s.info().hash, Args: append([]Term(nil), fields...)}
}

// wholeOf is v when fields are v.0, v.1, ..: all the fields of one value v
// of the sort s.
func wholeOf(s Sort, fields []Term) Term {
	var v Term
	for i, f := range fields {
		a, ok := f.(*App)
		if !ok || a.Op != getStruct+strconv.Itoa(i) || a.Args[0].Sort() != s || v != nil && a.Args[0] != v {
			return nil
		}
		v = a.Args[0]
	}
	return v
}

// Field is field number i of the struct value t.
func Field(t Term, i int) Term {
	if a, ok := t.(*App); ok && strings.HasPrefix(a.Op, mkStruct) {
		return a.Args[i]
	}
	return &App{Op: getStruct + strconv.Itoa(i), Args: []Term{t}}
}

// SortsID names a list of sorts, for a solver function made for them: a
// text that is the same in every run and can end a solver symbol.
func SortsID(sorts []Sort) string {
	parts := make([]string, len(sorts))
	for i, s := range sorts {
		parts[i] = s.String()
		if s.IsStruct() {
			parts[i] = s.info().hash
		}
	}
	return strings.Join(parts, "!")
}

func isStructOp(op string) bool {
	return strings.HasPrefix(op, mkStruct) || strings.HasPrefix(op, getStruct)
}

// fieldNum is the field a selector reads.
func fieldNum(op string) int {
	i, _ := strconv.Atoi(strings.TrimPrefix(op, getStruct))
	return i
}

// structOpSort is the sort of a constructor's or a selector's result.
func (a *App) structOpSort() Sort {
	if hash, ok := strings.CutPrefix(a.Op, mkStruct); ok {
		s, _ := structByHash(hash)
		return s
	}
	return a.Args[0].Sort().StructFields()[fieldNum(a.Op)].Sort
}

// structOpSMT is the solver's name of a constructor or a selector.
func (a *App) structOpSMT() string {
	if hash, ok := strings.CutPrefix(a.Op, mkStruct); ok {
		return "tgs_" + hash
	}
	return selector(a.Args[0].Sort().info().hash, fieldNum(a.Op))
}

func selector(hash string, i int) string { return fmt.Sprintf("tgs_%s_%d", hash, i) }

func (a *App) structOpString() string {
	if strings.HasPrefix(a.Op, mkStruct) {
		in := a.Sort().info()
		parts := make([]string, len(a.Args))
		for i, x := range a.Args {
			parts[i] = in.shown(i, "") + ": " + x.String()
		}
		return in.name + " { " + strings.Join(parts, ", ") + " }"
	}
	return a.Args[0].Sort().info().shown(fieldNum(a.Op), wrap(a.Args[0], precAtom)+".")
}

// shown is how messages name field i of the value of, 'a[0].' or "": the
// length of the array or text 'name' is a field 'name.len', and an index of
// a record held by a field 'box' a field 'box@n' (check/slots.go).
func (in *structInfo) shown(i int, of string) string {
	name := in.fields[i].Name
	if arr, ok := strings.CutSuffix(name, ".len"); ok {
		for _, f := range in.fields {
			if f.Name == arr && f.Sort.isContents() {
				return "len(" + of + arr + ")"
			}
		}
	}
	return of + strings.ReplaceAll(name, "@", ".")
}

// zeroStruct is the struct whose fields are 0, false and 0.0: what a
// slice of contents holds outside its range (seg.go).
func zeroStruct(s Sort) Term {
	fs := s.StructFields()
	zeros := make([]Term, len(fs))
	for i, f := range fs {
		zeros[i] = segZero(ArrayOf(f.Sort))
	}
	return Struct(s, zeros)
}

// holdsContents reports whether the terms ts or the variables vars speak of
// structs that hold arrays.
func holdsContents(ts []Term, vars map[string]*Var) bool {
	found := false
	note := func(s Sort) {
		s.under(func(s Sort) {
			if s.IsStruct() {
				found = found || slices.ContainsFunc(s.StructFields(), func(f StructField) bool { return f.Sort.isContents() })
			}
		})
	}
	for _, v := range vars {
		note(v.S)
	}
	for _, t := range ts {
		walk(t, func(x Term) {
			if q, ok := x.(*Quant); ok {
				for _, v := range q.Vars {
					note(v.S)
				}
			}
		})
	}
	return found
}

// structSupport declares the datatypes of the structs and rows (rowsort.go)
// that the terms ts and the variables vars speak of, after the sort of
// floats.
func structSupport(ts []Term, vars map[string]*Var) []string {
	used := map[string]Sort{} // by their names, for an order that does not vary
	note := func(s Sort) { used[s.smt()] = s }
	for _, t := range ts {
		walk(t, func(x Term) {
			note(x.Sort())
			switch x := x.(type) {
			case *App:
				for _, a := range x.Args {
					note(a.Sort())
				}
			case *UF:
				for _, s := range x.ArgSorts {
					note(s)
				}
			case *Quant:
				for _, v := range x.Vars {
					note(v.S)
				}
			}
		})
	}
	for _, v := range vars {
		note(v.S)
	}
	var out []string
	done := map[Sort]bool{}
	var declare func(s Sort)
	declare = func(s Sort) { // what s is made of first
		if s.Is2D() && s >= rowSorts {
			s = ElemOf(s)
		}
		if done[s] {
			return
		}
		done[s] = true
		switch {
		case s >= rowSorts:
			declare(CellsOf(s))
			out = append(out, rowDecl(CellsOf(s)))
		case s.IsStructArray():
			declare(ElemOf(s))
		case s.IsStruct():
			for _, f := range s.StructFields() {
				declare(f.Sort)
			}
			h := s.info().hash
			var b strings.Builder
			fmt.Fprintf(&b, "(declare-datatypes ((TgS_%s 0)) (((tgs_%s", h, h)
			for i, f := range s.StructFields() {
				fmt.Fprintf(&b, " (%s %s)", selector(h, i), f.Sort.smt())
			}
			b.WriteString("))))")
			out = append(out, b.String())
		}
	}
	for _, name := range sortedKeys(used) {
		declare(used[name])
	}
	return out
}

// structValue renders a struct in a counterexample.
func structValue(s *sexp) (string, bool) {
	if len(s.list) == 0 {
		return "", false
	}
	hash, ok := strings.CutPrefix(s.list[0].atom, "tgs_")
	if !ok {
		return "", false
	}
	of, ok := structByHash(hash)
	if !ok || len(of.StructFields()) != len(s.list)-1 {
		return "", false
	}
	parts := make([]string, len(s.list)-1)
	for i, f := range of.StructFields() {
		v, ok := cellValue(s.list[i+1])
		if !ok {
			return "", false
		}
		if k, err := strconv.Atoi(v); err == nil && 0 <= k && k < len(f.Enum) {
			v = f.Enum[k]
		}
		parts[i] = of.info().shown(i, "") + ": " + v
	}
	return of.StructName() + " { " + strings.Join(parts, ", ") + " }", true
}

// sortedKeys lists the keys of m in order, so that a query's text does not
// depend on the order of a map.
func sortedKeys(m map[string]Sort) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}
