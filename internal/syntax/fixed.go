package syntax

// Fixed-width integer types. A value of one is an int (its index is a
// mathematical integer) whose range is known: the type is like nat with
// other bounds. Scalars are int64_t in C; array elements and record
// and payload fields are stored in the C type of the width.

// FixedTypes lists the fixed-width integer types in a stable order.
var FixedTypes = []string{"u8", "u16", "u32", "i8", "i16", "i32"}

// FixedRange gives the range lo..hi (inclusive) and the C storage type
// of a fixed-width integer type name.
func FixedRange(name string) (lo, hi int64, ctype string, ok bool) {
	switch name {
	case "u8":
		return 0, 1<<8 - 1, "uint8_t", true
	case "u16":
		return 0, 1<<16 - 1, "uint16_t", true
	case "u32":
		return 0, 1<<32 - 1, "uint32_t", true
	case "i8":
		return -1 << 7, 1<<7 - 1, "int8_t", true
	case "i16":
		return -1 << 15, 1<<15 - 1, "int16_t", true
	case "i32":
		return -1 << 31, 1<<31 - 1, "int32_t", true
	}
	return 0, 0, "", false
}

// IsFixed reports whether name is a fixed-width integer type.
func IsFixed(name string) bool {
	_, _, _, ok := FixedRange(name)
	return ok
}

// Name spells the type: "nat" or the fixed-width name.
func (t *TNat) Name() string {
	if t.Fixed != "" {
		return t.Fixed
	}
	return "nat"
}
