package inspect

import (
	"math/bits"
	"strings"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/pclntab"
)

// Function is one function of the table, with its addresses resolved.
type Function struct {
	// VA is the link-time virtual address, which is where disassemblers that honour the preferred
	// image base (Ghidra for PE, Mach-O and ELF linked above 0) show the function. HasVA is false
	// when the text start is unknown or the address does not fit in 64 bits.
	VA    uint64
	HasVA bool
	// RVA is VA minus the image base of the container, absent for addresses below the image base.
	RVA    uint64
	HasRVA bool
	// FileOffset is the position of the first byte in the file, absent when the address has no
	// file bytes behind it.
	FileOffset    uint64
	HasFileOffset bool
	// End is the entry of the next function.
	End       uint64
	HasEnd    bool
	Name      []byte // belongs to the table, nil when unknown
	Package   string // inferred from the name
	File      []byte // belongs to the table, nil when unknown
	EntryLine int
	StartLine int
	Problems  []string
	// NameDoubtful is set when the record that gives the name is not the one of this entry.
	NameDoubtful bool
}

// Functions decodes the function table once and returns a listing to walk. It returns nil when
// there is no table. What the listing takes (pclntab.Table.ListingCost) is charged to the memory and
// work budgets before anything is decoded.
func (res *Result) Functions() (*Functions, error) {
	if res.Table == nil {
		return nil, nil
	}
	if err := res.chargeListing(int(res.Table.NFunc)); err != nil {
		return nil, err
	}
	return &Functions{res: res, l: res.Table.Funcs()}, nil
}

// chargeListing reserves what decoding the first n functions takes.
func (res *Result) chargeListing(n int) error {
	memory, work := res.Table.ListingCost(n)
	b := res.File.Budget()
	if err := b.Alloc(memory); err != nil {
		return err
	}
	return b.Work(work)
}

// Functions is a decoded table. Each record is resolved when it is visited, so walking it doesn't
// keep the resolved records in memory.
type Functions struct {
	res *Result
	l   *pclntab.Listing
}

// Len is the number of functions.
func (fs *Functions) Len() int { return len(fs.l.Funcs) }

// TextBytes is the number of bytes of names and files a listing of every function writes.
func (fs *Functions) TextBytes() uint64 { return fs.l.TextBytes() }

// Entry is the raw table entry of function i, an offset from the text start for Go 1.18 and later.
func (fs *Functions) Entry(i int) uint64 { return fs.l.Funcs[i].Entry }

// At resolves function i.
func (fs *Functions) At(i int) Function {
	res, f, r := fs.res, fs.res.File, &fs.l.Funcs[i]
	fn := Function{Name: fs.l.Name(r), File: fs.l.File(r), EntryLine: int(r.EntryLine), StartLine: int(r.StartLine),
		Problems: r.Problems.Messages(), NameDoubtful: r.Problems&pclntab.ProblemEntry != 0}
	if r.HasName && len(fn.Name) == 0 {
		fn.Problems = append(fn.Problems, "empty name")
	}
	base := uint64(0)
	if res.Table.EntriesAreOffsets() {
		base = res.textStart
	}
	if res.AddressesKnown() {
		var carry uint64
		fn.VA, carry = bits.Add64(base, r.Entry, 0)
		fn.HasVA = carry == 0
		if !fn.HasVA {
			fn.Problems = append(fn.Problems, "address does not fit in 64 bits")
		}
		if r.HasEnd {
			fn.End, carry = bits.Add64(base, r.End, 0)
			fn.HasEnd = carry == 0 && fn.HasVA
		}
	}
	if fn.HasVA {
		if fn.VA >= f.ImageBase {
			fn.RVA, fn.HasRVA = fn.VA-f.ImageBase, true
		}
		fn.FileOffset, fn.HasFileOffset = f.Offset(fn.VA)
	}
	if fn.Name != nil {
		fn.Package = PackageName(string(fn.Name), res.Table.Version >= pclntab.Go120)
	}
	return fn
}

// PackageName returns the import path of the package a function name belongs to, or "" for names
// that belong to no package. It follows Sym.PackageName in debug/gosym (Go source tree, see
// LICENSE-Go), with two corrections for module paths that contain dots.
//
//   - The linker writes a dot in the last element of an import path as %2e (cmd/internal/objabi
//     PathToPrefix), so the package ends at the first dot after the last slash, and the escapes are
//     undone in the result. gopkg.in/yaml%2ev3.(*Decoder).Decode is in gopkg.in/yaml.v3.
//   - Compiler generated names start with "go:" or "type:" from Go 1.20 (colonPrefixes) and with
//     "go." or "type." before that, which a module path such as go.dev/a/lib also starts with. In
//     the older form a name that starts with "go." is still a package path when its first element is
//     a domain followed by a slash, which go.buildid and go.itab.* names never have.
//
// Bracketed type arguments are ignored.
func PackageName(name string, colonPrefixes bool) string {
	masked := maskBrackets(name)
	if strings.HasPrefix(masked, "go:") || strings.HasPrefix(masked, "type:") {
		return ""
	}
	if !colonPrefixes {
		if strings.HasPrefix(masked, "type.") {
			return ""
		}
		if strings.HasPrefix(masked, "go.") && !domainFirstElement(masked) {
			return ""
		}
	}
	pathend := strings.LastIndex(masked, "/")
	if pathend < 0 {
		pathend = 0
	}
	if i := strings.Index(masked[pathend:], "."); i != -1 {
		return unescapePath(name[:pathend+i])
	}
	return ""
}

// domainFirstElement reports whether the name starts with a domain-like element (letters, digits,
// dots and hyphens) followed by a slash.
func domainFirstElement(name string) bool {
	slash := strings.IndexByte(name, '/')
	if slash <= 0 {
		return false
	}
	for _, c := range name[:slash] {
		if !(c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9' || c == '.' || c == '-') {
			return false
		}
	}
	return true
}

// unescapePath undoes the %XX escapes PathToPrefix writes in symbol names. A malformed escape is
// left as it is.
func unescapePath(p string) string {
	if !strings.Contains(p, "%") {
		return p
	}
	var b strings.Builder
	for i := 0; i < len(p); i++ {
		if p[i] == '%' && i+2 < len(p) {
			if v, ok := hexByte(p[i+1], p[i+2]); ok {
				b.WriteByte(v)
				i += 2
				continue
			}
		}
		b.WriteByte(p[i])
	}
	return b.String()
}

func hexByte(a, b byte) (byte, bool) {
	h := func(c byte) (byte, bool) {
		switch {
		case c >= '0' && c <= '9':
			return c - '0', true
		case c >= 'a' && c <= 'f':
			return c - 'a' + 10, true
		case c >= 'A' && c <= 'F':
			return c - 'A' + 10, true
		}
		return 0, false
	}
	x, ok1 := h(a)
	y, ok2 := h(b)
	return x<<4 | y, ok1 && ok2
}

// maskBrackets replaces the text inside balanced brackets with underscores, keeping byte positions.
func maskBrackets(name string) string {
	depth := 0
	b := []byte(name)
	for i, c := range b {
		switch c {
		case '[':
			depth++
		case ']':
			depth--
			if depth < 0 {
				return name
			}
		default:
			if depth > 0 {
				b[i] = '_'
			}
		}
	}
	if depth != 0 {
		return name
	}
	return string(b)
}
