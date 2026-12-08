package inspect

import (
	"strings"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/pclntab"
)

// Function is one function of the table, with its addresses resolved.
type Function struct {
	// VA is the link-time virtual address, which is where disassemblers that honour the preferred
	// image base (Ghidra for PE, Mach-O and non-PIE ELF) show the function.
	VA uint64
	// RVA is VA minus the image base of the container.
	RVA uint64
	// FileOffset is the position of the first byte in the file, absent when the address has no
	// file bytes behind it.
	FileOffset    uint64
	HasFileOffset bool
	// End is the entry of the next function, 0 when the table does not give one.
	End       uint64
	Name      string
	Package   string // inferred from the name
	File      string
	EntryLine int
	StartLine int
	Problems  []string
}

// Functions decodes the function table. It returns nil when there is no table.
func (res *Result) Functions() []Function {
	if res.Table == nil {
		return nil
	}
	f := res.File
	base := uint64(0)
	if res.Table.EntriesAreOffsets() {
		base = res.textStart
	}
	raw := res.Table.Funcs()
	out := make([]Function, 0, len(raw))
	for _, r := range raw {
		fn := Function{Name: r.Name, File: r.File, EntryLine: r.EntryLine, StartLine: r.StartLine, Problems: r.Problems}
		fn.VA = base + r.Entry
		if r.End != 0 {
			fn.End = base + r.End
		}
		if fn.VA >= f.ImageBase {
			fn.RVA = fn.VA - f.ImageBase
		}
		if base != 0 || !res.Table.EntriesAreOffsets() {
			fn.FileOffset, fn.HasFileOffset = f.Offset(fn.VA)
		}
		fn.Package = PackageName(r.Name, res.Table.Version >= pclntab.Go120)
		out = append(out, fn)
	}
	return out
}

// PackageName returns the import path part of a function name, or "" for names that belong to no
// package. It follows Sym.PackageName in debug/gosym (Go source tree, see LICENSE-Go). Bracketed type
// arguments are ignored, and the package ends at the first dot after the last slash. Compiler
// generated names have no package. From Go 1.20 (colonPrefixes) they start with "go:" or "type:",
// and before that with "go." or "type.". In the older form a name such as go.uber.org/zap.New is
// still a package path, told apart by the domain-like first element.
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
		return name[:pathend+i]
	}
	return ""
}

// domainFirstElement reports whether the name starts with an element like go.uber.org followed by a
// slash, which compiler generated names such as go.buildid or go.itab.* never are.
func domainFirstElement(name string) bool {
	slash := strings.IndexByte(name, '/')
	if slash < 0 {
		return false
	}
	elem := name[:slash]
	if strings.Count(elem, ".") < 2 {
		return false
	}
	for _, c := range elem {
		if !(c >= 'a' && c <= 'z' || c >= '0' && c <= '9' || c == '.' || c == '-') {
			return false
		}
	}
	return true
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
