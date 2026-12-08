// Package binfile reads the container of an executable (ELF, PE or Mach-O) and exposes what the Go
// metadata readers need. That is the architecture, the loadable regions with their file offsets,
// the named sections and a few symbols.
//
// The headers, sections and segments come from debug/elf, debug/pe and debug/macho, which read
// through the budget of the limits package. Each format is checked first for what those parsers
// would do in proportion to a declared value rather than to the bytes they read, and the tables
// they would expand most are kept from them. elf.go, pe.go and macho.go describe what each check
// covers. The few symbols go-inspect needs are looked up by reading the symbol tables directly,
// without building a record per symbol. The parsers also run under recover, which turns a panic on
// malformed input into an error but is not what bounds memory.
package binfile

import (
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"math/bits"
	"sort"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/limits"
)

// Region is a loadable segment (ELF program header, PE section, Mach-O segment). FileSize may be
// smaller than Size, and the rest of the region is zero-filled memory with no bytes in the file.
// Regions never overlap in address and their file bytes lie inside the file.
type Region struct {
	Name     string
	VA       uint64
	Size     uint64
	Offset   uint64
	FileSize uint64
	Exec     bool
	Write    bool
}

// Section is a named section, when the container has a section table. Its file bytes lie inside the
// file. Flags holds the format's own flags (sh_flags, PE Characteristics, Mach-O flags).
type Section struct {
	Name     string
	VA       uint64
	Size     uint64
	Offset   uint64
	FileSize uint64
	Flags    uint64
}

// Symbol is an entry of the static symbol table. Size is 0 when the format does not record it.
type Symbol struct {
	VA   uint64
	Size uint64
}

// File is an opened executable.
type File struct {
	Format    string // elf, pe, macho
	Arch      string // spelled as GOARCH (386, amd64, arm, arm64 and so on)
	Type      string // exe, pie, dll, ... as declared by the header
	ByteOrder binary.ByteOrder
	PtrSize   int
	ImageBase uint64 // preferred load address, see ImageBaseNote
	// ImageBaseNote says where ImageBase comes from.
	ImageBaseNote string
	Entry         uint64
	HasEntry      bool
	Regions       []Region // sorted by address
	Sections      []Section
	// Symbols holds the static symbols whose names WantSymbol accepts. HasSymtab reports whether
	// the file has a static symbol table at all.
	Symbols   map[string]Symbol
	HasSymtab bool
	Warnings  []string

	r      io.ReaderAt
	size   uint64
	budget *limits.Budget
}

var wanted = []string{"runtime.text", "runtime.etext", "runtime.pclntab", "runtime.epclntab",
	"runtime.buildVersion", "runtime.firstmoduledata", "pclntab", "epclntab"}

// WantSymbol reports whether a static symbol is kept in File.Symbols.
func WantSymbol(name string) bool {
	for _, w := range wanted {
		if name == w {
			return true
		}
	}
	return false
}

// wantedName returns the wanted name that b spells, comparing at most the length of the longest
// wanted name, so that a lookup costs the same however long the string in the table is.
func wantedName(b []byte) (string, bool) {
	for _, w := range wanted {
		if len(b) > len(w) && b[len(w)] == 0 && string(b[:len(w)]) == w {
			return w, true
		}
		if len(b) == len(w) && string(b) == w {
			return w, true
		}
	}
	return "", false
}

// ErrFormat is returned for input that is not an ELF, PE or Mach-O file.
var ErrFormat = errors.New("not an ELF, PE or Mach-O executable")

// Open identifies the container and reads its headers. size is the length of the file, and every
// read, here and later, is charged to budget.
func Open(r io.ReaderAt, size int64, budget *limits.Budget) (f *File, err error) {
	if size < 0 || uint64(size) > limits.MaxFileSize {
		return nil, fmt.Errorf("file size %d is outside the supported range", size)
	}
	defer func() {
		if p := recover(); p != nil {
			f, err = nil, fmt.Errorf("malformed headers (the parser failed: %v)", p)
		}
	}()
	f = &File{r: r, size: uint64(size), budget: budget, Symbols: map[string]Symbol{}}
	magic, err := f.ReadAt(0, min(4, f.size))
	if err != nil || len(magic) < 4 {
		return nil, ErrFormat
	}
	switch {
	case string(magic) == "\x7fELF":
		err = f.openELF()
	case magic[0] == 'M' && magic[1] == 'Z':
		err = f.openPE()
	case isMachO(magic):
		err = f.openMachO()
	case binary.BigEndian.Uint32(magic) == 0xcafebabe:
		return nil, errors.New("Mach-O universal binary: extract one architecture first (lipo -thin)")
	default:
		return nil, ErrFormat
	}
	if err != nil {
		return nil, err
	}
	f.sanitize()
	return f, nil
}

// reader is what the standard library parsers get.
func (f *File) reader() io.ReaderAt { return limits.ReaderAt{R: f.r, B: f.budget} }

// Budget is the budget of the analysis.
func (f *File) Budget() *limits.Budget { return f.budget }

// sanitize clamps the file bytes of regions and sections to the file, drops regions whose address
// range wraps around, sorts the regions and drops any that overlap an earlier one, so that an
// address belongs to one region at most and lookups are binary searches.
func (f *File) sanitize() {
	clamp := func(off, n uint64) uint64 {
		if off >= f.size {
			return 0
		}
		return min(n, f.size-off)
	}
	var regions []Region
	for _, r := range f.Regions {
		if r.Size == 0 {
			continue // not loaded, such as the __DWARF segment of Mach-O files
		}
		if _, carry := bits.Add64(r.VA, r.Size, 0); carry != 0 {
			f.warnf("region %s at %#x of %d bytes is dropped, its range wraps around", r.Name, r.VA, r.Size)
			continue
		}
		r.FileSize = clamp(r.Offset, min(r.FileSize, r.Size))
		regions = append(regions, r)
	}
	sort.SliceStable(regions, func(i, j int) bool { return regions[i].VA < regions[j].VA })
	f.Regions = f.Regions[:0]
	for _, r := range regions {
		if n := len(f.Regions); n > 0 {
			last := f.Regions[n-1]
			if r.VA < last.VA+last.Size {
				f.warnf("region %s at %#x overlaps %s and is dropped", r.Name, r.VA, last.Name)
				continue
			}
		}
		f.Regions = append(f.Regions, r)
	}
	for i := range f.Sections {
		s := &f.Sections[i]
		s.FileSize = clamp(s.Offset, s.FileSize)
	}
}

// GhidraImageBase is where Ghidra loads the file by default. Its ELF loader (ElfLoaderOptionsFactory
// in Ghidra 12.2) moves an image linked at address 0, such as a PIE built with the external linker,
// to 0x100000 for 64-bit and 0x10000 for 32-bit files. Other files keep their preferred base.
func (f *File) GhidraImageBase() uint64 {
	if f.Format == "elf" && f.ImageBase == 0 {
		if f.PtrSize == 8 {
			return 0x100000
		}
		return 0x10000
	}
	return f.ImageBase
}

// Size returns the length of the file.
func (f *File) Size() uint64 { return f.size }

// ReadAt reads n bytes at file offset off, charged to the budget, which also caps the size of one
// read. It fails instead of returning a short read.
func (f *File) ReadAt(off, n uint64) ([]byte, error) {
	if off > f.size || n > f.size-off {
		return nil, fmt.Errorf("read of %d bytes at offset %#x goes past the end of the file", n, off)
	}
	if err := f.budget.Read(n); err != nil {
		return nil, err
	}
	b := make([]byte, n)
	if _, err := f.r.ReadAt(b, int64(off)); err != nil && !(err == io.EOF && n == 0) {
		return nil, err
	}
	return b, nil
}

// RegionAt returns the region that contains va.
func (f *File) RegionAt(va uint64) (Region, bool) {
	i := sort.Search(len(f.Regions), func(i int) bool { return f.Regions[i].VA > va }) - 1
	if i < 0 || va-f.Regions[i].VA >= f.Regions[i].Size {
		return Region{}, false
	}
	return f.Regions[i], true
}

// Offset maps a virtual address to a file offset. It fails for addresses outside the regions and for
// addresses in the zero-filled tail of a region.
func (f *File) Offset(va uint64) (uint64, bool) {
	r, ok := f.RegionAt(va)
	if !ok || va-r.VA >= r.FileSize {
		return 0, false
	}
	return r.Offset + (va - r.VA), true // below the file size, as sanitize clamped FileSize
}

// ReadVA reads n bytes at va. The bytes must all be backed by the file and lie in one region.
func (f *File) ReadVA(va, n uint64) ([]byte, error) {
	r, ok := f.RegionAt(va)
	if !ok {
		return nil, fmt.Errorf("address %#x is not in any loadable region", va)
	}
	rel := va - r.VA
	if rel > r.FileSize || n > r.FileSize-rel {
		return nil, fmt.Errorf("%d bytes at %#x are not all backed by the file", n, va)
	}
	return f.ReadAt(r.Offset+rel, n)
}

// ReadUpTo reads at most n bytes at va, stopping at the end of the file bytes of its region.
func (f *File) ReadUpTo(va, n uint64) ([]byte, error) {
	r, ok := f.RegionAt(va)
	if !ok {
		return nil, fmt.Errorf("address %#x is not in any loadable region", va)
	}
	return f.ReadRegion(r, va, n)
}

// ReadRegion reads the file bytes of region r from va to the end of the region, or n bytes when n
// is smaller. The bytes come from r itself, which is the region the caller validated.
func (f *File) ReadRegion(r Region, va, n uint64) ([]byte, error) {
	if va < r.VA || va-r.VA >= r.FileSize {
		return nil, fmt.Errorf("address %#x is not backed by the file in %s", va, r.Name)
	}
	rel := va - r.VA
	return f.ReadAt(r.Offset+rel, min(n, r.FileSize-rel))
}

// Section returns the section with the given name.
func (f *File) Section(name string) (Section, bool) {
	for _, s := range f.Sections {
		if s.Name == name {
			return s, true
		}
	}
	return Section{}, false
}

// Uintptr decodes a pointer-sized word.
func (f *File) Uintptr(b []byte) uint64 {
	if f.PtrSize == 4 {
		return uint64(f.ByteOrder.Uint32(b))
	}
	return f.ByteOrder.Uint64(b)
}

func (f *File) warnf(format string, args ...any) {
	if len(f.Warnings) < limits.MaxWarnings {
		f.Warnings = append(f.Warnings, fmt.Sprintf(format, args...))
	}
}

// overlay is a view of the file with some bytes replaced, used to hide tables from a parser by
// zeroing their counts. The replaced ranges are small header fields.
type overlay struct {
	r       io.ReaderAt
	patches []patch
}

type patch struct {
	off  int64
	data []byte
}

func (o overlay) ReadAt(p []byte, off int64) (int, error) {
	n, err := o.r.ReadAt(p, off)
	for _, pt := range o.patches {
		for i, b := range pt.data {
			if at := pt.off + int64(i) - off; at >= 0 && at < int64(n) {
				p[at] = b
			}
		}
	}
	return n, err
}
