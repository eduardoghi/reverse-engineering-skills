// Package binfile reads the container of an executable (ELF, PE or Mach-O) and exposes what the Go
// metadata readers need. That is the architecture, the loadable regions with their file offsets,
// the named sections and a few symbols.
//
// The file may be hostile, so every read goes through the read budget of the limits package,
// including the reads of the debug/elf, debug/pe and debug/macho parsers. Before debug/pe runs, the
// relocation tables it would allocate are checked against the file, because it allocates them
// before reading. The ELF symbol table is searched in place instead of through elf.File.Symbols,
// which builds a record for every symbol. The parsers run under recover as well, which turns a
// panic on malformed input into an error but is not what bounds memory.
package binfile

import (
	"bytes"
	"debug/elf"
	"debug/macho"
	"debug/pe"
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
// file.
type Section struct {
	Name     string
	VA       uint64
	Size     uint64
	Offset   uint64
	FileSize uint64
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
	case binary.LittleEndian.Uint32(magic) == macho.Magic32 || binary.LittleEndian.Uint32(magic) == macho.Magic64 ||
		binary.BigEndian.Uint32(magic) == macho.Magic32 || binary.BigEndian.Uint32(magic) == macho.Magic64:
		err = f.openMachO()
	case binary.BigEndian.Uint32(magic) == macho.MagicFat:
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

// Budget is the read budget of the file.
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

// ReadAt reads n bytes at file offset off, charged to the budget. It fails instead of returning a
// short read.
func (f *File) ReadAt(off, n uint64) ([]byte, error) {
	if off > f.size || n > f.size-off {
		return nil, fmt.Errorf("read of %d bytes at offset %#x goes past the end of the file", n, off)
	}
	if err := f.budget.Take(n); err != nil {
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

func (f *File) openELF() error {
	e, err := elf.NewFile(f.reader())
	if err != nil {
		return fmt.Errorf("ELF: %w", err)
	}
	f.Format = "elf"
	f.ByteOrder = e.ByteOrder
	f.PtrSize = 8
	if e.Class == elf.ELFCLASS32 {
		f.PtrSize = 4
	}
	f.Arch = elfArch(e.Machine)
	f.Entry, f.HasEntry = e.Entry, true
	switch e.Type {
	case elf.ET_EXEC:
		f.Type = "exe"
	case elf.ET_DYN:
		f.Type = "pie or shared object"
	default:
		f.Type = e.Type.String()
	}
	base := uint64(0)
	first := true
	for _, p := range e.Progs {
		if p.Type != elf.PT_LOAD {
			continue
		}
		f.Regions = append(f.Regions, Region{Name: fmt.Sprintf("PT_LOAD %#x", p.Vaddr), VA: p.Vaddr, Size: p.Memsz,
			Offset: p.Off, FileSize: p.Filesz, Exec: p.Flags&elf.PF_X != 0, Write: p.Flags&elf.PF_W != 0})
		aligned := p.Vaddr
		if p.Align > 1 && p.Align&(p.Align-1) == 0 {
			aligned &^= p.Align - 1
		}
		if first || aligned < base {
			base, first = aligned, false
		}
	}
	f.ImageBase = base
	f.ImageBaseNote = "lowest PT_LOAD address, rounded down to its alignment"
	var symtab, strtab *elf.Section
	for i, s := range e.Sections {
		if s.Type == elf.SHT_NULL {
			continue
		}
		fs := s.FileSize
		if s.Type == elf.SHT_NOBITS {
			fs = 0
		}
		f.Sections = append(f.Sections, Section{Name: s.Name, VA: s.Addr, Size: s.Size, Offset: s.Offset, FileSize: fs})
		if s.Type == elf.SHT_SYMTAB && symtab == nil {
			symtab = e.Sections[i]
			if int(s.Link) > 0 && int(s.Link) < len(e.Sections) {
				strtab = e.Sections[s.Link]
			}
		}
	}
	if len(f.Regions) == 0 {
		// Without program headers, the allocated sections stand in for the regions.
		for _, s := range e.Sections {
			if s.Flags&elf.SHF_ALLOC == 0 {
				continue
			}
			fs := s.FileSize
			if s.Type == elf.SHT_NOBITS {
				fs = 0
			}
			f.Regions = append(f.Regions, Region{Name: s.Name, VA: s.Addr, Size: s.Size, Offset: s.Offset, FileSize: fs,
				Exec: s.Flags&elf.SHF_EXECINSTR != 0, Write: s.Flags&elf.SHF_WRITE != 0})
		}
	}
	if symtab != nil && strtab != nil {
		if err := f.elfSymbols(e, symtab, strtab); err != nil {
			f.warnf("ELF symbol table unreadable: %v", err)
		}
	}
	return nil
}

// elfSymbols looks the wanted names up in the symbol table without building a record per symbol.
func (f *File) elfSymbols(e *elf.File, symtab, strtab *elf.Section) error {
	entsize := uint64(elf.Sym64Size)
	if e.Class == elf.ELFCLASS32 {
		entsize = elf.Sym32Size
	}
	syms, err := f.ReadAt(symtab.Offset, symtab.Size)
	if err != nil {
		return err
	}
	strs, err := f.ReadAt(strtab.Offset, strtab.Size)
	if err != nil {
		return err
	}
	f.HasSymtab = len(syms) >= int(2*entsize)
	for off := entsize; off+entsize <= uint64(len(syms)); off += entsize { // entry 0 is the null symbol
		s := syms[off:]
		var nameOff uint32
		var value, size uint64
		if entsize == elf.Sym32Size {
			nameOff, value, size = e.ByteOrder.Uint32(s), uint64(e.ByteOrder.Uint32(s[4:])), uint64(e.ByteOrder.Uint32(s[8:]))
		} else {
			nameOff, value, size = e.ByteOrder.Uint32(s), e.ByteOrder.Uint64(s[8:]), e.ByteOrder.Uint64(s[16:])
		}
		if uint64(nameOff) >= uint64(len(strs)) {
			continue
		}
		name := strs[nameOff:]
		if end := bytes.IndexByte(name[:min(len(name), 64)], 0); end >= 0 {
			name = name[:end]
		} else {
			continue // longer than every wanted name
		}
		for _, w := range wanted {
			if string(name) == w {
				f.Symbols[w] = Symbol{VA: value, Size: size}
			}
		}
	}
	return nil
}

func elfArch(m elf.Machine) string {
	switch m {
	case elf.EM_386:
		return "386"
	case elf.EM_X86_64:
		return "amd64"
	case elf.EM_ARM:
		return "arm"
	case elf.EM_AARCH64:
		return "arm64"
	case elf.EM_PPC64:
		return "ppc64"
	case elf.EM_S390:
		return "s390x"
	case elf.EM_RISCV:
		return "riscv64"
	case elf.EM_MIPS:
		return "mips"
	case elf.EM_LOONGARCH:
		return "loong64"
	}
	return "unknown (" + m.String() + ")"
}

// checkPE reads the COFF header and the section table and refuses relocation tables that debug/pe
// would allocate from their declared counts but that don't fit in the file.
func (f *File) checkPE() error {
	dos, err := f.ReadAt(0, min(64, f.size))
	if err != nil || len(dos) < 64 {
		return errors.New("PE: truncated DOS header")
	}
	peOff := uint64(binary.LittleEndian.Uint32(dos[0x3c:]))
	hdr, err := f.ReadAt(peOff, 24)
	if err != nil || string(hdr[:4]) != "PE\x00\x00" {
		return errors.New("PE: no PE signature at the offset of the DOS header")
	}
	nsect := uint64(binary.LittleEndian.Uint16(hdr[6:]))
	optSize := uint64(binary.LittleEndian.Uint16(hdr[20:]))
	table, err := f.ReadAt(peOff+24+optSize, nsect*40)
	if err != nil {
		return fmt.Errorf("PE: section table: %w", err)
	}
	var relocBytes uint64
	for i := uint64(0); i < nsect; i++ {
		s := table[i*40:]
		ptr, n := uint64(binary.LittleEndian.Uint32(s[24:])), uint64(binary.LittleEndian.Uint16(s[32:]))
		if n == 0 {
			continue
		}
		if ptr > f.size || n*10 > f.size-ptr {
			return fmt.Errorf("PE: relocations of section %d at %#x go past the end of the file", i, ptr)
		}
		relocBytes += n * 10
	}
	if relocBytes > f.size {
		return fmt.Errorf("PE: the relocation tables declare %d bytes, more than the file has", relocBytes)
	}
	return nil
}

func (f *File) openPE() error {
	if err := f.checkPE(); err != nil {
		return err
	}
	p, err := pe.NewFile(f.reader())
	if err != nil {
		return fmt.Errorf("PE: %w", err)
	}
	f.Format = "pe"
	f.ByteOrder = binary.LittleEndian
	var entry uint32
	switch oh := p.OptionalHeader.(type) {
	case *pe.OptionalHeader32:
		f.PtrSize, f.ImageBase, entry = 4, uint64(oh.ImageBase), oh.AddressOfEntryPoint
	case *pe.OptionalHeader64:
		f.PtrSize, f.ImageBase, entry = 8, oh.ImageBase, oh.AddressOfEntryPoint
	default:
		return errors.New("PE: no optional header")
	}
	if v, carry := bits.Add64(f.ImageBase, uint64(entry), 0); carry == 0 && entry != 0 {
		f.Entry, f.HasEntry = v, true
	}
	f.ImageBaseNote = "ImageBase of the optional header"
	switch p.Machine {
	case pe.IMAGE_FILE_MACHINE_I386:
		f.Arch = "386"
	case pe.IMAGE_FILE_MACHINE_AMD64:
		f.Arch = "amd64"
	case pe.IMAGE_FILE_MACHINE_ARM64:
		f.Arch = "arm64"
	case pe.IMAGE_FILE_MACHINE_ARMNT:
		f.Arch = "arm"
	default:
		f.Arch = fmt.Sprintf("unknown (machine %#x)", p.Machine)
	}
	f.Type = "exe"
	if p.Characteristics&pe.IMAGE_FILE_DLL != 0 {
		f.Type = "dll"
	}
	for _, s := range p.Sections {
		va, carry := bits.Add64(f.ImageBase, uint64(s.VirtualAddress), 0)
		if carry != 0 {
			f.warnf("section %s is dropped, its address wraps around", s.Name)
			continue
		}
		size := uint64(s.VirtualSize)
		if size == 0 {
			size = uint64(s.Size)
		}
		fs := uint64(s.Size)
		if s.Characteristics&pe.IMAGE_SCN_CNT_UNINITIALIZED_DATA != 0 {
			fs = 0
		}
		f.Regions = append(f.Regions, Region{Name: s.Name, VA: va, Size: size, Offset: uint64(s.Offset), FileSize: fs,
			Exec: s.Characteristics&pe.IMAGE_SCN_MEM_EXECUTE != 0, Write: s.Characteristics&pe.IMAGE_SCN_MEM_WRITE != 0})
		f.Sections = append(f.Sections, Section{Name: s.Name, VA: va, Size: size, Offset: uint64(s.Offset), FileSize: min(fs, size)})
	}
	f.HasSymtab = len(p.Symbols) > 0
	for _, s := range p.Symbols {
		if !WantSymbol(s.Name) || s.SectionNumber <= 0 || int(s.SectionNumber) > len(p.Sections) {
			continue
		}
		sec := p.Sections[s.SectionNumber-1]
		va, c1 := bits.Add64(f.ImageBase, uint64(sec.VirtualAddress), 0)
		va, c2 := bits.Add64(va, uint64(s.Value), 0)
		if c1 == 0 && c2 == 0 {
			f.Symbols[s.Name] = Symbol{VA: va}
		}
	}
	return nil
}

func (f *File) openMachO() error {
	m, err := macho.NewFile(f.reader())
	if err != nil {
		return fmt.Errorf("Mach-O: %w", err)
	}
	f.Format = "macho"
	f.ByteOrder = m.ByteOrder
	f.PtrSize = 4
	if m.Magic == macho.Magic64 {
		f.PtrSize = 8
	}
	switch m.Cpu {
	case macho.Cpu386:
		f.Arch = "386"
	case macho.CpuAmd64:
		f.Arch = "amd64"
	case macho.CpuArm:
		f.Arch = "arm"
	case macho.CpuArm64:
		f.Arch = "arm64"
	case macho.CpuPpc64:
		f.Arch = "ppc64"
	default:
		f.Arch = "unknown (" + m.Cpu.String() + ")"
	}
	switch m.Type {
	case macho.TypeExec:
		f.Type = "exe"
	case macho.TypeDylib:
		f.Type = "dylib"
	case macho.TypeBundle:
		f.Type = "bundle"
	default:
		f.Type = m.Type.String()
	}
	f.ImageBaseNote = "address of the __TEXT segment"
	for _, l := range m.Loads {
		seg, ok := l.(*macho.Segment)
		if !ok || seg.Name == "__PAGEZERO" {
			continue
		}
		if seg.Name == "__TEXT" {
			f.ImageBase = seg.Addr
		}
		const protW, protX = 2, 4
		f.Regions = append(f.Regions, Region{Name: seg.Name, VA: seg.Addr, Size: seg.Memsz, Offset: seg.Offset,
			FileSize: seg.Filesz, Exec: seg.Prot&protX != 0, Write: seg.Prot&protW != 0})
	}
	for _, l := range m.Loads {
		// LC_MAIN (0x80000028) holds the entry as an offset from the __TEXT segment. debug/macho
		// keeps it as raw bytes, which are cmd, cmdsize, entryoff and stacksize.
		raw := l.Raw()
		if len(raw) < 16 {
			continue
		}
		switch m.ByteOrder.Uint32(raw) {
		case 0x80000028:
			if v, carry := bits.Add64(f.ImageBase, m.ByteOrder.Uint64(raw[8:]), 0); f.ImageBase != 0 && carry == 0 {
				f.Entry, f.HasEntry = v, true
			}
		case 0x5:
			// LC_UNIXTHREAD holds cmd, cmdsize, flavor, count, then the thread state with the PC.
			if pc, ok := threadPC(m.Cpu, m.ByteOrder, raw[8:]); ok {
				f.Entry, f.HasEntry = pc, true
			}
		}
	}
	for _, s := range m.Sections {
		fs := s.Size
		if s.Offset == 0 || s.Flags&0xff == 1 || s.Flags&0xff == 0xc { // S_ZEROFILL, S_GB_ZEROFILL
			fs = 0
		}
		f.Sections = append(f.Sections, Section{Name: s.Name, VA: s.Addr, Size: s.Size, Offset: uint64(s.Offset), FileSize: fs})
	}
	if m.Symtab != nil {
		f.HasSymtab = len(m.Symtab.Syms) > 0
		for _, s := range m.Symtab.Syms {
			name := s.Name
			if len(name) > 0 && name[0] == '_' {
				name = name[1:] // Mach-O prefixes C-visible symbols with an underscore
			}
			if WantSymbol(name) && s.Type&0xe0 == 0 && s.Type&0x0e == 0x0e { // not a stab, and N_SECT (defined in a section)
				f.Symbols[name] = Symbol{VA: s.Value}
			}
		}
	}
	return nil
}

// threadPC reads the program counter of the first thread state of LC_UNIXTHREAD. The register order
// is that of the Mach thread state structures (x86_thread_state64_t, arm_thread_state64_t and
// i386_thread_state_t).
func threadPC(cpu macho.Cpu, order binary.ByteOrder, b []byte) (uint64, bool) {
	if len(b) < 8 {
		return 0, false
	}
	flavor, state := order.Uint32(b), b[8:]
	switch {
	case cpu == macho.CpuAmd64 && flavor == 4 && len(state) >= 17*8:
		return order.Uint64(state[16*8:]), true // rip after 16 general registers
	case cpu == macho.CpuArm64 && flavor == 6 && len(state) >= 33*8:
		return order.Uint64(state[32*8:]), true // pc after x0-x28, fp, lr and sp
	case cpu == macho.Cpu386 && flavor == 1 && len(state) >= 11*4:
		return uint64(order.Uint32(state[10*4:])), true // eip after 10 registers
	}
	return 0, false
}
