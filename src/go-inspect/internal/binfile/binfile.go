// Package binfile reads the container of an executable (ELF, PE or Mach-O) through the standard
// library parsers and exposes what the Go metadata readers need. That is the architecture, the
// loadable regions with their file offsets, the named sections and a few symbols.
//
// Every read is bounded by the file size and by the region it falls in, because the file may be
// hostile. The standard parsers are called under recover, since a malformed header can still make
// them panic.
package binfile

import (
	"debug/elf"
	"debug/macho"
	"debug/pe"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"sort"
)

// MaxRead is the largest single read this package performs. A Go pclntab of a very large program is
// a few hundred MiB at most.
const MaxRead = 1 << 30

// Region is a loadable segment (ELF program header, PE section, Mach-O segment). FileSize may be
// smaller than Size, and the rest of the region is zero-filled memory with no bytes in the file.
type Region struct {
	Name     string
	VA       uint64
	Size     uint64
	Offset   uint64
	FileSize uint64
	Exec     bool
	Write    bool
}

// Section is a named section, when the container has a section table.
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
	Regions       []Region
	Sections      []Section
	// Symbols holds the static symbols whose names WantSymbol accepts. HasSymtab reports whether
	// the file has a static symbol table at all.
	Symbols   map[string]Symbol
	HasSymtab bool
	Warnings  []string

	r    io.ReaderAt
	size uint64
}

// WantSymbol reports whether a static symbol is kept in File.Symbols.
func WantSymbol(name string) bool {
	switch name {
	case "runtime.text", "runtime.etext", "runtime.pclntab", "runtime.epclntab",
		"runtime.buildVersion", "runtime.firstmoduledata", "pclntab", "epclntab":
		return true
	}
	return false
}

// ErrFormat is returned for input that is not an ELF, PE or Mach-O file.
var ErrFormat = errors.New("not an ELF, PE or Mach-O executable")

// Open identifies the container and reads its headers. size is the length of the file.
func Open(r io.ReaderAt, size int64) (f *File, err error) {
	if size < 0 {
		return nil, errors.New("negative file size")
	}
	defer func() {
		if p := recover(); p != nil {
			f, err = nil, fmt.Errorf("malformed headers (the parser failed: %v)", p)
		}
	}()
	var magic [4]byte
	if _, err := r.ReadAt(magic[:], 0); err != nil {
		return nil, ErrFormat
	}
	f = &File{r: r, size: uint64(size), Symbols: map[string]Symbol{}}
	switch {
	case string(magic[:]) == "\x7fELF":
		err = f.openELF()
	case magic[0] == 'M' && magic[1] == 'Z':
		err = f.openPE()
	case binary.LittleEndian.Uint32(magic[:]) == macho.Magic32 || binary.LittleEndian.Uint32(magic[:]) == macho.Magic64 ||
		binary.BigEndian.Uint32(magic[:]) == macho.Magic32 || binary.BigEndian.Uint32(magic[:]) == macho.Magic64:
		err = f.openMachO()
	case binary.BigEndian.Uint32(magic[:]) == macho.MagicFat:
		return nil, errors.New("Mach-O universal binary: extract one architecture first (lipo -thin)")
	default:
		return nil, ErrFormat
	}
	if err != nil {
		return nil, err
	}
	sort.Slice(f.Regions, func(i, j int) bool { return f.Regions[i].VA < f.Regions[j].VA })
	return f, nil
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

// ReadAt reads n bytes at file offset off. It fails instead of returning a short read.
func (f *File) ReadAt(off, n uint64) ([]byte, error) {
	if n > MaxRead {
		return nil, fmt.Errorf("read of %d bytes exceeds the limit", n)
	}
	if off > f.size || n > f.size-off {
		return nil, fmt.Errorf("read of %d bytes at offset %#x goes past the end of the file", n, off)
	}
	b := make([]byte, n)
	if _, err := f.r.ReadAt(b, int64(off)); err != nil && !(err == io.EOF && n == 0) {
		return nil, err
	}
	return b, nil
}

// RegionAt returns the region that contains va.
func (f *File) RegionAt(va uint64) (Region, bool) {
	for _, r := range f.Regions {
		if va >= r.VA && va-r.VA < r.Size {
			return r, true
		}
	}
	return Region{}, false
}

// Offset maps a virtual address to a file offset. It fails for addresses outside the regions and for
// addresses in the zero-filled tail of a region.
func (f *File) Offset(va uint64) (uint64, bool) {
	r, ok := f.RegionAt(va)
	if !ok || va-r.VA >= r.FileSize {
		return 0, false
	}
	off := r.Offset + (va - r.VA)
	if off >= f.size {
		return 0, false
	}
	return off, true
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

// RegionTail reads from va to the end of the file-backed part of its region, at most limit bytes.
func (f *File) RegionTail(va, limit uint64) ([]byte, error) {
	r, ok := f.RegionAt(va)
	if !ok {
		return nil, fmt.Errorf("address %#x is not in any loadable region", va)
	}
	rel := va - r.VA
	if rel >= r.FileSize {
		return nil, fmt.Errorf("address %#x is not backed by the file", va)
	}
	n := r.FileSize - rel
	if off := r.Offset + rel; off > f.size {
		return nil, fmt.Errorf("address %#x maps past the end of the file", va)
	} else if n > f.size-off {
		n = f.size - off
	}
	if n > limit {
		n = limit
	}
	return f.ReadAt(r.Offset+rel, n)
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

// SectionData reads the file-backed bytes of a section.
func (f *File) SectionData(s Section) ([]byte, error) {
	return f.ReadAt(s.Offset, s.FileSize)
}

// Uintptr decodes a pointer-sized word.
func (f *File) Uintptr(b []byte) uint64 {
	if f.PtrSize == 4 {
		return uint64(f.ByteOrder.Uint32(b))
	}
	return f.ByteOrder.Uint64(b)
}

func (f *File) warnf(format string, args ...any) {
	f.Warnings = append(f.Warnings, fmt.Sprintf(format, args...))
}

func (f *File) openELF() error {
	e, err := elf.NewFile(f.r)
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
			Offset: p.Off, FileSize: min(p.Filesz, p.Memsz), Exec: p.Flags&elf.PF_X != 0, Write: p.Flags&elf.PF_W != 0})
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
	for _, s := range e.Sections {
		if s.Type == elf.SHT_NULL {
			continue
		}
		fs := s.FileSize
		if s.Type == elf.SHT_NOBITS {
			fs = 0
		}
		f.Sections = append(f.Sections, Section{Name: s.Name, VA: s.Addr, Size: s.Size, Offset: s.Offset, FileSize: fs})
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
			f.Regions = append(f.Regions, Region{Name: s.Name, VA: s.Addr, Size: s.Size, Offset: s.Offset, FileSize: min(fs, s.Size),
				Exec: s.Flags&elf.SHF_EXECINSTR != 0, Write: s.Flags&elf.SHF_WRITE != 0})
		}
	}
	syms, err := e.Symbols()
	if err == nil {
		f.HasSymtab = len(syms) > 0
		for _, s := range syms {
			if WantSymbol(s.Name) {
				f.Symbols[s.Name] = Symbol{VA: s.Value, Size: s.Size}
			}
		}
	} else if !errors.Is(err, elf.ErrNoSymbols) {
		f.warnf("ELF symbol table unreadable: %v", err)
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

func (f *File) openPE() error {
	p, err := pe.NewFile(f.r)
	if err != nil {
		return fmt.Errorf("PE: %w", err)
	}
	f.Format = "pe"
	f.ByteOrder = binary.LittleEndian
	switch oh := p.OptionalHeader.(type) {
	case *pe.OptionalHeader32:
		f.PtrSize = 4
		f.ImageBase = uint64(oh.ImageBase)
		f.Entry, f.HasEntry = f.ImageBase+uint64(oh.AddressOfEntryPoint), oh.AddressOfEntryPoint != 0
	case *pe.OptionalHeader64:
		f.PtrSize = 8
		f.ImageBase = oh.ImageBase
		f.Entry, f.HasEntry = f.ImageBase+uint64(oh.AddressOfEntryPoint), oh.AddressOfEntryPoint != 0
	default:
		return errors.New("PE: no optional header")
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
		va := f.ImageBase + uint64(s.VirtualAddress)
		size := uint64(s.VirtualSize)
		if size == 0 {
			size = uint64(s.Size)
		}
		fs := min(uint64(s.Size), size)
		if s.Characteristics&pe.IMAGE_SCN_CNT_UNINITIALIZED_DATA != 0 {
			fs = 0
		}
		f.Regions = append(f.Regions, Region{Name: s.Name, VA: va, Size: size, Offset: uint64(s.Offset), FileSize: fs,
			Exec: s.Characteristics&pe.IMAGE_SCN_MEM_EXECUTE != 0, Write: s.Characteristics&pe.IMAGE_SCN_MEM_WRITE != 0})
		f.Sections = append(f.Sections, Section{Name: s.Name, VA: va, Size: size, Offset: uint64(s.Offset), FileSize: fs})
	}
	f.HasSymtab = len(p.Symbols) > 0
	for _, s := range p.Symbols {
		if !WantSymbol(s.Name) || s.SectionNumber <= 0 || int(s.SectionNumber) > len(p.Sections) {
			continue
		}
		sec := p.Sections[s.SectionNumber-1]
		f.Symbols[s.Name] = Symbol{VA: f.ImageBase + uint64(sec.VirtualAddress) + uint64(s.Value)}
	}
	return nil
}

func (f *File) openMachO() error {
	m, err := macho.NewFile(f.r)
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
			FileSize: min(seg.Filesz, seg.Memsz), Exec: seg.Prot&protX != 0, Write: seg.Prot&protW != 0})
	}
	for _, s := range m.Sections {
		fs := s.Size
		if s.Offset == 0 || s.Flags&0xff == 1 || s.Flags&0xff == 0xc { // S_ZEROFILL, S_GB_ZEROFILL
			fs = 0
		}
		f.Sections = append(f.Sections, Section{Name: s.Name, VA: s.Addr, Size: s.Size, Offset: uint64(s.Offset), FileSize: fs})
	}
	for _, l := range m.Loads {
		// LC_MAIN (0x80000028) holds the entry as an offset from the __TEXT segment. debug/macho
		// keeps it as raw bytes: cmd, cmdsize, entryoff, stacksize.
		raw := l.Raw()
		if len(raw) < 16 {
			continue
		}
		switch m.ByteOrder.Uint32(raw) {
		case 0x80000028:
			if f.ImageBase != 0 {
				f.Entry, f.HasEntry = f.ImageBase+m.ByteOrder.Uint64(raw[8:]), true
			}
		case 0x5:
			// LC_UNIXTHREAD: cmd, cmdsize, flavor, count, then the thread state with the initial PC.
			if pc, ok := threadPC(m.Cpu, m.ByteOrder, raw[8:]); ok {
				f.Entry, f.HasEntry = pc, true
			}
		}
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
