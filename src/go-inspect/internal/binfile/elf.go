package binfile

import (
	"debug/elf"
	"encoding/binary"
	"errors"
	"fmt"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/limits"
)

// checkELF looks at the section header table before debug/elf does. elf.NewFile reads the section
// name table with Section.Data, which decompresses a compressed table to the size its compression
// header declares, without a limit, and then looks each name up with a linear search. Go never
// compresses the name table, so a compressed one is refused. The section count is capped, and the
// name lookups, at most one table length per section, are charged as work.
func (f *File) checkELF() error {
	ident, err := f.ReadAt(0, min(64, f.size))
	if err != nil || len(ident) < 52 {
		return errors.New("ELF: truncated header")
	}
	var order binary.ByteOrder = binary.LittleEndian
	if ident[elf.EI_DATA] == byte(elf.ELFDATA2MSB) {
		order = binary.BigEndian
	}
	is64 := ident[elf.EI_CLASS] == byte(elf.ELFCLASS64)
	var shoff, shentsize, shnum, shstrndx uint64
	if is64 {
		if len(ident) < 64 {
			return errors.New("ELF: truncated header")
		}
		shoff = order.Uint64(ident[0x28:])
		shentsize, shnum, shstrndx = uint64(order.Uint16(ident[0x3a:])), uint64(order.Uint16(ident[0x3c:])), uint64(order.Uint16(ident[0x3e:]))
	} else {
		shoff = uint64(order.Uint32(ident[0x20:]))
		shentsize, shnum, shstrndx = uint64(order.Uint16(ident[0x2e:])), uint64(order.Uint16(ident[0x30:])), uint64(order.Uint16(ident[0x32:]))
	}
	if shoff == 0 {
		return nil
	}
	if shentsize < 40 || shoff >= f.size {
		return nil // debug/elf reports what is wrong with the table
	}
	// The section header at index i, read from the file.
	header := func(i uint64) (flags, offset, size, link uint64, err error) {
		if i >= (f.size-shoff)/shentsize {
			return 0, 0, 0, 0, fmt.Errorf("ELF: section header %d is past the end of the file", i)
		}
		h, err := f.ReadAt(shoff+i*shentsize, min(shentsize, 64))
		if err != nil {
			return 0, 0, 0, 0, err
		}
		if is64 {
			return order.Uint64(h[8:]), order.Uint64(h[24:]), order.Uint64(h[32:]), uint64(order.Uint32(h[40:])), nil
		}
		return uint64(order.Uint32(h[8:])), uint64(order.Uint32(h[16:])), uint64(order.Uint32(h[20:])), uint64(order.Uint32(h[24:])), nil
	}
	// Counts past 0xff00 live in section 0 (extended numbering).
	if shnum == 0 || shstrndx == uint64(elf.SHN_XINDEX) {
		_, _, size0, link0, err := header(0)
		if err != nil {
			return err
		}
		if shnum == 0 {
			shnum = size0
		}
		if shstrndx == uint64(elf.SHN_XINDEX) {
			shstrndx = link0
		}
	}
	if shnum > limits.MaxSections {
		return fmt.Errorf("ELF: %d sections, more than the %d go-inspect reads", shnum, limits.MaxSections)
	}
	if shstrndx == 0 || shstrndx >= shnum {
		return nil
	}
	flags, _, size, _, err := header(shstrndx)
	if err != nil {
		return err
	}
	if flags&uint64(elf.SHF_COMPRESSED) != 0 {
		return errors.New("ELF: the section name table is compressed, which Go never writes and debug/elf would decompress without a limit")
	}
	return f.budget.Work(shnum * min(size, f.size))
}

func (f *File) openELF() error {
	if err := f.checkELF(); err != nil {
		return err
	}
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
		if s.Type == elf.SHT_NOBITS || s.Flags&elf.SHF_COMPRESSED != 0 {
			fs = 0 // go-inspect reads sections raw, so a compressed one has no usable bytes
		}
		f.Sections = append(f.Sections, Section{Name: s.Name, VA: s.Addr, Size: s.Size, Offset: s.Offset, FileSize: fs, Flags: uint64(s.Flags)})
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
	if symtab != nil && strtab != nil && (symtab.Flags|strtab.Flags)&elf.SHF_COMPRESSED == 0 {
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
	if err := f.budget.Work(uint64(len(syms))); err != nil {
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
		if w, ok := wantedName(strs[nameOff:min(len(strs), int(nameOff)+32)]); ok {
			f.Symbols[w] = Symbol{VA: value, Size: size}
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
