package binfile

import (
	"debug/pe"
	"encoding/binary"
	"errors"
	"fmt"
	"math/bits"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/limits"
)

// peLayout is what checkPE reads from the headers.
type peLayout struct {
	coff       uint64 // offset of the COFF file header, after the PE signature
	nsyms      uint64
	symptr     uint64
	strtab     uint64 // offset of the string table, after the symbol records
	strtabSize uint64 // including its 4-byte length
}

// checkPE reads the COFF header and the section table before debug/pe does.
//
//   - debug/pe allocates each relocation table from its declared count before reading it, so
//     tables that don't fit in the file are refused.
//   - It turns every COFF symbol into a record and copies its name out of the string table, with a
//     search for the terminator at each reference. go-inspect needs a handful of symbols, so the
//     parser is given a view with no symbols (openPE), and pe.go reads them directly.
//   - It looks long section names ("/123") up in the string table with the same search, which is
//     charged as work, one table length per such section.
func (f *File) checkPE() (peLayout, error) {
	var l peLayout
	dos, err := f.ReadAt(0, min(64, f.size))
	if err != nil || len(dos) < 64 {
		return l, errors.New("PE: truncated DOS header")
	}
	peOff := uint64(binary.LittleEndian.Uint32(dos[0x3c:]))
	hdr, err := f.ReadAt(peOff, 24)
	if err != nil || string(hdr[:4]) != "PE\x00\x00" {
		return l, errors.New("PE: no PE signature at the offset of the DOS header")
	}
	l.coff = peOff + 4
	nsect := uint64(binary.LittleEndian.Uint16(hdr[6:]))
	l.symptr = uint64(binary.LittleEndian.Uint32(hdr[12:]))
	l.nsyms = uint64(binary.LittleEndian.Uint32(hdr[16:]))
	optSize := uint64(binary.LittleEndian.Uint16(hdr[20:]))
	if nsect > limits.MaxSections {
		return l, fmt.Errorf("PE: %d sections, more than the %d go-inspect reads", nsect, limits.MaxSections)
	}
	table, err := f.ReadAt(peOff+24+optSize, nsect*40)
	if err != nil {
		return l, fmt.Errorf("PE: section table: %w", err)
	}
	if l.symptr != 0 {
		l.strtab = l.symptr + 18*l.nsyms
		if l.strtab > f.size || f.size-l.strtab < 4 {
			return l, errors.New("PE: the COFF symbol table goes past the end of the file")
		}
		n, err := f.ReadAt(l.strtab, 4)
		if err != nil {
			return l, err
		}
		l.strtabSize = uint64(binary.LittleEndian.Uint32(n))
		if l.strtabSize > f.size-l.strtab {
			return l, errors.New("PE: the COFF string table goes past the end of the file")
		}
	}
	var relocBytes, longNames uint64
	for i := uint64(0); i < nsect; i++ {
		s := table[i*40:]
		if s[0] == '/' {
			longNames++
		}
		ptr, n := uint64(binary.LittleEndian.Uint32(s[24:])), uint64(binary.LittleEndian.Uint16(s[32:]))
		if n == 0 {
			continue
		}
		if ptr > f.size || n*10 > f.size-ptr {
			return l, fmt.Errorf("PE: relocations of section %d at %#x go past the end of the file", i, ptr)
		}
		relocBytes += n * 10
	}
	if relocBytes > f.size {
		return l, fmt.Errorf("PE: the relocation tables declare %d bytes, more than the file has", relocBytes)
	}
	return l, f.budget.Work(longNames * l.strtabSize)
}

func (f *File) openPE() error {
	l, err := f.checkPE()
	if err != nil {
		return err
	}
	// debug/pe gets no symbols. It finds the string table right after the symbol records, so the
	// table pointer moves to the string table when the count becomes 0.
	view := overlay{r: f.r}
	if l.nsyms > 0 {
		var ptr, zero [4]byte
		if l.strtab <= 0xffffffff {
			binary.LittleEndian.PutUint32(ptr[:], uint32(l.strtab))
		}
		view.patches = []patch{{int64(l.coff + 8), ptr[:]}, {int64(l.coff + 12), zero[:]}}
	}
	p, err := pe.NewFile(limits.ReaderAt{R: view, B: f.budget})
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
	sectionVA := make([]uint64, len(p.Sections))
	for i, s := range p.Sections {
		va, carry := bits.Add64(f.ImageBase, uint64(s.VirtualAddress), 0)
		if carry != 0 {
			f.warnf("section %s is dropped, its address wraps around", s.Name)
			continue
		}
		sectionVA[i] = va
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
		f.Sections = append(f.Sections, Section{Name: s.Name, VA: va, Size: size, Offset: uint64(s.Offset),
			FileSize: min(fs, size), Flags: uint64(s.Characteristics)})
	}
	if l.nsyms > 0 {
		f.HasSymtab = true
		if err := f.coffSymbols(l, sectionVA); err != nil {
			f.warnf("COFF symbol table unreadable: %v", err)
		}
	}
	return nil
}

// coffSymbols looks the wanted names up in the COFF symbol table. A record is 18 bytes, with the
// name inline when it fits in 8 bytes and as an offset into the string table otherwise, and is
// followed by its auxiliary records.
func (f *File) coffSymbols(l peLayout, sectionVA []uint64) error {
	recs, err := f.ReadAt(l.symptr, 18*l.nsyms)
	if err != nil {
		return err
	}
	strs, err := f.ReadAt(l.strtab, l.strtabSize)
	if err != nil {
		return err
	}
	if err := f.budget.Work(uint64(len(recs))); err != nil {
		return err
	}
	for i := uint64(0); i < l.nsyms; i++ {
		r := recs[18*i : 18*i+18]
		aux := uint64(r[17])
		var name []byte
		if binary.LittleEndian.Uint32(r) == 0 {
			off := uint64(binary.LittleEndian.Uint32(r[4:]))
			if off >= uint64(len(strs)) {
				i += aux
				continue
			}
			name = strs[off:min(uint64(len(strs)), off+32)]
		} else {
			name = r[:8]
		}
		sect := int(int16(binary.LittleEndian.Uint16(r[12:])))
		if w, ok := wantedName(name); ok && sect > 0 && sect <= len(sectionVA) && sectionVA[sect-1] != 0 {
			if va, carry := bits.Add64(sectionVA[sect-1], uint64(binary.LittleEndian.Uint32(r[8:])), 0); carry == 0 {
				f.Symbols[w] = Symbol{VA: va}
			}
		}
		i += aux
	}
	return nil
}
