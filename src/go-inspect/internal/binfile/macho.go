package binfile

import (
	"debug/macho"
	"encoding/binary"
	"errors"
	"fmt"
	"math/bits"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/limits"
)

func isMachO(magic []byte) bool {
	for _, order := range []binary.ByteOrder{binary.LittleEndian, binary.BigEndian} {
		if m := order.Uint32(magic); m == macho.Magic32 || m == macho.Magic64 {
			return true
		}
	}
	return false
}

// machoSymtab is the LC_SYMTAB command, found by checkMachO.
type machoSymtab struct {
	cmdOff                         uint64 // file offset of the command
	symoff, nsyms, stroff, strsize uint64
}

// checkMachO walks the load commands before debug/macho does. debug/macho turns every nlist entry
// into a record and copies its name out of the string table, with a search for the terminator at
// each reference. go-inspect needs a handful of symbols, so the parser is given a view where
// LC_SYMTAB has no symbols (and LC_DYSYMTAB no symbol ranges), and macho.go reads them directly. The other tables debug/macho reads
// (relocations, indirect symbols) are allocated after they are read, so the memory budget covers
// what they read. A file has one LC_SYMTAB and one LC_DYSYMTAB at most, and a file with more is
// refused, since debug/macho would parse every one and only one could be hidden.
func (f *File) checkMachO() (order binary.ByteOrder, is64 bool, st *machoSymtab, dysymtab uint64, err error) {
	hdr, err := f.ReadAt(0, min(32, f.size))
	if err != nil || len(hdr) < 28 {
		return nil, false, nil, 0, errors.New("Mach-O: truncated header")
	}
	order = binary.LittleEndian
	if m := binary.BigEndian.Uint32(hdr); m == macho.Magic32 || m == macho.Magic64 {
		order = binary.BigEndian
	}
	is64 = order.Uint32(hdr) == macho.Magic64
	ncmds, sizeofcmds := uint64(order.Uint32(hdr[16:])), uint64(order.Uint32(hdr[20:]))
	start := uint64(28)
	if is64 {
		start = 32
	}
	if sizeofcmds > f.size || start > f.size-sizeofcmds {
		return nil, false, nil, 0, errors.New("Mach-O: the load commands go past the end of the file")
	}
	cmds, err := f.ReadAt(start, sizeofcmds)
	if err != nil {
		return nil, false, nil, 0, err
	}
	if err := f.budget.Work(sizeofcmds); err != nil {
		return nil, false, nil, 0, err
	}
	var sections uint64
	for i, off := uint64(0), uint64(0); i < ncmds && off+8 <= sizeofcmds; i++ {
		cmd, size := order.Uint32(cmds[off:]), uint64(order.Uint32(cmds[off+4:]))
		if size < 8 || size > sizeofcmds-off {
			return nil, false, nil, 0, fmt.Errorf("Mach-O: load command %d has a bad size", i)
		}
		c := cmds[off : off+size]
		switch {
		case cmd == uint32(macho.LoadCmdSymtab) && size >= 24:
			if st != nil {
				return nil, false, nil, 0, errors.New("Mach-O: more than one LC_SYMTAB command")
			}
			st = &machoSymtab{cmdOff: start + off, symoff: uint64(order.Uint32(c[8:])), nsyms: uint64(order.Uint32(c[12:])),
				stroff: uint64(order.Uint32(c[16:])), strsize: uint64(order.Uint32(c[20:]))}
		case cmd == uint32(macho.LoadCmdDysymtab) && size >= 80:
			if dysymtab != 0 {
				return nil, false, nil, 0, errors.New("Mach-O: more than one LC_DYSYMTAB command")
			}
			dysymtab = start + off
		case cmd == uint32(macho.LoadCmdSegment) && size >= 56:
			sections += uint64(order.Uint32(c[48:]))
		case cmd == uint32(macho.LoadCmdSegment64) && size >= 72:
			sections += uint64(order.Uint32(c[64:]))
		}
		off += size
	}
	if sections > limits.MaxSections {
		return nil, false, nil, 0, fmt.Errorf("Mach-O: %d sections, more than the %d go-inspect reads", sections, limits.MaxSections)
	}
	return order, is64, st, dysymtab, nil
}

// machoView is the file as debug/macho gets it, through the budget and with no symbol records.
func (f *File) machoView() (limits.ReaderAt, error) {
	_, _, st, dysymtab, err := f.checkMachO()
	if err != nil {
		return limits.ReaderAt{}, err
	}
	view := overlay{r: f.r}
	if st != nil && st.nsyms > 0 {
		view.patches = []patch{{int64(st.cmdOff + 12), make([]byte, 4)}} // nsyms
		if dysymtab != 0 {
			// LC_DYSYMTAB indexes into the symbols, which debug/macho checks against nsyms, so its
			// ranges of local, defined and undefined symbols are emptied too.
			view.patches = append(view.patches, patch{int64(dysymtab + 8), make([]byte, 24)})
		}
	}
	return limits.ReaderAt{R: view, B: f.budget}, nil
}

func (f *File) openMachO() error {
	order, is64, st, _, err := f.checkMachO()
	if err != nil {
		return err
	}
	view, err := f.machoView()
	if err != nil {
		return err
	}
	m, err := macho.NewFile(view)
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
		f.Sections = append(f.Sections, Section{Name: s.Name, VA: s.Addr, Size: s.Size, Offset: uint64(s.Offset), FileSize: fs, Flags: uint64(s.Flags)})
	}
	if st != nil && st.nsyms > 0 {
		f.HasSymtab = true
		if err := f.nlistSymbols(order, is64, st); err != nil {
			f.warnf("Mach-O symbol table unreadable: %v", err)
		}
	}
	return nil
}

// nlistSymbols looks the wanted names up in the nlist entries. Mach-O prefixes C-visible names with
// an underscore, which the lookup skips.
func (f *File) nlistSymbols(order binary.ByteOrder, is64 bool, st *machoSymtab) error {
	size := uint64(12)
	if is64 {
		size = 16
	}
	recs, err := f.ReadAt(st.symoff, st.nsyms*size)
	if err != nil {
		return err
	}
	strs, err := f.ReadAt(st.stroff, st.strsize)
	if err != nil {
		return err
	}
	if err := f.budget.Work(uint64(len(recs))); err != nil {
		return err
	}
	for i := uint64(0); i < st.nsyms; i++ {
		r := recs[i*size:]
		strx, typ := uint64(order.Uint32(r)), r[4]
		if typ&0xe0 != 0 || typ&0x0e != 0x0e || strx >= uint64(len(strs)) { // a stab, or not N_SECT
			continue
		}
		name := strs[strx:min(uint64(len(strs)), strx+33)]
		if len(name) > 0 && name[0] == '_' {
			name = name[1:]
		}
		var value uint64
		if is64 {
			value = order.Uint64(r[8:])
		} else {
			value = uint64(order.Uint32(r[8:]))
		}
		if w, ok := wantedName(name); ok {
			f.Symbols[w] = Symbol{VA: value}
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
