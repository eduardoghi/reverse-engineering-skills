// Package pclntab reads the Go function table (pclntab) of Go 1.2 and later.
//
// The layout follows debug/gosym and runtime/symtab.go of the Go source tree (see LICENSE-Go). This
// package reads the same structures with its own bounds checks instead of calling debug/gosym,
// because debug/gosym trusts the counts in the header (a forged function count reaches a make of
// that size, and running out of memory is not recoverable), drops the whole table when one entry is
// bad, does not expose the header, and has no way to read the fields later stages need.
package pclntab

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"sort"
)

// Version is the layout of the table, identified by its magic number.
type Version int

const (
	Go12  Version = iota + 1 // Go 1.2 to 1.15
	Go116                    // Go 1.16 and 1.17
	Go118                    // Go 1.18 and 1.19
	Go120                    // Go 1.20 and later
)

// GoRange is the range of Go releases that write this layout.
func (v Version) GoRange() string {
	switch v {
	case Go12:
		return "1.2-1.15"
	case Go116:
		return "1.16-1.17"
	case Go118:
		return "1.18-1.19"
	case Go120:
		return "1.20+"
	}
	return "unknown"
}

// Magic numbers, from internal/abi/symtab.go.
const (
	magic12  = 0xfffffffb
	magic116 = 0xfffffffa
	magic118 = 0xfffffff0
	magic120 = 0xfffffff1
)

// MaxNameLen bounds a function or file name. Longer strings are reported as problems.
const MaxNameLen = 1 << 16

// Header is the decoded table header.
type Header struct {
	Version   Version
	Magic     uint32
	ByteOrder binary.ByteOrder
	Quantum   uint8
	PtrSize   uint8
	NFunc     uint64
	NFiles    uint64
	// TextStart is the textStart word of the 1.18+ header, as stored. Go 1.26 and later always
	// write 0 there and keep the address in moduledata.
	TextStart uint64
}

// Table is a validated function table.
type Table struct {
	Header
	data        []byte
	str         string // data as a string, so that names are substrings without copies
	funcnametab []byte
	cutab       []byte
	filetab     []byte
	pctab       []byte
	funcdata    []byte
	functab     []byte
	fieldSize   int
	// offsets of the tables from the start of data, for the 1.2 layout where they all share data
	funcnameBase, filetabBase, pctabBase, funcdataBase int
}

// ErrMagic means the bytes do not start with a known pclntab header.
var ErrMagic = errors.New("no pclntab header (unknown magic, padding, quantum or pointer size)")

// ParseHeader checks the fixed part of a header.
func ParseHeader(data []byte) (Header, error) {
	var h Header
	if len(data) < 8 || data[4] != 0 || data[5] != 0 ||
		(data[6] != 1 && data[6] != 2 && data[6] != 4) || (data[7] != 4 && data[7] != 8) {
		return h, ErrMagic
	}
	le, be := binary.LittleEndian.Uint32(data), binary.BigEndian.Uint32(data)
	for _, c := range []struct {
		order binary.ByteOrder
		magic uint32
	}{{binary.LittleEndian, le}, {binary.BigEndian, be}} {
		switch c.magic {
		case magic12:
			h.Version = Go12
		case magic116:
			h.Version = Go116
		case magic118:
			h.Version = Go118
		case magic120:
			h.Version = Go120
		default:
			continue
		}
		h.ByteOrder, h.Magic = c.order, c.magic
		break
	}
	if h.Version == 0 {
		return h, ErrMagic
	}
	h.Quantum, h.PtrSize = data[6], data[7]
	return h, nil
}

// New validates the header and the table bounds of data, which runs from the header to at most
// the end of the region that holds it. Entries are checked one by one when they are read.
func New(data []byte) (*Table, error) {
	h, err := ParseHeader(data)
	if err != nil {
		return nil, err
	}
	t := &Table{Header: h, data: data}
	ps := int(h.PtrSize)
	word := func(i int) (uint64, error) {
		off := 8 + i*ps
		if off+ps > len(data) {
			return 0, fmt.Errorf("header word %d is past the end of the table", i)
		}
		if ps == 4 {
			return uint64(h.ByteOrder.Uint32(data[off:])), nil
		}
		return h.ByteOrder.Uint64(data[off:]), nil
	}
	sub := func(name string, i int) ([]byte, int, error) {
		off, err := word(i)
		if err != nil {
			return nil, 0, err
		}
		if off == 0 || off >= uint64(len(data)) {
			return nil, 0, fmt.Errorf("%s offset %#x is outside the table (%d bytes)", name, off, len(data))
		}
		return data[off:], int(off), nil
	}
	if t.NFunc, err = word(0); err != nil {
		return nil, err
	}
	switch h.Version {
	case Go118, Go120:
		t.fieldSize = 4
		if t.NFiles, err = word(1); err != nil {
			return nil, err
		}
		if t.TextStart, err = word(2); err != nil {
			return nil, err
		}
		var errs [5]error
		t.funcnametab, t.funcnameBase, errs[0] = sub("funcnametab", 3)
		t.cutab, _, errs[1] = sub("cutab", 4)
		t.filetab, t.filetabBase, errs[2] = sub("filetab", 5)
		t.pctab, t.pctabBase, errs[3] = sub("pctab", 6)
		t.funcdata, t.funcdataBase, errs[4] = sub("pclntable", 7)
		if err := errors.Join(errs[:]...); err != nil {
			return nil, err
		}
	case Go116:
		t.fieldSize = ps
		if t.NFiles, err = word(1); err != nil {
			return nil, err
		}
		var errs [5]error
		t.funcnametab, t.funcnameBase, errs[0] = sub("funcnametab", 2)
		t.cutab, _, errs[1] = sub("cutab", 3)
		t.filetab, t.filetabBase, errs[2] = sub("filetab", 4)
		t.pctab, t.pctabBase, errs[3] = sub("pctab", 5)
		t.funcdata, t.funcdataBase, errs[4] = sub("pclntable", 6)
		if err := errors.Join(errs[:]...); err != nil {
			return nil, err
		}
	case Go12:
		t.fieldSize = ps
		t.funcnametab, t.pctab, t.funcdata = data, data, data
		ftStart := 8 + ps
		if ftStart > len(data) {
			return nil, errors.New("functab is past the end of the table")
		}
		t.functab = data[ftStart:]
	}
	ft := t.functab
	if h.Version != Go12 {
		ft = t.funcdata
	}
	// nfunc pairs and the end PC, as checked arithmetic before any allocation depends on nfunc.
	maxFuncs := uint64(len(ft)) / uint64(2*t.fieldSize)
	if t.NFunc == 0 || t.NFunc > maxFuncs {
		return nil, fmt.Errorf("function count %d does not fit in the %d bytes of the function table", t.NFunc, len(ft))
	}
	size := (2*int(t.NFunc) + 1) * t.fieldSize
	if size > len(ft) {
		return nil, fmt.Errorf("function table of %d entries is past the end of the table", t.NFunc)
	}
	t.functab = ft[:size]
	if h.Version == Go12 {
		// In 1.2 the function table is followed by the offset of the file table, which holds a count
		// and then one offset per file.
		end := 8 + ps + size
		if end+4 > len(data) {
			return nil, errors.New("1.2 file table offset is past the end of the table")
		}
		fileoff := h.ByteOrder.Uint32(data[end:])
		if uint64(fileoff)+4 > uint64(len(data)) {
			return nil, fmt.Errorf("1.2 file table at %#x is outside the table", fileoff)
		}
		n := uint64(h.ByteOrder.Uint32(data[fileoff:]))
		if n*4 > uint64(len(data))-uint64(fileoff) {
			return nil, fmt.Errorf("1.2 file table of %d entries is past the end of the table", n)
		}
		t.NFiles = n
		t.filetab = data[fileoff : uint64(fileoff)+n*4]
	}
	t.str = string(data)
	return t, nil
}

// Func is one entry of the function table.
type Func struct {
	// Entry and End are addresses for the 1.2 and 1.16 layouts and offsets from the start of the
	// text for 1.18 and later. End is the entry of the next function in the table (the last one
	// uses the end PC that closes the table), so it includes any padding after the code.
	Entry, End uint64
	Name       string
	File       string // file of the entry instruction, empty when unknown
	EntryLine  int    // line of the entry instruction, 0 when unknown
	StartLine  int    // line of the func keyword, recorded from Go 1.20 on, 0 when absent
	Problems   []string
}

// Data returns the bytes the table was read from.
func (t *Table) Data() []byte { return t.data }

// EntriesAreOffsets reports whether Func.Entry and End are relative to the start of the text.
func (t *Table) EntriesAreOffsets() bool { return t.Version >= Go118 }

func (t *Table) uint(b []byte, size int) uint64 {
	if size == 4 {
		return uint64(t.ByteOrder.Uint32(b))
	}
	return t.ByteOrder.Uint64(b)
}

// ftEntry returns the PC (or offset) and function data offset of functab entry i.
func (t *Table) ftEntry(i int) (pc, funcoff uint64) {
	fs := t.fieldSize
	pc = t.uint(t.functab[2*i*fs:], fs)
	if 2*i+1 < len(t.functab)/fs {
		funcoff = t.uint(t.functab[(2*i+1)*fs:], fs)
	}
	return pc, funcoff
}

// funcFields are the fixed fields of _func that this package reads.
type funcFields struct {
	entry, nameOff, pcfile, pcln, cuOffset uint64
	startLine                              int32
	hasCU, hasStartLine                    bool
}

func (t *Table) readFunc(funcoff uint64) (funcFields, error) {
	var ff funcFields
	sz0 := int(t.PtrSize)
	if t.Version >= Go118 {
		sz0 = 4
	}
	nfields := 8 // nameoff, args, deferreturn or frame, pcsp, pcfile, pcln, npcdata, cuOffset or nfuncdata
	if t.Version >= Go120 {
		nfields = 9
	}
	need := uint64(sz0 + 4*nfields)
	if funcoff >= uint64(len(t.funcdata)) || need > uint64(len(t.funcdata))-funcoff {
		return ff, fmt.Errorf("function data at %#x is outside the table", funcoff)
	}
	d := t.funcdata[funcoff:]
	ff.entry = t.uint(d, sz0)
	field := func(n int) uint32 { return t.ByteOrder.Uint32(d[sz0+(n-1)*4:]) }
	ff.nameOff = uint64(field(1))
	ff.pcfile = uint64(field(5))
	ff.pcln = uint64(field(6))
	if t.Version >= Go116 {
		ff.cuOffset, ff.hasCU = uint64(field(8)), true
	}
	if t.Version >= Go120 {
		ff.startLine, ff.hasStartLine = int32(field(9)), true
	}
	return ff, nil
}

// Funcs decodes every entry. A bad entry keeps what could be read and lists its problems, and only
// a table that cannot be walked at all fails.
func (t *Table) Funcs() []Func { return t.FirstFuncs(int(t.NFunc)) }

// FirstFuncs decodes the first n entries, or all of them when the table has fewer.
func (t *Table) FirstFuncs(n int) []Func {
	n = max(0, min(n, int(t.NFunc)))
	funcs := make([]Func, n)
	fields := make([]funcFields, n)
	read := make([]bool, n)
	nameOffs := make([]uint64, 0, n)
	for i := range funcs {
		f := &funcs[i]
		pc, funcoff := t.ftEntry(i)
		next, _ := t.ftEntry(i + 1)
		f.Entry = pc
		if next > pc {
			f.End = next
		} else {
			f.Problems = append(f.Problems, fmt.Sprintf("next table entry %#x does not follow the entry %#x", next, pc))
		}
		ff, err := t.readFunc(funcoff)
		if err != nil {
			f.Problems = append(f.Problems, err.Error())
			continue
		}
		fields[i], read[i] = ff, true
		if ff.entry != pc {
			f.Problems = append(f.Problems, fmt.Sprintf("function data entry %#x differs from the table entry", ff.entry))
		}
		if ff.hasStartLine && ff.startLine > 0 {
			f.StartLine = int(ff.startLine)
		}
		nameOffs = append(nameOffs, ff.nameOff)
	}
	names := cstrings(t.funcnametab, nameOffs)
	var fileOffs []uint64
	fileOf := make([]uint64, n)
	hasFile := make([]bool, n)
	for i := range funcs {
		f := &funcs[i]
		if !read[i] {
			continue
		}
		ff := fields[i]
		if s, ok := names[ff.nameOff]; ok {
			f.Name = s
		} else {
			f.Problems = append(f.Problems, fmt.Sprintf("name at %#x is outside the name table or unterminated", ff.nameOff))
		}
		// Linker generated functions such as go:buildid have no line or file table (offset 0).
		if line, ok, err := t.firstValue(ff.pcln); err != nil {
			f.Problems = append(f.Problems, "line table: "+err.Error())
		} else if ok && line > 0 {
			f.EntryLine = int(line)
		}
		fno, ok, err := t.firstValue(ff.pcfile)
		if err != nil {
			f.Problems = append(f.Problems, "file table: "+err.Error())
			continue
		}
		if !ok {
			continue
		}
		if off, ok, err := t.fileOffset(ff, fno); err != nil {
			f.Problems = append(f.Problems, err.Error())
		} else if ok {
			fileOf[i], hasFile[i] = off, true
			fileOffs = append(fileOffs, off)
		}
	}
	filetab := t.filetab
	if t.Version == Go12 {
		filetab = t.data
	}
	files := cstrings(filetab, fileOffs)
	for i := range funcs {
		if !hasFile[i] {
			continue
		}
		if s, ok := files[fileOf[i]]; ok {
			funcs[i].File = s
		} else {
			funcs[i].Problems = append(funcs[i].Problems, fmt.Sprintf("file name at %#x is outside the file table or unterminated", fileOf[i]))
		}
	}
	return funcs
}

// fileOffset maps a file number from the pcfile table to the offset of its name.
func (t *Table) fileOffset(ff funcFields, fno int32) (uint64, bool, error) {
	if t.Version == Go12 {
		if fno <= 0 {
			return 0, false, nil
		}
		if uint64(fno) >= t.NFiles {
			return 0, false, fmt.Errorf("file number %d is outside the file table", fno)
		}
		return uint64(t.ByteOrder.Uint32(t.filetab[4*uint64(fno):])), true, nil
	}
	if fno < 0 || ff.cuOffset == 0xffffffff {
		return 0, false, nil
	}
	idx := (ff.cuOffset + uint64(fno)) * 4
	if idx+4 > uint64(len(t.cutab)) {
		return 0, false, fmt.Errorf("compilation unit entry %d+%d is outside the table", ff.cuOffset, fno)
	}
	off := t.ByteOrder.Uint32(t.cutab[idx:])
	if off == 0xffffffff {
		return 0, false, nil
	}
	return uint64(off), true, nil
}

// firstValue decodes the value a pc-value table gives at the function entry. ok is false when the
// function has no table.
func (t *Table) firstValue(off uint64) (v int32, ok bool, err error) {
	if off == 0 {
		return 0, false, nil
	}
	if off >= uint64(len(t.pctab)) {
		return 0, false, fmt.Errorf("offset %#x is outside the table", off)
	}
	uv, n := uvarint32(t.pctab[off:])
	if n <= 0 {
		return 0, false, errors.New("truncated value")
	}
	if uv == 0 {
		return 0, false, errors.New("empty table")
	}
	// Values start at -1 and the delta is zig-zag encoded, as in debug/gosym step.
	var delta int32
	if uv&1 != 0 {
		delta = int32(^(uv >> 1))
	} else {
		delta = int32(uv >> 1)
	}
	return -1 + delta, true, nil
}

// uvarint32 reads an unsigned varint of at most 5 bytes, as the Go linker writes for pc-value tables.
func uvarint32(b []byte) (uint32, int) {
	var v uint32
	for i := 0; i < 5 && i < len(b); i++ {
		v |= uint32(b[i]&0x7f) << (7 * i)
		if b[i]&0x80 == 0 {
			return v, i + 1
		}
	}
	return 0, -1
}

// cstrings resolves NUL-terminated strings at the given offsets of tab. The offsets are visited in
// ascending order and the search for each terminator resumes from the previous one, so the work is
// linear in the table size however the offsets overlap. Strings longer than MaxNameLen are left out.
func cstrings(tab []byte, offs []uint64) map[uint64]string {
	out, _ := cstringsCounted(tab, offs)
	return out
}

// cstringsCounted is cstrings that also returns how many bytes it searched, for the tests.
func cstringsCounted(tab []byte, offs []uint64) (map[uint64]string, int) {
	out := make(map[uint64]string, len(offs))
	scanned := 0
	if len(offs) == 0 {
		return out, 0
	}
	sorted := append([]uint64(nil), offs...)
	sort.Slice(sorted, func(i, j int) bool { return sorted[i] < sorted[j] })
	s := string(tab)
	nul := -1 // position of the terminator found for the previous offset
	for i, off := range sorted {
		if i > 0 && off == sorted[i-1] {
			continue
		}
		if off >= uint64(len(tab)) {
			break
		}
		start := int(off)
		if nul < start {
			k := bytes.IndexByte(tab[start:], 0)
			if k < 0 {
				scanned += len(tab) - start
				break // no terminator up to the end of the table, for this and every later offset
			}
			scanned += k + 1
			nul = start + k
		}
		if nul-start <= MaxNameLen {
			out[off] = s[start:nul]
		}
	}
	return out, scanned
}
