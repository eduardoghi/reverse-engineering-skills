// Package pclntab reads the Go function table (pclntab) of Go 1.2 and later.
//
// The layout follows debug/gosym and runtime/symtab.go of the Go source tree (see LICENSE-Go). This
// package reads the same structures with its own bounds checks instead of calling debug/gosym,
// because debug/gosym trusts the counts in the header (a forged function count reaches a make of
// that size, and running out of memory is not recoverable), drops the whole table when one entry is
// bad, does not expose the header, and has no way to read the fields later stages need.
//
// Every subtable is read inside its own bounds. From Go 1.16 the header gives the offsets of the
// name, compilation unit, file, pc-value and function tables, which the linker writes in that order,
// so each one ends where the next begins. The function table and the function records are required.
// The others only add files and lines, and a damaged one leaves the functions with their names and
// addresses.
package pclntab

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"sort"
	"unsafe"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/limits"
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
	funcnametab []byte
	cutab       []byte
	filetab     []byte
	pctab       []byte
	funcdata    []byte
	functab     []byte
	fieldSize   int
	recordSize  uint64 // fixed part of a function record, which every record needs to itself
	firstRecord uint64 // lowest offset in funcdata where a record may start
	lines       bool   // the pc-value tables are usable
	files       bool   // the compilation unit and file tables are usable as well
	before18    bool   // the file table is one of Go 1.2 to 1.7, whose C code has functions without tables
	// Warnings describes subtables that could not be used.
	Warnings []string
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
	for _, order := range []binary.ByteOrder{binary.LittleEndian, binary.BigEndian} {
		switch order.Uint32(data) {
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
		h.ByteOrder, h.Magic = order, order.Uint32(data)
		break
	}
	if h.Version == 0 {
		return h, ErrMagic
	}
	h.Quantum, h.PtrSize = data[6], data[7]
	return h, nil
}

// New validates the header and the bounds of every subtable of data, which runs from the header to
// the end of the table, or of the region that holds it when the end is unknown.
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
	if t.NFunc, err = word(0); err != nil {
		return nil, err
	}
	sz0 := ps
	nfields := uint64(8) // nameoff, args, deferreturn or frame, pcsp, pcfile, pcln, npcdata, cuOffset or nfuncdata
	if h.Version >= Go118 {
		sz0 = 4
	}
	if h.Version >= Go120 {
		nfields = 9 // startLine
	}
	t.recordSize = uint64(sz0) + 4*nfields
	if h.Version == Go12 {
		t.fieldSize = ps
		t.funcnametab, t.pctab, t.funcdata = data, data, data
		if 8+ps > len(data) {
			return nil, errors.New("function table is past the end of the table")
		}
		if err := t.sizeFunctab(uint64(8 + ps)); err != nil {
			return nil, err
		}
		t.lines = true
		t.go12Files()
		return t, nil
	}
	t.fieldSize = ps
	first := 2 // offsets start at header word 2 (1.16) or 3 (1.18+, after textStart)
	if h.Version >= Go118 {
		t.fieldSize = 4
		first = 3
		if t.TextStart, err = word(2); err != nil {
			return nil, err
		}
	}
	if t.NFiles, err = word(1); err != nil {
		return nil, err
	}
	names := []string{"funcnametab", "cutab", "filetab", "pctab", "pclntable"}
	var offs [5]uint64
	for k := range offs {
		if offs[k], err = word(first + k); err != nil {
			return nil, err
		}
	}
	hdrEnd := uint64(8 + (first+5)*ps)
	n := uint64(len(data))
	if offs[0] < hdrEnd || offs[0] >= offs[4] || offs[4] >= n {
		return nil, fmt.Errorf("funcnametab at %#x and pclntable at %#x are not in order inside the table (%d bytes)", offs[0], offs[4], n)
	}
	// An optional subtable is usable when its offset falls between the previous usable one and the
	// function table. Each subtable ends where the next usable one starts.
	valid := [5]bool{true, false, false, false, true}
	prev := offs[0]
	for k := 1; k < 4; k++ {
		if offs[k] > prev && offs[k] < offs[4] {
			valid[k], prev = true, offs[k]
		} else {
			t.Warnings = append(t.Warnings, fmt.Sprintf("%s offset %#x is out of order or outside the table, so it is not used", names[k], offs[k]))
		}
	}
	bound := func(k int) []byte {
		end := offs[4]
		for j := k + 1; j < 5; j++ {
			if valid[j] {
				end = offs[j]
				break
			}
		}
		return data[offs[k]:end]
	}
	t.funcnametab = bound(0)
	if valid[1] {
		t.cutab = bound(1)
	}
	if valid[2] {
		t.filetab = bound(2)
	}
	if valid[3] {
		t.pctab = bound(3)
	}
	t.funcdata = data[offs[4]:]
	if err := t.sizeFunctab(0); err != nil {
		return nil, err
	}
	t.lines = valid[3]
	t.files = valid[1] && valid[2] && valid[3]
	if !t.lines {
		t.Warnings = append(t.Warnings, "without the pc-value tables, no function has a file or line")
	} else if !t.files {
		t.Warnings = append(t.Warnings, "without the compilation unit and file tables, no function has a file")
	}
	return t, nil
}

// sizeFunctab bounds the function count by what the table can hold, before anything is allocated
// for it. Each function needs a pair of functab fields and a record of its own (the linker writes
// the records one after another, which the reader enforces), so n functions take at least
// (2n+1) fields and n records. start is the offset of the functab inside funcdata.
func (t *Table) sizeFunctab(start uint64) error {
	fs := uint64(t.fieldSize)
	if start > uint64(len(t.funcdata)) || uint64(len(t.funcdata))-start < fs {
		return errors.New("function table is past the end of the table")
	}
	avail := uint64(len(t.funcdata)) - start
	maxFuncs := (avail - fs) / (2*fs + t.recordSize)
	if t.NFunc == 0 || t.NFunc > maxFuncs {
		return fmt.Errorf("function count %d does not fit in the %d bytes of the function table", t.NFunc, avail)
	}
	size := (2*t.NFunc + 1) * fs
	t.functab = t.funcdata[start : start+size]
	t.firstRecord = start + size
	return nil
}

// go12Files locates the file table of the 1.2 layout, which follows the function table as an
// offset to a count and one offset per file. A damaged one leaves the functions without files.
func (t *Table) go12Files() {
	end := t.firstRecord
	data := t.data
	if end+4 > uint64(len(data)) {
		t.Warnings = append(t.Warnings, "1.2 file table offset is past the end of the table, so files are not read")
		return
	}
	t.firstRecord = end + 4
	fileoff := uint64(t.ByteOrder.Uint32(data[end:]))
	if fileoff+4 > uint64(len(data)) {
		t.Warnings = append(t.Warnings, fmt.Sprintf("1.2 file table at %#x is outside the table, so files are not read", fileoff))
		return
	}
	n := uint64(t.ByteOrder.Uint32(data[fileoff:]))
	if n*4 > uint64(len(data))-fileoff {
		t.Warnings = append(t.Warnings, fmt.Sprintf("1.2 file table of %d entries is past the end of the table, so files are not read", n))
		return
	}
	t.NFiles = n
	entries := n
	if t.hasEntry(fileoff, n) {
		entries++
		t.before18 = true
	}
	t.filetab = data[fileoff : fileoff+entries*4]
	t.files = true
}

// hasEntry reports whether the file table at off has an entry n. Go 1.2 to 1.7 give the number of
// files as the count, so their table goes from entry 0 to entry n, and later releases count entry 0
// as well. The names follow the table, so it has the entry when every name starts after it.
func (t *Table) hasEntry(off, n uint64) bool {
	end := off + (n+1)*4
	if n == 0 || end > uint64(len(t.data)) {
		return false
	}
	for i := uint64(1); i <= n; i++ {
		if name := uint64(t.ByteOrder.Uint32(t.data[off+4*i:])); name < end || name >= uint64(len(t.data)) {
			return false
		}
	}
	return true
}

// Data returns the bytes the table was read from.
func (t *Table) Data() []byte { return t.data }

// EntriesAreOffsets reports whether Func.Entry and End are relative to the start of the text.
func (t *Table) EntriesAreOffsets() bool { return t.Version >= Go118 }

// Problem is a set of things that went wrong while decoding one function.
type Problem uint16

const (
	ProblemEnd      Problem = 1 << iota // the next entry does not follow this one
	ProblemRecord                       // the function record is outside the table
	ProblemOverlap                      // the record overlaps the previous one or the function table
	ProblemEntry                        // the record's entry differs from the table entry
	ProblemName                         // the name is outside the name table or unterminated
	ProblemNameLong                     // the name is longer than limits.MaxNameLen
	ProblemLines                        // the line table is unreadable
	ProblemFiles                        // the file table is unreadable for this function
	ProblemFileName                     // the file name is outside the file table, unterminated or too long
)

// StructuralProblems are the problems that say a record does not belong to a sound table: the
// function table, the record or the name it points at is wrong. The others only take away optional
// information (the end, lines and files), and a table is identified by the first kind alone.
const StructuralProblems = ProblemRecord | ProblemOverlap | ProblemEntry | ProblemName | ProblemNameLong

var problemText = []string{
	"the next table entry does not follow this one, so the end is unknown",
	"function record outside the table",
	"function record overlaps the previous one or the function table",
	"function record entry differs from the table entry",
	"name outside the name table or unterminated",
	"name longer than the limit",
	"line table unreadable",
	"file table unreadable",
	"file name outside the file table, unterminated or too long",
}

// Messages describes the problems, in a fixed order.
func (p Problem) Messages() []string {
	var out []string
	for i, text := range problemText {
		if p&(1<<i) != 0 {
			out = append(out, text)
		}
	}
	return out
}

// Func is one entry of the table. Names and files are offsets into the table, read with
// Listing.Name and Listing.File, so a listing costs a fixed amount of memory per function.
type Func struct {
	// Entry and End are addresses for the 1.2 and 1.16 layouts and offsets from the start of the
	// text for 1.18 and later. End is the next larger entry in the table (the last one uses the
	// end PC that closes the table), so it includes any padding after the code.
	Entry, End       uint64
	HasEnd           bool
	HasName, HasFile bool
	nameOff, fileOff uint32
	EntryLine        int32 // line of the entry instruction, 0 when unknown
	StartLine        int32 // line of the func keyword, recorded from Go 1.20 on, 0 when absent
	Problems         Problem
}

// Listing is the decoded table.
type Listing struct {
	Funcs []Func
	names strIndex
	files strIndex
}

// Name returns the name of f, nil when it has none. The bytes belong to the table.
func (l *Listing) Name(f *Func) []byte {
	if !f.HasName {
		return nil
	}
	return l.names.get(f.nameOff)
}

// File returns the source file of f's entry, nil when unknown.
func (l *Listing) File(f *Func) []byte {
	if !f.HasFile {
		return nil
	}
	return l.files.get(f.fileOff)
}

// TextBytes is the number of bytes of names and file names a listing writes.
func (l *Listing) TextBytes() uint64 {
	var n uint64
	for i := range l.Funcs {
		n += uint64(len(l.Name(&l.Funcs[i])) + len(l.File(&l.Funcs[i])))
	}
	return n
}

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

// ListingCost is an upper bound on what FirstFuncs(n) takes, for the caller to reserve before the
// call. memory counts the records (Func), the offsets collected for names and files, the two indexes
// built from them (a sorted copy of the offsets and a length per offset), plus a margin per function
// and a constant for the listing itself and the sorting. work counts the records and pc-value entries
// read, the sorting of the offsets, and the name and file tables, which the terminator searches
// examine at most once. TestListingCostCoversAllocations checks the memory bound against what
// decoding the fixtures allocates.
func (t *Table) ListingCost(n int) (memory, work uint64) {
	n = max(0, min(n, int(t.NFunc)))
	k := uint64(n)
	memory = k*uint64(unsafe.Sizeof(Func{})+2*4+2*(4+4)+16) + 4096
	files := len(t.filetab)
	if t.Version == Go12 {
		files = len(t.data)
	}
	work = k*(t.recordSize+uint64(4*t.fieldSize)+64) + uint64(len(t.funcnametab)+files)
	return memory, work
}

// Funcs decodes every entry. A bad entry keeps what could be read and lists its problems.
func (t *Table) Funcs() *Listing { return t.FirstFuncs(int(t.NFunc)) }

// FirstFuncs decodes the first n entries, or all of them when the table has fewer.
func (t *Table) FirstFuncs(n int) *Listing {
	n = max(0, min(n, int(t.NFunc)))
	l := &Listing{Funcs: make([]Func, n)}
	nameOffs := make([]uint32, 0, n)
	fileOffs := make([]uint32, 0, n)
	sz0 := int(t.PtrSize)
	if t.Version >= Go118 {
		sz0 = 4
	}
	next := t.firstRecord // records must follow the function table and each other
	for i := range l.Funcs {
		f := &l.Funcs[i]
		pc, funcoff := t.ftEntry(i)
		nextPC, _ := t.ftEntry(i + 1)
		f.Entry = pc
		if nextPC > pc {
			f.End, f.HasEnd = nextPC, true
		} else if nextPC < pc || i == int(t.NFunc)-1 && !t.before18 {
			// C code can close the table of Go 1.2 to 1.7 with a function of size 0.
			f.Problems |= ProblemEnd
		}
		switch {
		case funcoff >= uint64(len(t.funcdata)) || t.recordSize > uint64(len(t.funcdata))-funcoff:
			f.Problems |= ProblemRecord
			continue
		case funcoff < next:
			f.Problems |= ProblemOverlap
			continue
		}
		next = funcoff + t.recordSize
		d := t.funcdata[funcoff:]
		field := func(k int) uint32 { return t.ByteOrder.Uint32(d[sz0+(k-1)*4:]) }
		if t.uint(d, sz0) != pc {
			f.Problems |= ProblemEntry
		}
		if off := uint64(field(1)); off < uint64(len(t.funcnametab)) {
			f.nameOff, f.HasName = uint32(off), true
			nameOffs = append(nameOffs, uint32(off))
		} else {
			f.Problems |= ProblemName
		}
		if t.Version >= Go120 {
			if v := int32(field(9)); v > 0 {
				f.StartLine = v
			}
		}
		// Go 1.2 to 1.15 write the tables of a function one after another, so pcsp, pcfile and pcln
		// that start at one place have no bytes, and what is there belongs to something else. Go 1.2
		// to 1.4 leave C code like that, and from Go 1.8 on it is damage. Offset 0 is for no table.
		if !t.lines {
			continue
		}
		if t.Version == Go12 && field(6) != 0 && field(4) == field(6) && field(5) == field(6) {
			if !t.before18 {
				f.Problems |= ProblemLines | ProblemFiles
			}
			continue
		}
		// Linker generated functions such as go:buildid have no line or file table (offset 0).
		if line, ok, err := t.firstValue(uint64(field(6))); err != nil {
			f.Problems |= ProblemLines
		} else if ok && line > 0 {
			f.EntryLine = line
		}
		if !t.files {
			continue
		}
		var cu uint64
		if t.Version >= Go116 {
			cu = uint64(field(8))
		}
		fno, ok, err := t.firstValue(uint64(field(5)))
		if err != nil {
			f.Problems |= ProblemFiles
			continue
		}
		if !ok {
			continue
		}
		if off, ok, err := t.fileOffset(cu, fno); err != nil {
			f.Problems |= ProblemFiles
		} else if ok {
			f.fileOff, f.HasFile = off, true
			fileOffs = append(fileOffs, off)
		}
	}
	// Names of C code for the same address, which race builds have, end where the last of them ends.
	for i := n - 2; i >= 0; i-- {
		if f, next := &l.Funcs[i], &l.Funcs[i+1]; f.Entry == next.Entry {
			f.End, f.HasEnd = next.End, next.HasEnd
			f.Problems |= next.Problems & ProblemEnd
		}
	}
	filetab := t.filetab
	if t.Version == Go12 {
		filetab = t.data
	}
	l.names = newStrIndex(t.funcnametab, nameOffs)
	l.files = newStrIndex(filetab, fileOffs)
	for i := range l.Funcs {
		f := &l.Funcs[i]
		if f.HasName && !l.names.ok(f.nameOff) {
			f.HasName = false
			if l.names.isTooLong(f.nameOff) {
				f.Problems |= ProblemNameLong
			} else {
				f.Problems |= ProblemName
			}
		}
		if f.HasFile && !l.files.ok(f.fileOff) {
			f.HasFile = false
			f.Problems |= ProblemFileName
		}
	}
	return l
}

// fileOffset maps a file number from the pcfile table to the offset of its name.
func (t *Table) fileOffset(cu uint64, fno int32) (uint32, bool, error) {
	if t.Version == Go12 {
		if fno <= 0 {
			return 0, false, nil
		}
		if 4*uint64(fno) >= uint64(len(t.filetab)) {
			return 0, false, fmt.Errorf("file number %d is outside the file table", fno)
		}
		return t.ByteOrder.Uint32(t.filetab[4*uint64(fno):]), true, nil
	}
	if fno < 0 || cu == 0xffffffff {
		return 0, false, nil
	}
	idx := (cu + uint64(fno)) * 4
	if idx+4 > uint64(len(t.cutab)) {
		return 0, false, fmt.Errorf("compilation unit entry %d+%d is outside the table", cu, fno)
	}
	off := t.ByteOrder.Uint32(t.cutab[idx:])
	if off == 0xffffffff {
		return 0, false, nil
	}
	return off, true, nil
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
	// A first delta of 0 gives the value -1, for none, which C code has in Go 1.2 to 1.4.
	if uv == 0 && !t.before18 {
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

// strIndex holds where each referenced NUL-terminated string of a table ends.
type strIndex struct {
	tab  []byte
	offs []uint32 // sorted, unique
	lens []uint32 // length of the string at offs[i] (at most MaxNameLen), or unterminated or tooLong
	work int      // bytes searched while building, for the tests
}

const (
	unterminated = ^uint32(0)
	tooLong      = ^uint32(0) - 1
)

// newStrIndex finds the terminator of every referenced string. The offsets are visited in ascending
// order and the search for each terminator resumes from the previous one, so the work is linear in
// the table size however the offsets overlap, and the memory is two words per distinct offset.
func newStrIndex(tab []byte, refs []uint32) strIndex {
	offs := append([]uint32(nil), refs...)
	sort.Slice(offs, func(i, j int) bool { return offs[i] < offs[j] })
	uniq := offs[:0]
	for i, o := range offs {
		if i == 0 || o != offs[i-1] {
			uniq = append(uniq, o)
		}
	}
	s := strIndex{tab: tab, offs: uniq, lens: make([]uint32, len(uniq))}
	nul := -1 // terminator found for the previous offset
	for i, off := range uniq {
		start := int(off)
		if start >= len(tab) {
			s.lens[i] = unterminated
			continue
		}
		if nul < start {
			k := bytes.IndexByte(tab[start:], 0)
			if k < 0 {
				s.work += len(tab) - start
				for j := i; j < len(uniq); j++ {
					s.lens[j] = unterminated // and so is every later offset
				}
				break
			}
			s.work += k + 1
			nul = start + k
		}
		// A length, not the end, so that tables larger than 4 GiB can't truncate it.
		if nul-start > limits.MaxNameLen {
			s.lens[i] = tooLong
		} else {
			s.lens[i] = uint32(nul - start)
		}
	}
	return s
}

func (s *strIndex) find(off uint32) int {
	i := sort.Search(len(s.offs), func(i int) bool { return s.offs[i] >= off })
	if i < len(s.offs) && s.offs[i] == off {
		return i
	}
	return -1
}

func (s *strIndex) ok(off uint32) bool {
	i := s.find(off)
	return i >= 0 && s.lens[i] < tooLong
}

func (s *strIndex) isTooLong(off uint32) bool {
	i := s.find(off)
	return i >= 0 && s.lens[i] == tooLong
}

func (s *strIndex) get(off uint32) []byte {
	i := s.find(off)
	if i < 0 || s.lens[i] >= tooLong {
		return nil
	}
	return s.tab[off : uint64(off)+uint64(s.lens[i])]
}
