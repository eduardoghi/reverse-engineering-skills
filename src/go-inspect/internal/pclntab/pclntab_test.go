package pclntab

import (
	"bytes"
	"encoding/binary"
	"runtime"
	"strings"
	"testing"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/limits"
)

// fn describes one function of a synthetic table.
type fn struct {
	entry     uint64 // address, or offset from the text start for 1.18+
	name      string
	file      string
	line      int32 // value of the line table at the entry, 0 for no table
	startLine int32
}

// pcvalue encodes a table whose first value is v, valid for size bytes, as the Go linker does.
func pcvalue(v int32, size uint32) []byte {
	delta := v + 1 // values start at -1
	var uv uint32
	if delta < 0 {
		uv = uint32(^delta)<<1 | 1
	} else {
		uv = uint32(delta) << 1
	}
	b := binary.AppendUvarint(nil, uint64(uv))
	b = binary.AppendUvarint(b, uint64(size))
	return append(b, 0)
}

// build writes a table of the given layout. The functions are 0x20 bytes long and in entry order.
func build(v Version, ptr int, funcs []fn) []byte {
	le := binary.LittleEndian
	magic := map[Version]uint32{Go12: magic12, Go116: magic116, Go118: magic118, Go120: magic120}[v]
	putPtr := func(b []byte, x uint64) []byte {
		if ptr == 4 {
			return le.AppendUint32(b, uint32(x))
		}
		return le.AppendUint64(b, x)
	}
	// Names, files and pc-value tables, each in its own buffer. The tables start with one byte so
	// that offset 0 means "no table".
	var names, files bytes.Buffer
	pctab := []byte{0}
	nameOff := make([]uint32, len(funcs))
	fileIdx := map[string]int{}
	var fileOffs []uint32
	lineOff := make([]uint32, len(funcs))
	fileTabOff := make([]uint32, len(funcs))
	for i, f := range funcs {
		nameOff[i] = uint32(names.Len())
		names.WriteString(f.name)
		names.WriteByte(0)
		if _, ok := fileIdx[f.file]; !ok {
			fileIdx[f.file] = len(fileOffs)
			fileOffs = append(fileOffs, uint32(files.Len()))
			files.WriteString(f.file)
			files.WriteByte(0)
		}
		if f.line != 0 {
			lineOff[i] = uint32(len(pctab))
			pctab = append(pctab, pcvalue(f.line, 0x20)...)
		}
		fno := int32(fileIdx[f.file])
		if v == Go12 {
			fno++ // the 1.2 file numbers start at 1
		}
		fileTabOff[i] = uint32(len(pctab))
		pctab = append(pctab, pcvalue(fno, 0x20)...)
	}
	n := len(funcs)
	end := funcs[n-1].entry + 0x20
	fieldSize := ptr
	if v >= Go118 {
		fieldSize = 4
	}
	sz0 := ptr
	if v >= Go118 {
		sz0 = 4
	}
	funcRecord := func(i int, nameBase, pcBase uint32) []byte {
		f := funcs[i]
		var r []byte
		if sz0 == 4 {
			r = le.AppendUint32(r, uint32(f.entry))
		} else {
			r = putPtr(r, f.entry)
		}
		lo, fo := lineOff[i], fileTabOff[i]
		if lo != 0 {
			lo += pcBase
		}
		fo += pcBase
		r = le.AppendUint32(r, nameOff[i]+nameBase)
		r = le.AppendUint32(r, 0)  // args
		r = le.AppendUint32(r, 0)  // deferreturn or frame
		r = le.AppendUint32(r, 0)  // pcsp
		r = le.AppendUint32(r, fo) // pcfile
		r = le.AppendUint32(r, lo) // pcln
		r = le.AppendUint32(r, 0)  // npcdata
		if v >= Go116 {
			r = le.AppendUint32(r, 0) // cuOffset, one unit for every function
		} else {
			r = le.AppendUint32(r, 0) // nfuncdata
		}
		if v >= Go120 {
			r = le.AppendUint32(r, uint32(f.startLine))
		}
		return append(r, 0, 0, 0, 0) // funcID, flag, pad, nfuncdata
	}
	hdr := []byte{0, 0, 0, 0, 0, 0, 1, byte(ptr)}
	le.PutUint32(hdr, magic)
	if v == Go12 {
		// header, nfunc, functab, end, file table offset, then names, files, pc tables and funcs
		data := putPtr(hdr, uint64(n))
		ftOff := len(data)
		ftSize := (2*n + 1) * fieldSize
		base := ftOff + ftSize + 4
		nameBase := uint32(base)
		fileNamesBase := nameBase + uint32(names.Len())
		pcBase := fileNamesBase + uint32(files.Len())
		funcBase := pcBase + uint32(len(pctab))
		var recs [][]byte
		for i := range funcs {
			recs = append(recs, funcRecord(i, nameBase, pcBase))
		}
		off := funcBase
		for i, f := range funcs {
			data = putPtr(data, f.entry)
			data = putPtr(data, uint64(off))
			off += uint32(len(recs[i]))
		}
		data = putPtr(data, end)
		fileTab := off
		data = le.AppendUint32(data, fileTab)
		data = append(data, names.Bytes()...)
		data = append(data, files.Bytes()...)
		data = append(data, pctab...)
		for _, r := range recs {
			data = append(data, r...)
		}
		data = le.AppendUint32(data, uint32(len(fileOffs)+1))
		for _, o := range fileOffs {
			data = le.AppendUint32(data, o+fileNamesBase)
		}
		return data
	}
	nwords := 7
	if v >= Go118 {
		nwords = 8
	}
	cutab := make([]byte, 0, 4*len(fileOffs))
	for _, o := range fileOffs {
		cutab = le.AppendUint32(cutab, o)
	}
	start := len(hdr) + nwords*ptr
	funcnameOff := start
	cuOff := funcnameOff + names.Len()
	fileOff := cuOff + len(cutab)
	pcOff := fileOff + files.Len()
	pclnOff := pcOff + len(pctab)
	words := []uint64{uint64(n), uint64(len(fileOffs))}
	if v >= Go118 {
		words = append(words, 0x1000) // textStart
	}
	words = append(words, uint64(funcnameOff), uint64(cuOff), uint64(fileOff), uint64(pcOff), uint64(pclnOff))
	data := hdr
	for _, w := range words {
		data = putPtr(data, w)
	}
	data = append(data, names.Bytes()...)
	data = append(data, cutab...)
	data = append(data, files.Bytes()...)
	data = append(data, pctab...)
	var recs [][]byte
	for i := range funcs {
		recs = append(recs, funcRecord(i, 0, 0))
	}
	ftSize := (2*n + 1) * fieldSize
	off := uint64(ftSize)
	var ft []byte
	put := func(x uint64) {
		if fieldSize == 4 {
			ft = le.AppendUint32(ft, uint32(x))
		} else {
			ft = putPtr(ft, x)
		}
	}
	for i, f := range funcs {
		put(f.entry)
		put(off)
		off += uint64(len(recs[i]))
	}
	put(end)
	data = append(data, ft...)
	for _, r := range recs {
		data = append(data, r...)
	}
	return data
}

var sample = []fn{
	{0x100, "main.main", "/src/main.go", 12, 11},
	{0x120, "main.(*T).Get", "/src/t.go", 30, 29},
	{0x140, "go:buildid", "", 0, 0},
	{0x160, "example.com/m/pkg.Func[...]", "/src/pkg/f.go", 7, 7},
}

func layouts() []struct {
	v   Version
	ptr int
} {
	return []struct {
		v   Version
		ptr int
	}{{Go12, 8}, {Go12, 4}, {Go116, 8}, {Go116, 4}, {Go118, 8}, {Go118, 4}, {Go120, 8}, {Go120, 4}}
}

func TestLayouts(t *testing.T) {
	for _, l := range layouts() {
		data := build(l.v, l.ptr, sample)
		tab, err := New(data)
		if err != nil {
			t.Fatalf("%v/%d: %v", l.v, l.ptr, err)
		}
		if tab.Version != l.v || int(tab.PtrSize) != l.ptr || tab.NFunc != uint64(len(sample)) {
			t.Fatalf("%v/%d: header %+v", l.v, l.ptr, tab.Header)
		}
		got := tab.Funcs()
		for i, want := range sample {
			g := &got.Funcs[i]
			wantEnd := want.entry + 0x20
			if g.Entry != want.entry || g.End != wantEnd || string(got.Name(g)) != want.name || g.EntryLine != want.line || g.Problems != 0 {
				t.Errorf("%v/%d: function %d = %+v, want %+v", l.v, l.ptr, i, g, want)
			}
			if want.file != "" && string(got.File(g)) != want.file {
				t.Errorf("%v/%d: function %d file %q, want %q", l.v, l.ptr, i, got.File(g), want.file)
			}
			wantStart := 0
			if l.v >= Go120 {
				wantStart = int(want.startLine)
			}
			if int(g.StartLine) != wantStart {
				t.Errorf("%v/%d: function %d start line %d, want %d", l.v, l.ptr, i, g.StartLine, wantStart)
			}
		}
	}
}

// Every prefix of a valid table must be rejected or decoded without a panic.
func TestTruncated(t *testing.T) {
	for _, l := range layouts() {
		data := build(l.v, l.ptr, sample)
		for n := 0; n < len(data); n++ {
			tab, err := New(data[:n:n])
			if err != nil {
				continue
			}
			for _, f := range tab.Funcs().Funcs {
				if !f.HasName && f.Problems == 0 {
					t.Errorf("%v/%d cut at %d: unnamed function without a problem", l.v, l.ptr, n)
				}
			}
		}
	}
}

// A forged function count is rejected before anything is allocated for it.
func TestHugeCount(t *testing.T) {
	for _, l := range layouts() {
		data := build(l.v, l.ptr, sample)
		forged := append([]byte(nil), data...)
		if l.ptr == 4 {
			binary.LittleEndian.PutUint32(forged[8:], 0xffffffff)
		} else {
			binary.LittleEndian.PutUint64(forged[8:], 1<<40)
		}
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		_, err := New(forged)
		runtime.ReadMemStats(&after)
		if err == nil || !strings.Contains(err.Error(), "does not fit") {
			t.Errorf("%v/%d: err = %v", l.v, l.ptr, err)
		}
		if grown := after.TotalAlloc - before.TotalAlloc; grown > 4*uint64(len(data))+1<<16 {
			t.Errorf("%v/%d: rejecting the count allocated %d bytes", l.v, l.ptr, grown)
		}
	}
}

// A function whose data or name lies outside the table keeps its entry and reports the problem,
// and the other functions are unaffected.
func TestBadEntries(t *testing.T) {
	for _, l := range layouts() {
		if l.v == Go12 {
			continue // funcoff and names share one table there, covered by TestTruncated
		}
		data := build(l.v, l.ptr, sample)
		tab, _ := New(data)
		fs := tab.fieldSize
		ftStart := len(data) - len(tab.funcdata)
		// funcoff of function 1 out of range
		bad := append([]byte(nil), data...)
		putField(bad[ftStart+3*fs:], fs, 1<<30)
		// name offset of function 2 out of range
		tab2, _ := New(bad)
		_, off2 := tab2.ftEntry(2)
		sz0 := l.ptr
		if l.v >= Go118 {
			sz0 = 4
		}
		binary.LittleEndian.PutUint32(bad[ftStart+int(off2)+sz0:], 1<<30)
		tab3, err := New(bad)
		if err != nil {
			t.Fatalf("%v/%d: %v", l.v, l.ptr, err)
		}
		l3 := tab3.Funcs()
		got := l3.Funcs
		if got[1].Entry != sample[1].entry || got[1].HasName || got[1].Problems&ProblemRecord == 0 {
			t.Errorf("%v/%d: bad function data gave %+v", l.v, l.ptr, got[1])
		}
		if got[2].HasName || got[2].Problems&ProblemName == 0 {
			t.Errorf("%v/%d: bad name gave %+v", l.v, l.ptr, got[2])
		}
		if string(l3.Name(&got[0])) != sample[0].name || string(l3.Name(&got[3])) != sample[3].name {
			t.Errorf("%v/%d: good functions changed: %+v %+v", l.v, l.ptr, got[0], got[3])
		}
	}
}

func putField(b []byte, size int, v uint64) {
	if size == 4 {
		binary.LittleEndian.PutUint32(b, uint32(v))
	} else {
		binary.LittleEndian.PutUint64(b, v)
	}
}

// Entries out of order leave the end unknown instead of inventing one.
func TestUnorderedEntries(t *testing.T) {
	funcs := append([]fn(nil), sample...)
	data := build(Go120, 8, funcs)
	tab, _ := New(data)
	ftStart := len(data) - len(tab.funcdata)
	binary.LittleEndian.PutUint32(data[ftStart+2*4:], 0x10) // entry of function 1 before function 0
	tab, _ = New(data)
	got := tab.Funcs().Funcs
	if got[0].HasEnd || got[0].Problems&ProblemEnd == 0 {
		t.Errorf("function 0 = %+v", got[0])
	}
}

func TestBadHeader(t *testing.T) {
	data := build(Go120, 8, sample)
	for _, mutate := range []func([]byte){
		func(b []byte) { b[0] = 0 },          // magic
		func(b []byte) { b[4] = 1 },          // padding
		func(b []byte) { b[6] = 3 },          // quantum
		func(b []byte) { b[7] = 2 },          // pointer size
		func(b []byte) { b[8+3*8+7] = 0xff }, // funcnametab offset far outside the table
	} {
		b := append([]byte(nil), data...)
		mutate(b)
		if _, err := New(b); err == nil {
			t.Errorf("mutated header accepted: % x", b[:16])
		}
	}
}

// Names are resolved in time linear in the table, however many offsets point into one long
// unterminated run.
func TestCStringsLinear(t *testing.T) {
	work := func(size int) int {
		tab := bytes.Repeat([]byte{'a'}, size)
		tab[size-1] = 0
		offs := make([]uint64, size/2)
		for i := range offs {
			offs[i] = uint64(i)
		}
		refs := make([]uint32, len(offs))
		for i, o := range offs {
			refs[i] = uint32(o)
		}
		return newStrIndex(tab, refs).work
	}
	small, large := work(1<<12), work(1<<16)
	if large > 20*small {
		t.Errorf("work grew from %d to %d for 16 times the input", small, large)
	}
}

func FuzzNew(f *testing.F) {
	for _, l := range layouts() {
		f.Add(build(l.v, l.ptr, sample))
	}
	f.Fuzz(func(t *testing.T, data []byte) {
		tab, err := New(data)
		if err != nil {
			return
		}
		if tab.NFunc > uint64(len(data)) {
			t.Fatalf("function count %d larger than the table", tab.NFunc)
		}
		l := tab.Funcs()
		if uint64(len(l.Funcs)) != tab.NFunc {
			t.Fatalf("%d functions for a count of %d", len(l.Funcs), tab.NFunc)
		}
		// Every function needs its own record, so the count can't exceed what the bytes hold.
		if tab.NFunc*tab.recordSize > uint64(len(data)) {
			t.Fatalf("%d functions of %d-byte records in a %d-byte table", tab.NFunc, tab.recordSize, len(data))
		}
		if l.TextBytes() > uint64(len(data))*uint64(len(l.Funcs)+1) {
			t.Fatalf("text larger than possible")
		}
		for i := range l.Funcs {
			if len(l.Name(&l.Funcs[i])) > limits.MaxNameLen || len(l.File(&l.Funcs[i])) > limits.MaxNameLen {
				t.Fatalf("name longer than the limit")
			}
		}
	})
}

// A damaged optional subtable leaves the functions with their entries and names. The file table of
// every layout and the pc-value table of the 1.16+ layouts are cut off in turn.
func TestOptionalSubtables(t *testing.T) {
	for _, l := range layouts() {
		data := build(l.v, l.ptr, sample)
		tab, _ := New(data)
		var cases [][]byte
		if l.v == Go12 {
			b := append([]byte(nil), data...)
			binary.LittleEndian.PutUint32(b[tab.firstRecord-4:], 0xfffffff0) // file table offset
			cases = append(cases, b)
		} else {
			first := 2
			if l.v >= Go118 {
				first = 3
			}
			for _, k := range []int{1, 2, 3} { // cutab, filetab, pctab
				b := append([]byte(nil), data...)
				putField(b[8+(first+k)*l.ptr:], l.ptr, 0)
				cases = append(cases, b)
			}
		}
		for n, b := range cases {
			tab, err := New(b)
			if err != nil {
				t.Fatalf("%v/%d case %d: %v", l.v, l.ptr, n, err)
			}
			if len(tab.Warnings) == 0 {
				t.Errorf("%v/%d case %d: no warning", l.v, l.ptr, n)
			}
			got := tab.Funcs()
			for i, want := range sample {
				f := &got.Funcs[i]
				if f.Entry != want.entry || string(got.Name(f)) != want.name || f.HasFile {
					t.Errorf("%v/%d case %d: function %d = %+v %q", l.v, l.ptr, n, i, f, got.Name(f))
				}
			}
		}
	}
}

// A name offset past the end of the name table is refused even when it lands on a NUL-terminated
// string of the next subtable.
func TestNameStaysInItsSubtable(t *testing.T) {
	for _, l := range layouts() {
		if l.v == Go12 {
			continue // one table holds everything in that layout
		}
		data := build(l.v, l.ptr, sample)
		tab, _ := New(data)
		_, off0 := tab.ftEntry(0)
		ftStart := len(data) - len(tab.funcdata)
		sz0 := l.ptr
		if l.v >= Go118 {
			sz0 = 4
		}
		b := append([]byte(nil), data...)
		// The file table follows the compilation units, so this points at a real file name.
		binary.LittleEndian.PutUint32(b[ftStart+int(off0)+sz0:], uint32(len(tab.funcnametab)+len(tab.cutab)))
		tab2, _ := New(b)
		got := tab2.Funcs()
		if f := &got.Funcs[0]; f.HasName || f.Problems&ProblemName == 0 {
			t.Errorf("%v/%d: name read from another subtable: %q", l.v, l.ptr, got.Name(f))
		}
	}
}

// Records that repeat or overlap an earlier one, or sit inside the function table, are not decoded,
// so a forged table can't describe more functions than its bytes hold.
func TestOverlappingRecords(t *testing.T) {
	for _, l := range layouts() {
		data := build(l.v, l.ptr, sample)
		tab, _ := New(data)
		fs := tab.fieldSize
		ftOff := len(data) - len(tab.funcdata) + int(tab.firstRecord) - len(tab.functab)
		if l.v == Go12 {
			ftOff = 8 + l.ptr
		}
		_, off0 := tab.ftEntry(0)
		b := append([]byte(nil), data...)
		putField(b[ftOff+3*fs:], fs, off0) // function 1 reuses the record of function 0
		putField(b[ftOff+5*fs:], fs, 0)    // function 2 points into the function table
		got := MustNew(t, b).Funcs().Funcs
		if got[1].Problems&ProblemOverlap == 0 || got[1].HasName {
			t.Errorf("%v/%d: repeated record decoded: %+v", l.v, l.ptr, got[1])
		}
		if got[2].Problems&(ProblemOverlap|ProblemRecord) == 0 || got[2].HasName {
			t.Errorf("%v/%d: record inside the function table decoded: %+v", l.v, l.ptr, got[2])
		}
		if !got[0].HasName || !got[3].HasName {
			t.Errorf("%v/%d: valid records lost", l.v, l.ptr)
		}
	}
}

// Many functions that name one long string cost one index entry, and the text they would write is
// counted so that the caller can refuse it.
func TestRepeatedName(t *testing.T) {
	long := strings.Repeat("x", 4000)
	funcs := make([]fn, 200)
	for i := range funcs {
		funcs[i] = fn{uint64(0x100 + 0x20*i), long, "/f.go", 1, 1}
	}
	data := build(Go120, 8, funcs)
	tab, _ := New(data)
	// Point every record at the first name.
	ftStart := len(data) - len(tab.funcdata)
	for i := range funcs {
		_, off := tab.ftEntry(i)
		binary.LittleEndian.PutUint32(data[ftStart+int(off)+4:], 0)
	}
	l := MustNew(t, data).Funcs()
	if len(l.names.offs) != 1 {
		t.Errorf("%d index entries for one name", len(l.names.offs))
	}
	if l.TextBytes() < 200*4000 {
		t.Errorf("text bytes %d do not count the repetitions", l.TextBytes())
	}
}

func MustNew(t *testing.T, data []byte) *Table {
	t.Helper()
	tab, err := New(data)
	if err != nil {
		t.Fatal(err)
	}
	return tab
}

// The index keeps lengths, so a string far into a large table is returned whole. The table here is
// small, but the offsets and lengths are those a table past 4 GiB would need to keep apart.
func TestStrIndexLengths(t *testing.T) {
	tab := append(bytes.Repeat([]byte{'a'}, 100), 0)
	tab = append(tab, []byte("name\x00")...)
	s := newStrIndex(tab, []uint32{101, 0, 101})
	if string(s.get(101)) != "name" || len(s.get(0)) != 100 || len(s.offs) != 2 {
		t.Errorf("get(101) = %q, len(get(0)) = %d, %d offsets", s.get(101), len(s.get(0)), len(s.offs))
	}
	long := append(bytes.Repeat([]byte{'b'}, limits.MaxNameLen+1), 0)
	s = newStrIndex(long, []uint32{0})
	if s.get(0) != nil || !s.isTooLong(0) {
		t.Errorf("a name past the limit was returned")
	}
}
