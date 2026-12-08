package pclntab

import (
	"bytes"
	"encoding/binary"
	"runtime"
	"strings"
	"testing"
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
			g := got[i]
			wantEnd := want.entry + 0x20
			if g.Entry != want.entry || g.End != wantEnd || g.Name != want.name || g.EntryLine != int(want.line) || len(g.Problems) != 0 {
				t.Errorf("%v/%d: function %d = %+v, want %+v", l.v, l.ptr, i, g, want)
			}
			if want.file != "" && g.File != want.file {
				t.Errorf("%v/%d: function %d file %q, want %q", l.v, l.ptr, i, g.File, want.file)
			}
			wantStart := 0
			if l.v >= Go120 {
				wantStart = int(want.startLine)
			}
			if g.StartLine != wantStart {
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
			for _, f := range tab.Funcs() {
				if f.Name == "" && len(f.Problems) == 0 {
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
		got := tab3.Funcs()
		if got[1].Entry != sample[1].entry || got[1].Name != "" || len(got[1].Problems) == 0 {
			t.Errorf("%v/%d: bad function data gave %+v", l.v, l.ptr, got[1])
		}
		if got[2].Name != "" || len(got[2].Problems) == 0 {
			t.Errorf("%v/%d: bad name gave %+v", l.v, l.ptr, got[2])
		}
		if got[0].Name != sample[0].name || got[3].Name != sample[3].name {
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
	got := tab.Funcs()
	if got[0].End != 0 || len(got[0].Problems) == 0 {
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
		func(b []byte) { b[8+4*8+7] = 0xff }, // cutab offset far outside the table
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
		_, scanned := cstringsCounted(tab, offs)
		return scanned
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
		funcs := tab.Funcs()
		if uint64(len(funcs)) != tab.NFunc {
			t.Fatalf("%d functions for a count of %d", len(funcs), tab.NFunc)
		}
		for _, fn := range funcs {
			if len(fn.Name) > MaxNameLen || len(fn.File) > MaxNameLen {
				t.Fatalf("name longer than the limit")
			}
		}
	})
}
