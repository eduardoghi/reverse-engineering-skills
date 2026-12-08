package binfile

import (
	"bytes"
	"debug/macho"
	"encoding/binary"
	"strings"
	"testing"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/limits"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/fixtures"
)

func budgetFor(n int) *limits.Budget { return limits.NewBudget(uint64(n)) }

func fixtureFiles(t testing.TB) map[string][]byte {
	t.Helper()
	m, err := fixtures.Load()
	if err != nil {
		t.Fatal(err)
	}
	out := map[string][]byte{}
	for _, name := range m.Names() {
		b, err := fixtures.Bytes(name)
		if err != nil {
			t.Fatal(err)
		}
		out[name] = b
	}
	return out
}

// Addresses map to offsets inside the file and reads stop at the end of the file even when a header
// declares more bytes than the file has.
func TestBoundedReads(t *testing.T) {
	for name, b := range fixtureFiles(t) {
		f, err := Open(bytes.NewReader(b), int64(len(b)), budgetFor(len(b)))
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		for _, r := range f.Regions {
			if r.FileSize == 0 {
				continue
			}
			off, ok := f.Offset(r.VA)
			if !ok || off != r.Offset {
				t.Errorf("%s: region %s at %#x maps to %#x, %v", name, r.Name, r.VA, off, ok)
			}
			if _, err := f.ReadVA(r.VA, r.FileSize+1); err == nil {
				t.Errorf("%s: read past the file-backed part of %s accepted", name, r.Name)
			}
		}
		if _, ok := f.Offset(0xffff_ffff_ffff_fff0); ok {
			t.Errorf("%s: an address outside every region mapped to an offset", name)
		}
		if _, err := f.ReadAt(uint64(len(b))-1, 2); err == nil {
			t.Errorf("%s: read past the end of the file accepted", name)
		}
		// Cut the file in the middle of its last region. The headers still declare the full size.
		last := f.Regions[len(f.Regions)-1]
		for _, r := range f.Regions {
			if r.FileSize > 0 && r.Offset+r.FileSize > last.Offset+last.FileSize {
				last = r
			}
		}
		cut := int(last.Offset + last.FileSize/2)
		if cut <= 0 || cut >= len(b) {
			continue
		}
		g, err := Open(bytes.NewReader(b[:cut]), int64(cut), budgetFor(cut))
		if err != nil {
			continue // a format whose headers sit at the end of the file
		}
		tail, err := g.ReadRegion(last, last.VA, ^uint64(0))
		if err == nil && uint64(len(tail)) > uint64(cut)-last.Offset {
			t.Errorf("%s: region tail of %d bytes from a file cut at %d", name, len(tail), cut)
		}
	}
}

func TestGhidraImageBase(t *testing.T) {
	cases := []struct {
		f    File
		want uint64
	}{
		{File{Format: "elf", PtrSize: 8, ImageBase: 0}, 0x100000},
		{File{Format: "elf", PtrSize: 4, ImageBase: 0}, 0x10000},
		{File{Format: "elf", PtrSize: 8, ImageBase: 0x400000}, 0x400000},
		{File{Format: "pe", PtrSize: 8, ImageBase: 0}, 0},
		{File{Format: "macho", PtrSize: 8, ImageBase: 0x100000000}, 0x100000000},
	}
	for _, c := range cases {
		if got := c.f.GhidraImageBase(); got != c.want {
			t.Errorf("%s/%d base %#x: %#x, want %#x", c.f.Format, c.f.PtrSize, c.f.ImageBase, got, c.want)
		}
	}
}

func TestNotAnExecutable(t *testing.T) {
	for _, b := range [][]byte{nil, []byte("MZ"), []byte("\x7fELF"), []byte("hello world"), {0xca, 0xfe, 0xba, 0xbe, 0, 0, 0, 1}} {
		if _, err := Open(bytes.NewReader(b), int64(len(b)), budgetFor(len(b))); err == nil {
			t.Errorf("%q accepted", b)
		}
	}
}

func FuzzOpen(f *testing.F) {
	for _, b := range fixtureFiles(f) {
		f.Add(b[:min(len(b), 8192)])
	}
	f.Fuzz(func(t *testing.T, b []byte) {
		file, err := Open(bytes.NewReader(b), int64(len(b)), budgetFor(len(b)))
		if err != nil {
			return
		}
		for _, r := range file.Regions {
			if tail, err := file.ReadRegion(r, r.VA, ^uint64(0)); err == nil && uint64(len(tail)) > uint64(len(b)) {
				t.Fatalf("region tail of %d bytes from a %d-byte file", len(tail), len(b))
			}
		}
	})
}

// Every read of the parsers goes through the budget, so a budget smaller than the headers stops them.
func TestBudgetCoversTheParsers(t *testing.T) {
	for name, b := range fixtureFiles(t) {
		small := limits.NewBudgetOf(256, 1<<30)
		if _, err := Open(bytes.NewReader(b), int64(len(b)), small); err == nil {
			t.Errorf("%s: opened within 256 bytes", name)
		}
		if small.MemoryUsed() > 256 {
			t.Errorf("%s: %d bytes read for a budget of 256", name, small.MemoryUsed())
		}
		full := budgetFor(len(b))
		f, err := Open(bytes.NewReader(b), int64(len(b)), full)
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		if full.MemoryUsed() == 0 || full.MemoryUsed() > uint64(len(b)) {
			t.Errorf("%s: opening read %d bytes of a %d-byte file", name, full.MemoryUsed(), len(b))
		}
		_ = f
	}
}

// debug/pe allocates each relocation table from its declared count before reading it, so tables
// that don't fit in the file are refused before it runs.
func TestPERelocationsChecked(t *testing.T) {
	b := append([]byte(nil), fixtureFiles(t)["go1.27.4-windows-amd64-strip.exe"]...)
	peOff := binary.LittleEndian.Uint32(b[0x3c:])
	optSize := binary.LittleEndian.Uint16(b[peOff+20:])
	nsect := binary.LittleEndian.Uint16(b[peOff+6:])
	table := peOff + 24 + uint32(optSize)
	for i := uint32(0); i < uint32(nsect); i++ {
		s := table + 40*i
		binary.LittleEndian.PutUint32(b[s+24:], 0x400)  // every section shares one table
		binary.LittleEndian.PutUint16(b[s+32:], 0xffff) // of the largest size
	}
	budget := budgetFor(len(b))
	if _, err := Open(bytes.NewReader(b), int64(len(b)), budget); err == nil || !strings.Contains(err.Error(), "relocation") {
		t.Fatalf("err = %v", err)
	}
	if budget.MemoryUsed() > 1<<16 {
		t.Errorf("%d bytes read before refusing", budget.MemoryUsed())
	}
}

// Regions are sorted, regions that overlap an earlier one are dropped, and so are regions whose
// range wraps around the address space.
func TestSanitizeRegions(t *testing.T) {
	f := &File{size: 0x3000, Regions: []Region{
		{Name: "b", VA: 0x2000, Size: 0x1000, Offset: 0x1000, FileSize: 0x1000},
		{Name: "a", VA: 0x1000, Size: 0x1000, Offset: 0, FileSize: 0x1000},
		{Name: "overlap", VA: 0x1800, Size: 0x1000, Offset: 0, FileSize: 0x1000},
		{Name: "wrap", VA: ^uint64(0) - 0x10, Size: 0x100, Offset: 0, FileSize: 0x100},
		{Name: "past", VA: 0x5000, Size: 0x1000, Offset: 0x2800, FileSize: 0x1000},
		{Name: "empty", VA: 0x9000, Size: 0, Offset: 0, FileSize: 0x100},
	}}
	f.sanitize()
	var names []string
	for _, r := range f.Regions {
		names = append(names, r.Name)
	}
	if strings.Join(names, ",") != "a,b,past" || f.Regions[2].FileSize != 0x800 {
		t.Errorf("regions %v, last file size %#x", names, f.Regions[2].FileSize)
	}
	if len(f.Warnings) != 2 {
		t.Errorf("warnings %v", f.Warnings)
	}
	if r, ok := f.RegionAt(0x2fff); !ok || r.Name != "b" {
		t.Errorf("RegionAt(0x2fff) = %v %v", r.Name, ok)
	}
	if _, ok := f.RegionAt(0x3000); ok {
		t.Errorf("RegionAt past the regions succeeded")
	}
}

// A single read can't pass MaxRead, whatever the budget left.
func TestReadCap(t *testing.T) {
	b := limits.NewBudgetOf(4*limits.MaxRead, 1)
	if err := b.Read(limits.MaxRead + 1); err == nil {
		t.Fatal("a read past MaxRead was allowed")
	}
	if b.MemoryUsed() != 0 {
		t.Errorf("a refused read was charged")
	}
}

// The name lookups of debug/elf are charged as work before it runs, so a tiny work budget stops it.
func TestSectionNameWorkCharged(t *testing.T) {
	b := fixtureFiles(t)["go1.27.4-linux-amd64-pie-strip"]
	if _, err := Open(bytes.NewReader(b), int64(len(b)), limits.NewBudgetOf(1<<30, 16)); err == nil || !strings.Contains(err.Error(), "work") {
		t.Fatalf("err = %v", err)
	}
}

// debug/macho never sees the symbol records, which go-inspect reads itself.
func TestMachOSymbolsHidden(t *testing.T) {
	src := fixtureFiles(t)["go1.27.4-darwin-arm64-strip"]
	plain, err := macho.NewFile(bytes.NewReader(src))
	if err != nil || plain.Symtab == nil || len(plain.Symtab.Syms) == 0 {
		t.Fatalf("the fixture should have symbols: %v", err)
	}
	f := &File{r: bytes.NewReader(src), size: uint64(len(src)), budget: budgetFor(len(src)), Symbols: map[string]Symbol{}}
	view, err := f.machoView()
	if err != nil {
		t.Fatal(err)
	}
	hidden, err := macho.NewFile(view)
	if err != nil {
		t.Fatal(err)
	}
	if hidden.Symtab != nil && len(hidden.Symtab.Syms) != 0 {
		t.Errorf("debug/macho saw %d symbols", len(hidden.Symtab.Syms))
	}
	if len(hidden.Sections) != len(plain.Sections) {
		t.Errorf("hiding the symbols changed the sections")
	}
}

// A second LC_SYMTAB could carry symbols past the one that is hidden, so it is refused.
func TestMachOSecondSymtab(t *testing.T) {
	src := append([]byte(nil), fixtureFiles(t)["go1.27.4-darwin-arm64-strip"]...)
	order := binary.LittleEndian
	ncmds, sizeofcmds := order.Uint32(src[16:]), order.Uint32(src[20:])
	// Turn the first load command after LC_SYMTAB into a copy of it.
	var symtab []byte
	for i, off := uint32(0), uint32(32); i < ncmds; i++ {
		cmd, size := order.Uint32(src[off:]), order.Uint32(src[off+4:])
		if symtab != nil && size >= uint32(len(symtab)) {
			copy(src[off:], symtab)
			order.PutUint32(src[off+4:], size)
			break
		}
		if cmd == uint32(macho.LoadCmdSymtab) {
			symtab = append([]byte(nil), src[off:off+24]...)
		}
		off += size
		if off >= 32+sizeofcmds {
			t.Fatal("no command to replace")
		}
	}
	_, err := Open(bytes.NewReader(src), int64(len(src)), budgetFor(len(src)))
	if err == nil || !strings.Contains(err.Error(), "more than one LC_SYMTAB") {
		t.Fatalf("err = %v", err)
	}
}

// A second LC_DYSYMTAB is refused like a second LC_SYMTAB (the review's duplicate-dysymtab).
func TestMachOSecondDysymtab(t *testing.T) {
	src := append([]byte(nil), fixtureFiles(t)["go1.27.4-darwin-arm64-strip"]...)
	order := binary.LittleEndian
	ncmds := order.Uint32(src[16:])
	type command struct{ off, cmd, size uint32 }
	var cmds []command
	for i, off := uint32(0), uint32(32); i < ncmds; i++ {
		c := command{off, order.Uint32(src[off:]), order.Uint32(src[off+4:])}
		cmds = append(cmds, c)
		off += c.size
	}
	var dysym []byte
	for _, c := range cmds {
		if c.cmd == uint32(macho.LoadCmdDysymtab) {
			dysym = append([]byte(nil), src[c.off:c.off+80]...)
		}
	}
	if dysym == nil {
		t.Fatal("no LC_DYSYMTAB")
	}
	replaced := false
	for _, c := range cmds {
		if c.cmd != uint32(macho.LoadCmdDysymtab) && c.cmd != uint32(macho.LoadCmdSymtab) && c.size >= 80 {
			copy(src[c.off:], dysym)
			order.PutUint32(src[c.off+4:], c.size)
			replaced = true
			break
		}
	}
	if !replaced {
		t.Fatal("no command to replace")
	}
	_, err := Open(bytes.NewReader(src), int64(len(src)), budgetFor(len(src)))
	if err == nil || !strings.Contains(err.Error(), "more than one LC_DYSYMTAB") {
		t.Fatalf("err = %v", err)
	}
}
