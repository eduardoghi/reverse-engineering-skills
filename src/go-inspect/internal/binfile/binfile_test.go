package binfile

import (
	"bytes"
	"testing"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/fixtures"
)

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
		f, err := Open(bytes.NewReader(b), int64(len(b)))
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
		g, err := Open(bytes.NewReader(b[:cut]), int64(cut))
		if err != nil {
			continue // a format whose headers sit at the end of the file
		}
		tail, err := g.RegionTail(last.VA, MaxRead)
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
		if _, err := Open(bytes.NewReader(b), int64(len(b))); err == nil {
			t.Errorf("%q accepted", b)
		}
	}
}

func FuzzOpen(f *testing.F) {
	for _, b := range fixtureFiles(f) {
		f.Add(b[:min(len(b), 8192)])
	}
	f.Fuzz(func(t *testing.T, b []byte) {
		file, err := Open(bytes.NewReader(b), int64(len(b)))
		if err != nil {
			return
		}
		for _, r := range file.Regions {
			if tail, err := file.RegionTail(r.VA, MaxRead); err == nil && uint64(len(tail)) > uint64(len(b)) {
				t.Fatalf("region tail of %d bytes from a %d-byte file", len(tail), len(b))
			}
		}
	})
}
