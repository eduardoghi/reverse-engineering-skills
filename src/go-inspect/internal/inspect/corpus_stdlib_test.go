//go:build corpus

package inspect

import (
	"debug/buildinfo"
	"debug/elf"
	"debug/macho"
	"debug/pe"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/binfile"
)

// The build information and the symbols go-inspect reads directly match what debug/buildinfo and
// the full symbol tables of debug/elf, debug/pe and debug/macho give, on every file of the corpus.
//
//	go test -tags corpus ./internal/inspect -run CorpusStdlib -corpus DIR
func TestCorpusStdlibMatches(t *testing.T) {
	if *corpus == "" {
		t.Fatal("-corpus is required")
	}
	files, withInfo, withSyms := 0, 0, 0
	filepath.WalkDir(*corpus, func(path string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return err
		}
		f, err := os.Open(path)
		if err != nil {
			return err
		}
		defer f.Close()
		st, _ := f.Stat()
		res, err := Analyze(f, st.Size())
		if err != nil {
			t.Errorf("%s: %v", path, err)
			return nil
		}
		files++
		want, werr := buildinfo.Read(f)
		switch {
		case (werr == nil) != (res.BuildInfo != nil):
			t.Errorf("%s: debug/buildinfo %v, go-inspect %s", path, werr, res.BuildError)
		case werr == nil && want.String() != res.BuildInfo.String():
			t.Errorf("%s: build information differs", path)
		case werr == nil:
			withInfo++
		}
		syms := stdlibSymbols(f)
		for _, name := range []string{"runtime.text", "runtime.pclntab", "runtime.epclntab", "runtime.buildVersion", "runtime.firstmoduledata"} {
			if got, ok := res.File.Symbols[name]; ok != (syms[name] != 0) || got.VA != syms[name] {
				t.Errorf("%s: %s go-inspect %#x (%v), standard library %#x", path, name, got.VA, ok, syms[name])
			}
		}
		if len(syms) > 0 {
			withSyms++
		}
		return nil
	})
	t.Logf("%d files, %d with build information, %d with symbols, compared with the standard library", files, withInfo, withSyms)
}

// stdlibSymbols reads the wanted symbols with the full symbol APIs of the standard library.
func stdlibSymbols(f *os.File) map[string]uint64 {
	out := map[string]uint64{}
	if e, err := elf.NewFile(f); err == nil {
		syms, _ := e.Symbols()
		for _, s := range syms {
			if binfile.WantSymbol(s.Name) {
				out[s.Name] = s.Value
			}
		}
		return out
	}
	if p, err := pe.NewFile(f); err == nil {
		var base uint64
		switch oh := p.OptionalHeader.(type) {
		case *pe.OptionalHeader32:
			base = uint64(oh.ImageBase)
		case *pe.OptionalHeader64:
			base = oh.ImageBase
		}
		for _, s := range p.Symbols {
			if binfile.WantSymbol(s.Name) && s.SectionNumber > 0 && int(s.SectionNumber) <= len(p.Sections) {
				out[s.Name] = base + uint64(p.Sections[s.SectionNumber-1].VirtualAddress) + uint64(s.Value)
			}
		}
		return out
	}
	if m, err := macho.NewFile(f); err == nil && m.Symtab != nil {
		for _, s := range m.Symtab.Syms {
			name := strings.TrimPrefix(s.Name, "_")
			if binfile.WantSymbol(name) && s.Type&0xe0 == 0 && s.Type&0x0e == 0x0e {
				out[name] = s.Value
			}
		}
	}
	return out
}
