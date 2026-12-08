package inspect

import (
	"bytes"
	"crypto/sha256"
	"debug/gosym"
	"encoding/hex"
	"path"
	"regexp"
	"strconv"
	"strings"
	"testing"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/binfile"
	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/fixtures"
)

func load(t testing.TB) (*fixtures.Manifest, map[string][]byte) {
	t.Helper()
	m, err := fixtures.Load()
	if err != nil {
		t.Fatal(err)
	}
	data := map[string][]byte{}
	for _, name := range m.Names() {
		b, err := fixtures.Bytes(name)
		if err != nil {
			t.Fatal(err)
		}
		sum := sha256.Sum256(b)
		if hex.EncodeToString(sum[:]) != m.Fixtures[name].SHA256 {
			t.Fatalf("%s: SHA-256 differs from the manifest", name)
		}
		data[name] = b
	}
	return m, data
}

func analyze(t testing.TB, b []byte) *Result {
	t.Helper()
	res, err := Analyze(bytes.NewReader(b), int64(len(b)))
	if err != nil {
		t.Fatal(err)
	}
	return res
}

var typeArgs = regexp.MustCompile(`\[[^\]]*\]`)

// sameName compares a pclntab name with a symbol table name. The pclntab of Go 1.18 to 1.21 writes
// the type arguments of instantiated generics as [...], and the symbol table adds .abi0 to wrappers.
func sameName(table, symbol string) bool {
	symbol = strings.TrimSuffix(symbol, ".abi0")
	if table == symbol {
		return true
	}
	return strings.Contains(table, "[...]") && typeArgs.ReplaceAllString(table, "") == typeArgs.ReplaceAllString(symbol, "")
}

// TestFixtures checks every fixture against the reference recorded from its unstripped build.
func TestFixtures(t *testing.T) {
	m, data := load(t)
	for _, name := range m.Names() {
		fx := m.Fixtures[name]
		ref := fx.Reference
		res := analyze(t, data[name])
		if res.Table == nil {
			t.Errorf("%s: no table: %s", name, res.TableError)
			continue
		}
		if res.File.Arch != fx.GOARCH {
			t.Errorf("%s: arch %s", name, res.File.Arch)
		}
		switch {
		case ref.BuildInfo != nil:
			if res.GoVersion.Value != ref.BuildInfo.GoVersion || res.GoVersion.Inferred {
				t.Errorf("%s: version %+v, want %s", name, res.GoVersion, ref.BuildInfo.GoVersion)
			}
			var deps [][]string
			for _, d := range res.BuildInfo.Deps {
				deps = append(deps, []string{d.Path, d.Version})
			}
			if len(deps) != len(ref.BuildInfo.Deps) || (len(deps) > 0 && deps[0][0] != ref.BuildInfo.Deps[0][0]) {
				t.Errorf("%s: deps %v, want %v", name, deps, ref.BuildInfo.Deps)
			}
		case fx.Kind == "sym":
			if res.GoVersion.Value != fx.Toolchain || res.GoVersion.Source != "symbol runtime.buildVersion" {
				t.Errorf("%s: version %+v", name, res.GoVersion)
			}
		default:
			if !res.GoVersion.Inferred || res.GoVersion.Value != res.Pclntab.GoRange {
				t.Errorf("%s: version without build information should be the inferred range, got %+v", name, res.GoVersion)
			}
		}
		if res.Table.EntriesAreOffsets() {
			want, _ := strconv.ParseUint(strings.TrimPrefix(ref.RuntimeText, "0x"), 16, 64)
			if res.TextStartAddr() != want {
				t.Errorf("%s: text start %#x from %s, want %#x", name, res.TextStartAddr(), res.TextStart.Source, want)
			}
		}
		funcs := map[uint64]Function{}
		for _, f := range res.Functions() {
			funcs[f.VA] = f
		}
		for _, pair := range ref.Functions {
			if pair[1] == "runtime.text" {
				continue // a marker symbol, not a function of the table
			}
			va, _ := strconv.ParseUint(strings.TrimPrefix(pair[0], "0x"), 16, 64)
			got, ok := funcs[va]
			if !ok || !sameName(got.Name, pair[1]) {
				t.Errorf("%s: %s %s, got %+v", name, pair[0], pair[1], got)
				continue
			}
			base := typeArgs.ReplaceAllString(pair[1], "")
			if line, ok := m.SourceLines[path.Base(got.File)][base]; ok {
				gotLine := got.StartLine
				if gotLine == 0 {
					gotLine = got.EntryLine
				}
				if gotLine != line {
					t.Errorf("%s: %s line %d, want %d", name, pair[1], gotLine, line)
				}
			}
			if got.End <= got.VA || !got.HasFileOffset {
				t.Errorf("%s: %s bounds %#x-%#x, file offset %v", name, pair[1], got.VA, got.End, got.HasFileOffset)
			}
		}
		compareGosym(t, name, res)
	}
}

// compareGosym checks the decoded table against debug/gosym, which reads the same bytes.
func compareGosym(t *testing.T, name string, res *Result) {
	t.Helper()
	tab, err := gosym.NewTable(nil, gosym.NewLineTable(res.Table.Data(), res.TextStartAddr()))
	if err != nil {
		t.Errorf("%s: gosym: %v", name, err)
		return
	}
	mine := res.Functions()
	if len(tab.Funcs) != len(mine) {
		t.Errorf("%s: gosym has %d functions, go-inspect %d", name, len(tab.Funcs), len(mine))
		return
	}
	for i, g := range tab.Funcs {
		file, line, _ := tab.PCToLine(g.Entry)
		if line < 0 {
			line = 0 // linker symbols without a line table
		}
		f := mine[i]
		if g.Entry != f.VA || g.End != f.End || g.Name != f.Name || file != f.File || line != f.EntryLine {
			t.Errorf("%s: function %d: gosym %#x-%#x %q %s:%d, go-inspect %#x-%#x %q %s:%d", name, i,
				g.Entry, g.End, g.Name, file, line, f.VA, f.End, f.Name, f.File, f.EntryLine)
			return
		}
	}
}

// Losing the function table leaves the build information readable, and the other way round.
func TestPartialRecovery(t *testing.T) {
	_, data := load(t)
	b := append([]byte(nil), data["go1.27.4-windows-amd64-strip.exe"]...)
	res := analyze(t, b)
	off := res.Pclntab.Offset

	noTable := append([]byte(nil), b...)
	copy(noTable[off:], []byte{0, 0, 0, 0})
	r := analyze(t, noTable)
	if r.Table != nil || r.TableError == "" {
		t.Errorf("table without magic accepted from %s", r.Pclntab.Source)
	}
	if r.BuildInfo == nil || r.GoVersion == nil || r.GoVersion.Value != "go1.27.4" {
		t.Errorf("build information lost with the table: %+v", r.GoVersion)
	}

	noBuild := append([]byte(nil), b...)
	i := bytes.Index(noBuild, []byte("\xff Go buildinf:"))
	noBuild[i] = 0
	r = analyze(t, noBuild)
	if r.BuildInfo != nil || r.BuildError == "" {
		t.Errorf("build information read without its magic")
	}
	if r.Table == nil || len(r.Functions()) != len(res.Functions()) {
		t.Errorf("functions lost with the build information")
	}
	if !r.GoVersion.Inferred {
		t.Errorf("version without build information not marked as inferred: %+v", r.GoVersion)
	}
}

// Every fixture cut at many lengths is rejected or analyzed without a panic.
func TestTruncatedFixtures(t *testing.T) {
	m, data := load(t)
	for _, name := range m.Names() {
		b := data[name]
		cuts := []int{0, 1, 4, 16, 64, 0x40, 0x80, 0x100, 0x200, 0x400, 0x1000}
		for i := 1; i < 64; i++ {
			cuts = append(cuts, len(b)*i/64)
		}
		for _, n := range cuts {
			if n > len(b) {
				continue
			}
			res, err := Analyze(bytes.NewReader(b[:n]), int64(n))
			if err == nil && res.Table != nil {
				res.Functions()
			}
		}
	}
}

func FuzzAnalyze(f *testing.F) {
	m, err := fixtures.Load()
	if err != nil {
		f.Fatal(err)
	}
	for _, name := range m.Names() {
		b, err := fixtures.Bytes(name)
		if err != nil {
			f.Fatal(err)
		}
		f.Add(b[:min(len(b), 4096)])
	}
	f.Fuzz(func(t *testing.T, b []byte) {
		res, err := Analyze(bytes.NewReader(b), int64(len(b)))
		if err == nil && res.Table != nil {
			res.Functions()
		}
	})
}

// A data section full of headers that parse but do not validate stops the scan after a bounded
// number of attempts.
func TestForgedHeaders(t *testing.T) {
	_, data := load(t)
	b := append([]byte(nil), data["go1.27.4-windows-amd64-strip.exe"]...)
	res := analyze(t, b)
	start := res.Pclntab.Offset
	// Destroy the real header and fill the table area with headers whose tables are out of range.
	header := []byte{0xf1, 0xff, 0xff, 0xff, 0, 0, 1, 8}
	for off := start; off+16 < start+uint64(len(res.Table.Data()))/2; off += 16 {
		copy(b[off:], header)
		for i := 8; i < 16; i++ {
			b[int(off)+i] = 0xff
		}
	}
	r := analyze(t, b)
	if r.Table != nil {
		t.Fatalf("forged header accepted")
	}
	if !strings.Contains(r.TableError, "gave up after") {
		t.Errorf("scan error: %s", r.TableError)
	}
}

// Regions declared many times over are scanned once, and the bytes read stay within the budget.
func TestScanBudget(t *testing.T) {
	_, data := load(t)
	b := data["go1.20.14-linux-386-strip"]
	res := analyze(t, b)
	regions := res.File.Regions
	for i := 0; i < 1000; i++ {
		res.File.Regions = append(res.File.Regions, regions...)
	}
	scan := res.newScanBudget()
	read, total := 0, 0
	for _, r := range res.File.Regions {
		if d, ok := scan.read(r); ok {
			read++
			total += len(d)
		}
	}
	if read > len(regions) || total > 2*len(b) {
		t.Errorf("%d reads of %d bytes for %d distinct regions of a %d-byte file", read, total, len(regions), len(b))
	}
}

// A region nested in a larger one at the same address is read for its own range only, so the budget
// counts what is read and can't wrap around.
func TestScanBudgetNestedRegion(t *testing.T) {
	_, data := load(t)
	b := data["go1.20.14-linux-386-strip"]
	res := analyze(t, b)
	big := res.File.Regions[0]
	for _, r := range res.File.Regions {
		if r.FileSize > big.FileSize {
			big = r
		}
	}
	small := big
	small.FileSize = 16
	res.File.Regions = append([]binfile.Region{big}, small)
	scan := res.newScanBudget()
	d, ok := scan.read(small)
	if !ok || len(d) != 16 || scan.left != 2*res.File.Size()-16 {
		t.Fatalf("nested region read %d bytes, budget left %d", len(d), scan.left)
	}
	for i := 0; i < 10000; i++ {
		r := small
		r.FileSize = uint64(17 + i)
		scan.read(r)
	}
	if scan.left > 2*res.File.Size() {
		t.Fatalf("budget wrapped around to %d", scan.left)
	}
}
