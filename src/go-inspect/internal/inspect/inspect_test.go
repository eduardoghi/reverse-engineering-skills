package inspect

import (
	"bytes"
	"crypto/sha256"
	"debug/buildinfo"
	"debug/elf"
	"debug/gosym"
	"encoding/binary"
	"encoding/hex"
	"path"
	"regexp"
	"runtime"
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
		all, _ := res.Functions()
		for i := 0; i < all.Len(); i++ {
			f := all.At(i)
			funcs[f.VA] = f
		}
		for _, pair := range ref.Functions {
			if pair[1] == "runtime.text" {
				continue // a marker symbol, not a function of the table
			}
			va, _ := strconv.ParseUint(strings.TrimPrefix(pair[0], "0x"), 16, 64)
			got, ok := funcs[va]
			if !ok || !sameName(string(got.Name), pair[1]) {
				t.Errorf("%s: %s %s, got %+v", name, pair[0], pair[1], got)
				continue
			}
			base := typeArgs.ReplaceAllString(pair[1], "")
			if line, ok := m.SourceLines[path.Base(string(got.File))][base]; ok {
				gotLine := got.StartLine
				if gotLine == 0 {
					gotLine = got.EntryLine
				}
				if gotLine != line {
					t.Errorf("%s: %s line %d, want %d", name, pair[1], gotLine, line)
				}
			}
			if !got.HasEnd || got.End <= got.VA || !got.HasFileOffset || !got.HasRVA {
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
	mine, _ := res.Functions()
	if len(tab.Funcs) != mine.Len() {
		t.Errorf("%s: gosym has %d functions, go-inspect %d", name, len(tab.Funcs), mine.Len())
		return
	}
	for i, g := range tab.Funcs {
		file, line, _ := tab.PCToLine(g.Entry)
		if line < 0 {
			line = 0 // linker symbols without a line table
		}
		f := mine.At(i)
		if g.Entry != f.VA || g.End != f.End || g.Name != string(f.Name) || file != string(f.File) || line != f.EntryLine {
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
	if r.Table == nil || mustLen(r) != mustLen(res) {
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
				walk(res)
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
			walk(res)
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

// A file range is read once for all scans however many times it is scanned, every scan gets its
// bytes, and a region is read for its own bytes, not for those of the region that holds its address.
func TestScanReadsOncePerRange(t *testing.T) {
	_, data := load(t)
	b := data["go1.20.14-linux-386-strip"]
	res := analyze(t, b)
	res.scanned = map[[2]uint64][]byte{}
	big := res.File.Regions[0]
	for _, r := range res.File.Regions {
		if r.FileSize > big.FileSize {
			big = r
		}
	}
	small := big
	small.FileSize = 16
	bud := res.File.Budget()
	memBefore, workBefore := bud.MemoryUsed(), bud.WorkUsed()
	d, ok := res.readForScan(small)
	if !ok || len(d) != 16 {
		t.Fatalf("nested region read %d bytes", len(d))
	}
	for i := 0; i < 3; i++ {
		if d, ok := res.readForScan(big); !ok || uint64(len(d)) != big.FileSize {
			t.Fatalf("scan %d of the region got %d bytes", i, len(d))
		}
	}
	if got := bud.MemoryUsed() - memBefore; got != 16+big.FileSize {
		t.Errorf("memory charged %d bytes, want %d", got, 16+big.FileSize)
	}
	if got := bud.WorkUsed() - workBefore; got != 16+3*big.FileSize {
		t.Errorf("work charged %d bytes, want %d", got, 16+3*big.FileSize)
	}
}

func walk(res *Result) {
	fs, _ := res.Functions()
	for i := 0; i < fs.Len(); i++ {
		fs.At(i)
	}
}

// moduledataPointer is where the moduledata of the cgo fixture keeps its pointer to the table.
func cgoFixture(t *testing.T) ([]byte, *Result) {
	t.Helper()
	_, data := load(t)
	b := append([]byte(nil), data["go1.26.11-linux-amd64-cgo-strip"]...)
	return b, analyze(t, b)
}

// Without the moduledata and the symbols, the text start of a cgo build can only be inferred from
// the section, which is wrong by the size of the C code. The result says so, which is what names
// relies on to refuse the addresses.
func TestInferredTextStart(t *testing.T) {
	b, res := cgoFixture(t)
	if !res.AddressesConfirmed() || res.Module == nil {
		t.Fatalf("the fixture's addresses should be confirmed by the moduledata")
	}
	off, ok := res.File.Offset(res.Module.VA)
	if !ok {
		t.Fatal("moduledata not in the file")
	}
	for i := uint64(0); i < 8; i++ {
		b[off+i] = 0 // the pcHeader pointer
	}
	r := analyze(t, b)
	if r.Module != nil || r.AddressesConfirmed() || !r.AddressesKnown() || !r.TextStart.Inferred {
		t.Fatalf("text start %+v, module %v", r.TextStart, r.Module)
	}
	if r.TextStartAddr() == res.TextStartAddr() {
		t.Errorf("the section start happens to equal runtime.text, so the test proves nothing")
	}
}

func TestSymbolAndModuledataThatDisagree(t *testing.T) {
	_, res := cgoFixture(t)
	if !res.AddressesConfirmed() || res.Module == nil {
		t.Fatal("the fixture has no confirmed addresses")
	}
	symbol := res.File.Symbols["runtime.text"]
	symbol.VA = res.Module.Text + 0x40
	res.File.Symbols = map[string]binfile.Symbol{"runtime.text": symbol}
	res.resolveTextStart()
	if res.AddressesConfirmed() || !strings.Contains(res.TextStart.Source, "moduledata.text contradicts") {
		t.Errorf("text start %+v", res.TextStart)
	}
}

// A damaged file table leaves every function with its address and name.
func TestDamagedFileTable(t *testing.T) {
	b, res := cgoFixture(t)
	ps := uint64(res.File.PtrSize)
	off := res.Pclntab.Offset + 8 + 5*ps // filetabOffset of the 1.20 header
	for i := uint64(0); i < ps; i++ {
		b[off+i] = 0
	}
	r := analyze(t, b)
	if r.Table == nil {
		t.Fatalf("table lost: %s", r.TableError)
	}
	before, _ := res.Functions()
	after, _ := r.Functions()
	if before.Len() != after.Len() {
		t.Fatalf("%d functions, then %d", before.Len(), after.Len())
	}
	for i := 0; i < after.Len(); i++ {
		x, y := before.At(i), after.At(i)
		if x.VA != y.VA || string(x.Name) != string(y.Name) || y.File != nil || y.StartLine != x.StartLine {
			t.Fatalf("function %d: %#x %q, then %#x %q file %q", i, x.VA, x.Name, y.VA, y.Name, y.File)
		}
	}
	if len(r.Warnings) == 0 {
		t.Errorf("no warning about the file table")
	}
}

func TestPackageName(t *testing.T) {
	for _, c := range []struct {
		name          string
		colonPrefixes bool
		want          string
	}{
		{"go.dev/a/lib.Answer", false, "go.dev/a/lib"},
		{"go.dev/a/lib.Answer", true, "go.dev/a/lib"},
		{"go.uber.org/zap.(*Logger).Info", false, "go.uber.org/zap"},
		{"gopkg.in/yaml%2ev3.(*Decoder).Decode", true, "gopkg.in/yaml.v3"},
		{"crypto/internal/entropy/v1%2e0%2e0.Seed", true, "crypto/internal/entropy/v1.0.0"},
		{"example.com/m/pkg.Func[go.shape.struct { A example.com/x.T }]", true, "example.com/m/pkg"},
		{"main.(*Stack[...]).Pop", true, "main"},
		{"go.buildid", false, ""},
		{"go:buildid", true, ""},
		{"go.itab.*example.com/x.T,error", false, ""},
		{"type..eq.example.com/x.T", false, ""},
		{"type:.eq.example.com/x.T", true, ""},
		{"runtime.main", true, "runtime"},
		{"gogo", true, ""},
	} {
		if got := PackageName(c.name, c.colonPrefixes); got != c.want {
			t.Errorf("PackageName(%q, %v) = %q, want %q", c.name, c.colonPrefixes, got, c.want)
		}
	}
}

// The reads of one analysis stay within the memory budget, and on the fixtures well within it.
func TestReadsWithinBudget(t *testing.T) {
	m, data := load(t)
	for _, name := range m.Names() {
		res := analyze(t, data[name])
		b := res.File.Budget()
		if b.MemoryUsed() > b.MemoryTotal() || b.MemoryUsed() > 3*uint64(len(data[name])) {
			t.Errorf("%s: read %d bytes of a %d-byte file (budget %d)", name, b.MemoryUsed(), len(data[name]), b.MemoryTotal())
		}
	}
}

func mustLen(res *Result) int {
	fs, err := res.Functions()
	if err != nil {
		return -1
	}
	return fs.Len()
}

// peSection finds a section header of a PE file by name and returns its file offset.
func peSection(t *testing.T, b []byte, name string) int {
	t.Helper()
	peOff := int(binary.LittleEndian.Uint32(b[0x3c:]))
	nsect := int(binary.LittleEndian.Uint16(b[peOff+6:]))
	table := peOff + 24 + int(binary.LittleEndian.Uint16(b[peOff+20:]))
	for i := 0; i < nsect; i++ {
		if s := table + 40*i; strings.TrimRight(string(b[s:s+8]), "\x00") == name {
			return s
		}
	}
	t.Fatalf("no section %s", name)
	return 0
}

// The search for the moduledata gets the bytes the search for the table already read. Making .rdata
// executable puts it last in the scan order, after .data, which the table search then reads first.
func TestScanSharesRegions(t *testing.T) {
	_, data := load(t)
	b := append([]byte(nil), data["go1.27.4-windows-amd64-strip.exe"]...)
	s := peSection(t, b, ".rdata")
	ch := binary.LittleEndian.Uint32(b[s+36:])
	binary.LittleEndian.PutUint32(b[s+36:], ch|0x20000000) // IMAGE_SCN_MEM_EXECUTE
	r := analyze(t, b)
	if r.Table == nil || r.Module == nil || !r.AddressesConfirmed() {
		t.Fatalf("table %v, module %v, text start %+v", r.Table != nil, r.Module, r.TextStart)
	}
}

// A table found by scanning is identified by its structure, so a damaged pc-value table leaves every
// function with its name and address.
func TestScannedTableWithDamagedPCValues(t *testing.T) {
	_, data := load(t)
	b := append([]byte(nil), data["go1.27.4-windows-amd64-strip.exe"]...)
	res := analyze(t, b)
	if !strings.HasPrefix(res.Pclntab.Source, "scan of") {
		t.Fatalf("the fixture's table is found by %s, not by scanning", res.Pclntab.Source)
	}
	off := res.Pclntab.Offset + 8 + 6*8 // pctabOffset of the 1.20 header
	for i := uint64(0); i < 8; i++ {
		b[off+i] = 0
	}
	r := analyze(t, b)
	if r.Table == nil {
		t.Fatalf("table lost: %s", r.TableError)
	}
	if mustLen(r) != mustLen(res) || !r.AddressesConfirmed() {
		t.Errorf("%d functions, then %d, addresses confirmed %v", mustLen(res), mustLen(r), r.AddressesConfirmed())
	}
}

// The build information read from the open container matches debug/buildinfo.
func TestBuildInfoMatchesStandardLibrary(t *testing.T) {
	m, data := load(t)
	for _, name := range m.Names() {
		res := analyze(t, data[name])
		want, werr := buildinfo.Read(bytes.NewReader(data[name]))
		switch {
		case werr != nil && res.BuildInfo != nil:
			t.Errorf("%s: debug/buildinfo failed (%v), go-inspect read %s", name, werr, res.BuildInfo.GoVersion)
		case werr == nil && res.BuildInfo == nil:
			t.Errorf("%s: debug/buildinfo read %s, go-inspect failed (%s)", name, want.GoVersion, res.BuildError)
		case werr == nil && want.String() != res.BuildInfo.String():
			t.Errorf("%s: build information differs:\n%s\n%s", name, want, res.BuildInfo)
		}
	}
}

// The ELF section name table is never compressed by Go, and debug/elf would decompress it without a
// limit, so a compressed one is refused before the parser runs.
func TestCompressedSectionNames(t *testing.T) {
	_, data := load(t)
	b := append([]byte(nil), data["go1.27.4-linux-amd64-pie-strip"]...)
	shoff := binary.LittleEndian.Uint64(b[0x28:])
	shstrndx := uint64(binary.LittleEndian.Uint16(b[0x3e:]))
	flags := shoff + 64*shstrndx + 8
	binary.LittleEndian.PutUint64(b[flags:], binary.LittleEndian.Uint64(b[flags:])|uint64(elf.SHF_COMPRESSED))
	if _, err := Analyze(bytes.NewReader(b), int64(len(b))); err == nil || !strings.Contains(err.Error(), "compressed") {
		t.Fatalf("err = %v", err)
	}
}

// Checking a scanned candidate decodes part of its table, which is charged before it happens. With
// the budget spent, the candidate is refused and nothing more is reserved (the review's
// audit_budget_test, which found it accepted with no budget left).
func TestCandidateCheckCharged(t *testing.T) {
	_, data := load(t)
	res := analyze(t, data["go1.27.4-windows-amd64-strip.exe"])
	b := res.File.Budget()
	if err := b.Work(b.WorkTotal() - b.WorkUsed()); err != nil {
		t.Fatal(err)
	}
	if err := b.Alloc(b.MemoryTotal() - b.MemoryUsed()); err != nil {
		t.Fatal(err)
	}
	if res.plausibleEntries() {
		t.Fatal("candidate accepted with no budget left")
	}
	if _, err := res.Functions(); err == nil {
		t.Fatal("listing decoded with no budget left")
	}
}

// What a listing reserves covers what decoding it allocates.
func TestListingCostCoversAllocations(t *testing.T) {
	m, data := load(t)
	for _, name := range m.Names() {
		res := analyze(t, data[name])
		for _, n := range []int{scanSample, int(res.Table.NFunc)} {
			memory, _ := res.Table.ListingCost(n)
			var before, after runtime.MemStats
			runtime.GC()
			runtime.ReadMemStats(&before)
			l := res.Table.FirstFuncs(n)
			runtime.ReadMemStats(&after)
			if got := after.TotalAlloc - before.TotalAlloc; got > memory {
				t.Errorf("%s: %d functions allocated %d bytes, %d reserved", name, len(l.Funcs), got, memory)
			}
		}
	}
}

// A PE section with no bytes in the file is passed over when looking for the build information, as
// go version -m does. The review made .rdata writable with no raw data, which put it before .data.
func TestBuildInfoSkipsSectionsWithoutBytes(t *testing.T) {
	_, data := load(t)
	b := append([]byte(nil), data["go1.27.4-windows-amd64-strip.exe"]...)
	s := peSection(t, b, ".rdata")
	binary.LittleEndian.PutUint32(b[s+16:], 0)          // SizeOfRawData
	binary.LittleEndian.PutUint32(b[s+36:], 0xc0000040) // initialized data, read, write
	res := analyze(t, b)
	want, err := buildinfo.Read(bytes.NewReader(b))
	if err != nil {
		t.Fatalf("debug/buildinfo: %v", err)
	}
	if res.BuildInfo == nil || res.BuildInfo.String() != want.String() {
		t.Fatalf("build information %v (%s), debug/buildinfo %s", res.BuildInfo, res.BuildError, want.GoVersion)
	}
}
