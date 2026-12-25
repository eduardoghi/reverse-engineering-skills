// Package inspect recovers the Go metadata of an executable. It finds the function table, the
// address its entries are relative to, the build information and the compiler version, and says
// for each value whether it was read from the file or inferred.
//
// One analysis shares one budget of the limits package. Reads, scans and the records derived from
// the tables are charged to it.
package inspect

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"runtime/debug"
	"sort"
	"strings"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/binfile"
	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/limits"
	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/pclntab"
)

// Sourced is a value with the evidence it comes from.
type Sourced struct {
	Value  string `json:"value,omitempty"`
	Source string `json:"source"`
	// Inferred is true when the value is a deduction and not a field read from the file.
	Inferred bool `json:"inferred,omitempty"`
}

// Pclntab describes where the function table is and how it is laid out.
type Pclntab struct {
	VA        uint64
	Offset    uint64
	Size      uint64 // bytes from the header to the end of the table, its symbol, section or region
	Source    string
	Magic     uint32
	GoRange   string
	Quantum   uint8
	PtrSize   uint8
	Functions uint64
	Files     uint64
}

// Module describes the moduledata found for Go 1.16 and later.
type Module struct {
	VA     uint64
	Source string
	Text   uint64
	Etext  uint64
	MinPC  uint64
}

// Result is everything recovered from one file.
type Result struct {
	File       *binfile.File
	GoVersion  *Sourced
	BuildInfo  *debug.BuildInfo
	BuildError string
	Table      *pclntab.Table
	Pclntab    *Pclntab
	Module     *Module
	TextStart  *Sourced
	textStart  uint64
	TableError string
	// BuildDamaged and TableDamaged say that the file has the build information or a function table
	// and it couldn't be read, as opposed to a file that has none. BuildError and TableError say why.
	BuildDamaged bool
	TableDamaged bool
	// Unlisted says that the table header counts another number of functions than the moduledata,
	// which is where the runtime of Go 1.5 and later takes them from.
	Unlisted  string
	Warnings  []string
	scanned   map[[2]uint64][]byte // bytes of the file ranges already read for a scan
	unscanned bool                 // a region was left out of a scan
}

// Analyze reads the container and the Go metadata. It fails only when the file is not a readable
// executable. Missing or damaged Go metadata is recorded in the result.
func Analyze(r io.ReaderAt, size int64) (*Result, error) {
	if size < 0 {
		return nil, errors.New("negative file size")
	}
	budget := limits.NewBudget(uint64(size))
	f, err := binfile.Open(r, size, budget)
	if err != nil {
		return nil, err
	}
	res := &Result{File: f, scanned: map[[2]uint64][]byte{}}
	for _, w := range f.Warnings {
		res.warnf("%s", w)
	}
	bi, err := res.readBuildInfo()
	res.BuildInfo = bi
	if err != nil {
		res.BuildError = err.Error()
		res.BuildDamaged = !errors.Is(err, errNoBuildInfo)
		if errors.Is(err, limits.ErrBudget) {
			res.warnf("the build information was not read: %v", err)
		}
	}
	if err := res.findPclntab(); err != nil {
		res.TableError = err.Error()
		// A program built by the gc toolchain always has a table, so one with build information
		// has lost it.
		res.TableDamaged = res.TableDamaged || res.unscanned || res.BuildInfo != nil || res.BuildDamaged
	} else {
		for _, w := range res.Table.Warnings {
			res.warnf("%s", w)
		}
		res.findModule()
		res.resolveTextStart()
	}
	res.resolveVersion()
	return res, nil
}

func (res *Result) warnf(format string, args ...any) {
	switch n := len(res.Warnings); {
	case n < limits.MaxWarnings:
		res.Warnings = append(res.Warnings, fmt.Sprintf(format, args...))
	case n == limits.MaxWarnings:
		res.Warnings = append(res.Warnings, "more warnings were left out")
	}
}

// pclntabSections are the section names the Go linker gives the table.
var pclntabSections = []string{".gopclntab", ".data.rel.ro.gopclntab", "__gopclntab"}

func (res *Result) findPclntab() error {
	f := res.File
	type candidate struct {
		va     uint64
		limit  uint64 // bytes from va that belong to the table, 0 for up to the end of the region
		source string
	}
	var cands []candidate
	for _, start := range []string{"runtime.pclntab", "pclntab"} {
		if s, ok := f.Symbols[start]; ok {
			end := f.Symbols["runtime.epclntab"]
			if start == "pclntab" {
				end = f.Symbols["epclntab"]
			}
			lim := uint64(0)
			if end.VA > s.VA {
				lim = end.VA - s.VA
			}
			cands = append(cands, candidate{s.VA, lim, "symbol " + start})
		}
	}
	for _, name := range pclntabSections {
		if s, ok := f.Section(name); ok && s.FileSize > 0 {
			cands = append(cands, candidate{s.VA, s.FileSize, "section " + name})
		}
	}
	var errs []error
	for _, c := range cands {
		r, ok := f.RegionAt(c.va)
		if !ok {
			errs = append(errs, fmt.Errorf("%s: address %#x is not in a loadable region", c.source, c.va))
			continue
		}
		n := ^uint64(0)
		if c.limit > 0 {
			n = c.limit
		}
		if c.va-r.VA >= r.FileSize {
			errs = append(errs, fmt.Errorf("%s: the file has no bytes at %#x, as in a truncated file or one that keeps only debug information", c.source, c.va))
			continue
		}
		data, err := f.ReadRegion(r, c.va, n)
		if err == nil {
			err = res.usePclntab(data, c.va, c.source)
		}
		if err == nil {
			return nil
		}
		errs = append(errs, fmt.Errorf("%s: %w", c.source, err))
	}
	// Stripped PE files and some others keep the table inside a data section with no name of its
	// own. Search the file-backed regions for a header that validates.
	found, err := res.scanPclntab()
	if found {
		if len(errs) > 0 {
			res.warnf("pclntab found by scanning after the named candidates failed: %v", errors.Join(errs...))
		}
		return nil
	}
	if err != nil {
		errs = append(errs, err)
	}
	res.TableDamaged = len(cands) > 0
	if len(errs) == 0 {
		return errors.New("no Go function table found (not a Go program, or its pclntab header was altered)")
	}
	return fmt.Errorf("no valid Go function table: %w", errors.Join(errs...))
}

// usePclntab validates data, which starts at va, as the function table and keeps it. The bytes
// validated are the bytes interpreted later.
func (res *Result) usePclntab(data []byte, va uint64, source string) error {
	t, err := pclntab.New(data)
	if err != nil {
		return err
	}
	off, _ := res.File.Offset(va)
	res.Table = t
	res.Pclntab = &Pclntab{VA: va, Offset: off, Size: uint64(len(data)), Source: source, Magic: t.Magic,
		GoRange: t.Version.GoRange(), Quantum: t.Quantum, PtrSize: t.PtrSize, Functions: t.NFunc, Files: t.NFiles}
	if int(t.PtrSize) != res.File.PtrSize {
		res.warnf("pclntab pointer size %d differs from the container's %d", t.PtrSize, res.File.PtrSize)
	}
	return nil
}

// readForScan returns the file bytes of a region for a scan. A file range is read once per analysis
// and kept, so the search for the moduledata sees the bytes the search for the table already read,
// and every scan of the bytes is charged as work.
func (res *Result) readForScan(r binfile.Region) ([]byte, bool) {
	if r.FileSize == 0 {
		return nil, false
	}
	key := [2]uint64{r.Offset, r.FileSize}
	data, ok := res.scanned[key]
	if !ok {
		var err error
		data, err = res.File.ReadRegion(r, r.VA, r.FileSize)
		if err != nil {
			res.warnf("region %s was not scanned: %v", r.Name, err)
			res.unscanned, data = true, nil
		}
		res.scanned[key] = data
	}
	if data == nil {
		return nil, false
	}
	if err := res.File.Budget().Work(uint64(len(data))); err != nil {
		res.warnf("region %s was not scanned: %v", r.Name, err)
		res.unscanned = true
		return nil, false
	}
	return data, true
}

// scanPclntab looks for the magic number in every file-backed region, read-only regions first.
func (res *Result) scanPclntab() (bool, error) {
	order := append([]binfile.Region(nil), res.File.Regions...)
	rank := func(r binfile.Region) int {
		switch {
		case !r.Write && !r.Exec:
			return 0
		case r.Write:
			return 1
		}
		return 2
	}
	sort.SliceStable(order, func(i, j int) bool { return rank(order[i]) < rank(order[j]) })
	var lastErr error
	tried := 0
	for _, r := range order {
		data, ok := res.readForScan(r)
		if !ok {
			continue
		}
		// The linker aligns the table, so only aligned positions are candidates, and the cheap
		// checks of pclntab.ParseHeader come first.
		for pos := 0; pos+8 <= len(data); pos += 4 {
			if data[pos+4] != 0 || data[pos+5] != 0 || (data[pos+1] != 0xff && data[pos+3] != 0xff) {
				continue
			}
			if _, err := pclntab.ParseHeader(data[pos:]); err != nil {
				continue
			}
			if tried++; tried > limits.ScanCandidates {
				return false, fmt.Errorf("gave up after %d headers that did not validate", limits.ScanCandidates)
			}
			// The candidate is decoded from the bytes just scanned, so it can't come from another
			// region that happens to map the same address.
			if err := res.usePclntab(data[pos:], r.VA+uint64(pos), "scan of "+r.Name); err != nil {
				lastErr = err
				continue
			}
			if res.plausibleEntries() {
				return true, nil
			}
			res.Table, res.Pclntab = nil, nil
		}
	}
	return false, lastErr
}

// scanSample is how many functions of a scanned candidate are decoded to check it.
const scanSample = 256

// plausibleEntries checks that a table found by scanning has structurally sound function records
// with names, and for the layouts with absolute entries that they lie in an executable region, so
// that a stray magic number in data is not taken for the table. Problems with the file, line and
// pc-value tables don't count against it, since they only take away optional information.
func (res *Result) plausibleEntries() bool {
	t := res.Table
	if err := res.chargeListing(scanSample); err != nil {
		res.warnf("a table candidate was not checked: %v", err)
		return false
	}
	l := t.FirstFuncs(scanSample)
	named := 0
	for i := range l.Funcs {
		if l.Funcs[i].HasName && l.Funcs[i].Problems&pclntab.StructuralProblems == 0 {
			named++
		}
	}
	if named*2 < len(l.Funcs) {
		return false
	}
	if t.EntriesAreOffsets() {
		return true // checked against the text start later
	}
	r, ok := res.File.RegionAt(l.Funcs[0].Entry)
	return ok && r.Exec
}

// findModule locates the moduledata of Go 1.16 and later. Its first fields (pcHeader, the six table
// slices, findfunctab, minpc, maxpc, text, etext) have the same layout from 1.16 to the newest
// release, which runtime/symtab.go documents.
func (res *Result) findModule() {
	t, p, f := res.Table, res.Pclntab, res.File
	if t.Version < pclntab.Go116 {
		res.checkOldModule()
		return
	}
	ps := uint64(f.PtrSize)
	if uint64(len(t.Data())) < 8+8*ps {
		return
	}
	hdr := t.Data()
	hw := func(i uint64) uint64 { return f.Uintptr(hdr[8+i*ps:]) }
	first := uint64(2)
	if t.Version >= pclntab.Go118 {
		first = 3
	}
	check := func(words []byte, va uint64, source string) bool {
		w := func(i uint64) uint64 { return f.Uintptr(words[i*ps:]) }
		if w(0) != p.VA {
			return false
		}
		// funcnametab and pclntable, which the table can't do without, must point where the header
		// says. cutab, filetab and pctab may differ when the header is damaged, which is reported.
		if w(1) != p.VA+hw(first) || w(13) != p.VA+hw(first+4) {
			return false
		}
		text, etext, minpc := w(22), w(23), w(20)
		if text == 0 || etext < text || minpc < text {
			return false
		}
		res.Module = &Module{VA: va, Source: source, Text: text, Etext: etext, MinPC: minpc}
		res.checkCount(w(17))
		for k, name := range []string{"cutab", "filetab", "pctab"} {
			if w(4+3*uint64(k)) != p.VA+hw(first+1+uint64(k)) {
				res.warnf("moduledata.%s %#x differs from the pclntab header", name, w(4+3*uint64(k)))
			}
		}
		return true
	}
	res.searchModule(24*ps, check)
}

// checkOldModule compares the function count with the moduledata of Go 1.5 to 1.15, which starts
// with the slices pclntable and ftab. Go 1.2 to 1.4 have none, and their runtime takes the count
// from the table header.
func (res *Result) checkOldModule() {
	p, f := res.Pclntab, res.File
	ps := uint64(f.PtrSize)
	res.searchModule(6*ps, func(words []byte, _ uint64, _ string) bool {
		w := func(i uint64) uint64 { return f.Uintptr(words[i*ps:]) }
		// The function table follows the eight bytes of the header and the count.
		if w(0) != p.VA || w(3) != p.VA+8+ps {
			return false
		}
		res.checkCount(w(4))
		return true
	})
}

// checkCount takes the length of moduledata.ftab, which has an entry more than the functions, for
// the end of the last one.
func (res *Result) checkCount(entries uint64) {
	if n := res.Table.NFunc; entries != n+1 {
		res.Unlisted = fmt.Sprintf("the pclntab header counts %d functions and moduledata.ftab, which the runtime takes them from, %d",
			n, max(entries, 1)-1)
		res.warnf("%s", res.Unlisted)
	}
}

// searchModule gives check the first size bytes of each place where the moduledata may be, until
// check accepts one.
func (res *Result) searchModule(size uint64, check func(words []byte, va uint64, source string) bool) {
	p, f := res.Pclntab, res.File
	ps := uint64(f.PtrSize)
	at := func(va uint64, source string) bool {
		words, err := f.ReadVA(va, size)
		return err == nil && check(words, va, source)
	}
	if s, ok := f.Symbols["runtime.firstmoduledata"]; ok && at(s.VA, "symbol runtime.firstmoduledata") {
		return
	}
	for _, name := range []string{".go.module", "__go_module"} {
		if s, ok := f.Section(name); ok && at(s.VA, "section "+name) {
			return
		}
	}
	// Search the writable regions for a pointer to the table header.
	var want [8]byte
	if ps == 4 {
		f.ByteOrder.PutUint32(want[:], uint32(p.VA))
	} else {
		f.ByteOrder.PutUint64(want[:], p.VA)
	}
	for _, r := range f.Regions {
		if !r.Write {
			continue
		}
		data, ok := res.readForScan(r)
		if !ok {
			continue
		}
		for pos := 0; ; {
			i := bytes.Index(data[pos:], want[:ps])
			if i < 0 {
				break
			}
			pos += i
			if uint64(pos)%ps == 0 && uint64(len(data)-pos) >= size &&
				check(data[pos:], r.VA+uint64(pos), "pointer to the pclntab in "+r.Name) {
				return
			}
			pos++
		}
	}
}

// resolveTextStart decides what the 1.18+ entry offsets are relative to.
func (res *Result) resolveTextStart() {
	t, f := res.Table, res.File
	if !t.EntriesAreOffsets() {
		res.TextStart = &Sourced{Source: "the entries of this layout are absolute addresses"}
		return
	}
	set := func(v uint64, source string, inferred bool) {
		res.textStart = v
		res.TextStart = &Sourced{Value: fmt.Sprintf("%#x", v), Source: source, Inferred: inferred}
	}
	switch {
	case f.Symbols["runtime.text"].VA != 0:
		set(f.Symbols["runtime.text"].VA, "symbol runtime.text", false)
	case res.Module != nil:
		set(res.Module.Text, "moduledata.text ("+res.Module.Source+")", false)
	case t.TextStart != 0:
		set(t.TextStart, "textStart field of the pclntab header", false)
	default:
		for _, name := range []string{".text", "__text"} {
			if s, ok := f.Section(name); ok {
				set(s.VA, "start of the "+name+" section, because no symbol, moduledata or header field gave it", true)
				res.warnf("text start inferred from the %s section, and with external linking (cgo) C code may precede the Go text and shift every address", name)
				return
			}
		}
		res.warnf("text start unknown, so function entries are reported as offsets")
		res.TextStart = &Sourced{Value: "unknown", Source: "no symbol, moduledata, header field or text section", Inferred: true}
		return
	}
	// Sources that disagree leave the addresses unproven, whichever of them is right.
	if res.Module != nil && res.Module.Text != res.textStart {
		res.warnf("moduledata.text %#x differs from the text start %#x", res.Module.Text, res.textStart)
		res.contradict("moduledata.text")
	}
	if t.TextStart != 0 && t.TextStart != res.textStart {
		res.warnf("pclntab header textStart %#x differs from the text start %#x", t.TextStart, res.textStart)
		res.contradict("the textStart field of the pclntab header")
	}
}

func (res *Result) contradict(source string) {
	if !res.TextStart.Inferred {
		res.TextStart.Source += ", which " + source + " contradicts"
		res.TextStart.Inferred = true
	}
}

// TextStartAddr returns the address the 1.18+ entries are relative to, 0 when unknown or not used.
func (res *Result) TextStartAddr() uint64 { return res.textStart }

// AddressesConfirmed reports whether the function addresses come from the file. That is the case
// for absolute entries and for a text start read from a symbol, the moduledata or the table header.
func (res *Result) AddressesConfirmed() bool {
	if res.Table == nil {
		return false
	}
	if !res.Table.EntriesAreOffsets() {
		return true
	}
	return res.textStart != 0 && res.TextStart != nil && !res.TextStart.Inferred
}

// AddressesKnown reports whether the function offsets can be turned into addresses at all,
// confirmed or inferred.
func (res *Result) AddressesKnown() bool {
	return res.Table != nil && (!res.Table.EntriesAreOffsets() || res.textStart != 0)
}

func (res *Result) resolveVersion() {
	if res.BuildInfo != nil && res.BuildInfo.GoVersion != "" {
		res.GoVersion = &Sourced{Value: res.BuildInfo.GoVersion, Source: "build information"}
		return
	}
	f := res.File
	if s, ok := f.Symbols["runtime.buildVersion"]; ok {
		ps := uint64(f.PtrSize)
		if hdr, err := f.ReadVA(s.VA, 2*ps); err == nil {
			ptr, n := f.Uintptr(hdr), f.Uintptr(hdr[ps:])
			if n > 0 && n <= 64 {
				if b, err := f.ReadVA(ptr, n); err == nil && strings.HasPrefix(string(b), "go") && printable(b) {
					res.GoVersion = &Sourced{Value: string(b), Source: "symbol runtime.buildVersion"}
					return
				}
			}
		}
	}
	if res.Pclntab != nil {
		res.GoVersion = &Sourced{Value: res.Pclntab.GoRange, Source: "layout of the pclntab", Inferred: true}
	}
}

func printable(b []byte) bool {
	for _, c := range b {
		if c < 0x20 || c > 0x7e {
			return false
		}
	}
	return true
}
