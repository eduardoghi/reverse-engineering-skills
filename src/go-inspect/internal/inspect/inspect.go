// Package inspect recovers the Go metadata of an executable. It finds the function table, the
// address its entries are relative to, the build information and the compiler version, and says
// for each value whether it was read from the file or inferred.
package inspect

import (
	"bytes"
	"debug/buildinfo"
	"errors"
	"fmt"
	"io"
	"runtime/debug"
	"strings"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/binfile"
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
	VA         uint64 `json:"-"`
	Offset     uint64 `json:"-"`
	Size       uint64 `json:"-"` // bytes available from the header to the end of its region or symbol
	Source     string `json:"source"`
	Magic      uint32 `json:"-"`
	Layout     string `json:"layout"`
	GoRange    string `json:"go_range"`
	Quantum    uint8  `json:"pc_quantum"`
	PtrSize    uint8  `json:"pointer_size"`
	Functions  uint64 `json:"functions"`
	Files      uint64 `json:"files"`
	TextHeader uint64 `json:"-"`
}

// Module describes the moduledata found for Go 1.16 and later.
type Module struct {
	VA     uint64 `json:"-"`
	Source string `json:"source"`
	Text   uint64 `json:"-"`
	Etext  uint64 `json:"-"`
	MinPC  uint64 `json:"-"`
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
	Warnings   []string
}

// Analyze reads the container and the Go metadata. It fails only when the file is not a readable
// executable. Missing or damaged Go metadata is recorded in the result.
func Analyze(r io.ReaderAt, size int64) (*Result, error) {
	f, err := binfile.Open(r, size)
	if err != nil {
		return nil, err
	}
	res := &Result{File: f}
	res.Warnings = append(res.Warnings, f.Warnings...)
	res.readBuildInfo(r)
	if err := res.findPclntab(); err != nil {
		res.TableError = err.Error()
	} else {
		res.findModule()
		res.resolveTextStart()
	}
	res.resolveVersion()
	return res, nil
}

func (res *Result) warnf(format string, args ...any) {
	res.Warnings = append(res.Warnings, fmt.Sprintf(format, args...))
}

// guard turns a panic of a standard library parser into an error.
func guard(what string, fn func() error) (err error) {
	defer func() {
		if p := recover(); p != nil {
			err = fmt.Errorf("%s failed on malformed input: %v", what, p)
		}
	}()
	return fn()
}

func (res *Result) readBuildInfo(r io.ReaderAt) {
	err := guard("debug/buildinfo", func() error {
		bi, err := buildinfo.Read(r)
		if err != nil {
			return err
		}
		res.BuildInfo = bi
		return nil
	})
	if err != nil {
		res.BuildError = err.Error()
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
		if s, ok := f.Section(name); ok {
			cands = append(cands, candidate{s.VA, s.FileSize, "section " + name})
		}
	}
	var errs []error
	for _, c := range cands {
		if err := res.tryPclntab(c.va, c.limit, c.source); err == nil {
			return nil
		} else {
			errs = append(errs, fmt.Errorf("%s: %w", c.source, err))
		}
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
	if len(errs) == 0 {
		return errors.New("no Go function table found (not a Go program, or its pclntab header was altered)")
	}
	return fmt.Errorf("no valid Go function table: %w", errors.Join(errs...))
}

func (res *Result) tryPclntab(va, limit uint64, source string) error {
	data, err := res.File.RegionTail(va, binfile.MaxRead)
	if err != nil {
		return err
	}
	if limit > 0 && limit < uint64(len(data)) {
		data = data[:limit]
	}
	t, err := pclntab.New(data)
	if err != nil {
		return err
	}
	off, _ := res.File.Offset(va)
	res.Table = t
	res.Pclntab = &Pclntab{VA: va, Offset: off, Size: uint64(len(data)), Source: source, Magic: t.Magic,
		Layout: fmt.Sprintf("%#08x", t.Magic), GoRange: t.Version.GoRange(), Quantum: t.Quantum, PtrSize: t.PtrSize,
		Functions: t.NFunc, Files: t.NFiles, TextHeader: t.TextStart}
	if int(t.PtrSize) != res.File.PtrSize {
		res.warnf("pclntab pointer size %d differs from the container's %d", t.PtrSize, res.File.PtrSize)
	}
	return nil
}

// scanBudget reads regions for a scan. Regions with the same file range are read once, and the
// bytes read in all add up to at most twice the file size, so that a header declaring the same
// bytes many times over can't multiply the work.
type scanBudget struct {
	res  *Result
	left uint64
	seen map[[2]uint64]bool
}

func (res *Result) newScanBudget() *scanBudget {
	return &scanBudget{res: res, left: 2 * res.File.Size(), seen: map[[2]uint64]bool{}}
}

func (b *scanBudget) read(r binfile.Region) ([]byte, bool) {
	key := [2]uint64{r.Offset, r.FileSize}
	if r.FileSize == 0 || b.seen[key] {
		return nil, false
	}
	b.seen[key] = true
	// Read exactly the file range of this region, which is what the key and the budget count.
	size := b.res.File.Size()
	if r.Offset >= size {
		return nil, false
	}
	n := min(r.FileSize, size-r.Offset, binfile.MaxRead)
	if n > b.left {
		if b.left > 0 {
			b.res.warnf("the regions declared add up to more than twice the file size, so the scan stopped")
			b.left = 0
		}
		return nil, false
	}
	data, err := b.res.File.ReadAt(r.Offset, n)
	if err != nil {
		return nil, false
	}
	b.left -= n
	return data, true
}

// maxScanCandidates bounds the headers the scan decodes, so that a file filled with forged headers
// costs linear time. A real file has one table, and the magic number seldom appears elsewhere.
const maxScanCandidates = 64

// scanPclntab looks for the magic number in every file-backed region, read-only regions first.
func (res *Result) scanPclntab() (bool, error) {
	f := res.File
	order := append([]binfile.Region(nil), f.Regions...)
	sortStable(order, func(r binfile.Region) int {
		switch {
		case !r.Write && !r.Exec:
			return 0
		case r.Write:
			return 1
		}
		return 2
	})
	var lastErr error
	tried := 0
	scan := res.newScanBudget()
	for _, r := range order {
		data, ok := scan.read(r)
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
			if tried++; tried > maxScanCandidates {
				return false, fmt.Errorf("gave up after %d headers that did not validate", maxScanCandidates)
			}
			if err := res.tryPclntab(r.VA+uint64(pos), 0, "scan of "+r.Name); err != nil {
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

// plausibleEntries checks that a table found by scanning names its first functions, and for the
// layouts with absolute entries that they lie in an executable region, so that a stray magic
// number in data is not taken for the table.
func (res *Result) plausibleEntries() bool {
	t := res.Table
	funcs := t.FirstFuncs(256)
	named := 0
	for _, fn := range funcs {
		if fn.Name != "" && len(fn.Problems) == 0 {
			named++
		}
	}
	if named*2 < len(funcs) {
		return false
	}
	if t.EntriesAreOffsets() {
		return true // checked against the text start later
	}
	r, ok := res.File.RegionAt(funcs[0].Entry)
	return ok && r.Exec
}

// findModule locates the moduledata of Go 1.16 and later. Its first fields (pcHeader, the six table
// slices, findfunctab, minpc, maxpc, text, etext) have the same layout from 1.16 to the newest
// release, which runtime/symtab.go documents.
func (res *Result) findModule() {
	t, p, f := res.Table, res.Pclntab, res.File
	if t.Version < pclntab.Go116 {
		return
	}
	ps := uint64(f.PtrSize)
	check := func(va uint64, source string) bool {
		words, err := f.ReadVA(va, 24*ps)
		if err != nil {
			return false
		}
		w := func(i uint64) uint64 { return f.Uintptr(words[i*ps:]) }
		if w(0) != p.VA {
			return false
		}
		// funcnametab, cutab, filetab, pctab and pclntable must point where the header says.
		hdr, err := f.ReadVA(p.VA, 8+8*ps)
		if err != nil {
			return false
		}
		hw := func(i uint64) uint64 { return f.Uintptr(hdr[8+i*ps:]) }
		first := uint64(2)
		if t.Version >= pclntab.Go118 {
			first = 3
		}
		for k := uint64(0); k < 5; k++ {
			if w(1+3*k) != p.VA+hw(first+k) {
				return false
			}
		}
		text, etext, minpc := w(22), w(23), w(20)
		if text == 0 || etext < text || minpc < text {
			return false
		}
		res.Module = &Module{VA: va, Source: source, Text: text, Etext: etext, MinPC: minpc}
		return true
	}
	if s, ok := f.Symbols["runtime.firstmoduledata"]; ok && check(s.VA, "symbol runtime.firstmoduledata") {
		return
	}
	for _, name := range []string{".go.module", "__go_module"} {
		if s, ok := f.Section(name); ok && check(s.VA, "section "+name) {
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
	scan := res.newScanBudget()
	for _, r := range f.Regions {
		if !r.Write {
			continue
		}
		data, ok := scan.read(r)
		if !ok {
			continue
		}
		for pos := 0; ; {
			i := bytes.Index(data[pos:], want[:ps])
			if i < 0 {
				break
			}
			pos += i
			if uint64(pos)%ps == 0 && check(r.VA+uint64(pos), "pointer to the pclntab in "+r.Name) {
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
				res.warnf("text start inferred from the %s section; with external linking (cgo) C code may precede the Go text and shift every address", name)
				return
			}
		}
		res.warnf("text start unknown: function entries are reported as offsets")
		res.TextStart = &Sourced{Value: "unknown", Source: "no symbol, moduledata, header field or text section"}
		return
	}
	// Cross-check the sources that agree on the same value.
	if res.Module != nil && res.Module.Text != res.textStart {
		res.warnf("moduledata.text %#x differs from the text start %#x", res.Module.Text, res.textStart)
	}
	if t.TextStart != 0 && t.TextStart != res.textStart {
		res.warnf("pclntab header textStart %#x differs from the text start %#x", t.TextStart, res.textStart)
	}
}

// TextStartAddr returns the address the 1.18+ entries are relative to, 0 when unknown or not used.
func (res *Result) TextStartAddr() uint64 { return res.textStart }

// TextStartKnown reports whether function offsets can be turned into addresses.
func (res *Result) TextStartKnown() bool {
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

func sortStable(rs []binfile.Region, key func(binfile.Region) int) {
	for i := 1; i < len(rs); i++ {
		for j := i; j > 0 && key(rs[j]) < key(rs[j-1]); j-- {
			rs[j], rs[j-1] = rs[j-1], rs[j]
		}
	}
}
