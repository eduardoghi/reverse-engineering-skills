package main

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"math"
	"math/bits"
	"runtime/debug"
	"strings"
	"unicode"
	"unicode/utf8"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/inspect"
	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/limits"
)

// schemaVersion changes when a JSON field changes meaning or is removed.
const schemaVersion = 1

func sha256File(r io.Reader) (string, error) {
	h := sha256.New()
	if _, err := io.Copy(h, r); err != nil {
		return "", err
	}
	return hex.EncodeToString(h.Sum(nil)), nil
}

// safe escapes what a terminal could interpret in a string taken from the file, so that a hostile
// name can't move the cursor, change colours or forge lines. Control, format and other non-printable
// characters and bytes that are not UTF-8 become \xNN or \uNNNN. JSON output needs no such step,
// because encoding/json escapes control characters itself.
func safe(s string) string {
	clean := true
	for _, r := range s {
		if r == utf8.RuneError || !unicode.IsPrint(r) {
			clean = false
			break
		}
	}
	if clean {
		return s
	}
	var b strings.Builder
	for i := 0; i < len(s); {
		r, size := utf8.DecodeRuneInString(s[i:])
		switch {
		case r == utf8.RuneError && size <= 1:
			fmt.Fprintf(&b, "\\x%02x", s[i])
		case !unicode.IsPrint(r) && r < 0x100:
			fmt.Fprintf(&b, "\\x%02x", r)
		case !unicode.IsPrint(r):
			fmt.Fprintf(&b, "\\u%04x", r)
		default:
			b.WriteString(s[i : i+size])
		}
		i += size
	}
	return b.String()
}

// hexAddr writes addresses as strings, so that 64-bit values survive JSON readers that use doubles.
func hexAddr(v uint64) string { return fmt.Sprintf("%#x", v) }

func writeJSON(w io.Writer, v any) error {
	enc := json.NewEncoder(w)
	enc.SetIndent("", "  ")
	enc.SetEscapeHTML(false)
	return enc.Encode(v)
}

type fileJSON struct {
	Path            string  `json:"path"`
	Size            uint64  `json:"size"`
	SHA256          string  `json:"sha256"`
	Format          string  `json:"format"`
	Arch            string  `json:"arch"`
	Type            string  `json:"type"`
	PointerSize     int     `json:"pointer_size"`
	ByteOrder       string  `json:"byte_order"`
	ImageBase       string  `json:"image_base"`
	ImageBaseSource string  `json:"image_base_source"`
	GhidraImageBase string  `json:"ghidra_image_base"`
	Entry           *string `json:"entry"`
	HasSymbolTable  bool    `json:"has_symbol_table"`
}

func fileInfo(path, digest string, res *inspect.Result) fileJSON {
	f := res.File
	out := fileJSON{Path: path, Size: f.Size(), SHA256: digest, Format: f.Format, Arch: f.Arch, Type: f.Type,
		PointerSize: f.PtrSize, ByteOrder: f.ByteOrder.String(), ImageBase: hexAddr(f.ImageBase),
		ImageBaseSource: f.ImageBaseNote, GhidraImageBase: hexAddr(f.GhidraImageBase()), HasSymbolTable: f.HasSymtab}
	if f.HasEntry {
		e := hexAddr(f.Entry)
		out.Entry = &e
	}
	return out
}

type moduleJSON struct {
	Path    string      `json:"path"`
	Version string      `json:"version,omitempty"`
	Sum     string      `json:"sum,omitempty"`
	Replace *moduleJSON `json:"replace,omitempty"`
}

func module(m *debug.Module) *moduleJSON {
	if m == nil {
		return nil
	}
	return &moduleJSON{Path: m.Path, Version: m.Version, Sum: m.Sum, Replace: module(m.Replace)}
}

type settingJSON struct {
	Key   string `json:"key"`
	Value string `json:"value"`
}

type buildJSON struct {
	GoVersion string        `json:"go_version"`
	Path      string        `json:"path,omitempty"`
	Main      *moduleJSON   `json:"main,omitempty"`
	Deps      []*moduleJSON `json:"deps"`
	Settings  []settingJSON `json:"settings"`
}

type pclntabJSON struct {
	VA         string `json:"va"`
	FileOffset string `json:"file_offset,omitempty"`
	Source     string `json:"source"`
	Magic      string `json:"magic"`
	GoRange    string `json:"go_range"`
	Quantum    uint8  `json:"pc_quantum"`
	PtrSize    uint8  `json:"pointer_size"`
	Functions  uint64 `json:"functions"`
	Files      uint64 `json:"files"`
}

type moduledataJSON struct {
	VA     string `json:"va"`
	Source string `json:"source"`
	Text   string `json:"text"`
	Etext  string `json:"etext"`
}

type infoOut struct {
	Schema         int              `json:"schema"`
	File           fileJSON         `json:"file"`
	GoVersion      *inspect.Sourced `json:"go_version"`
	BuildInfo      *buildJSON       `json:"build_info"`
	BuildInfoError string           `json:"build_info_error,omitempty"`
	Pclntab        *pclntabJSON     `json:"pclntab"`
	PclntabError   string           `json:"pclntab_error,omitempty"`
	Moduledata     *moduledataJSON  `json:"moduledata"`
	TextStart      *inspect.Sourced `json:"text_start"`
	Addresses      string           `json:"addresses"`
	Resources      resourcesJSON    `json:"resources"`
	Warnings       []string         `json:"warnings"`
}

// resourcesJSON is the resources object of info --json, all values in bytes. memory_budget and
// work_budget are the totals of limits.MemoryBudget and limits.WorkBudget for the file. memory_used is
// what the analysis read from the file plus the records it derived, and work_used is what its scans
// and searches examined, both up to the moment info writes its output (a funcs or names run adds the
// listing on top). Renaming or removing one of these fields takes a new schema number.
type resourcesJSON struct {
	MemoryBudget uint64 `json:"memory_budget"`
	MemoryUsed   uint64 `json:"memory_used"`
	WorkBudget   uint64 `json:"work_budget"`
	WorkUsed     uint64 `json:"work_used"`
}

func infoJSON(path, digest string, res *inspect.Result) infoOut {
	out := infoOut{Schema: schemaVersion, File: fileInfo(path, digest, res), GoVersion: res.GoVersion,
		BuildInfoError: res.BuildError, PclntabError: res.TableError, TextStart: res.TextStart, Warnings: res.Warnings,
		Addresses: addressBasis(res), Resources: resources(res)}
	if out.Warnings == nil {
		out.Warnings = []string{}
	}
	if bi := res.BuildInfo; bi != nil {
		b := &buildJSON{GoVersion: bi.GoVersion, Path: bi.Path, Deps: []*moduleJSON{}, Settings: []settingJSON{}}
		if bi.Main.Path != "" {
			b.Main = module(&bi.Main)
		}
		for _, d := range bi.Deps {
			b.Deps = append(b.Deps, module(d))
		}
		for _, s := range bi.Settings {
			b.Settings = append(b.Settings, settingJSON{s.Key, s.Value})
		}
		out.BuildInfo = b
	}
	if p := res.Pclntab; p != nil {
		pj := &pclntabJSON{VA: hexAddr(p.VA), Source: p.Source, Magic: fmt.Sprintf("%#08x", p.Magic), GoRange: p.GoRange,
			Quantum: p.Quantum, PtrSize: p.PtrSize, Functions: p.Functions, Files: p.Files}
		if off, ok := res.File.Offset(p.VA); ok {
			pj.FileOffset = hexAddr(off)
		}
		out.Pclntab = pj
	}
	if m := res.Module; m != nil {
		out.Moduledata = &moduledataJSON{VA: hexAddr(m.VA), Source: m.Source, Text: hexAddr(m.Text), Etext: hexAddr(m.Etext)}
	}
	return out
}

func writeInfo(w io.Writer, path, digest string, res *inspect.Result) error {
	bw := bufio.NewWriter(w)
	o := infoJSON(path, digest, res)
	f := o.File
	fmt.Fprintf(bw, "file         %s\n", safe(f.Path))
	fmt.Fprintf(bw, "sha256       %s\n", f.SHA256)
	fmt.Fprintf(bw, "format       %s %s (%s, %d-bit, %s)\n", f.Format, safe(f.Type), safe(f.Arch), f.PointerSize*8, f.ByteOrder)
	fmt.Fprintf(bw, "image base   %s (%s)\n", f.ImageBase, f.ImageBaseSource)
	if f.GhidraImageBase != f.ImageBase {
		fmt.Fprintf(bw, "ghidra base  %s (Ghidra's ELF loader moves images linked at 0, see names --base ghidra)\n", f.GhidraImageBase)
	}
	if f.Entry != nil {
		fmt.Fprintf(bw, "entry        %s\n", *f.Entry)
	} else {
		fmt.Fprintf(bw, "entry        unknown\n")
	}
	fmt.Fprintf(bw, "symbols      %s\n", yesNo(f.HasSymbolTable, "symbol table present", "no symbol table"))
	if v := o.GoVersion; v != nil {
		fmt.Fprintf(bw, "go version   %s (%s)\n", safe(v.Value), safe(describe(v)))
	} else {
		fmt.Fprintf(bw, "go version   unknown\n")
	}
	if p := o.Pclntab; p != nil {
		off := ""
		if p.FileOffset != "" {
			off = ", file offset " + p.FileOffset
		}
		fmt.Fprintf(bw, "pclntab      %s%s, magic %s (Go %s), %d functions, %d files (%s)\n",
			p.VA, off, p.Magic, p.GoRange, p.Functions, p.Files, safe(p.Source))
	} else {
		fmt.Fprintf(bw, "pclntab      none (%s)\n", safe(o.PclntabError))
	}
	if t := o.TextStart; t != nil && t.Value == "" {
		fmt.Fprintf(bw, "text start   not needed, %s\n", safe(t.Source))
	} else if t != nil {
		fmt.Fprintf(bw, "text start   %s (%s)\n", t.Value, safe(describe(t)))
	}
	if m := o.Moduledata; m != nil {
		fmt.Fprintf(bw, "moduledata   %s, text %s-%s (%s)\n", m.VA, m.Text, m.Etext, safe(m.Source))
	}
	if b := o.BuildInfo; b != nil {
		fmt.Fprintf(bw, "path         %s\n", safe(b.Path))
		if b.Main != nil {
			fmt.Fprintf(bw, "main module  %s\n", moduleLine(b.Main))
		}
		for _, d := range b.Deps {
			fmt.Fprintf(bw, "dep          %s\n", moduleLine(d))
		}
		for _, s := range b.Settings {
			fmt.Fprintf(bw, "build        %s=%s\n", safe(s.Key), safe(s.Value))
		}
		if o.BuildInfoError != "" {
			fmt.Fprintf(bw, "build info   incomplete (%s)\n", safe(o.BuildInfoError))
		}
	} else {
		fmt.Fprintf(bw, "build info   none (%s)\n", safe(o.BuildInfoError))
	}
	for _, warn := range o.Warnings {
		fmt.Fprintf(bw, "warning      %s\n", safe(warn))
	}
	return bw.Flush()
}

func moduleLine(m *moduleJSON) string {
	s := safe(m.Path)
	if m.Version != "" {
		s += " " + safe(m.Version)
	}
	if m.Sum != "" {
		s += " " + safe(m.Sum)
	}
	if m.Replace != nil {
		s += " => " + moduleLine(m.Replace)
	}
	return s
}

func describe(v *inspect.Sourced) string {
	if v.Inferred {
		return "inferred from " + v.Source
	}
	return "from " + v.Source
}

func yesNo(b bool, yes, no string) string {
	if b {
		return yes
	}
	return no
}

type funcJSON struct {
	VA         *string  `json:"va"`
	RVA        *string  `json:"rva"`
	FileOffset *string  `json:"file_offset"`
	End        *string  `json:"end"`
	Size       *uint64  `json:"size"`
	Name       *string  `json:"name"`
	Package    string   `json:"package"`
	File       *string  `json:"file"`
	EntryLine  int      `json:"entry_line"`
	StartLine  int      `json:"start_line"`
	Problems   []string `json:"problems,omitempty"`
}

// funcsHead is the part of the funcs output before the function list. The list is written one
// record at a time after it, so the output is never held in memory as a whole.
type funcsHead struct {
	Schema       int               `json:"schema"`
	File         fileJSON          `json:"file"`
	TextStart    *inspect.Sourced  `json:"text_start"`
	Addresses    string            `json:"addresses"`
	FieldSources map[string]string `json:"field_sources"`
	Warnings     []string          `json:"warnings"`
}

// fieldSources documents, once per output, where each function field comes from.
var fieldSources = map[string]string{
	"va":          "function table entry plus the text start for Go 1.18 and later, null when the text start is unknown. The addresses field says whether the text start is confirmed or inferred",
	"rva":         "va minus file.image_base, null below the image base",
	"file_offset": "va mapped through the loadable regions of the container, null when no file bytes back it",
	"end":         "next larger entry in the table, so it includes alignment padding. Null when the table gives no larger entry",
	"size":        "end minus va",
	"name":        "function name table, null when unreadable",
	"package":     "inferred from the name with the rules of debug/gosym, and empty for compiler generated names",
	"file":        "file table, for the entry instruction, null when unknown",
	"entry_line":  "line table at the entry instruction, 0 when unknown",
	"start_line":  "startLine field of the function data (Go 1.20 and later), 0 when absent",
}

// addressBasis says how far the function addresses can be trusted.
func addressBasis(res *inspect.Result) string {
	switch {
	case res.AddressesConfirmed():
		return "confirmed"
	case res.AddressesKnown():
		return "inferred"
	}
	return "unknown"
}

func strPtr(s string) *string { return &s }

func bytesPtr(b []byte) *string {
	if b == nil {
		return nil
	}
	s := string(b)
	return &s
}

func funcRecord(fn inspect.Function) funcJSON {
	j := funcJSON{Name: bytesPtr(fn.Name), Package: fn.Package, File: bytesPtr(fn.File), EntryLine: fn.EntryLine,
		StartLine: fn.StartLine, Problems: fn.Problems}
	if fn.HasVA {
		j.VA = strPtr(hexAddr(fn.VA))
	}
	if fn.HasRVA {
		j.RVA = strPtr(hexAddr(fn.RVA))
	}
	if fn.HasFileOffset {
		j.FileOffset = strPtr(hexAddr(fn.FileOffset))
	}
	if fn.HasEnd {
		size := fn.End - fn.VA
		j.End, j.Size = strPtr(hexAddr(fn.End)), &size
	}
	return j
}

// checkOutput refuses a listing whose names and paths would exceed the output budget, before any of
// it is written, so that names referenced again and again can't multiply the output.
func checkOutput(res *inspect.Result, fs *inspect.Functions) error {
	if n, max := fs.TextBytes(), limits.OutputBudget(res.Pclntab.Size); n > max {
		return fmt.Errorf("the listing would write %d bytes of names and paths, more than the %d bytes allowed for a %d-byte table", n, max, res.Pclntab.Size)
	}
	return nil
}

// flaws counts the functions of a listing that have problems.
type flaws struct {
	n     int
	first string // the problems of the first one
}

func (f *flaws) add(fn inspect.Function) {
	if len(fn.Problems) == 0 {
		return
	}
	if f.n++; f.n == 1 {
		f.first = strings.Join(fn.Problems, ", ")
	}
}

func writeFuncsJSON(w io.Writer, path, digest string, res *inspect.Result, fs *inspect.Functions) (bad flaws, err error) {
	if err := checkOutput(res, fs); err != nil {
		return bad, err
	}
	bw := bufio.NewWriter(w)
	head := funcsHead{Schema: schemaVersion, File: fileInfo(path, digest, res), TextStart: res.TextStart,
		Addresses: addressBasis(res), FieldSources: fieldSources, Warnings: res.Warnings}
	if head.Warnings == nil {
		head.Warnings = []string{}
	}
	b, err := json.MarshalIndent(head, "", "  ")
	if err != nil {
		return bad, err
	}
	bw.Write(b[:len(b)-2]) // drop the closing "\n}" to append the list
	bw.WriteString(",\n  \"functions\": [")
	for i := 0; i < fs.Len(); i++ {
		if i > 0 {
			bw.WriteString(",")
		}
		bw.WriteString("\n    ")
		var rec bytes.Buffer
		e := json.NewEncoder(&rec)
		e.SetEscapeHTML(false)
		fn := fs.At(i)
		bad.add(fn)
		if err := e.Encode(funcRecord(fn)); err != nil {
			return bad, err
		}
		bw.Write(bytes.TrimRight(rec.Bytes(), "\n"))
	}
	bw.WriteString("\n  ]\n}\n")
	return bad, bw.Flush()
}

func writeFuncs(w io.Writer, res *inspect.Result, fs *inspect.Functions) (bad flaws, err error) {
	if err := checkOutput(res, fs); err != nil {
		return bad, err
	}
	bw := bufio.NewWriter(w)
	switch addressBasis(res) {
	case "inferred":
		fmt.Fprintf(bw, "# warning: the addresses are relative to an inferred text start (%s)\n", safe(res.TextStart.Source))
	case "unknown":
		fmt.Fprintln(bw, "# text start unknown, so the first column is an offset from the start of the text")
	}
	for _, warn := range res.Warnings {
		fmt.Fprintf(bw, "# warning: %s\n", safe(warn))
	}
	for i := 0; i < fs.Len(); i++ {
		fn := fs.At(i)
		bad.add(fn)
		size := "?"
		if fn.HasEnd {
			size = fmt.Sprint(fn.End - fn.VA)
		}
		loc := string(fn.File)
		if line := fn.StartLine; line > 0 {
			loc += fmt.Sprintf(":%d", line)
		} else if fn.EntryLine > 0 {
			loc += fmt.Sprintf(":%d", fn.EntryLine)
		}
		name := string(fn.Name)
		if fn.Name == nil {
			name = "?"
		}
		addr := "?"
		if fn.HasVA {
			addr = hexAddr(fn.VA)
		} else if !res.AddressesKnown() {
			addr = "+" + hexAddr(fs.Entry(i))
		}
		fmt.Fprintf(bw, "%s\t%s\t%s\t%s", addr, size, safe(name), safe(loc))
		if len(fn.Problems) > 0 {
			fmt.Fprintf(bw, "\t[%s]", safe(strings.Join(fn.Problems, ", ")))
		}
		fmt.Fprintln(bw)
	}
	return bad, bw.Flush()
}

// ghidraName replaces characters that Ghidra rejects in a symbol name, which in Go names are the
// spaces of instantiated generic types, with underscores, as Ghidra's own Go analyzer does.
func ghidraName(name string) string {
	return strings.Map(func(r rune) rune {
		if unicode.IsSpace(r) || !unicode.IsPrint(r) {
			return '_'
		}
		return r
	}, name)
}

func resources(res *inspect.Result) resourcesJSON {
	b := res.File.Budget()
	return resourcesJSON{b.MemoryTotal(), b.MemoryUsed(), b.WorkTotal(), b.WorkUsed()}
}

// maxAddress is the largest address names may write for a file. A 32-bit file can't hold an
// address past 32 bits, and ApplyNames.java parses addresses with Long.decode, which stops at the
// largest signed 64-bit value.
func maxAddress(ptrSize int) uint64 {
	if ptrSize == 4 {
		return 0xffffffff
	}
	return math.MaxInt64
}

// rebase moves va from the image base of the file to target, failing on underflow and when the
// result passes limit.
func rebase(va, imageBase, target, limit uint64) (uint64, bool) {
	if va < imageBase {
		return 0, false
	}
	v, carry := bits.Add64(va-imageBase, target, 0)
	return v, carry == 0 && v <= limit
}

// writeNames writes "0xADDRESS name" lines, with addresses moved from the image base of the file to
// target. A function without a name, or with a doubtful one, is skipped. Every address is checked
// before the first line is written, so an address that doesn't fit leaves the output empty.
func writeNames(w io.Writer, res *inspect.Result, fs *inspect.Functions, target uint64) (written, skipped int, err error) {
	if err := checkOutput(res, fs); err != nil {
		return 0, 0, err
	}
	imageBase, limit := res.File.ImageBase, maxAddress(res.File.PtrSize)
	for i := 0; i < fs.Len(); i++ {
		fn := fs.At(i)
		if fn.Name == nil {
			continue
		}
		if !fn.HasVA {
			return 0, 0, fmt.Errorf("function %d (%s) has no address", i, safe(string(fn.Name)))
		}
		if _, ok := rebase(fn.VA, imageBase, target, limit); !ok {
			return 0, 0, fmt.Errorf("function %s at %#x can't be moved from image base %#x to %#x, because the result would overflow or pass %#x, the largest address of a %d-bit file that ApplyNames.java accepts",
				safe(string(fn.Name)), fn.VA, imageBase, target, limit, 8*res.File.PtrSize)
		}
	}
	bw := bufio.NewWriter(w)
	for i := 0; i < fs.Len(); i++ {
		fn := fs.At(i)
		if len(fn.Name) == 0 || fn.NameDoubtful {
			skipped++
			continue
		}
		addr, _ := rebase(fn.VA, imageBase, target, limit)
		fmt.Fprintf(bw, "%#x %s\n", addr, ghidraName(string(fn.Name)))
		written++
	}
	return written, skipped, bw.Flush()
}
