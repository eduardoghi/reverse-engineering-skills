package main

import (
	"bufio"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"runtime/debug"
	"strings"
	"unicode"
	"unicode/utf8"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/inspect"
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
	Warnings       []string         `json:"warnings"`
}

func infoJSON(path, digest string, res *inspect.Result) infoOut {
	out := infoOut{Schema: schemaVersion, File: fileInfo(path, digest, res), GoVersion: res.GoVersion,
		BuildInfoError: res.BuildError, PclntabError: res.TableError, TextStart: res.TextStart, Warnings: res.Warnings}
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
	VA         string   `json:"va"`
	RVA        string   `json:"rva"`
	FileOffset *string  `json:"file_offset"`
	End        *string  `json:"end"`
	Size       *uint64  `json:"size"`
	Name       string   `json:"name"`
	Package    string   `json:"package"`
	File       string   `json:"file"`
	EntryLine  int      `json:"entry_line"`
	StartLine  int      `json:"start_line"`
	Problems   []string `json:"problems,omitempty"`
}

type funcsOut struct {
	Schema       int               `json:"schema"`
	File         fileJSON          `json:"file"`
	TextStart    *inspect.Sourced  `json:"text_start"`
	FieldSources map[string]string `json:"field_sources"`
	Warnings     []string          `json:"warnings"`
	Functions    []funcJSON        `json:"functions"`
}

// fieldSources documents, once per output, where each function field comes from.
var fieldSources = map[string]string{
	"va":          "function table entry plus the text start for Go 1.18 and later",
	"rva":         "va minus file.image_base",
	"file_offset": "va mapped through the loadable regions of the container, null when no file bytes back it",
	"end":         "entry of the next function in the table, so it includes alignment padding. Null when the table gives no larger entry",
	"size":        "end minus va",
	"name":        "function name table",
	"package":     "inferred from the name with the rules of debug/gosym, and empty for compiler generated names",
	"file":        "file table, for the entry instruction",
	"entry_line":  "line table at the entry instruction, 0 when unknown",
	"start_line":  "startLine field of the function data (Go 1.20 and later), 0 when absent",
}

func funcsJSON(path, digest string, res *inspect.Result, funcs []inspect.Function) funcsOut {
	out := funcsOut{Schema: schemaVersion, File: fileInfo(path, digest, res), TextStart: res.TextStart,
		FieldSources: fieldSources, Warnings: res.Warnings, Functions: make([]funcJSON, 0, len(funcs))}
	if out.Warnings == nil {
		out.Warnings = []string{}
	}
	known := res.TextStartKnown()
	for _, fn := range funcs {
		j := funcJSON{VA: hexAddr(fn.VA), RVA: hexAddr(fn.RVA), Name: fn.Name, Package: fn.Package, File: fn.File,
			EntryLine: fn.EntryLine, StartLine: fn.StartLine, Problems: fn.Problems}
		if !known {
			j.VA, j.RVA = "", ""
		}
		if fn.HasFileOffset {
			s := hexAddr(fn.FileOffset)
			j.FileOffset = &s
		}
		if fn.End != 0 && known {
			s := hexAddr(fn.End)
			size := fn.End - fn.VA
			j.End, j.Size = &s, &size
		}
		out.Functions = append(out.Functions, j)
	}
	return out
}

func writeFuncs(w io.Writer, res *inspect.Result, funcs []inspect.Function) error {
	bw := bufio.NewWriter(w)
	known := res.TextStartKnown()
	if !known {
		fmt.Fprintln(bw, "# text start unknown, so the first column is an offset from the start of the text")
	}
	for _, warn := range res.Warnings {
		fmt.Fprintf(bw, "# warning: %s\n", safe(warn))
	}
	for _, fn := range funcs {
		size := "?"
		if fn.End != 0 {
			size = fmt.Sprint(fn.End - fn.VA)
		}
		loc := fn.File
		if line := fn.StartLine; line > 0 {
			loc += fmt.Sprintf(":%d", line)
		} else if fn.EntryLine > 0 {
			loc += fmt.Sprintf(":%d", fn.EntryLine)
		}
		name := fn.Name
		if name == "" {
			name = "?"
		}
		fmt.Fprintf(bw, "%#x\t%s\t%s\t%s", fn.VA, size, safe(name), safe(loc))
		if len(fn.Problems) > 0 {
			fmt.Fprintf(bw, "\t[%s]", safe(strings.Join(fn.Problems, "; ")))
		}
		fmt.Fprintln(bw)
	}
	return bw.Flush()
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

// writeNames writes "0xADDRESS name" lines. Addresses are moved from the image base of the file to
// target, the image base the disassembler used.
func writeNames(w io.Writer, res *inspect.Result, funcs []inspect.Function, target uint64) (written, skipped int, err error) {
	bw := bufio.NewWriter(w)
	imageBase := res.File.ImageBase
	for _, fn := range funcs {
		if fn.Name == "" {
			skipped++
			continue
		}
		addr := fn.VA - imageBase + target
		fmt.Fprintf(bw, "%#x %s\n", addr, ghidraName(fn.Name))
		written++
	}
	return written, skipped, bw.Flush()
}
