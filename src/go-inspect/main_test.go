package main

import (
	"bytes"
	"encoding/binary"
	"encoding/json"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/fixtures"
	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/inspect"
)

func fixture(t *testing.T, name string) string {
	t.Helper()
	b, err := fixtures.Bytes(name)
	if err != nil {
		t.Fatal(err)
	}
	path := filepath.Join(t.TempDir(), name)
	if err := os.WriteFile(path, b, 0o644); err != nil {
		t.Fatal(err)
	}
	return path
}

func cli(args ...string) (int, string, string) {
	var out, errb bytes.Buffer
	code := run(args, &out, &errb)
	return code, out.String(), errb.String()
}

func TestInfoJSON(t *testing.T) {
	path := fixture(t, "go1.27.4-windows-amd64-strip.exe")
	code, out, stderr := cli("info", "--json", path)
	if code != exitOK {
		t.Fatalf("exit %d: %s", code, stderr)
	}
	var info struct {
		Schema    int
		File      map[string]any
		GoVersion map[string]any `json:"go_version"`
		BuildInfo struct {
			Main struct{ Path string }
			Deps []struct{ Path, Version string }
		} `json:"build_info"`
		Pclntab   map[string]any
		TextStart map[string]any `json:"text_start"`
	}
	if err := json.Unmarshal([]byte(out), &info); err != nil {
		t.Fatal(err)
	}
	if info.Schema != schemaVersion || info.File["format"] != "pe" || info.File["image_base"] != "0x140000000" {
		t.Errorf("file %v", info.File)
	}
	if info.GoVersion["value"] != "go1.27.4" || info.GoVersion["inferred"] != nil {
		t.Errorf("go_version %v", info.GoVersion)
	}
	if info.BuildInfo.Main.Path != "example.com/fixture" || len(info.BuildInfo.Deps) != 1 {
		t.Errorf("build_info %+v", info.BuildInfo)
	}
	if !strings.HasPrefix(info.TextStart["source"].(string), "moduledata.text") {
		t.Errorf("text_start %v", info.TextStart)
	}
}

func TestFuncsJSON(t *testing.T) {
	path := fixture(t, "go1.20.14-linux-386-strip")
	code, out, stderr := cli("funcs", "--json", path)
	if code != exitOK {
		t.Fatalf("exit %d: %s", code, stderr)
	}
	var fj struct {
		Functions []struct {
			VA, RVA, Name, Package, File string
			FileOffset                   *string `json:"file_offset"`
			End                          *string
			Size                         *uint64
			StartLine                    int `json:"start_line"`
		}
		FieldSources map[string]string `json:"field_sources"`
	}
	if err := json.Unmarshal([]byte(out), &fj); err != nil {
		t.Fatal(err)
	}
	found := false
	for _, f := range fj.Functions {
		if f.Name != "main.describe" {
			continue
		}
		found = true
		va, _ := strconv.ParseUint(f.VA[2:], 16, 64)
		rva, _ := strconv.ParseUint(f.RVA[2:], 16, 64)
		end, _ := strconv.ParseUint((*f.End)[2:], 16, 64)
		if va-rva != 0x8048000 || end-va != *f.Size || f.FileOffset == nil || f.Package != "main" || f.StartLine != 10 {
			t.Errorf("main.describe %+v", f)
		}
	}
	if !found || fj.FieldSources["package"] == "" {
		t.Errorf("main.describe missing or no field sources")
	}
}

var nameLine = regexp.MustCompile(`^0x[0-9a-f]+ \S+$`)

func TestNames(t *testing.T) {
	path := fixture(t, "go1.27.4-linux-amd64-pie-strip")
	code, out, stderr := cli("names", path)
	if code != exitOK || stderr != "" {
		t.Fatalf("exit %d: %s", code, stderr)
	}
	lines := strings.Split(strings.TrimSuffix(out, "\n"), "\n")
	for _, l := range lines {
		if !nameLine.MatchString(l) {
			t.Fatalf("bad line %q", l)
		}
	}
	_, rebased, _ := cli("names", "--base", "0x0", path)
	first := strings.Fields(lines[0])
	firstRebased := strings.Fields(strings.SplitN(rebased, "\n", 2)[0])
	a, _ := strconv.ParseUint(first[0][2:], 16, 64)
	b, _ := strconv.ParseUint(firstRebased[0][2:], 16, 64)
	if a-b != 0x400000 || first[1] != firstRebased[1] {
		t.Errorf("rebasing to 0 moved %s to %s", lines[0], firstRebased)
	}
	_, ghidra, _ := cli("names", "--base", "ghidra", path)
	if ghidra != out {
		t.Errorf("Ghidra keeps the link address of a PIE linked at 0x400000")
	}
}

func TestGhidraName(t *testing.T) {
	got := ghidraName("main.(*Stack[go.shape.struct { Key string; Val int }]).Pop")
	if got != "main.(*Stack[go.shape.struct_{_Key_string;_Val_int_}]).Pop" {
		t.Errorf("%q", got)
	}
}

func TestExitCodes(t *testing.T) {
	path := fixture(t, "go1.16.15-darwin-amd64-strip")
	b, _ := os.ReadFile(path)
	broken := bytes.Replace(b, []byte{0xfa, 0xff, 0xff, 0xff, 0, 0}, []byte{0, 0, 0, 0, 0, 0}, -1)
	nopcln := filepath.Join(t.TempDir(), "nopcln")
	os.WriteFile(nopcln, broken, 0o644)
	text := filepath.Join(t.TempDir(), "text.txt")
	os.WriteFile(text, []byte("line one\r\nline two\r\n"), 0o644)
	cases := []struct {
		args []string
		code int
	}{
		{nil, exitUsage},
		{[]string{"--help"}, exitOK},
		{[]string{"bogus", path}, exitUsage},
		{[]string{"funcs"}, exitUsage},
		{[]string{"funcs", "--base", "0x1", path}, exitUsage},
		{[]string{"names", "--json", path}, exitUsage},
		{[]string{"names", "--base", "xyz", path}, exitUsage},
		{[]string{"info", filepath.Join(t.TempDir(), "missing")}, exitFile},
		{[]string{"info", t.TempDir()}, exitFile},
		{[]string{"info", text}, exitFile},
		{[]string{"info", nopcln}, exitOK},
		{[]string{"funcs", nopcln}, exitNoTable},
		{[]string{"names", nopcln}, exitNoTable},
		{[]string{"funcs", path}, exitOK},
	}
	for _, c := range cases {
		if code, _, stderr := cli(c.args...); code != c.code {
			t.Errorf("%v: exit %d, want %d (%s)", c.args, code, c.code, stderr)
		}
	}
	_, out, _ := cli("info", nopcln)
	if !strings.Contains(out, "pclntab      none") || !strings.Contains(out, "go1.16.15") {
		t.Errorf("info without a table:\n%s", out)
	}
}

// Names and paths from the file can't put terminal control sequences or extra lines in text output.
func TestTextOutputEscapes(t *testing.T) {
	path := fixture(t, "go1.20.14-linux-386-strip")
	b, _ := os.ReadFile(path)
	b = bytes.Replace(b, []byte("main.describe\x00"), []byte("main.\x1b[2J\nx\xffb\x00") /* same length */, 1)
	os.WriteFile(path, b, 0o644)
	_, out, _ := cli("funcs", path)
	if strings.ContainsAny(out, "\x1b\xff") {
		t.Fatalf("raw control bytes in the output")
	}
	if !strings.Contains(out, `main.\x1b[2J\x0ax\xffb`) {
		t.Errorf("escaped name missing:\n%s", out[:200])
	}
	if got := safe("C:\\Go\\src\u202e.go"); got != `C:\Go\src\u202e.go` {
		t.Errorf("safe = %q", got)
	}
}

// zeroModulePointer removes the pointer from the moduledata of the cgo fixture to its table, which
// leaves the text start to be inferred from the .text section (the reproduction of the review).
func zeroModulePointer(t *testing.T) string {
	t.Helper()
	path := fixture(t, "go1.26.11-linux-amd64-cgo-strip")
	b, _ := os.ReadFile(path)
	res, _, err := analyzeFile(path)
	if err != nil || res.Module == nil {
		t.Fatalf("no moduledata: %v", err)
	}
	off, _ := res.File.Offset(res.Module.VA)
	copy(b[off:off+8], make([]byte, 8))
	os.WriteFile(path, b, 0o644)
	return path
}

func TestNamesRefuseInferredAddresses(t *testing.T) {
	path := zeroModulePointer(t)
	code, out, stderr := cli("names", "--base", "ghidra", path)
	if code != exitRefused || out != "" || !strings.Contains(stderr, "inferred") {
		t.Fatalf("exit %d, %d bytes out, stderr %q", code, len(out), stderr)
	}
	code, out, stderr = cli("names", "--allow-inferred-addresses", path)
	if code != exitOK || out == "" || !strings.Contains(stderr, "WARNING") {
		t.Fatalf("exit %d, %d bytes out, stderr %q", code, len(out), stderr)
	}
	_, info, _ := cli("info", "--json", path)
	if !strings.Contains(info, `"addresses": "inferred"`) {
		t.Errorf("info does not mark the addresses as inferred")
	}
	_, funcs, _ := cli("funcs", "--json", path)
	if !strings.Contains(funcs, `"addresses": "inferred"`) {
		t.Errorf("funcs does not mark the addresses as inferred")
	}
	_, text, _ := cli("funcs", path)
	if !strings.HasPrefix(text, "# warning: the addresses are relative to an inferred text start") {
		t.Errorf("funcs text starts with %q", text[:80])
	}
}

func TestNamesRebaseOverflow(t *testing.T) {
	path := fixture(t, "go1.26.11-linux-amd64-cgo-strip")
	for _, base := range []string{"ffffffffffffffff", "0xffffffffffff0000"} {
		code, out, stderr := cli("names", "--base", base, path)
		if code != exitRefused || out != "" || !strings.Contains(stderr, "overflow") {
			t.Errorf("--base %s: exit %d, %d bytes out, stderr %q", base, code, len(out), stderr)
		}
	}
	if code, _, _ := cli("names", "--base", "0", path); code != exitOK {
		t.Errorf("--base 0 refused")
	}
	if code, _, _ := cli("funcs", "--allow-inferred-addresses", path); code != exitUsage {
		t.Errorf("--allow-inferred-addresses accepted by funcs")
	}
}

// The JSON listing is written record by record and stays valid JSON.
func TestFuncsJSONStreamed(t *testing.T) {
	path := fixture(t, "go1.27.4-windows-amd64-strip.exe")
	_, out, _ := cli("funcs", "--json", path)
	var v struct {
		Addresses string
		Functions []map[string]any
	}
	if err := json.Unmarshal([]byte(out), &v); err != nil {
		t.Fatal(err)
	}
	_, info, _ := cli("info", "--json", path)
	var i struct{ Pclntab struct{ Functions int } }
	json.Unmarshal([]byte(info), &i)
	if v.Addresses != "confirmed" || len(v.Functions) != i.Pclntab.Functions {
		t.Errorf("addresses %q, %d functions of %d", v.Addresses, len(v.Functions), i.Pclntab.Functions)
	}
}

func TestRebase(t *testing.T) {
	for _, c := range []struct {
		va, base, target, want uint64
		ok                     bool
	}{
		{0x401000, 0x400000, 0x100000, 0x101000, true},
		{0x401000, 0x400000, 0, 0x1000, true},
		{0x3ff000, 0x400000, 0, 0, false},
		{0x401000, 0x400000, ^uint64(0), 0, false},
	} {
		got, ok := rebase(c.va, c.base, c.target, ^uint64(0))
		if ok != c.ok || (ok && got != c.want) {
			t.Errorf("rebase(%#x, %#x, %#x) = %#x, %v", c.va, c.base, c.target, got, ok)
		}
	}
}

// names refuses a base that puts an address past what the file's width holds or past the largest
// value ApplyNames.java parses.
func TestNamesAddressWidth(t *testing.T) {
	for _, c := range []struct{ fixture, base string }{
		{"go1.20.14-linux-386-strip", "0xfffff000"},              // past 32 bits
		{"go1.27.4-linux-amd64-pie-strip", "0x8000000000000000"}, // past Long.MAX_VALUE
	} {
		path := fixture(t, c.fixture)
		code, out, stderr := cli("names", "--base", c.base, path)
		if code != exitRefused || out != "" || !strings.Contains(stderr, "ApplyNames.java") {
			t.Errorf("%s --base %s: exit %d, %d bytes out, stderr %q", c.fixture, c.base, code, len(out), stderr)
		}
	}
	if code, _, _ := cli("names", "--base", "0x10000", fixture(t, "go1.20.14-linux-386-strip")); code != exitOK {
		t.Errorf("a base inside 32 bits was refused")
	}
}

// The JSON outputs keep schema 1, and the resource counters of info have exactly these fields, in
// bytes, with the used values within their budgets.
func TestResourceSchema(t *testing.T) {
	path := fixture(t, "go1.20.14-linux-386-strip")
	_, out, _ := cli("info", "--json", path)
	var info map[string]json.RawMessage
	if err := json.Unmarshal([]byte(out), &info); err != nil {
		t.Fatal(err)
	}
	if string(info["schema"]) != "1" {
		t.Errorf("info schema %s", info["schema"])
	}
	var r map[string]uint64
	if err := json.Unmarshal(info["resources"], &r); err != nil {
		t.Fatal(err)
	}
	keys := []string{"memory_budget", "memory_used", "work_budget", "work_used"}
	if len(r) != len(keys) {
		t.Errorf("resources %v", r)
	}
	for _, k := range keys {
		if _, ok := r[k]; !ok {
			t.Errorf("resources lacks %s", k)
		}
	}
	if r["memory_used"] == 0 || r["memory_used"] > r["memory_budget"] || r["work_used"] > r["work_budget"] {
		t.Errorf("resources %v", r)
	}
	_, funcs, _ := cli("funcs", "--json", path)
	if !strings.HasPrefix(funcs, "{\n  \"schema\": 1,") {
		t.Errorf("funcs schema: %q", funcs[:40])
	}
}

// patched writes a fixture with some bytes changed by change, which gets the bytes and the analysis
// of the unchanged file.
func patched(t *testing.T, name string, change func(b []byte, res *inspect.Result)) string {
	t.Helper()
	path := fixture(t, name)
	res, _, err := analyzeFile(path)
	if err != nil {
		t.Fatal(err)
	}
	b, _ := os.ReadFile(path)
	change(b, res)
	if err := os.WriteFile(path, b, 0o644); err != nil {
		t.Fatal(err)
	}
	return path
}

// The fixture of the Go 1.20 layout is 32-bit and little-endian, with header words for nfunc, nfiles,
// textStart, funcnametab, cutab, filetab, pctab and pclntable.
const linux386 = "go1.20.14-linux-386-strip"

func headerWord(b []byte, res *inspect.Result, word int) []byte {
	return b[res.Pclntab.Offset+8+4*uint64(word):][:4]
}

// recordField is field k of the record of function i, where field 0 is the entry and 1 the name.
func recordField(b []byte, res *inspect.Result, i, k int) []byte {
	data := b[res.Pclntab.Offset+uint64(binary.LittleEndian.Uint32(headerWord(b, res, 7))):]
	record := binary.LittleEndian.Uint32(data[8*i+4:])
	return data[record+4*uint32(k):][:4]
}

func set(field []byte, v uint32) { binary.LittleEndian.PutUint32(field, v) }

// A race build has C++ constructors with two names for one address.
func TestFunctionsAtTheSameAddress(t *testing.T) {
	path := patched(t, linux386, func(b []byte, res *inspect.Result) {
		entry := binary.LittleEndian.Uint32(recordField(b, res, 3, 0))
		data := b[res.Pclntab.Offset+uint64(binary.LittleEndian.Uint32(headerWord(b, res, 7))):]
		set(data[8*2:], entry)
		set(recordField(b, res, 2, 0), entry)
	})
	code, out, stderr := cli("funcs", path)
	if code != exitOK || stderr != "" || strings.Contains(out, "\t?\t") {
		t.Errorf("exit %d, stderr %q", code, stderr)
	}
}

// Neither of two functions at one address has an end when the next entry is before them. A last
// function of no size, as C code of old cgo programs can be, has no end and no problem.
func TestFunctionsWithoutAnEnd(t *testing.T) {
	entries := func(b []byte, res *inspect.Result) []byte {
		return b[res.Pclntab.Offset+uint64(binary.LittleEndian.Uint32(headerWord(b, res, 7))):]
	}
	shared := patched(t, linux386, func(b []byte, res *inspect.Result) {
		data := entries(b, res)
		// Functions 2 and 3 get one address, and function 4 one before it.
		same := binary.LittleEndian.Uint32(recordField(b, res, 2, 0))
		for i, v := range map[int]uint32{3: same, 4: 0} {
			set(data[8*i:], v)
			set(recordField(b, res, i, 0), v)
		}
	})
	last := patched(t, linux386, func(b []byte, res *inspect.Result) {
		data, n := entries(b, res), int(res.Table.NFunc)
		copy(data[8*n:][:4], data[8*(n-1):][:4])
	})
	for path, want := range map[string]struct{ unknown, problems int }{shared: {2, 2}, last: {1, 0}} {
		_, out, _ := cli("funcs", path)
		if strings.Count(out, "\t?\t") != want.unknown || strings.Count(out, "so the end is unknown") != want.problems {
			t.Errorf("%d ends unknown and %d problems, want %v", strings.Count(out, "\t?\t"), strings.Count(out, "so the end is unknown"), want)
		}
	}
}

// Go 1.2 to 1.7 count the source files without entry 0 of the file table, which later releases count
// too. Lowering the count of a Go 1.8 table by one gives the older form of the same table.
func TestFileCountOfGo12To17(t *testing.T) {
	const name = "go1.8.7-windows-386-strip.exe"
	_, want, _ := cli("funcs", fixture(t, name))
	path := patched(t, name, func(b []byte, res *inspect.Result) {
		data := b[res.Pclntab.Offset:]
		// The offset of the file table follows the function table.
		off := binary.LittleEndian.Uint32(data[8+4+(2*res.Table.NFunc+1)*4:])
		set(data[off:], uint32(res.Table.NFiles)-1)
	})
	if code, out, stderr := cli("funcs", path); code != exitOK || stderr != "" || out != want {
		t.Errorf("exit %d, stderr %q, same listing %t", code, stderr, out == want)
	}
}

// The C code of Go 1.2 to 1.4 programs has tables with no bytes, whose offsets are of whatever
// follows, or tables that give no file and no line from the first byte.
func TestTablesOfCCode(t *testing.T) {
	const name = "go1.8.7-windows-386-strip.exe"
	// Field 4 of a record of this layout is pcsp, 5 pcfile and 6 pcln, after the entry and the name.
	record := func(b []byte, res *inspect.Result, i int) []byte {
		data := b[res.Pclntab.Offset:]
		return data[binary.LittleEndian.Uint32(data[8+4+(2*i+1)*4:]):]
	}
	_, whole, _ := cli("funcs", fixture(t, name))
	line := strings.Split(whole, "\n")[2]
	noBytes := patched(t, name, func(b []byte, res *inspect.Result) {
		r := record(b, res, 2)
		copy(r[4*4:][:4], r[4*6:])
		copy(r[4*5:][:4], r[4*6:])
	})
	// The eight bytes of the header have two zeros at offset 4.
	noValue := patched(t, name, func(b []byte, res *inspect.Result) {
		r := record(b, res, 2)
		set(r[4*5:], 4)
		set(r[4*6:], 4)
	})
	for _, path := range []string{noBytes, noValue} {
		code, out, stderr := cli("funcs", path)
		got := strings.Split(out, "\n")[2]
		if code != exitOK || stderr != "" || got == line || !strings.HasPrefix(line, strings.TrimRight(got, "\t")) || strings.Contains(got, ".go:") {
			t.Errorf("exit %d, stderr %q, line %q instead of %q", code, stderr, got, line)
		}
	}
}
