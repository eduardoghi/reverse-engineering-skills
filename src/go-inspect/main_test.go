package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/fixtures"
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
