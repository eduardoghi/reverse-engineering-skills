// Package fixtures loads the executables of tests/fixtures/go and their manifest for the tests.
package fixtures

import (
	"bytes"
	"compress/gzip"
	"encoding/json"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"sort"
)

// Reference is the data recorded by make_fixtures.py from the same program built with symbols.
type Reference struct {
	BuildInfo *struct {
		GoVersion string     `json:"go_version"`
		Main      string     `json:"main"`
		Deps      [][]string `json:"deps"`
	} `json:"build_info"`
	RuntimeText string     `json:"runtime_text"`
	Functions   [][]string `json:"functions"`
}

// Fixture is one entry of the manifest.
type Fixture struct {
	Toolchain string    `json:"toolchain"`
	GOOS      string    `json:"goos"`
	GOARCH    string    `json:"goarch"`
	Kind      string    `json:"kind"`
	SHA256    string    `json:"sha256"`
	Size      int64     `json:"size"`
	Reference Reference `json:"reference"`
}

// Manifest is tests/fixtures/go/manifest.json.
type Manifest struct {
	SourceLines map[string]map[string]int `json:"source_lines"` // file name, then function name
	Fixtures    map[string]Fixture        `json:"fixtures"`
}

// Dir is the fixture directory of the repository.
func Dir() string {
	_, file, _, _ := runtime.Caller(0)
	return filepath.Join(filepath.Dir(file), "..", "..", "..", "..", "tests", "fixtures", "go")
}

// Load reads the manifest.
func Load() (*Manifest, error) {
	b, err := os.ReadFile(filepath.Join(Dir(), "manifest.json"))
	if err != nil {
		return nil, err
	}
	var m Manifest
	return &m, json.Unmarshal(b, &m)
}

// Names lists the fixtures in a stable order.
func (m *Manifest) Names() []string {
	var names []string
	for n := range m.Fixtures {
		names = append(names, n)
	}
	sort.Strings(names)
	return names
}

// Bytes decompresses one fixture.
func Bytes(name string) ([]byte, error) {
	b, err := os.ReadFile(filepath.Join(Dir(), name+".gz"))
	if err != nil {
		return nil, err
	}
	z, err := gzip.NewReader(bytes.NewReader(b))
	if err != nil {
		return nil, err
	}
	return io.ReadAll(z)
}
