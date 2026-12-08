//go:build corpus

package inspect

import (
	"debug/gosym"
	"flag"
	"io/fs"
	"os"
	"path/filepath"
	"testing"
)

// The corpus test compares the function table reader with debug/gosym on every file under a
// directory of real Go executables. It is excluded from normal runs because the corpus lives
// outside the repository.
//
//	go test -tags corpus ./internal/inspect -run Corpus -corpus DIR
var corpus = flag.String("corpus", "", "directory of Go executables")

func TestCorpusMatchesGosym(t *testing.T) {
	if *corpus == "" {
		t.Fatal("-corpus is required")
	}
	files, funcs := 0, 0
	err := filepath.WalkDir(*corpus, func(path string, d fs.DirEntry, err error) error {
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
		if err != nil || res.Table == nil {
			t.Logf("%s: no table (%v, %s)", path, err, resErr(res))
			return nil
		}
		files++
		lt := gosym.NewLineTable(res.Table.Data(), res.TextStartAddr())
		tab, err := gosym.NewTable(nil, lt)
		if err != nil {
			t.Errorf("%s: gosym: %v", path, err)
			return nil
		}
		mine, _ := res.Functions()
		if len(tab.Funcs) != mine.Len() {
			t.Errorf("%s: gosym has %d functions, go-inspect %d", path, len(tab.Funcs), mine.Len())
			return nil
		}
		bad := 0
		for i, g := range tab.Funcs {
			m := mine.At(i)
			file, line, _ := tab.PCToLine(g.Entry)
			if line < 0 {
				// Functions without a line table (go:buildid and other linker symbols). gosym
				// returns -1, or for Go 1.2 to 1.15 a value decoded from the table header.
				line = 0
			}
			if g.Entry != m.VA || g.End != m.End || g.Name != string(m.Name) || file != string(m.File) || line != m.EntryLine {
				if bad < 3 {
					t.Errorf("%s: function %d: gosym %#x-%#x %q %s:%d, go-inspect %#x-%#x %q %s:%d", path, i,
						g.Entry, g.End, g.Name, file, line, m.VA, m.End, m.Name, m.File, m.EntryLine)
				}
				bad++
			}
		}
		funcs += mine.Len()
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("%d files, %d functions compared with debug/gosym", files, funcs)
	if testing.Verbose() {
		os.Stdout.WriteString("")
	}
}

func resErr(res *Result) string {
	if res == nil {
		return ""
	}
	return res.TableError
}
