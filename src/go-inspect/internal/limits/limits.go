// Package limits holds the resource policy of go-inspect. Every byte read from the file, by this
// program or by the standard library parsers it calls, goes through a Budget, and the sizes that
// decide how much memory and output a file can cause are bounded here.
//
// The bounds come from the executables of the validation corpus (Go 1.8 to 1.27, and releases of
// gh, rclone, caddy, hugo and restic up to 86 MB). The values are several times what those files
// need, so that legitimate files are never refused, while a forged file can't make the work grow
// faster than its own size.
package limits

import (
	"errors"
	"fmt"
	"io"
)

const (
	// MaxNameLen bounds one function or file name. The longest seen is 1,255 bytes (generic
	// instantiations in rclone).
	MaxNameLen = 64 << 10

	// ScanCandidates bounds the table headers a scan decodes. Real files have one table.
	ScanCandidates = 64

	// MaxWarnings bounds the warnings kept for one file.
	MaxWarnings = 64

	// MaxFileSize is the largest file the arithmetic below is checked for.
	MaxFileSize = 1 << 40
)

// ReadBudget is how many bytes the analysis of a file may read in all, the standard library parsers
// and the build information reader included. On the 336 files of the corpus the analysis reads at
// most 1.13 times the file size, and 1.45 times for garble builds, whose table is not found and
// whose regions are all scanned. Four times the size leaves room for layouts the corpus lacks, and
// the constant covers the headers of small files. Hashing the file for the report streams it with
// a fixed buffer and is not counted, since it holds no memory in proportion to the file.
func ReadBudget(fileSize uint64) uint64 {
	return 4*min(fileSize, MaxFileSize) + 64<<20
}

// OutputBudget is how many bytes of names and paths the listing of a table may write. The text the
// corpus emits is at most 0.93 times its table, so twice the table plus a constant leaves room,
// while names referenced again and again can't multiply the output.
func OutputBudget(tableSize uint64) uint64 {
	return 2*min(tableSize, MaxFileSize) + 16<<20
}

// ErrBudget reports that a read would go past the read budget.
var ErrBudget = errors.New("the read budget of the file is exhausted")

// Budget counts the bytes read from one file.
type Budget struct {
	total, left uint64
}

// NewBudget returns a budget of n bytes.
func NewBudget(n uint64) *Budget { return &Budget{total: n, left: n} }

// Take reserves n bytes, or fails without reserving anything.
func (b *Budget) Take(n uint64) error {
	if n > b.left {
		b.left = 0
		return fmt.Errorf("%w (%d bytes allowed)", ErrBudget, b.total)
	}
	b.left -= n
	return nil
}

// Used is the number of bytes reserved so far.
func (b *Budget) Used() uint64 { return b.total - b.left }

// Total is the size of the budget.
func (b *Budget) Total() uint64 { return b.total }

// ReaderAt charges every read to a Budget before it happens. The standard library parsers get one
// of these, so that what they read, and the memory that grows with it, stays within the budget.
type ReaderAt struct {
	R io.ReaderAt
	B *Budget
}

func (r ReaderAt) ReadAt(p []byte, off int64) (int, error) {
	if err := r.B.Take(uint64(len(p))); err != nil {
		return 0, err
	}
	return r.R.ReadAt(p, off)
}
