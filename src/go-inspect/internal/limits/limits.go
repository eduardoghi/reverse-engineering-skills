// Package limits holds the resource policy of go-inspect.
//
// A Budget meters one analysis on two counters. The memory counter is charged with every byte read
// from the file (each read is an allocation of that size) and with the records derived from the
// tables. The work counter is charged with the bytes that searches and scans examine. Reads are
// also capped one by one at MaxRead.
//
// The standard library parsers read through the same budget, so what they read is metered, but the
// structures they build from it are not counted byte by byte. binfile checks the headers before
// calling them so that those structures stay proportional to what they read, and hides from them
// the tables they would expand most (the PE and Mach-O symbol tables). That keeps their memory
// within a small multiple of the metered reads, which is a bound, not an exact count.
//
// The values come from the executables of the validation corpus (Go 1.8 to 1.27, and releases of
// gh, rclone, caddy, hugo and restic up to 86 MB). They are several times what those files need, so
// that legitimate files are not refused, while a forged file can't make the work grow faster than
// its own size.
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

	// MaxRead bounds a single read, and so a single allocation. The largest region read in the
	// corpus is the 42 MB .rdata of an rclone build.
	MaxRead = 1 << 30

	// ScanCandidates bounds the table headers a scan decodes. Real files have one table.
	ScanCandidates = 64

	// MaxWarnings bounds the warnings kept for one file.
	MaxWarnings = 64

	// MaxSections bounds the section table handed to the standard library parsers. The Windows loader
	// refuses images with more than 96 sections, and Go executables have a few dozen at most.
	MaxSections = 4096

	// MaxFileSize is the largest file the arithmetic below is checked for.
	MaxFileSize = 1 << 40
)

// MemoryBudget is how many bytes an analysis may read and derive from a file. On the 341 files of
// the corpus the reads stay under 1.06 times the file (1.45 for garble builds, whose table is not
// found and whose regions are all scanned), and the function records add less than half the table.
// Four times the size leaves room for layouts the corpus lacks, and the constant covers the headers
// of small files. Hashing the file for the report streams it with a fixed buffer and is not
// counted.
func MemoryBudget(fileSize uint64) uint64 {
	return 4*min(fileSize, MaxFileSize) + 64<<20
}

// WorkBudget is how many bytes the searches and scans of an analysis may examine. A scan looks at
// each byte of a region once, and the corpus needs at most 1.49 times the file size.
func WorkBudget(fileSize uint64) uint64 {
	return 16*min(fileSize, MaxFileSize) + 256<<20
}

// OutputBudget is how many bytes of names and paths the listing of a table may write. The text the
// corpus emits is at most 0.93 times its table, so twice the table plus a constant leaves room,
// while names referenced again and again can't multiply the output.
func OutputBudget(tableSize uint64) uint64 {
	return 2*min(tableSize, MaxFileSize) + 16<<20
}

// ErrBudget reports that an analysis would go past one of its budgets.
var ErrBudget = errors.New("resource budget of the file exhausted")

type meter struct {
	name        string
	total, left uint64
}

func (m *meter) take(n uint64) error {
	if n > m.left {
		m.left = 0
		return fmt.Errorf("%w (%s, %d bytes allowed)", ErrBudget, m.name, m.total)
	}
	m.left -= n
	return nil
}

// Budget meters one analysis.
type Budget struct {
	memory, work meter
}

// NewBudget returns the budget for a file of the given size.
func NewBudget(fileSize uint64) *Budget {
	return NewBudgetOf(MemoryBudget(fileSize), WorkBudget(fileSize))
}

// NewBudgetOf returns a budget with explicit totals, for the tests.
func NewBudgetOf(memory, work uint64) *Budget {
	return &Budget{memory: meter{"memory", memory, memory}, work: meter{"work", work, work}}
}

// Read reserves an allocation of n bytes for data read from the file.
func (b *Budget) Read(n uint64) error {
	if n > MaxRead {
		return fmt.Errorf("%w (a single read of %d bytes, %d allowed)", ErrBudget, n, MaxRead)
	}
	return b.memory.take(n)
}

// Alloc reserves n bytes of records derived from the file.
func (b *Budget) Alloc(n uint64) error { return b.memory.take(n) }

// Work reserves the examination of n bytes.
func (b *Budget) Work(n uint64) error { return b.work.take(n) }

// MemoryUsed and WorkUsed report what was reserved so far, and MemoryTotal and WorkTotal the sizes.
func (b *Budget) MemoryUsed() uint64  { return b.memory.total - b.memory.left }
func (b *Budget) WorkUsed() uint64    { return b.work.total - b.work.left }
func (b *Budget) MemoryTotal() uint64 { return b.memory.total }
func (b *Budget) WorkTotal() uint64   { return b.work.total }

// ReaderAt charges every read to a Budget before it happens. The standard library parsers get one
// of these.
type ReaderAt struct {
	R io.ReaderAt
	B *Budget
}

func (r ReaderAt) ReadAt(p []byte, off int64) (int, error) {
	if err := r.B.Read(uint64(len(p))); err != nil {
		return 0, err
	}
	return r.R.ReadAt(p, off)
}
