package inspect

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"runtime/debug"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/limits"
)

// The build information blob, as debug/buildinfo of the Go source tree reads it (see LICENSE-Go).
// debug/buildinfo opens the container again with debug/elf, debug/pe or debug/macho, so this reads
// the blob from the container already open, with the same rules, and leaves the parsing of the
// module text to runtime/debug.ParseBuildInfo.
//
// The blob is a 32-byte header that starts with buildInfoMagic at a 16-byte aligned address. From Go
// 1.18 the version and module strings follow it, each prefixed by its length as a varint. Before
// that, the header holds pointers to two Go string headers.
var buildInfoMagic = []byte("\xff Go buildinf:")

const (
	buildInfoAlign      = 16
	buildInfoHeaderSize = 32
	buildInfoChunk      = 1 << 20
)

var (
	errNoBuildInfo        = errors.New("no build information (Go 1.12 and older don't write it)")
	errTruncatedBuildInfo = errors.New("build information header is truncated")
)

// buildInfoArea is where debug/buildinfo looks for the blob. ELF and Mach-O files have a section of
// its own. In PE files it is the first section with bytes in the file and exactly the flags of
// initialized, readable and writable data, ignoring the alignment. A section with no bytes in the
// file (SizeOfRawData 0) is passed over, as debug/buildinfo and go version -m do.
func (res *Result) buildInfoArea() (start, size uint64, ok bool) {
	f := res.File
	switch f.Format {
	case "elf":
		if s, ok := f.Section(".go.buildinfo"); ok {
			return s.VA, s.Size, true
		}
	case "macho":
		if s, ok := f.Section("__go_buildinfo"); ok {
			return s.VA, s.Size, true
		}
	case "pe":
		const data = 0x00000040 | 0x40000000 | 0x80000000 // initialized data, read, write
		const align32 = 0x600000
		for _, s := range f.Sections {
			if s.VA != f.ImageBase && s.FileSize != 0 && s.Flags&^align32 == data {
				return s.VA, s.Size, true
			}
		}
	}
	return 0, 0, false
}

// readBuildInfo finds and decodes the blob. It returns errNoBuildInfo when the file has none. When
// only the module text can't be read, it returns the Go version along with the error.
func (res *Result) readBuildInfo() (*debug.BuildInfo, error) {
	f := res.File
	start, size, ok := res.buildInfoArea()
	if !ok || size == 0 {
		return nil, errNoBuildInfo
	}
	addr, err := res.searchBuildInfo(start, size)
	if err != nil {
		return nil, err
	}
	header, err := f.ReadUpTo(addr, buildInfoHeaderSize)
	if err != nil || len(header) < buildInfoHeaderSize {
		return nil, errTruncatedBuildInfo
	}
	var vers, mod string
	var modErr error
	flags := header[15]
	if flags&2 != 0 { // inline strings, Go 1.18 and later
		var next uint64
		if vers, next, err = res.varintString(addr + buildInfoHeaderSize); err != nil {
			return nil, err
		}
		mod, _, modErr = res.varintString(next)
	} else { // pointers to string headers, Go 1.13 to 1.17
		ptrSize := int(header[14])
		if ptrSize != 4 && ptrSize != 8 {
			return nil, fmt.Errorf("build information pointer size %d", ptrSize)
		}
		var order binary.ByteOrder = binary.LittleEndian
		if flags&1 != 0 {
			order = binary.BigEndian
		}
		ptr := func(b []byte) uint64 {
			if ptrSize == 4 {
				return uint64(order.Uint32(b))
			}
			return order.Uint64(b)
		}
		if vers, err = res.goString(ptr(header[16:]), ptrSize, ptr); err != nil {
			return nil, fmt.Errorf("Go version of the build information: %w", err)
		}
		mod, modErr = res.goString(ptr(header[16+ptrSize:]), ptrSize, ptr)
	}
	if vers == "" {
		return nil, errors.New("build information without a Go version")
	}
	// The module text is framed by two 16-byte sentinels (cmd/go/internal/modload infoStart and
	// infoEnd).
	switch {
	case modErr != nil:
		mod = ""
	case len(mod) >= 33 && mod[len(mod)-17] == '\n':
		mod = mod[16 : len(mod)-16]
	case mod != "":
		mod, modErr = "", errors.New("it is not framed as Go writes it")
	}
	bi, err := debug.ParseBuildInfo(mod)
	if err != nil {
		bi, modErr = &debug.BuildInfo{}, err
	}
	bi.GoVersion = vers
	if modErr != nil {
		return bi, fmt.Errorf("module text of the build information: %w", modErr)
	}
	return bi, nil
}

// searchBuildInfo looks for the magic at aligned addresses of the area, a chunk at a time. Each byte
// of the area is read and examined once.
func (res *Result) searchBuildInfo(start, size uint64) (uint64, error) {
	f := res.File
	end := start + size
	if end < start {
		return 0, errors.New("build information area wraps around")
	}
	start = (start + buildInfoAlign - 1) &^ (buildInfoAlign - 1)
	for start < end {
		chunk, err := f.ReadUpTo(start, min(buildInfoChunk, end-start))
		if errors.Is(err, limits.ErrBudget) {
			return 0, err
		}
		// The area may go on into memory that has no bytes in the file.
		if err != nil || len(chunk) == 0 {
			return 0, errNoBuildInfo
		}
		if err := f.Budget().Work(uint64(len(chunk))); err != nil {
			return 0, err
		}
		for data, at := chunk, uint64(0); ; {
			i := bytes.Index(data, buildInfoMagic)
			if i < 0 {
				break
			}
			pos := at + uint64(i)
			if pos%buildInfoAlign == 0 {
				if end-(start+pos) < buildInfoHeaderSize {
					return 0, errTruncatedBuildInfo
				}
				return start + pos, nil
			}
			skip := uint64(i) + 1
			at += skip
			data = data[skip:]
		}
		start += uint64(len(chunk))
	}
	return 0, errNoBuildInfo
}

// varintString reads a string prefixed by its length as a varint, up to the end of its region.
func (res *Result) varintString(addr uint64) (string, uint64, error) {
	b, err := res.File.ReadUpTo(addr, binary.MaxVarintLen64)
	if err != nil {
		return "", 0, err
	}
	n, k := binary.Uvarint(b)
	if k <= 0 {
		return "", 0, errors.New("bad string length in the build information")
	}
	addr += uint64(k)
	data, err := res.File.ReadUpTo(addr, n)
	if err != nil {
		return "", 0, err
	}
	if uint64(len(data)) < n {
		return "", 0, errors.New("build information string goes past the end of its region")
	}
	return string(data), addr + n, nil
}

// goString reads a Go string header (pointer and length) at addr and the bytes it points at. The
// string is empty when addr is 0 or in the zero-filled memory of a region, where the linker puts a
// variable that holds nothing.
func (res *Result) goString(addr uint64, ptrSize int, ptr func([]byte) uint64) (string, error) {
	if r, ok := res.File.RegionAt(addr); addr == 0 || ok && addr-r.VA >= r.FileSize {
		return "", nil
	}
	hdr, err := res.File.ReadVA(addr, uint64(2*ptrSize))
	if err != nil {
		return "", err
	}
	n := ptr(hdr[ptrSize:])
	if n == 0 {
		return "", nil
	}
	data, err := res.File.ReadVA(ptr(hdr), n)
	return string(data), err
}
