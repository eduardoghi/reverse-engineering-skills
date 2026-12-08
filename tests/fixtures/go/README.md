# Go fixtures

Executables built from `src/` with the official Go toolchains, gzip-compressed. The tests read them
with `go-inspect` and with the Go unit tests and never run them.

| Fixture | Case it covers |
|---|---|
| `go1.8.7-windows-386-strip.exe` | Go 1.2 table layout, PE32, no build information, table found by scanning |
| `go1.12.17-linux-arm64-sym` | symbol table kept (`-ldflags=-w`), version read from `runtime.buildVersion` |
| `go1.16.15-darwin-amd64-strip` | Go 1.16 layout, Mach-O, build information with pointers |
| `go1.18.10-windows-arm64-strip.exe` | Go 1.18 layout, PE for ARM64 |
| `go1.20.14-linux-386-strip` | Go 1.20 layout with `startLine`, ELF32 |
| `go1.26.11-linux-amd64-cgo-strip` | external linker, so the Go text starts after the C code of `.text` |
| `go1.27.4-windows-amd64-strip.exe` | text start taken from a moduledata found through its pointer to the table |
| `go1.27.4-darwin-arm64-strip` | Mach-O for ARM64, moduledata in `__go_module`, entry from `LC_MAIN` |
| `go1.27.4-linux-amd64-pie-strip` | `-buildmode=pie` (ELF type DYN) |

- `src/` is the program, written for these tests. `extra_old.go`, `generic_go118.go` and the cgo
  files are selected by build tags, so older toolchains build the same program without the parts
  they cannot compile. `src/dep` is a local module replaced in `go.mod`, which gives the fixtures a
  dependency without downloads.
- `manifest.json` records the toolchain URLs and SHA-256 hashes, the build command of each fixture
  (`WORK` and `OUTPUT` stand for the work directory and the output file), the size and hash of the
  executable and of its gzip file, and the reference data. That data comes from the same program
  built with its symbol table and read with `go tool nm` and `go version -m` of Go 1.27.4. It has
  the `runtime.text` address, the user functions with their addresses, and the build information.
  `source_lines` holds the line of each `func` keyword in `src/`.
- `licenses/Go-LICENSE` is the license of the Go toolchain, whose runtime and standard library
  are compiled into every fixture. The cgo fixture also contains the C start-up objects of glibc
  and GCC, which their licenses allow in compiled programs.

## Regeneration

Linux x86-64 with Python 3, plus gcc and binutils `strip` for the cgo fixture. The script
downloads the seven toolchain archives into `--cache` (or uses the ones there) and checks their
hashes.

```sh
python3 tests/fixtures/go/make_fixtures.py --cache ~/go-archives --output /tmp/go-fixtures
```

Omit `--output` to refresh the checked-in files. `--output` may name a directory that doesn't exist
yet. Eight fixtures come out byte for byte the same from any work directory. The Go 1.12 fixture
does not, because in module mode that release compiles a generated `_gomod_.go` from a random
temporary directory of the go command, whose path lands in the file table and in the build ID. Its
names, addresses and lines don't change. The `symbols_sha256` of the Go 1.8 and 1.12 references
depends on the work directory too, because their DWARF records it. The tests check the stored
fixtures against their recorded hashes, so after regenerating, compare the reference data of those
two instead of their bytes.
