// Command go-inspect reads the Go metadata of an executable without running it.
//
//	go-inspect info  [--json] FILE
//	go-inspect funcs [--json] FILE
//	go-inspect names [--base ADDRESS|ghidra] FILE
//
// info prints the container (format, architecture, image base), the compiler version, the module,
// its dependencies and build settings, and where the function table is. funcs lists every function
// of the table with its addresses, bounds, package, file and line. names writes "0xADDRESS name"
// lines for ApplyNames.java in Ghidra, at the link-time addresses or rebased with --base.
//
// ELF, PE and Mach-O files built by Go 1.2 and later are read, with or without symbols. The input
// is treated as untrusted, and every offset, size and count is checked before it is used.
package main

import (
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"strconv"
	"strings"

	"github.com/eduardoghi/reverse-engineering-skills/src/go-inspect/internal/inspect"
)

const usage = `usage:
  go-inspect info  [--json] FILE
  go-inspect funcs [--json] FILE
  go-inspect names [--base ADDRESS|ghidra] FILE

info   compiler version, module, dependencies, build settings and where the Go tables are
funcs  every function of the Go function table, with addresses, bounds, package, file and line
names  "0xADDRESS name" lines for ApplyNames.java at the link-time addresses. --base moves them to
       the image base a disassembler used, and --base ghidra to the one Ghidra picks by default
`

// Exit codes. A file without a Go function table is not an error for info, but funcs and names have
// nothing to print.
const (
	exitOK      = 0
	exitNoTable = 1
	exitUsage   = 2
	exitFile    = 3
)

func main() {
	os.Exit(run(os.Args[1:], os.Stdout, os.Stderr))
}

func run(args []string, stdout, stderr io.Writer) int {
	if len(args) == 0 || args[0] == "-h" || args[0] == "--help" || args[0] == "help" {
		fmt.Fprint(stdout, usage)
		if len(args) == 0 {
			return exitUsage
		}
		return exitOK
	}
	cmd := args[0]
	fs := flag.NewFlagSet(cmd, flag.ContinueOnError)
	fs.SetOutput(stderr)
	jsonOut := fs.Bool("json", false, "write JSON")
	base := fs.String("base", "", "image base the addresses of names are rebased to (hexadecimal, or ghidra)")
	switch cmd {
	case "info", "funcs", "names":
	default:
		fmt.Fprintf(stderr, "go-inspect: unknown command %q\n%s", cmd, usage)
		return exitUsage
	}
	if err := fs.Parse(args[1:]); err != nil {
		return exitUsage
	}
	if fs.NArg() != 1 {
		fmt.Fprintf(stderr, "go-inspect %s: expected one FILE\n%s", cmd, usage)
		return exitUsage
	}
	if cmd != "names" && *base != "" {
		fmt.Fprintf(stderr, "go-inspect %s: --base only applies to names\n", cmd)
		return exitUsage
	}
	if cmd == "names" && *jsonOut {
		fmt.Fprintln(stderr, "go-inspect names: the output is always in the ApplyNames.java format, and funcs --json writes JSON")
		return exitUsage
	}
	path := fs.Arg(0)
	res, digest, err := analyzeFile(path)
	if err != nil {
		fmt.Fprintf(stderr, "go-inspect: %s: %s\n", safe(path), safe(err.Error()))
		return exitFile
	}
	switch cmd {
	case "info":
		if *jsonOut {
			err = writeJSON(stdout, infoJSON(path, digest, res))
		} else {
			err = writeInfo(stdout, path, digest, res)
		}
		if err != nil {
			fmt.Fprintf(stderr, "go-inspect: %v\n", err)
			return exitFile
		}
		return exitOK
	case "funcs":
		if res.Table == nil {
			fmt.Fprintf(stderr, "go-inspect: %s: %s\n", safe(path), safe(res.TableError))
			return exitNoTable
		}
		funcs := res.Functions()
		if *jsonOut {
			err = writeJSON(stdout, funcsJSON(path, digest, res, funcs))
		} else {
			err = writeFuncs(stdout, res, funcs)
		}
		if err != nil {
			fmt.Fprintf(stderr, "go-inspect: %v\n", err)
			return exitFile
		}
		return exitOK
	default: // names
		if res.Table == nil {
			fmt.Fprintf(stderr, "go-inspect: %s: %s\n", safe(path), safe(res.TableError))
			return exitNoTable
		}
		if !res.TextStartKnown() {
			fmt.Fprintf(stderr, "go-inspect: %s: the text start is unknown, so the functions have no addresses\n", safe(path))
			return exitNoTable
		}
		target := res.File.ImageBase
		if *base == "ghidra" {
			target = res.File.GhidraImageBase()
		} else if *base != "" {
			v, err := strconv.ParseUint(strings.TrimPrefix(strings.ToLower(*base), "0x"), 16, 64)
			if err != nil {
				fmt.Fprintf(stderr, "go-inspect names: --base %q is neither a hexadecimal address nor ghidra\n", *base)
				return exitUsage
			}
			target = v
		}
		if *base == "" && res.File.GhidraImageBase() != res.File.ImageBase {
			fmt.Fprintf(stderr, "go-inspect: the file is linked at %#x and Ghidra loads it at %#x by default; pass --base ghidra for Ghidra\n",
				res.File.ImageBase, res.File.GhidraImageBase())
		}
		n, skipped, err := writeNames(stdout, res, res.Functions(), target)
		if err != nil {
			fmt.Fprintf(stderr, "go-inspect: %v\n", err)
			return exitFile
		}
		if skipped > 0 {
			fmt.Fprintf(stderr, "go-inspect: %d of %d functions have no usable name and were left out\n", skipped, n+skipped)
		}
		return exitOK
	}
}

func analyzeFile(path string) (*inspect.Result, string, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, "", err
	}
	defer f.Close()
	st, err := f.Stat()
	if err != nil {
		return nil, "", err
	}
	if !st.Mode().IsRegular() {
		return nil, "", errors.New("not a regular file")
	}
	digest, err := sha256File(f)
	if err != nil {
		return nil, "", err
	}
	res, err := inspect.Analyze(f, st.Size())
	return res, digest, err
}
