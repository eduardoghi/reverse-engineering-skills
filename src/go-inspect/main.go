// Command go-inspect reads the Go metadata of an executable without running it.
//
//	go-inspect info  [--json] FILE
//	go-inspect funcs [--json] FILE
//	go-inspect names [--base ADDRESS|ghidra] [--allow-inferred-addresses] FILE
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
  go-inspect names [--base ADDRESS|ghidra] [--allow-inferred-addresses] FILE

info   compiler version, module, dependencies, build settings and where the Go tables are
funcs  every function of the Go function table, with addresses, bounds, package, file and line
names  "0xADDRESS name" lines for ApplyNames.java at the link-time addresses. --base moves them to
       the image base a disassembler used, and --base ghidra to the one Ghidra picks by default.
       It refuses addresses based on an inferred text start unless --allow-inferred-addresses

Exit status:
  0  success. funcs says in stderr when the addresses rest on an inferred text start
  1  funcs and names, when the file has no Go function table
  2  usage error
  3  the file or its Go function table can't be read, or a part of what the command reports can't be
     read, after writing the rest: damaged build information for info, functions without names,
     files, lines, ends or addresses for funcs, functions left without a name for names, and for
     funcs and names a table that counts another number of functions than the program
  4  the output is withheld (inferred or overflowing addresses, or an output larger than its budget)
`

// Exit codes. A file without a Go function table is not an error for info, but funcs and names have
// nothing to print. exitFile also means that a part that the file has or names can't be read, after
// writing the rest. exitRefused means the output was withheld, because the addresses can't be
// established safely, an address would overflow, or the output would exceed its budget.
const (
	exitOK      = 0
	exitNoTable = 1
	exitUsage   = 2
	exitFile    = 3
	exitRefused = 4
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
	allowInferred := fs.Bool("allow-inferred-addresses", false, "let names write addresses based on an inferred text start")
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
	if cmd != "names" && (*base != "" || *allowInferred) {
		fmt.Fprintf(stderr, "go-inspect %s: --base and --allow-inferred-addresses only apply to names\n", cmd)
		return exitUsage
	}
	if cmd == "names" && *jsonOut {
		fmt.Fprintln(stderr, "go-inspect names: the output is always in the ApplyNames.java format, and funcs --json writes JSON")
		return exitUsage
	}
	var target uint64
	if cmd == "names" && *base != "" && *base != "ghidra" {
		v, err := strconv.ParseUint(strings.TrimPrefix(strings.ToLower(*base), "0x"), 16, 64)
		if err != nil {
			fmt.Fprintf(stderr, "go-inspect names: --base %q is neither a hexadecimal address nor ghidra\n", safe(*base))
			return exitUsage
		}
		target = v
	}
	path := fs.Arg(0)
	res, digest, err := analyzeFile(path)
	if err != nil {
		fmt.Fprintf(stderr, "go-inspect: %s: %s\n", safe(path), safe(err.Error()))
		return exitFile
	}
	if cmd == "info" {
		if *jsonOut {
			err = writeJSON(stdout, infoJSON(path, digest, res))
		} else {
			err = writeInfo(stdout, path, digest, res)
		}
		if err != nil {
			fmt.Fprintf(stderr, "go-inspect: %s\n", safe(err.Error()))
			return exitFile
		}
		code := exitOK
		if res.BuildDamaged {
			fmt.Fprintf(stderr, "go-inspect: %s: incomplete: the build information can't be read: %s\n", safe(path), safe(res.BuildError))
			code = exitFile
		}
		if res.TableDamaged {
			fmt.Fprintf(stderr, "go-inspect: %s: incomplete: the Go function table can't be read: %s\n", safe(path), safe(res.TableError))
			code = exitFile
		}
		return code
	}
	if res.Table == nil {
		fmt.Fprintf(stderr, "go-inspect: %s: %s\n", safe(path), safe(res.TableError))
		if res.TableDamaged {
			return exitFile
		}
		return exitNoTable
	}
	funcs, err := res.Functions()
	if err != nil {
		fmt.Fprintf(stderr, "go-inspect: %s: %s\n", safe(path), safe(err.Error()))
		return exitRefused
	}
	if cmd == "funcs" {
		var bad flaws
		if *jsonOut {
			bad, err = writeFuncsJSON(stdout, path, digest, res, funcs)
		} else {
			bad, err = writeFuncs(stdout, res, funcs)
		}
		if err != nil {
			fmt.Fprintf(stderr, "go-inspect: %s: %s\n", safe(path), safe(err.Error()))
			return exitRefused
		}
		return funcsStatus(stderr, safe(path), res, funcs.Len(), bad)
	}
	// names
	for _, w := range res.Warnings {
		if w != res.Unlisted {
			fmt.Fprintf(stderr, "go-inspect: %s: warning: %s\n", safe(path), safe(w))
		}
	}
	code := exitOK
	if res.Unlisted != "" {
		fmt.Fprintf(stderr, "go-inspect: %s: incomplete: %s\n", safe(path), res.Unlisted)
		code = exitFile
	}
	switch {
	case !res.AddressesKnown():
		fmt.Fprintf(stderr, "go-inspect: %s: the text start is unknown, so the functions have no addresses\n", safe(path))
		return exitRefused
	case !res.AddressesConfirmed() && !*allowInferred:
		fmt.Fprintf(stderr, "go-inspect: %s: refusing to write names, because the text start is inferred (%s) and every address may be shifted. "+
			"Pass --allow-inferred-addresses to write them anyway\n", safe(path), safe(res.TextStart.Source))
		return exitRefused
	case !res.AddressesConfirmed():
		fmt.Fprintf(stderr, "go-inspect: WARNING: the addresses below are relative to an inferred text start (%s) and may all be shifted. "+
			"Check a few of them against the disassembly before applying the names\n", safe(res.TextStart.Source))
	}
	switch *base {
	case "ghidra":
		target = res.File.GhidraImageBase()
	case "":
		target = res.File.ImageBase
		if res.File.GhidraImageBase() != res.File.ImageBase {
			fmt.Fprintf(stderr, "go-inspect: the file is linked at %#x and Ghidra loads it at %#x by default, so pass --base ghidra for Ghidra\n",
				res.File.ImageBase, res.File.GhidraImageBase())
		}
	}
	n, skipped, err := writeNames(stdout, res, funcs, target)
	if err != nil {
		fmt.Fprintf(stderr, "go-inspect: %s: %s\n", safe(path), safe(err.Error()))
		return exitRefused
	}
	if skipped > 0 {
		fmt.Fprintf(stderr, "go-inspect: %s: incomplete: %d of %d functions have no usable name and were left out\n",
			safe(path), skipped, n+skipped)
		code = exitFile
	}
	return code
}

// funcsStatus says what a listing that was written lacks or can't vouch for.
func funcsStatus(stderr io.Writer, path string, res *inspect.Result, total int, bad flaws) int {
	code := exitOK
	switch {
	case !res.AddressesKnown():
		fmt.Fprintf(stderr, "go-inspect: %s: incomplete: the text start is unknown, so no function has an address\n", path)
		code = exitFile
	case !res.AddressesConfirmed():
		fmt.Fprintf(stderr, "go-inspect: %s: warning: the addresses are relative to an inferred text start (%s) and may all be shifted\n",
			path, safe(res.TextStart.Source))
	}
	for _, w := range res.Table.Warnings {
		fmt.Fprintf(stderr, "go-inspect: %s: incomplete: %s\n", path, safe(w))
		code = exitFile
	}
	if res.Unlisted != "" {
		fmt.Fprintf(stderr, "go-inspect: %s: incomplete: %s\n", path, res.Unlisted)
		code = exitFile
	}
	if bad.n > 0 {
		fmt.Fprintf(stderr, "go-inspect: %s: incomplete: %d of %d functions have problems, listed with each one. The first has: %s\n",
			path, bad.n, total, safe(bad.first))
		code = exitFile
	}
	return code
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
