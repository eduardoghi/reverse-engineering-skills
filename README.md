# reverse-engineering-skills

[![CI](https://github.com/eduardoghi/reverse-engineering-skills/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/eduardoghi/reverse-engineering-skills/actions/workflows/ci.yml)
[![XERJ Corpus Hub contributor](https://hub.xerj.org/contributors/eduardoghi/badge.svg)](https://hub.xerj.org/contributors/eduardoghi)
[![Listed in Awesome Delphi AI](https://img.shields.io/badge/Awesome%20Delphi%20AI-listed-fc60a8?logo=awesomelists&logoColor=white)](https://github.com/cihadkocasahan/Awesome-Delphi-AI#agent-skills-prompts--devex)

Reverse engineering skills for Codex and Claude Code, with tools for inspecting binaries, installers,
and game files. New skills get added as they're needed.

## Skills

- `skills/java-decompile`: decompile JAR and class files with Vineflower, CFR as a second opinion and
  `javap` bytecode to settle disagreements.
- `skills/delphi-bpl`: reverse engineer 32-bit Delphi packages and binaries, from exported names and
  string literals to decompiled functions with rz-ghidra or Ghidra and ReVa.
- `skills/binary-diff`: compare two builds of a native binary with ghidriff and read which functions
  were added, removed or changed.
- `skills/binary-patch`: patch the machine code of a 32-bit PE file in place, add new code through
  trampolines in unused space, test it with unicorn and describe the patch as byte patterns.
- `skills/binary-emulation` runs functions of a Windows program in an emulator, outside the program, to prove
  what they compute, reproduce a defect, check a rewrite or compare two versions.
- `skills/wine-debugging`: find why a Windows program is slow or dies under Wine on Linux, measure what
  a network share and the font engine cost, and capture a silent crash.
- `skills/unreal-engine`: go from what a player sees in an Unreal Engine 4 game to the map or blueprint
  behind it, export it with CUE4Parse and read its bytecode with `kismet-trace`.
- `skills/native-memory-tracing` finds what keeps growing in a native program on Linux without its source,
  including GPU memory per DRM client, stacks of each allocation and isolation by layers.
- `skills/dotnet-decompile`: decompile .NET assemblies to C# and XAML with ilspycmd, list the native
  functions they call and read the configuration and Entity Framework model of the program.
- `skills/installer-triage`: decide whether a Windows installer or the programs inside it look malicious
  without running anything, from what the installer declares to tampering in each binary.

- `skills/golang-reverse`: read what a Go executable is built from and name its functions, with or
  without symbols, from the metadata every Go build keeps, using `go-inspect` and Ghidra.

## Scripts

- `bin/gem-log.c` is an `LD_PRELOAD` library for the `native-memory-tracing` skill that records the size and
  stack of each i915 buffer a program creates.
- `bin/ue-export.cs` is the source of `ue-export`, a program over CUE4Parse for the `unreal-engine` skill that
  lists the files in the paks of a game and exports them as JSON or as their bytes. The skill says how to build it.
- `bin/java-decompile`: wrapper around Vineflower used by the `java-decompile` skill. It refuses a JAR or ZIP
  with entry names that Vineflower could write outside of the output folder. It exits with 1 when the sources
  are written but methods or classes are missing or marked as wrong. Run it with `--help` for the options and
  exit statuses.
- `bin/bpl-xref`: cross-references for 32-bit PE files, used by the `delphi-bpl` skill. Finds the code
  that uses a string literal or a resourcestring (`str`), the calls and pointers to an address
  (`calls`), prints rizin flags that name import thunks and string literals in the disassembly
  (`flags`), lists every literal and resourcestring in a form `diff` can compare between builds
  (`strings`), reads the form resources to map each event to its method or prints them as JSON for
  scripts (`dfm`), lists the published methods and fields of each class from its VMT, which also
  works on EXEs without exports (`vmt`). It lists possible targets of virtual and interface calls by
  tracing object types through assignments, callers, and function results (`vcall`), reads enumeration
  names from RTTI (`enum`), maps case values to jump targets, including two-level tables (`case`), and
  generates normalized function hashes for comparison between builds (`fingerprint`).
- `bin/pe-stacks`: call stacks of 32-bit Windows code from a `perf` recording of a Wine process, used by
  the `wine-debugging` skill. Under wow64 `perf` can't unwind those frames, so it scans the raw user
  stack that `--call-graph=dwarf` copies for return addresses into the PE images and names them from
  the export tables.
  It is written in Rust, with an executable for Linux only, and a version in Python runs where there is no
  executable, as described under Setup.
- `ghidra_scripts/ApplyNames.java`: Ghidra script that names functions from `bpl-xref vmt --names`,
  creating the ones Ghidra missed, used by the `binary-diff` skill before diffing Delphi executables.
- `ghidra_scripts/ExportFunctions.java`: Ghidra script that writes the functions of a program as the
  `0xADDRESS Name` lines that `ApplyNames.java` and `pe-emu --names` read and, for the addresses given, the C of
  the functions that hold them, with their callers. Used by the `binary-emulation` skill.
- `ghidra_scripts/AuditTimestep.java`: Ghidra script that finds code whose result depends on the frame
  rate. It lists the globals that look like the timestep and the frame counter and, given their places,
  where the timestep divides or is truncated, where a constant is added or multiplied per call, where a
  value is smoothed without it and what runs on some frames only. These are candidates to check, and the
  header of the script says what it can't see. Used by the `binary-emulation` skill.
- `bin/pe-emu` runs functions of x86 and x64 PE files in the Unicorn emulator, over the globals, tables and callees
  of the file, which never runs natively. It calls one function from the command line and prints what it returned
  and changed (`call`), or gives a Python script the whole program to set up, sweep and compare (`run`). A fault says
  which pointer is missing and where it came from. Every call is limited in instructions, time and memory. With
  `--pid` it takes the data from a process that already runs the file, and `pe-emu diff` lists the functions whose code
  in that process isn't the one of the file. It only reads, and only a process of the same user, given by its number,
  that has the same build of the file loaded. AVX code, threads, C++ exceptions and system calls don't run in it, and
  `skills/binary-emulation/references/limits.md` says where a result can differ from the real program. No saving of
  tokens is shown for it. In the tasks compared, agents with the skill used about as many as agents without it. It is
  written in Rust, so build it once as described under Setup.
- `bin/kismet-trace`: reads Unreal Engine blueprint bytecode from a CUE4Parse JSON export. Prints the
  functions as pseudocode with the start of each event marked (`list`), lists the events (`events`)
  and follows one event through the jumps of the ubergraph, branch by branch (`follow`). It exits with
  status 1 when something asked for couldn't be read.
- `bin/ue-locres`: prints the strings of an Unreal Engine `.locres` file, any format version, and
  filters them by key or text. It exits with 1, after printing everything, when entries or their texts are
  missing from what the file has.
  It is written in Rust, as a crate without dependencies in `src/ue-locres`, and a version in Python runs where
  there is no executable, as described under Setup.
- `bin/ue-save`: reads Unreal Engine save files (GVAS), also inside Unreal's compressed chunk format
  with zlib or Oodle, and lists the header and the properties with their values (`props`) or writes
  the plain GVAS (`unpack`). `props` exits with status 1 when it has to mark something as unreadable.
  An interruption that comes while `unpack` writes over a file takes effect once the file is whole.
  It is written in Rust, as a crate in `src/ue-save`, and a version in Python runs where there is no executable,
  as described under Setup, and for every call with `--oodle`.
- `bin/inno-unpack` reads Inno Setup 5.5.7 Unicode installers and formats from 6.0 to 7.1 without running them.
  It is written in Rust, as a crate in `src/inno-unpack`, and a version in Python runs where there is no
  executable, as described under Setup.
  Prints the format and how the data is stored (`info`), the files with size and hash (`list`), what the
  installer does besides copying files (`actions`), the names and strings in the compiled `[Code]`
  script (`code`) and its disassembly with every external function it can reach (`disasm`), writes the
  setup engine with the call filter undone (`engine`), and extracts the embedded files and verifies their
  hashes when supported (`extract`). `--password` decrypts formats from 6.4 on, including `Encryption=full`.
  A modified build is reported as such, and the fork of 6.4.2 that uses XXH32 is read in full. Use innoextract
  for other formats older than 6.0 and for ARC4 encryption before 6.4. It exits with status 1 when `extract`
  leaves out a file or can't check it and when nothing matches `--only`, and with status 2 when a part of the
  installer can't be read, after showing or writing the rest. With status 0, a line in stderr says what isn't in
  the output, such as files that Setup downloads or a program added after the end of the installer.
- `bin/nsis-script` prints what an NSIS 3 Unicode installer does without running it, such as the files it
  extracts, what it runs and the registry keys it writes. 7-Zip extracts the files but doesn't show this.
  It is written in Rust, as a crate in `src/nsis-script`, and a version in Python runs where there is no executable,
  as described under Setup.
  It takes the code of the installer to be the one of an official build, and a changed one, also one with a text or a
  number put in or taken out, can be read wrong. Comparing the two is a separate step, which the `installer-triage`
  skill describes.
- `bin/hsp-unpack` reads standalone AX files from the official Windows HSP releases through 3.7 and DPMX
  archives through HSP 3.6 without running them. It lists archive entries (`list`), shows DLL imports,
  COM interfaces and vtable slots, plug-ins, module names and DS text candidates (`script`),
  disassembles the bytecode (`disasm`), and writes archive files (`extract`). It reads the archive that an
  official runtime would open and exits with status 2 when that isn't certain. `--archive` reads the one at
  a given offset. Each command also exits with 2 when its output lacks something, such as a file that had to
  be written as stored or an instruction that it couldn't read, after giving all the rest.
  `extract` decodes a file encrypted with `#epack` when the format of the file proves the key. A file
  that is already in the output folder is replaced only when the new one is complete, keeping its
  permissions and attributes, and a link or a special file there is refused.

- `bin/go-inspect` reads the Go metadata of ELF, PE and Mach-O executables from Go 1.2 to the newest
  release, with or without symbols, without running them. It prints the compiler version, module,
  dependencies and build settings (`info`), every function of the Go function table with its
  addresses, bounds, package, file and line (`funcs`, also as JSON), and names for
  `ghidra_scripts/ApplyNames.java` at the addresses Ghidra uses (`names`), which it refuses to write
  when they rest on an inferred text start unless told to. It exits with 3 when a part of the metadata
  can't be read or the function table counts another number of functions than the program, after
  writing what it read. Reads, records, scans and output are
  metered against budgets proportional to the size of the file, including what the standard library
  parsers read, as the `golang-reverse` skill details. The installed plugin has it built for Linux and
  Windows on x86-64. In a clone of the development repository, and in any copy on macOS or ARM, build it
  as described under Setup. `bin/go-inspect` runs that executable and never builds or downloads anything.

The scripts other than `bpl-xref` write UTF-8 on every system, and exit with status 141 when the reader of the
output, such as `head`, stops early. Those in Python take another encoding from `PYTHONIOENCODING`.

## Setup

There are two repositories:

- [reverse-engineering-skills](https://github.com/eduardoghi/reverse-engineering-skills) is where the
  development happens. It has the source, the tests, the issues and the pull requests, and no executables.
- [reverse-engineering-skills-dist](https://github.com/eduardoghi/reverse-engineering-skills-dist) only holds the
  releases. Each one has the plugin as it was in a commit of the development repository, plus the executables that
  it runs on Linux and Windows on x86-64, which `bin/native/release.json` lists. Nothing is developed there.

Install the plugin from the release repository, as below. A copy that was installed from the address of the
development repository still works and gets the same releases with the same update commands, so there is no need to
install it again. A change in development reaches an installed plugin only with the next release.

In Codex, a copy from before the first release can be in a directory named after its version, such as `0.1.0`. The
update moves it to one named `local`, so a `PATH` with the old directory has to be changed that one time.

The oldest versions that installing from the release repository was tried with are Claude Code 2.1.223 and Codex
0.131.0. From the address of the development repository, a Claude Code older than 2.1.288 with a Git older than 2.39
can install the plugin incompletely, so update one of them or change to the release repository.

### Codex

Add the marketplace and install the plugin from a terminal:

```sh
codex plugin marketplace add eduardoghi/reverse-engineering-skills-dist --sparse .claude-plugin --sparse plugin
codex plugin add reverse-engineering-skills@reverse-engineering-skills
```

With `--sparse`, Codex takes only those two folders, which have the current release. Without it, it also
downloads every earlier release.

To update, run `codex plugin marketplace upgrade` and start a new session. An update that fails, or whose
session ends in the middle of it, can leave Codex on the old version while it says that the marketplace is up
to date. Run `codex plugin add reverse-engineering-skills@reverse-engineering-skills` again then.

From an existing clone, `codex plugin marketplace add .` in the repository root takes the place of the first
command, and installs the release that the `.claude-plugin/marketplace.json` of the clone names. `marketplace upgrade`
doesn't update it, so after `git pull` run the `codex plugin add` command again.

For skills that invoke the helper scripts by name, add the plugin's `bin/` directory to `PATH`.
Replace the example path with the `installedPath` that `codex plugin add` prints with `--json`, or
with the path to your clone. Set `PATH` before starting Codex from that terminal:

```sh
export PATH="/path/to/reverse-engineering-skills/bin:$PATH"
codex
```

On Windows, a release has a program beside each helper, such as `go-inspect.exe`, which runs it. In PowerShell:

```powershell
$env:Path = "C:\path\to\reverse-engineering-skills\bin;$env:Path"
codex
```

A clone doesn't have these programs until you [build them](#windows). Until then, run each helper with Python, as in
`python C:\path\to\reverse-engineering-skills\bin\go-inspect --help`.

In a new Codex session, type `$` to select a skill such as `reverse-engineering-skills:java-decompile`.

### go-inspect

`go-inspect` is a compiled program. Its source is in `src/go-inspect`, a Go module that uses only the
standard library and pins its toolchain in `go.mod`. The installed plugin has it built for Linux and
Windows on x86-64, with nothing else to do. Build it, with Go 1.21 or later on `PATH`, in these cases:

- in a clone of the development repository, once and again after `go-inspect` changes
- in any copy on macOS or ARM, after installing the plugin and after each update

Without the executable, `go-inspect` prints this command with the full path of the installed copy. On Windows, use
`python` in place of `python3`:

```sh
python3 src/go-inspect/build.py
```

The `go` command fetches the pinned toolchain when the installed one is another release and checks it
against the Go checksum database. With `GOTOOLCHAIN=local` set it never downloads, and the build then
needs exactly the pinned release. Settings from outside the script don't reach the build, neither
the `GO` variables of the environment nor the user's `go env -w` file, and the script checks the
values that decide the output before building. The executable goes to `bin/native/<os>-<arch>/`, where
`bin/go-inspect` finds it. The build is reproducible (no cgo, `-trimpath`, no VCS stamp or build ID),
so the same source and toolchain give the same bytes, and `bin/native/SHA256SUMS` lists their hashes.
`--all` builds Linux, Windows and macOS executables for amd64 and arm64 from any of them.

### pe-emu

`pe-emu` is a compiled program too. Its source is in `src/pe-emu`, a Rust crate that compiles the Unicorn emulator
from the C sources of its crate. Build it after installing or updating the plugin, with the requirements for `pe-emu`
below:

```sh
rustup toolchain install 1.99.0 --profile minimal
python3 src/pe-emu/build.py
```

The executable goes to `bin/native/<os>-<arch>/`, where `bin/pe-emu` finds it, next to the licenses of what it links.
Flags and tools that the environment sets for compilers, CMake, bindgen or Cargo, such as `CFLAGS`, `CC` or a linker,
don't reach the build. `--verify` also refuses a Cargo configuration that can change the executable, compares the
sources of the dependencies with the lockfile, and a second build from another folder with the first one. Both builds
use the compiler, CMake, `libclang`, headers and libraries of the machine, so it doesn't check those, nor what
`INCLUDE`, `LIB` and `PATH` say about them.

The source of `pe-emu` is MIT like the rest. Its executable links [Unicorn](https://github.com/unicorn-engine/unicorn),
which is under the GNU GPL version 2, so whoever distributes the executable has to follow that license for the whole of
it and give its source. Building it for your own use has no such condition. The repository has no executable of it.

[game-frame](https://github.com/tanepiper/game-frame) also calls functions of a game in Unicorn to check a reading of its
code. It was studied before `pe-emu` was written, and none of its code is here.

[i76-everywhere](https://github.com/therealjkvalentine/i76-everywhere) also looks for code that depends on the frame
rate, in the assembly of one game. It was studied before `AuditTimestep.java` was written, and none of its code is here.

### Tools with an executable

The tools above that say that a version in Python runs where there is no executable are compiled programs, with
their sources in `src/`. A release of the plugin has them built for Linux and Windows on x86-64, or only for Linux
where the tool says so, from the first release that runs each one in Rust. An older installed copy has the version
in Python. In a clone, build one with `rustup` and `python3 src/native/build.py NAME`, and again when its source
changes, because an old one is refused. Where there is no executable, which is macOS, Linux on ARM and any copy of
this repository where nothing was built, the version in Python runs in its place, `src/NAME/reference/NAME`. The
<<<<<<< HEAD
first call says so on stderr, and `NAME --version` always tells which one runs. Windows 11 on ARM runs the
executable for x86-64. The one of a release for Linux needs glibc 2.28 or newer, so it doesn't start on Alpine or on
an older system, and the status there isn't 0. With the name of the tool in capitals, `_` for `-` and
<<<<<<< HEAD
<<<<<<< HEAD
`_BACKEND=python`, as in `UE_LOCRES_BACKEND=python`, the version in Python runs, there or on any other system.
=======
`_BACKEND=python`, as in `UE_SAVE_BACKEND=python`, the version in Python runs, there or on any other system.
>>>>>>> origin/switch-ue-save
=======
`_BACKEND=python`, as in `UE_LOCRES_BACKEND=python`, the version in Python runs, there or on any other system.
>>>>>>> origin/switch-nsis-script
=======
first call says so on stderr, and `NAME --version` tells which one runs, but for `inno-unpack`, whose version in
Python has no such option. Windows 11 on ARM runs the executable for x86-64. The one of a release for Linux needs
glibc 2.28 or newer, so it doesn't start on Alpine or on an older system, and the status there isn't 0. With the
name of the tool in capitals, `_` for `-` and `_BACKEND=python`, as in `UE_LOCRES_BACKEND=python`, the version in
Python runs, there or on any other system.
>>>>>>> origin/switch-inno-unpack

### Claude Code

Add the marketplace and install the plugin from a terminal:

```sh
claude plugin marketplace add eduardoghi/reverse-engineering-skills-dist
claude plugin install reverse-engineering-skills@reverse-engineering-skills
```

To update, run these two, then restart Claude Code or run `/reload-plugins` in it:

```sh
claude plugin marketplace update reverse-engineering-skills
claude plugin update reverse-engineering-skills@reverse-engineering-skills
```

The skills show up as `reverse-engineering-skills:java-decompile` and so on, and the scripts in `bin/` are on `PATH`
inside Claude Code. To use the scripts outside it, or to work on a clone, link them instead.

Claude Code loads personal skills from `~/.claude/skills`. Link each skill there and put the scripts on
`PATH`. The links can be re-run safely:

```sh
mkdir -p ~/.claude/skills ~/.local/bin
ln -sfn "$PWD/skills/java-decompile" ~/.claude/skills/java-decompile
ln -sfn "$PWD/bin/java-decompile" ~/.local/bin/java-decompile
ln -sfn "$PWD/skills/delphi-bpl" ~/.claude/skills/delphi-bpl
ln -sfn "$PWD/bin/bpl-xref" ~/.local/bin/bpl-xref
ln -sfn "$PWD/bin/kismet-trace" ~/.local/bin/kismet-trace
ln -sfn "$PWD/bin/ue-locres" ~/.local/bin/ue-locres
ln -sfn "$PWD/bin/ue-save" ~/.local/bin/ue-save
ln -sfn "$PWD/skills/binary-diff" ~/.claude/skills/binary-diff
ln -sfn "$PWD/skills/binary-patch" ~/.claude/skills/binary-patch
ln -sfn "$PWD/skills/wine-debugging" ~/.claude/skills/wine-debugging
ln -sfn "$PWD/bin/pe-stacks" ~/.local/bin/pe-stacks
ln -sfn "$PWD/skills/unreal-engine" ~/.claude/skills/unreal-engine
ln -sfn "$PWD/skills/dotnet-decompile" ~/.claude/skills/dotnet-decompile
ln -sfn "$PWD/skills/native-memory-tracing" ~/.claude/skills/native-memory-tracing
ln -sfn "$PWD/bin/inno-unpack" ~/.local/bin/inno-unpack
ln -sfn "$PWD/bin/nsis-script" ~/.local/bin/nsis-script
ln -sfn "$PWD/bin/hsp-unpack" ~/.local/bin/hsp-unpack
ln -sfn "$PWD/skills/installer-triage" ~/.claude/skills/installer-triage
ln -sfn "$PWD/skills/golang-reverse" ~/.claude/skills/golang-reverse
ln -sfn "$PWD/bin/go-inspect" ~/.local/bin/go-inspect
ln -sfn "$PWD/skills/binary-emulation" ~/.claude/skills/binary-emulation
ln -sfn "$PWD/bin/pe-emu" ~/.local/bin/pe-emu
python3 src/go-inspect/build.py
python3 src/pe-emu/build.py
java-decompile --check
bpl-xref --help > /dev/null && echo 'bpl-xref ok'   # fails if pefile is missing
```

#### Windows

Windows runs a file by its extension and ignores the `#!` line, so a release has a program beside each tool in
`bin/`, such as `ue-save.exe`. It runs the script of its name with the interpreter that the first line asks for and
gives it the arguments as they were written. The tools run by name once `bin\` is on `PATH`, which the plugin already
does. When the program is ended from outside, the tool and what it started end with it. When the tool ends by itself,
what it left running goes on. While a tool runs, nothing it starts can leave its job object, so a script of
`pe-emu run` that asks Windows to start a process outside of the job gets an error.

For a tool written in Rust the script of `bin/` is a shell launcher, and the program follows it without a shell. It
starts the executable of `bin\native\windows-amd64`, or the Python version when `<TOOL>_BACKEND` is `python`, such as
`UE_SAVE_BACKEND`. When the executable of a release is missing or damaged, the tool ends with status 127, on Windows
and on Linux, and doesn't run the Python version unless that variable asks for it. Install the plugin again. An
executable counts as damaged when it doesn't start as a program of the system. One that does and is cut short, or on
Windows one that holds only `MZ`, is handed to the system, and the Python version doesn't run either. When Windows
can't start it, the status is 126. On Linux the status is the one of the system, such as 126 or 139. A clone
without these programs can't run such a script with Python. Run `python src\<tool>\reference\<tool>` there, or the
executable of `bin\native\windows-amd64` once it is built.

The program takes `python.exe` and `bash.exe` from the first absolute directory of `PATH` that has one, never from the
current directory, which can hold files under analysis. The `python.bat` of pyenv-win stands for the `python.exe` of
the version in `PYENV_VERSION` or of the global one, and the `.python-version` of a folder isn't read. Any other
`python.bat` or `python.cmd` is passed over. The tools in Python need Python 3.

`java-decompile` needs the `bash.exe` of Git for Windows on `PATH`, which is usually `C:\Program Files\Git\bin\bash.exe`,
or the one of MSYS2 or Cygwin. The program takes a `bash.exe` only with the runtime of one of these beside it, so the
ones of WSL are passed over. The `bash.exe` shim of Scoop stands for the one that its `bash.shim` names.

The runtime of that bash reads a command line by rules of its own, so the program puts each argument in quotes and adds
`noglob` to `MSYS` or `CYGWIN`, which leaves wildcards and `@file` as they are. An argument that starts with `@` and has
a double quote is refused, and under Cygwin so is any argument with a double quote. What bash does afterwards still
applies. Git for Windows, for one, rewrites an argument that looks like a path of its own, such as `/x`, when bash
starts a Windows program like Java.

When cmd looks for a tool itself, because you typed `bpl-xref` or another program ran it through a shell, a `bpl-xref`
in the current directory with any extension of `PATHEXT` runs in place of ours. PowerShell doesn't look there, and cmd
stops looking there when your own environment has `NoDefaultCurrentDirectoryInExePath`. Through `cmd /c` with a path
in quotes, put the whole command in a second pair of quotes, as in
`cmd /s /c ""C:\some dir\bin\go-inspect.exe" info "C:\a b\app.exe""`.

A clone doesn't have these programs. Calling a tool there by name from PowerShell 5.1 or 7 runs nothing, and
PowerShell may not show any error. Run it with its interpreter, such as
`python C:\path\to\reverse-engineering-skills\bin\go-inspect info app.exe`. For `java-decompile` give the whole path of
the bash of Git, because a `bash` by name can be the one of WSL, as in
`& "C:\Program Files\Git\bin\bash.exe" C:\path\to\reverse-engineering-skills\bin\java-decompile app.jar`. That bash
expands wildcards and `@file` in the arguments. To run the tools by name, build the programs with `rustup` and
MinGW-w64, and again after `src/entry` changes or a tool is added:

```powershell
rustup toolchain install 1.99.0 --profile minimal --target x86_64-pc-windows-gnu
python src\native\build.py entry --launchers
```

The programs aren't signed, so Smart App Control or a policy of a company can block them, and they weren't tested with
Smart App Control on. Leave these protections as they are. `python` followed by the path of a tool still runs it, and
`java-decompile` runs with the bash of Git, as above.

The programs were tested on Windows 11 with Windows PowerShell 5.1, PowerShell 7, cmd and Git for Windows, and not with a
real pyenv-win, MSYS2, Cygwin or the `bash.exe` of WSL in System32.

On a clone, run this in PowerShell from the repository folder (it can be re-run safely). Junctions are
used because symbolic links need administrator rights or Developer Mode:

```powershell
New-Item -ItemType Directory -Force "$HOME\.claude\skills" | Out-Null
foreach ($s in 'java-decompile', 'delphi-bpl', 'binary-diff', 'binary-patch', 'binary-emulation', 'unreal-engine', 'dotnet-decompile', 'installer-triage', 'golang-reverse') {
    if (-not (Test-Path "$HOME\.claude\skills\$s")) { New-Item -ItemType Junction -Path "$HOME\.claude\skills\$s" -Target "$PWD\skills\$s" | Out-Null }
}
$userPath = [Environment]::GetEnvironmentVariable('Path', 'User')
if (($userPath -split ';') -notcontains "$PWD\bin") { [Environment]::SetEnvironmentVariable('Path', "$userPath;$PWD\bin", 'User') }
python src\go-inspect\build.py
```

Open a new terminal for the `PATH` change to take effect.

### Recover an installation

When an update fails or the installed copy looks damaged, remove the marketplace, which also removes the plugin,
and install it again. This is also how to change between the two addresses, because both have the same marketplace
name:

```sh
claude plugin marketplace remove reverse-engineering-skills
claude plugin marketplace add eduardoghi/reverse-engineering-skills-dist
claude plugin install reverse-engineering-skills@reverse-engineering-skills
```

```sh
codex plugin marketplace remove reverse-engineering-skills
codex plugin marketplace add eduardoghi/reverse-engineering-skills-dist --sparse .claude-plugin --sparse plugin
codex plugin add reverse-engineering-skills@reverse-engineering-skills
```

When a release is bad, the usual update commands bring its replacement, which can be a newer release or an earlier
one put back. 0.3.0 is never put back, because its `.cmd` files have a flaw that 0.4.0 fixed, so there is none before
0.4.0 to put back. If that one has to be withdrawn before another one exists, the address of the development
repository goes back to installing the files of its own `main` branch, without executables, and the usual update
commands bring them to the copies installed from there. A copy from the release repository stays on the withdrawn
release until a newer one is published. To leave it sooner, change to the address of the development repository. This
helps only once the release is withdrawn there, because until then both addresses install the same one:

```sh
claude plugin marketplace remove reverse-engineering-skills
claude plugin marketplace add eduardoghi/reverse-engineering-skills
claude plugin install reverse-engineering-skills@reverse-engineering-skills
```

```sh
codex plugin marketplace remove reverse-engineering-skills
codex plugin marketplace add eduardoghi/reverse-engineering-skills
codex plugin add reverse-engineering-skills@reverse-engineering-skills
```

While the release is withdrawn, a copy from there has no executables, so `go-inspect` has to be built on every system.
The steps for the maintainer are in
[src/release/README.md](https://github.com/eduardoghi/reverse-engineering-skills/blob/main/src/release/README.md).

### Skills that need Linux

`wine-debugging` and `native-memory-tracing` only work on a Linux host, since they rely on Wine, `perf`,
`strace`, `LD_PRELOAD` and `/proc`. That is why the Claude Code junction setup on Windows leaves them
out, and why `bin/pe-stacks` and `bin/gem-log.c` have no program for Windows. Their `SKILL.md` declares this in the
frontmatter:

```yaml
metadata:
  os: [linux]
```

The values are `linux`, `macos` and `windows`, and a skill without `os` runs on all of them. Claude Code ignores
the field, so the plugin still lists these skills on Windows. It is there for scripts that link the skills one
by one, which can skip a skill whose list leaves out the current system.

Requirements for `java-decompile`:

- Java 17+ with the JDK tools (`javap`, `jar`). `java-decompile` reads the entry names of a JAR with `jar`
- Vineflower (AUR package `vineflower` on Arch)
- CFR (`pacman -S cfr`)
- `unzip`, for commands in the skill. `java-decompile` doesn't use it

Requirements for `delphi-bpl`:

- Python 3 with `pefile` (`pacman -S python-pefile`), and `capstone` for `vcall`, `case` and `fingerprint`
  (`pacman -S python-capstone`). `str` and `calls` run without it but check less, since the function of a
  reference is then the nearest prologue, and a conditional jump stays unchecked
- rizin with the rz-ghidra plugin (`pacman -S rizin rz-ghidra`)
- Optional, for long sessions: Ghidra 12.1.3 or newer and the ReVa extension

Requirements for `unreal-engine`:

- The .NET 10 SDK to build CUE4Parse and the small exporter the skill shows
- `ue-locres`, which needs nothing where its executable runs and Python 3 elsewhere (see Setup)
- `kismet-trace`, below
- `ue-save`, which needs nothing where the executable of a release runs and Python 3 elsewhere, including a clone (see
  Setup). For Oodle-compressed saves it needs Python 3 everywhere, as `python.exe` or pyenv-win on Windows, and the
  Oodle library that the exporter downloads

Requirements for `dotnet-decompile`:

- The .NET SDK and `ilspycmd` (`dotnet tool install -g ilspycmd`), tried with version 11.1 on .NET 10
- The .NET Framework reference assemblies from NuGet, for .NET Framework programs (see the skill)
- `jq` to list the native calls, and Python 3 with `pefile` to sort an install folder

Requirements for `kismet-trace`:

- Python 3, standard library only
- A JSON export from [CUE4Parse](https://github.com/FabianFG/CUE4Parse) made with `ReadScriptData`
  set on the provider, so the functions carry their bytecode

Requirements for `inno-unpack`:

- Nothing where its executable runs, and Python 3, standard library only, elsewhere (see Setup).
  `inno-unpack --version` prints `(Rust)` for the executable, and the version in Python has no such option
- Optional, for the version in Python, `pycryptodome` to decrypt large installers, since plain Python manages
  about half a megabyte per second
- Optional, for the version in Python, `xxhash` to verify the files of a modified build, which are otherwise
  written but reported as not verified

Requirements for `nsis-script`:

- Nothing where its executable runs, and Python 3, standard library only, elsewhere (see Setup)

Requirements for `hsp-unpack`:

- Python 3, standard library only

Requirements for `installer-triage`:

- `inno-unpack`, `nsis-script` and `hsp-unpack`, above
- Python 3 with `pefile`, and `capstone` to read machine code when a finding calls for it
- `objdump`, from `binutils`, and `7z`, from 7-Zip, to compare the program of an NSIS installer with the official one

Requirements for `go-inspect` and `golang-reverse`:

- Go 1.21 or later where `go-inspect` has to be built (see above), and Python 3 for `bin/go-inspect`
- Ghidra 12.2 or newer to read the code, with `ghidra_scripts/ApplyNames.java`

Requirements for `binary-diff`:

- Ghidra 12.1.3 or newer, with the PyGhidra wheel it ships
- `uv` to install the ghidriff fork into its own venv (see the skill) and `jq` to read its JSON

Requirements for `pe-emu` and `binary-emulation`:

- Python 3.11 or later, for `bin/pe-emu` and for building `pe-emu` (see above)
- [rustup](https://rustup.rs), CMake and Ninja. On Linux, `cmake` and `ninja-build` or `ninja` from the distribution
- A C compiler and `libclang`. On Linux, `gcc` and `libclang-dev` or `clang`. On Windows, the build tools of Visual
  Studio with the C++ workload, which also have CMake and Ninja, and `python -m pip install libclang`
- `pkg-config` on Linux, from the distribution. The build of Unicorn stops without it
- Ghidra 12.2 or newer to read the C of the functions, with `ghidra_scripts/ExportFunctions.java`, or `rizin` with the
  `rz-ghidra` plugin for one function at a time

Requirements for `binary-patch`:

- Python 3 with `pefile`
- `keystone` to assemble the new code and `unicorn` to run it before patching
  (`pacman -S python-keystone python-unicorn` on Arch, or `pip install keystone-engine unicorn` in a venv)

Requirements for `native-memory-tracing`:

- `strace` and `perf`, `gcc` and the kernel DRM headers for the allocation shim
- `binutils` for `readelf` and `addr2line`

Requirements for `wine-debugging`:

- `strace` and `perf` (`pacman -S strace perf`)
- `pe-stacks`, which needs nothing where its executable runs and Python 3 with `pefile` elsewhere (see Setup)
- `mingw-w64-gcc`, only for the text width measurement

## Examples

```sh
java-decompile app.jar                          # -> /tmp/app-src.XXXXXX
java-decompile app.jar /tmp/app-src
java-decompile --clean app.jar /tmp/app-src     # replace an earlier java-decompile run
java-decompile --only=com/vendor/product app.jar /tmp/product-src
java-decompile --check

bpl-xref str app.bpl 'CustomerName' 'Invalid order'
bpl-xref calls app.bpl 0x0045a1c0
bpl-xref flags app.bpl 0x0045a1c0 0x0045b000 > flags.rz
bpl-xref dfm app.bpl TFORDEREDIT
bpl-xref dfm --events app.bpl
bpl-xref dfm --all --no-geometry app.bpl > app.dfm
bpl-xref strings app.bpl > app.txt

kismet-trace events Level.umap.json
kismet-trace list Level.umap.json --hide DoOnce
kismet-trace follow Level.umap.json OnDoorOpened

ue-locres Game.locres "old door"
ue-save props slot1.sav --depth 1
bpl-xref vmt app.exe TFORDEREDIT
bpl-xref vcall app.bpl 0x0045b2c4 --with vcl70.bpl

inno-unpack info setup.exe
inno-unpack actions setup.exe
inno-unpack code setup.exe --dump script.bin
inno-unpack disasm setup.exe --proc CurPageChanged
inno-unpack engine setup.exe engine.bin
inno-unpack extract setup.exe /tmp/setup-files --only '*.exe'
inno-unpack extract setup.exe /tmp/setup-files --password secret

nsis-script setup.exe --strings

hsp-unpack list keygen.exe
hsp-unpack script keygen.exe --dump start.ax
hsp-unpack script start.ax
hsp-unpack script start.ax --encoding utf-8
hsp-unpack disasm keygen.exe --hsp-version 3.6
hsp-unpack disasm start.ax --hsp-version 3.7
hsp-unpack disasm start.ax --encoding utf-8 --metadata-encoding cp932
hsp-unpack extract keygen.exe /tmp/keygen-files
hsp-unpack extract keygen.exe /tmp/keygen-files --name-encoding cp1252

go-inspect info app.exe
go-inspect funcs --json app.exe > funcs.json
go-inspect names --base ghidra app.exe > app.names
```

For both commands, `--encoding auto` checks the bytecode's typed string references against
CP932 and UTF-8. `script` also checks any remaining DS text candidates separately.
If only one encoding fits, it uses that encoding and warns if this contradicts a UTF-8 hint.
If both fit non-ASCII bytes, it warns about the ambiguity and prefers UTF-8 when the AX boot
flag or the standard `hsp3utf` runtime suggests it. Otherwise it prefers CP932. Pure ASCII
produces the same text with either encoding. If neither encoding fits all candidates, the report
warns and uses the same preference with replacement characters. Either header hint can be missing
or can disagree with how the compiler wrote the strings. Force the display encoding with
`--encoding cp932` or `--encoding utf-8`. `--dump` writes the decoded AX bytes after validation,
independent of the display encoding.

`[String literals]` lists strings referenced by bytecode tokens. Imports, plug-ins and COM
metadata are reported in their own fields. `[Modules]` lists each structure, command and function
that the script defines with `#module`, `#deffunc`, `#defcfunc` and their variants, by FINFO index as
`disasm` shows them. `[Text candidates from DS]` lists NUL-separated byte
sequences of at least four bytes from the remaining data. The scan excludes known literal and
metadata ranges, referenced doubles and binary COM IIDs. The remaining bytes can still include
binary or debug data, so candidates can influence the heuristic encoding of that section.
`script` reads token types without requiring the disassembler to recognize the instructions.
A truncated token stops the report before `--dump` writes the destination.

The COM report labels a valid braced GUID as a CLSID and reports other class strings as ProgID
candidates, following the runtime's lookup order. The report does not resolve the Windows registry.

`script` and `disasm` accept standalone AX and select the stored `start.ax` entry of a DPMX archive,
including when another AX precedes it. This matches the runtime lookup of the lowercase name.
`disasm` lists one token per row with the raw header and value in hex, the type, flags and
interpreted operand. Addresses are byte offsets from the start of CS. Conditional instructions
show their encoded skip in 16-bit words
and the resulting CS address. Label operands resolve through OT. Module calls, DLL exports and COM
references resolve through the AX tables. COM methods are identified by their interface and slot.
Loop back edges that depend on the active runtime loop and jumps through variables have no direct
static target in the listing.

`extract` writes each file apart and gives it its name in the output folder only when it is complete, so a
failure or an interruption leaves what was there as it was. This needs write permission in that folder, and
room for the old and the new file at once. Other hard links to a replaced file keep the old content.

A replaced file keeps its permissions, without setuid, setgid and sticky, and when one of the other things
listed here can't be given to the new file, `extract` stops with status 2 and the old file stays. On Linux
and macOS they are the owner, the group and the extended attributes, and on Linux the POSIX ACL too. The
`security.*` attributes are the ones that the folder gives, and the `trusted.*` ones, which a program
without privilege may not see, are then lost. What else the folder gives a new file, such as the compression
of btrfs, stays. The creation time and the file flags, such as the ones of `chattr`, aren't kept.

On Windows they are the owner, the primary group, the DACL with what it takes from the folder, the hidden,
system, not content indexed and compressed attributes, the named streams and the creation time. The new
content is written to a file that has the owner and the DACL of the old one from its creation and that nobody
else can open until it is in place, so who can't read the old file can't read the new one. Windows only lets a
file belong to who extracts or to a group that can own files, as an elevated administrator has, so a file of
someone else is refused even when it can be written to, and so is one of `Administrators` without elevation. A
file that Windows encrypts (EFS) is refused too, since the new content would be on the disk in clear. So is a
file that isn't encrypted in a folder that is, since the new one would be born encrypted. Where a folder has
an entry for `OWNER RIGHTS` that keeps users from changing the DACL of their own files, as can be set on a
share, Windows doesn't let a new file have the DACL of the old one from its creation, so a file there is
refused as well. The extended attributes of NTFS, the object identifier, the short name and attributes such as
archive, temporary, offline and pinned aren't kept or can change, and none of this is told.

A file that can have audit entries is refused as well, since reading them takes a privilege that `extract`
doesn't ask for. On NTFS, on ReFS and on a share of Windows, a program without it still sees that a file has
the list that they are in, the SACL. When that list looks empty, it has entries that aren't shown, or on ReFS
it can be one without any, and when it shows an integrity label, a resource attribute or a central policy,
there may be others beside them. Both are refused, and the message tells which it is. So these can't be written
over, not even by who wrote them:

- a file in a folder whose audit entries are inherited, as a company can set on a share
- a file in `AppData\LocalLow` or another folder that gives an integrity label
- a file made by a process of low integrity, as some sandboxes are, since Windows gives it a label

A Samba server keeps the list and doesn't tell who can't read it that it is there. So where a file shows no
list, `extract` first makes an empty file in the folder with an integrity label, once, and looks at whether its
list shows. Where it doesn't, every replacement is refused, also of a file without audit entries, with a
message that says that the folder doesn't tell. Files that aren't there yet are still written. FAT, exFAT and
UDF have no such list, so files are replaced there, but UDF is only believed on a volume of this machine, since
on a share it is the server that answers.

A security descriptor has a single list for the label and the audit entries
([MS-DTYP, 2.4.6](https://learn.microsoft.com/en-us/openspecs/windows_protocols/ms-dtyp/7d4dac05-9cef-4563-a058-f108abecce1d)).
So a folder that shows the list of the label is taken to show the one of audit entries too. NTFS, ReFS and the
shares of Windows do. A server that kept the two apart and only showed the first would be wrongly believed, and
none is known.

On Linux and macOS, a file is only replaced on a file system that is known to show all that a file has. Anywhere
else its owner, DACL, audit entries or attributes could be lost without a sign of it, so the replacement is
refused in the same way, and new files are written. Files are replaced on:

- ext2, ext3, ext4, btrfs, xfs, f2fs, bcachefs and zfs, where the mount shows ACLs and attributes. With `noacl`,
  `nouser_xattr` or `noxattr` the disk can have some that it hides. ZFS hides ACLs unless the dataset has
  `acltype=posixacl`, which isn't the default
- tmpfs, ramfs and overlay, which is the root of most containers
- FAT and exFAT on Linux (`vfat`, `msdos` and `exfat`), which have neither there. The hidden and system marks of a
  replaced file are lost, as `chattr` flags are elsewhere
- NFS that shows both the ACL and the `user.*` attributes of the file, which takes version 4.2
- APFS and HFS+ on macOS, unless the volume ignores ownership (`noowners`), as an external disk can, since it then
  doesn't show the owner that the disk has for a file. The reading of that sign from the system has never run on a Mac

So they aren't on a share (`cifs`, `smbfs`), an NTFS volume, a drive of Windows in WSL, any mount of FUSE, such as
`sshfs` or `fuse-overlayfs`, NFS before 4.2, nor in a folder of the host in a virtual machine or container when it
comes by `9p`, `virtiofs`, `vboxsf` or `fakeowner`, as with Docker Desktop. Nor are they on FAT and exFAT on macOS,
which keeps the attributes of a file there in another one, `._NAME`, and it wasn't tested whether a new file gets
them. An ordinary bind mount of Linux has the file system of the folder that it shows.

Linux tells the mount in `/proc`. Without it, every replacement is refused. In a `chroot` whose root isn't a mount
point, only `/proc/1/mountinfo` can tell it, which takes a first process that is in the same mount namespace and
that `/proc` shows. Otherwise the replacement is refused. An overlay shows what its folders show, so one over a
folder on a share, or on a disk that hides ACLs, isn't noticed.

Deleting such a file lets `extract` write it, but the new one only gets what the folder gives. A file that few
could read can then be open to everyone who reads the folder, and the owner, the DACL, the named streams and
the audit entries of the old one are gone. A new file gets the audit entries of the folder.

`extract` also refuses with status 2 a link, a junction, a pipe, a socket, a device or a folder with the
name of a file, the file being read, a file that changes while its replacement is written, and a file that
is a mount point, such as one bound into a container. On Linux and macOS it refuses too, in a sticky folder
that a group or everyone can write, a file that belongs neither to who extracts nor to the owner of the
folder, as `fs.protected_regular` of Linux does for a write in place. In a user namespace, a file with an
owner or group that isn't mapped can be refused, and two that aren't mapped look the same, so one can take
the place of the other.

The output folder is opened once, so a link put in its place later isn't followed. On Linux and macOS,
`extract` exits with 2 when the folder was moved or replaced meanwhile, and the files are in the one that
was there when it started. On Windows it holds the folder, so neither it nor the ones above it can be renamed,
and it refuses a volume that gives no final path for the folder, as some RAM disks and network shares do. The
new file is renamed over the old one, in one step on NTFS.

Extract into a new folder that only you can write and that nothing else writes in meanwhile. Another program
that writes there while `extract` runs can still get in the way:

- What it writes to the old file, or puts at its name, between the last look and the replacement is lost,
  with status 0, and so is what it writes later through a file that it already had open. A change before
  that is seen by the size, the times and what else the system tells, except one that keeps size, mode and
  owner within one tick of the clock of the file system.
- On Linux and macOS, it can swap the temporary file before it gets its name, and its own is then published,
  with status 0. On Windows it can't open the temporary file to write, rename or remove it.
- On Windows, an owner, a SACL or content that changes right before the replacement is told with status 2,
  with the new file in place, and so is an old file that can't be read again then. A DACL that changes then is
  given to the new one. On FAT, exFAT, some network folders and other places where Windows doesn't replace
  a file that is open, the window is larger. The old file is looked at for the last time right before it is
  closed, and a change between that and the replacement is lost without a message.

`inno-unpack extract` has a race of its own. It looks at where each folder of the output leads before it
writes, and a program that puts a link in the place of one after that can have files written elsewhere. So
extract with it into such a new folder too.

An extraction that is killed, or a loss of power, can leave files in the folder, and so can a failure that
names the file in its message:

- `.hsp-unpack-PID-N.part` is a new file that may be cut. Remove it and extract again. On Windows it has
  the owner and the ACL that the old file had when the writing began, so it can be open to someone who lost
  access after that.
- `.hsp-unpack-PID-N.audit`, only on Windows, is the empty file that asks about audit entries. Remove it.

Nothing is flushed to the disk, so a loss of power can also lose what was just written. macOS, OneDrive and
folders of another machine weren't tested, and neither was an extraction killed at the very instant of a
replacement. FAT, exFAT and ReFS were tested only on virtual disks of Windows, and a network folder only as a
share that Windows opens on the same machine.

`extract` takes the key of a file encrypted with `#epack` from the options of the runtime, and the
`start.ax` that it decodes tells which of the two ways of the official runtimes makes it. That doesn't
prove the content of another file, so `extract` counts one as decoded only when the decoded bytes follow
a format from the first to the last. For a PNG and an Ogg file that includes every CRC, for a BMP, a
RIFF, a MIDI or an icon the declared sizes, and for a GIF or a JPEG the blocks that lead from one to the
next. A key comes down to two bytes and one of two ways to apply them, 131,072 in all. Each of
these was tried on 750 files of public programs, and no wrong one gave any of these structures. Wrong
keys do give texts, mostly for a file with few different bytes, so a text counts only when no other key
gives one from its first 4096 bytes. This proves the key, not that the author packed a good file. A table
of numbers, a short text or a text that starts as one of these formats, such as with `BM`, isn't proven.
Such a file is written as stored with `.encrypted`, and what the key gives goes beside it with
`.unconfirmed`. An `.ax` that decodes only with a key that the program isn't known to use gives two files
too, with `.scrambled` and `.unconfirmed`. Trying the keys takes time, so an archive has a limit of 1024
texts, and of 65,536 keys that read the first 64 bytes of one as text. The texts after either limit are
written as unproven. When `start.ax` isn't encrypted, nothing tells which of the two ways is right, and one
file can follow a format in one and hold something else in the other, so none is decoded.

An AX header of `0x0360` can come from HSP 3.6 or 3.7. Automatic mode shows both interpretations
when the mnemonic tables disagree. For example, `0x1e` is `resume` in 3.6 and `varprop` in 3.7. Use
`--hsp-version 3.51`, `3.6` or `3.7` to select a table explicitly. Automatic mode refuses other
header versions. AX files with `0x0300` or `0x0301` headers, from releases before 3.5, can be
disassembled with `--hsp-version 3.51`. The official AX and executables of HSP 3.32 and 3.4 tested
this way decoded without unknown opcodes, but the 3.51 table is not verified against those releases.
Unknown tokens and invalid operand references are shown in the listing. A static target must start
an instruction. The reader checks token widths, conditional displacements and statement boundaries.
A truncated token, an empty CS or a CS that doesn't start with an instruction ends the command with
an error before printing a listing, because the token stream can't be framed. Within an instruction,
the reader also checks parentheses, expressions and mandatory operand positions in standard
commands. Optional positions can use the runtime's defaults. A problem there is marked on the
instruction's row with `[problem: ...]` and the listing continues with the next instruction. After the
listing, the count of these marks, of unknown opcodes and of invalid references goes to stderr and the
status is 2. The official compilers accept a missing mandatory operand, which fails only
if the runtime executes the instruction, so the reader doesn't decide whether the code is reachable.
An opcode of a plug-in shows the name of the plug-in. Only its DLL tells what the opcode does, so a
warning counts these and the status stays 0.
A supplied expression that the runtime evaluates as a label is displayed as a dynamic target. A cut
that leaves a legal instruction prefix can be indistinguishable if the AX section sizes are also
rewritten. The operand rules follow the
[OpenHSP runtime](https://github.com/onitama/OpenHSP/blob/456fd2c8c20e8dd26eebfe1f00f1e6adeb64058b/src/hsp3/hsp3code.cpp).

The compiler emits bytecode string literals through `PutDS`, which can convert them for a UTF-8
runtime. DLL names, exports, plug-in names, COM class references and module names go through
`PutDSBuf`. Their bytes can follow the source encoding instead. In particular, a CP932 source
with UTF-8 output can yield UTF-8 literals and CP932 metadata in the same AX. UTF-8 input can
also yield UTF-8 metadata, depending on compiler settings. Both commands check typed metadata
without using the runtime hints and warn when the two encodings fit with different results.
In that case, they prefer CP932. Use
`--metadata-encoding cp932` or `--metadata-encoding utf-8` to override the metadata decision
without changing `--encoding`. An explicit `--encoding` applies to both literals and remaining
text candidates. See the OpenHSP
emitters in [3.6](https://github.com/onitama/OpenHSP/blob/b3f5abe784f94ba22efa37e114deeff922f6692a/src/hspcmp/codegen.cpp)
and [3.7](https://github.com/onitama/OpenHSP/blob/456fd2c8c20e8dd26eebfe1f00f1e6adeb64058b/src/hspcmp/codegen.cpp#L2599-L2655).

The table covers standard HSP mnemonics. HGIMG4 and other runtime or plug-in extensions can
assign their own meanings to opcodes. The listing retains the token type, raw opcode, flags and
operands for extensions, with an unknown opcode shown when there is no standard mnemonic.

The opcode table in `bin/hsp-opcodes.tsv` includes the OpenHSP BSD three-clause notices and the
revisions used for the mnemonic tables. Keep it next to the script when installing the tool.

AX validation covers the DSINDEX and VARFIX records emitted by the official HSP 3.6 and 3.7
compilers. Other EXOPT tags are rejected. OpenHSP 3.6 builds targeting native Linux x86-64 can
produce divergent AX records, including 24-byte LIBDAT and 32-byte FINFO records. Their AX layout
is outside the supported formats. The reader uses fixed record widths for the supported layout.

`--clean` only empties directories that java-decompile created or initialized while they were empty
(they have a `.java-decompile-output` marker). It refuses any other non-empty folder.

## Tests

To reproduce the Linux and Windows CI jobs, use Python 3.14 with the pinned test dependencies:

```sh
python -m pip install --only-binary=:all: -r requirements-test.txt
python tests/run_ci.py
```

The suite also runs `go vet` and `go test` for `go-inspect` and checks that the executable in
`bin/native` matches a fresh build, so build it first with `python src/go-inspect/build.py` and keep
Go on `PATH`.

The Python blocks in the `unicorn` part of `skills/binary-patch/SKILL.md` run as tests, exactly as they
are written, and are skipped without `unicorn`.

The CI runner fails on skipped tests. Two Inno Setup tests need permission to create symbolic
links, which on Windows requires Developer Mode or the appropriate privilege.

The tests of `pe-emu` have a CI job of their own, since compiling the emulator takes minutes. Run them from the
repository folder. `--test` runs the ones of the Rust crate with the tools that the build uses. The others need the
executable, and one of them the permission to create symbolic links:

```sh
python src/pe-emu/build.py --test
python src/pe-emu/build.py
python tests/run_ci.py tests/pe_emu
```

The tests of the Ghidra scripts are apart, in `tests/ghidra`. They run `analyzeHeadless` on small x86
and x64 PE files built in code and take about two minutes. With Ghidra 12.2 and a JDK it accepts, point
`GHIDRA_INSTALL_DIR` at the installation:

```sh
GHIDRA_INSTALL_DIR=/path/to/ghidra python tests/run_ci.py tests/ghidra
```

The tests of `ue-export` are apart too, in `tests/ue_export`, and have a workflow of their own, since they need
CUE4Parse and the .NET SDK. Build the program as the `unreal-engine` skill says and point `UE_EXPORT` at it:

```sh
UE_EXPORT=/path/to/ue-export/out/ue-export python tests/run_ci.py tests/ue_export
```

For a local run that allows skips when optional dependencies or permissions are missing:

```sh
python3 -m unittest discover -s tests
```

The tests build their inputs in code (small PE files for `bpl-xref`, a blueprint export for
`kismet-trace`, localization files and saves for `ue-locres` and `ue-save`, installers of every
format for `inno-unpack` and `nsis-script`, DPMX archives for `hsp-unpack`), so no real binaries or
games are needed. The `inno-unpack`, `nsis-script` and `hsp-unpack` tests also read outputs built by
the official Inno Setup, NSIS and HSP compilers. Their fixture directories contain the sources,
generation recipes, provenance and licenses. The packed executables in the corpus have been trimmed
so they cannot run.
The `go-inspect` tests read executables built from a small program by the official Go toolchains, in
`tests/fixtures/go` with the recipe, toolchain hashes and the reference data taken from the same
program built with symbols. Its Go tests also build function tables of every layout in code and fuzz
the parsers (`go test -fuzz FuzzNew ./internal/pclntab` and likewise `FuzzOpen` and `FuzzAnalyze`).
The `ue-locres` and `ue-save` tests also read `.locres` files and saves copied from other
repositories into `tests/fixtures/ue` with their commits, hashes and licenses.
The `bpl-xref` tests need `pefile` and are
skipped without it, the `vcall` ones also need `capstone`, and the `inno-unpack` tests that check XXH128 digests need `xxhash`.
The tests of the `bpl-xref` build and notices that run Cargo are skipped without the toolchain that
`src/bpl-xref/rust-toolchain.toml` pins and, for the notices, the crates of its `Cargo.lock` already downloaded.

## License

The repository uses the MIT license in `LICENSE`. `src/go-inspect` follows the table layouts and
package name rules of the Go source tree, whose BSD three-clause license is in
`src/go-inspect/LICENSE-Go`, and the Go fixtures carry the same license in
`tests/fixtures/go/licenses`. The HSP opcode table carries its OpenHSP
BSD three-clause notices in `bin/hsp-opcodes.tsv`. The licenses of the crates `bpl-xref` links and
of the Unicode data in its source are in `src/bpl-xref/THIRD-PARTY-NOTICES`.
