# Tools written in Rust

This directory builds, tests and launches the tools whose source is a crate in `src/<tool>/`. A crate belongs here
when its `Cargo.toml` has a `[package.metadata.native]` table. `bpl-xref` and `pe-emu` have scripts of their own
and are not among them.

| File | What it does |
| --- | --- |
| `build.py` | builds the executables into `bin/native/<os>-<arch>/` |
| `suite.py` | runs the Python tests of a tool against its executable |
| `notices.py` | writes the `THIRD-PARTY-NOTICES` of a tool |
| `changed.py` | picks the tools that a pull request can affect, for `.github/workflows/native-tools.yml` |
| `launch.sh` | what the launchers of the tools in Rust share |
| `common/` | the Rust code that every tool includes, and `interrupt.rs`, which only a tool that hears interruptions includes |
| `gen_printable.py` | writes the table of printable characters in `common/` |

## Building

`rustup` is needed, and `mingw-w64` to build for Windows on Linux.

```sh
python3 src/native/build.py                                  # every tool, for this machine
python3 src/native/build.py ue-locres --target windows-amd64
python3 src/native/build.py ue-locres --verify               # as the CI does, from two directories
```

An executable is refused when it holds a path of the machine that built it, or asks for a DLL that is not part of
Windows. The flags of `rustc` and the release profile in the environment and in the Cargo configuration are left out.
On Linux the executable needs the glibc of the machine that built it, and `--max-glibc 2.28` refuses one that needs a
newer version.

The bytes depend on the C compiler and the libraries of the machine. The ones of a release come from
`src/release/container.py`, where these are pinned too. For Windows it passes `--self-contained`, which links with
`rust-lld` and the C runtime that Rust publishes.

A record of the source and of the bytes is written beside the executable. In a clone the launchers compare it with
what is there and refuse an executable that was built from another version or put there by hand. A copy without
`.git` skips this, since its files come from one commit.

## The program that starts the tools on Windows

`src/entry` is one program for every tool. A release copies it to `bin/<tool>.exe` for each name in `starts` of its
`Cargo.toml`, and `python src/native/build.py entry --launchers` does that in a clone. It reads the first line of
`bin/<tool>` for the interpreter. Python gets the command line after the name of the program as it is. The bash of Git,
MSYS2 and Cygwin read a command line by rules of their own, so for it the program splits the line as Windows does, puts
each argument in quotes and turns off the globbing of the runtime, as `src/entry/src/line.rs` says. `bin/` has no `.cmd`
or `.bat`.

The script of a tool in Rust is a shell launcher, which the program neither runs nor reads as shell. It takes one whose
first line is `#!/bin/sh` and whose last line is the following, with its own name, the default backend and the variable
of that name, and refuses any other:

```sh
launch ue-save rust-or-python "${UE_SAVE_BACKEND-}" "$@"
```

It then follows the rules of `launch.sh`, and starts the executable itself, by its whole path and with the command line
as it is. One that Windows can't start ends with status 126. A change in those rules goes into both, and into the tests
of both.

A job object ends the tool, and what it started, when the program is ended. No process can leave it, because the runtime
of bash asks to leave a job that allows it, for every program that it starts. Once the tool ends by itself, the program
takes the limit off, and what the tool left running goes on.

It stands for no tool, so `suite.py` doesn't run for it. Its tests are `tests/test_entry.py`, which the workflow runs on
Windows with the program that it built, and the release check runs with the published copies. `tests/native_example.py`
also builds it there, to test the launcher of the example with it.

## Adding a tool

The crate has its own `Cargo.lock`, a `rust-toolchain.toml` with an exact version and an empty `[workspace]` table.
The directory has the name of the executable. The shared code is included with a path, because a dependency by path
from another directory would put the directory of the build into the executable:

```rust
#[path = "../../native/common/mod.rs"]
mod common;
```

What can't be a module, as code with `unsafe` for a tool that forbids it, is a crate inside the directory of the tool,
as `src/hsp-unpack/win-security`. Cargo then names it by its path from the tool, the scripts here take it as part of
the tool, and its tests and lints need `--workspace`.

```toml
[package.metadata.native]
tests = ["test_ue_data.LocresTest"]   # modules, classes or tests, from tests/
windows-tests = ["test_ue_data.Drives"]  # the ones that are only there on Windows
systems = ["linux"]                   # when it doesn't run on every one of linux, windows and darwin
inputs = ["bin/table.tsv"]            # files outside of the crate that it includes, from the root

# Tests of the Python tool that the executable fails on purpose. A test that passes can't stay here.
[package.metadata.native.differs]
"test_ue_data.LocresTest.test_name" = "The reason."

# Texts for THIRD-PARTY-NOTICES, from the directory of the crate. A crate that ships no license file needs one.
[package.metadata.native.notices]
"some-crate 1.0.0" = "notices/some-crate.txt"
```

Run `python3 src/native/notices.py <tool>`. A text file that the crate includes in the executable, as with
`include_str!`, needs `eol=lf` in `.gitattributes`, or an executable built on Windows would hold it with CRLF.

While `bin/<tool>` is the Python tool, nothing uses the executable but the tests. To switch, the Python code moves to
`src/<tool>/reference/<tool>` and `bin/` gets the shell launcher of `tests/fixtures/native/example/bin`, with the name of
the tool and `eol=lf`. It runs the executable, and `<TOOL>_BACKEND=python` or `rust` picks one side. `--version` of both
says which one it is, `(Rust)` or `(Python)`. A tool that runs on Windows is also in `starts` of `src/entry/Cargo.toml`.

Only `pe-stacks` has switched.

The same pull request also carries what only that tool changes:

- the second word after `launch` as `rust-or-python`, while a release doesn't cover every system
- a Python tool that reads a file beside itself finds it from its new directory
- the description and the requirements of the tool in `README.md`, and a note in each skill that runs it
- any open pull request that changes `bin/<tool>` is merged first, or moved to the new paths

Nothing falls back to Python unless the launcher says `rust-or-python`, and then only where nobody expects an
executable. This is a system that the releases don't have, one that the `systems` of the crate leave out, which the
message says in place of calling the executable missing, or a copy that isn't a release, such as a clone where nothing
was built or a plugin installed from this repository. A line on stderr says it in the first call, and an empty directory
in the temporary one remembers that, `<tool>-python-<uid>` for `launch.sh` and `<tool>-python` of `TEMP` for the program
of Windows.

A release has `bin/native/release.json`. When the executable of one is missing or damaged, every call ends with status
127, asks to install the plugin again and says that `<TOOL>_BACKEND=python` runs the other version. A file is damaged
when its first bytes aren't the ones of an executable of the system. One that has them and that the system can't start,
as on Alpine or with a glibc older than the one it was built for, is an error too, and `<TOOL>_BACKEND=python` picks the
other side without a message. The same goes for a file cut short, and on Windows for one with only `MZ`. The status is
then 126 on Windows, and on Linux it is the one of the system, such as 126 or 139.

## Interruptions

`extract` of `inno-unpack` and of `hsp-unpack` hears interruptions. It then ends with status 130, and the files that
are complete stay. `inno-unpack` removes its temporary folder. `hsp-unpack` removes the file that it was writing, and
one that it was to replace stays as it was. The other commands that write a file, such as `engine` of `inno-unpack`
and `script --dump` of `hsp-unpack`, don't hear interruptions.

When the caller ignores one of SIGINT, SIGTERM and SIGHUP on Linux, as `nohup` does, and another one comes while
files are written, the tool cleans up first and then has five seconds to write its last messages. What isn't read in
that time is lost, also with a reader that is only slow, and the status is still 130. Another signal in that time
ends the tool by that signal. `interrupt.rs` has the reason, and both tools test this with a pipe that nobody reads.

## Tests

`tests/test_native.py` is part of the usual suite and compiles nothing. `python3 tests/native_example.py` builds the
small tool of `tests/fixtures/native` and tests the scripts and the launchers with it. The workflow runs both the
example and every tool through the same steps, on Linux and on Windows.

The tests don't use your Wine prefix. The test modules and `.cargo/config.toml` set `WINEPREFIX` to a place where Wine
refuses to start, even when yours is exported. The modules of `bpl-xref`, which run no Windows program, have it only when
the whole suite runs. To run the tests of a crate in Wine, name a prefix that is only for them in the runner, in a path
without spaces, because cargo splits it there:

```sh
export CARGO_TARGET_X86_64_PC_WINDOWS_GNU_RUNNER="env WINEPREFIX=$(mktemp -d) wine"
cargo test --target x86_64-pc-windows-gnu
```

Cargo reads that file only when it runs inside the repository, and `GOOS=windows go test` has nothing like it.
