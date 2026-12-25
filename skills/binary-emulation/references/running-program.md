# State from a running program

Read this to run a function over the data of a program that is open, or to see which functions a mod, a patch or an
injected DLL changed in its memory.

## Before reading it

- Ask the user first when they didn't mention that program. Leave alone one with anti-cheat, which can punish any
  reader, and one that the user has no right to inspect.
- `pe-emu` takes the number of the process and never looks for one. `Get-Process app` or `pgrep -f app.exe` gives it.
- It only reads. The program keeps running, and what the emulated code writes stays in the emulator.
- FILE has to be the build that is loaded there, and the process one of the same user. When another program loads
  FILE, such as the host of a plugin, name that program with `--process host.exe`.

## Calling over its data

```sh
pe-emu call app.exe 0x401230 --pid 4321 --this 0x2A4310 --reads
```

- The writable data of FILE comes from the process, and so does every page that the code touches, such as the heap and
  other DLLs. The pointers of the process work as they are, and `--alloc` still gives blocks that it doesn't have.
- The addresses are the ones of the process, which can load FILE somewhere else than it asks for. Those in `--names`
  stay as in the file.
- The code is the one of the file, so a patch in memory doesn't count. `--code live` runs the one of the process. In a
  script, `emu.use_code('live')` and `emu.use_code('file')` switch between them over the same data. A section that is
  code and that the program can also write comes from the process with both, because it can have variables, and in a
  packed program the file doesn't have that code. Each `emu.use_code('live')` copies that section again, so what the
  calls wrote in it is lost, also in the snapshots. Code that the program has outside FILE stays as it came.
- A page is copied the first time something touches it, while the program goes on. What changes all the time, such as
  a position and its speed, can come from two moments. Repeat the run and trust what repeats, or read those fields with
  `emu.read` at the start of the script, one right after the other.
- `emu.restore` also takes back what the code wrote over the data of the process, so every case of a sweep can start
  from the same state.
- The code runs in a new thread, which is the one of the emulator. The thread variables of FILE (`__declspec(thread)`)
  have their first values, the slots of `TlsAlloc` hold zero, the last error is zero, and the numbers of the process
  and of the thread aren't the real ones. When one of them matters, replace the function that reads it with `emu.on`, or
  write the value in the thread block, at these offsets from `emu.teb`:

  | Value | 64 bits | 32 bits |
  | --- | --- | --- |
  | Last error, 4 bytes | `0x68` | `0x34` |
  | Number of the process | `0x40` | `0x20` |
  | Slot `n` of `TlsAlloc`, up to 63 | `0x1480 + 8 * n` | `0xE10 + 4 * n` |

- A function of another DLL runs until it makes a system call or needs the process block of Windows, which is a read
  below `0x1000`. Stub that one.
- `pe-emu` answers some imports of FILE with a function of its own, such as `strlen` and `HeapAlloc`, whatever address
  their slots have. So a hook that the process has in one of those slots doesn't run, also with `--code live`.
- `emu.on('dll!name', fn)` replaces what FILE imports. For the calls of the other DLLs as well, give it the address of
  the function, which the slot of the import has when `pe-emu` has no function for it.
- The blocks and the stack of the emulator are at addresses that were free when it opened the process. When the program
  uses one of them later, a pointer to there finds what the emulator has. Open the file again to get past that.
- Under Wine, memory that the program watches for writes (`MEM_WRITE_WATCH`) looks read-only until something writes to
  it. `emu.unlock` lets the code write there.

## What changed in the code

```sh
pe-emu diff app.exe --pid 4321 --names functions.txt
```

It lists the functions whose code in memory isn't the one of the file, with the bytes and, for a jump or a call, the
module that it leads to. Start here when a program doesn't do what its file says, only fails with a mod, or behaves
differently on two machines. Then run each suspect with the code of the file and with the code of the process, on the
same cases, to see what the change does.

When the process doesn't let some of the code be read, or after 65536 changes, the list ends with what wasn't compared
and the exit status is 1. A `no code differs` is then only about the rest.

It compares only the code of FILE. A hook in the import table, in a table of methods or in another DLL doesn't show. In
a section that is code and that the program can also write, the variables that changed are listed too. A file that
unpacks itself differs everywhere, and Windows points a few calls of its own programs, such as `cmd.exe`, to another
function of the same file.
