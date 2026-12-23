---
name: binary-emulation
description: Run functions of a compiled Windows program, library or game (x86 or x64 PE file) in an emulator with pe-emu, outside the program, on a state you build or on the data of the running program. Use when you need to prove what compiled code computes, reproduce a wrong result or a crash, check a formula or a rewrite against the original, compare a patched file with the original one, find what depends on the frame rate, decide between explanations that the decompiled code leaves open, or list the functions that a mod or a patch changed in the memory of a program.
---

# Running original code outside the program

Reading compiled code gives hypotheses, and running it decides between them. One run usually costs less
than reading one more function, so emulate as soon as one or two functions are suspects.

`pe-emu` loads the whole file into the Unicorn emulator. Globals, tables and callees are the real ones, nothing
of the file runs natively, and the file is only read. It is a Rust program, built once as the README says.

## Reference files

Read only the file that matches the problem. Each one is self-contained.

- **A result differs from the real program, or its last bit, a NaN or a flag matters.** See
  [references/limits.md](references/limits.md).
- **The program is open and in the state you need, or something changed its code in memory.** See
  [references/running-program.md](references/running-program.md).
- **Something happens only at high, low or uneven FPS.** See [references/frame-timing.md](references/frame-timing.md).

## Start with the smallest function

Call the function that holds the suspect instruction, not the one the program enters first, which needs the
whole program around it.

1. Read its C. This writes the list of all functions, which `--names` takes to name the addresses in the output, and
   the C of the ones that hold the addresses you give. For more of them later, `-process app.exe -noanalysis` in place
   of `-import app.exe` reads the same project. `analyzeHeadless` is in `support` of Ghidra:

   ```sh
   mkdir ghidra
   analyzeHeadless ghidra app -import app.exe -scriptPath <this repo>/ghidra_scripts \
       -postScript ExportFunctions.java functions.txt code.c 0x401230
   ```

   For one function alone, `rizin` with the `rz-ghidra` plugin is enough:

   ```sh
   rizin -q -e scr.color=0 -c 'af @ 0x401230' -c 'pdg @ 0x401230' app.exe
   ```

2. Call it with nothing set up. The fault names the missing pointer, here a global:

   ```sh
   pe-emu call app.exe 0x401230
   # read of 4 bytes at 0x14 in 0x401236 ... loaded from [0x512340]
   ```

3. Give that place a block and call it again, until it returns. `--reads` lists the fields it read:

   ```sh
   pe-emu call app.exe 0x401230 --alloc obj=0x400 --set 0x512340=ptr=obj --set obj+0x10=f64=19.9 --reads
   ```

4. Write the sweep or the counterproof as a short `run` script over that call.
5. Go up to the caller only for what the function alone can't answer.

An address can also be a name, of an export or of `--names`, as in `pe-emu call app.dll Total --arg i32=3` and
`emu.call('Total', 3)`. `emu.names` has all of them by address, and `emu.import_names` has the imports.

`call` prints the return value and the fields and globals that changed, up to 40. `--ret` says the type of the result.
A function that returns `bool`, `char` or `short` leaves anything above it in the register, so say `--ret bool`, `i8` or
`i16` for one.

Imports of the common C library functions already work, and so do the memory, lock and thread storage functions of
Windows. Any other import stops the run with its name, to be replaced with `--stub user32.dll!MessageBeep@4=1` or with
`emu.on`. In 32 bits the name ends in the bytes of arguments that the function removes from the stack, `@4` here, and
`@0` when its caller does it, as with every `cdecl` one. An import can also be a variable of another DLL. The fault says
where its pointer goes, so write there the address of a block with the value.

## Scripts

`pe-emu run app.exe test.py` runs the script as `python` does, so it can import the modules next to it, and gives it
`emu`, `Emu`, `F32`, `F64`, `I64` and `Fault`:

| Call | Effect |
|---|---|
| `emu.call(addr, *args, this=, ret='f32')` | runs it. An int is a pointer or integer, a float is 32 bits unless `F64(x)`, and `I64(n)` is a 64-bit integer on x86. `ret` is `f32`, `f64`, `bool`, `i8` to `i64` or `u8` to `u64`, and the whole register without it. `limit=` in seconds and `instructions=` are limits of this call |
| `emu.calls(addr, cases)` | runs it once per list of arguments in one request, for sweeps of thousands of cases |
| `emu.alloc(size, 'name')`, `emu.write(addr, 'f32', 1, 2)`, `emu.read(addr, 'f32', 3)`, `emu.ptr_write` | builds and reads the state. A read of one value gives it alone, and of more a tuple. `emu.data(b'text\0')` is a block with those bytes, and `emu.load(addr, size)` gives bytes |
| `emu.stub(addr, value)` | makes a function return a constant. A float needs `ret='f32'` or `ret='f64'`, here and in `emu.on` |
| `emu.on(addr or 'dll!name@8', fn)`, `emu.callback(fn)` | runs `fn(emu, args)` instead of a function or an import, or as a function pointer. `args.this`, `args.int(i)`, `args.f32(i)`, `args.text(i)`. A 32-bit `stdcall` callback needs `pops=8`, the bytes of its arguments |
| `emu.on(addr, 'sprintf')` | runs a built-in function instead of one in the file, with the C library that the file imports or that its linker came with. `'msvcrt.dll!sprintf'` chooses another. `emu.callback('msvcrt.dll!rand')` is the address of one, which a handler can call to change its result |
| `s = emu.snapshot()`, `emu.restore(s)`, `emu.changes(s)` | same start for every case, and what changed. What was replaced stays that way |
| `emu.patch(addr, bytes)` | changes code, until a `restore` to before it |
| `emu.compare(addr, model, cases)` | runs your formula against the original and returns the cases, the worst error and the first difference |
| `Emu('patched.dll', fpcw=0x1332)` | loads a second file, to run both on the same cases. It takes its own options and none of the command line |

A sweep with a state for each case, and two versions on the same cases:

```python
start = emu.snapshot()
for dt in (1 / 30, 1 / 60, 1 / 144):
    emu.restore(start)
    emu.write(obj + 0x10, 'f32', dt)
    emu.call(0x401230, this=obj)
    print(dt, emu.read(obj + 0x14, 'f32'))

new = Emu('patched.dll')
cases = [(F64(amount), kind) for amount in range(1000) for kind in range(5)]
for name in ('Discount', 'Freight'):
    results = zip(cases, emu.calls(name, cases, ret='f64'), new.calls(name, cases, ret='f64'))
    changed = [result for result in results if result[1] != result[2]]
    print(name, len(changed), changed[:3])
```

Say the right `ret` there. With another one, both versions give the same leftover of a register, and nothing seems to
have changed.

## Where the state comes from

When the program is open and in the state you need, `--pid PID` takes the data from there and nothing has to be built.
Read [references/running-program.md](references/running-program.md) first, and ask the user before touching a program
that they didn't mention.

Otherwise, fill what the faults ask for, and stub what can't change the result, such as sound, drawing or a log. State
that the program sets at startup is missing, so call its initializer or write the global. The options that Visual C++
gives to `printf` and `scanf` are the exception. They are zero in the file and decide how a tie is rounded, and
`pe-emu` sets them as the startup code does. Use the program's own table, file or animation instead of an idealized
one, since half of a defect can live in the data.

A program with the C library inside it (it imports no `msvcr*`, `ucrtbase` or `api-ms-win-crt-*`) never started that
library either, and `malloc`, `sprintf` or `strtok` can fail in it. Give their addresses to the built-in ones,
`emu.on(0x4A10C0, 'sprintf')`.

## Proving a cause

1. Calibrate. Reproduce a number you already know, such as a total on an old invoice or a normal speed, before
   trusting a new one.
2. Reproduce the defect with the original code.
3. Turn off one suspected cause at a time, with `emu.patch`. If the defect only shrinks, there is another cause.
4. Sweep the condition (amount, date, size, slope) and look for the threshold and the law it follows.
5. Check one prediction in the running program, or ask the user to try it.

Say which of these you did. Decompiled code alone supports "probably", not "is".

For a patched file, find the functions that changed with the `binary-diff` skill and run both versions here on the
same cases.

## Limits

- A call stops at `--max-instructions` and `--max-seconds`, and the emulated memory at `--max-memory`. The message
  says which one it was and where the code stood. Raise one only after checking that the loop is really making
  progress.
- A result such as `0xCCCCCCCC` or `0xCDCDCDCD` comes from memory that nobody wrote. Every call starts with the stack
  full of `0xCC`, and `malloc` and `HeapAlloc` give blocks full of `0xCD`.
- Compare floats with a tolerance. The last bit of a math function changes with the processor and the C library.
- The x87 control word starts at `0x027F`, 53 bits. Delphi programs run with `--fpcw 0x1332`, and one that uses
  Direct3D 8 or 9 usually with `--fpcw 0x007F`, 24 bits. No control word makes a division by zero raise. The result is
  an infinity, and the code goes on.
- An instruction that the emulator would get wrong stops the run with its name. AVX is one, and the emulated processor
  says that it has none, so only code compiled for AVX alone stops.
- Code and constants are read-only, as in the program. A write there is usually a wrong pointer. Code that changes
  itself needs `emu.unlock(addr, size)`, and the pages stay writable after `restore`.
- C++ exceptions, threads and system calls don't work. Stub the function that needs them.
- `rdtsc` and `rdrand` read the real machine, so code that uses them changes its result from run to run.
- A packed or encrypted file has no readable code before it unpacks itself.
