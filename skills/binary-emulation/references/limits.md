# Where a result can differ from the real program

An instruction that the emulator is known to get wrong is either calculated apart or stops the run with its name. The
ones below do neither. The code goes on with another value, so look here when a comparison with the running program
doesn't match, and before trusting the last bit of a float or an unusual flag.

## Floating point

- **Exceptions never happen.** Delphi unmasks them with the control word `0x1332`, and there a division by zero or the
  root of a negative number raises. Here the code goes on with an infinity or a NaN, so look for both in the results.
  The flags in the status word and in `mxcsr` don't tell either, since most of them are never set.
- **A ninth value on the x87 stack** takes the place of the oldest one, and an empty register gives what it had
  before. A processor gives a NaN for both.
- **`fsin`, `fcos`, `fsincos`, `fptan`, `fpatan`, `f2xm1`, `fyl2x` and `fyl2xp1`** run on your processor, and their last
  bit can differ between Intel and AMD.
- **The processor has SSE4.2 and no AVX or FMA**, whatever yours has. Code that chooses by that, as the math functions
  of the C library do, takes another path, and the last bit can change.
- **`sin`, `cos` and `tan` imported by a 32-bit program.** The ones of Windows lose precision as the argument grows. The
  relative error is about 1e-12 at 1e5 and 1e-8 at 1e10, and nothing of the result is left at 1e18. The built-in ones
  are exact to the last bits everywhere.
- **A C library inside a 32-bit file** that never started calculates `sin`, `exp` and `asin` with the x87 and not with
  SSE2, which changes the last bits, and more of them near the zeros of `sin`. When you know the address of
  `___use_sse2_mathfcns`, write 1 to it.
- **`rcpss`, `rcpps`, `rsqrtss` and `rsqrtps`** give the exact value, rounded. A processor gives about 12 bits of it.
- **`dpps`** adds the four products one after the other, and a processor adds them in pairs. When they cancel out, all
  of the result can change. It and `dppd` give `0` where every product is `-0`, and a processor gives `-0`.
- **Denormals.** The bit of `mxcsr` that flushes small results to zero does nothing to SSE, and flushes the results
  of the x87 instead. With the bit that reads denormals as zero, `minps`, `maxps` and the others of that family compare
  them as zero but can return the denormal itself.
- **Constants of the x87**, such as `fldpi` and `fldln2`, are rounded to the nearest in every rounding mode, and so
  are the results of `atof` and `strtod`. In the universal CRT these two follow the mode.
- **Out of range**, `fisttp` to 32 or 64 bits gives the largest or the smallest integer, and a processor gives
  `0x80000000` and `0x8000000000000000` for everything, NaN included. `fbstp` gives digits in place of the invalid
  value.
- **The bits of a NaN.** An operation on two of them can give the other one, and `fld` leaves a signaling one as it is,
  which a processor makes quiet.

## Integers, flags and memory

- An SSE instruction with memory that isn't aligned, such as `movaps`, goes on. The program would stop there.
- In 64 bits, `bsf` and `bsr` of zero with 32-bit registers clear the upper half of a register that a processor leaves
  alone. So does a 32-bit `cmpxchg`, the one of `rax` when it finds what it compares with, and the one of a destination
  that is a register when it doesn't.
- A flag that the manual of the processor calls undefined can have another value, and `fcomi` doesn't clear the
  overflow, sign and adjust flags. Compiled code doesn't look at them, and obfuscated code may.
- What `fnstsw`, `fnstenv` and `fnsave` show can differ in the bit C1, which tells that a result was rounded up, and in
  the top of the stack, which a lone `emms` and the MMX instructions of SSSE3 don't take to zero. The last two never
  have the opcode of the last instruction, nor its address when it was `fprem`, `fprem1`, `fxtract`, `fscale` or one of
  the functions above, and MMX leaves other tags in them.
- In 32 bits, `shlx`, `rorx`, `andn` and others of BMI take another register when their prefix has bits that only 64
  bits uses. A processor ignores them, and no compiler sets them.
- In 32 bits, `fs` reaches past the 4 KiB of the thread block without a fault when memory is mapped there.
- In 64 bits, a prefix of `cs`, `ds`, `es` or `ss` after the one of `gs` takes its place, and the instruction faults at
  a low address. A processor ignores it. Only obfuscated code has both.
- An SSE instruction with two of the prefixes `66`, `F2` and `F3` can run as another one, such as `66 F2 0F 58`, which
  is `addsd` to a processor and `addpd` here. Only obfuscated code has them.

## Built-in functions

- Each one follows the DLL that its import names. One given by name follows the first C library among the imports, or
  the one that came with the linker of the file. MinGW can put its own `printf` in a program, and none of them is like
  that one.
- They are all in the `C` locale. A program that calls `setlocale` when it starts can write and read a decimal comma,
  and change the case of accented letters.
- **A tie in `printf`** depends on the options that a Visual C++ program gives to the universal CRT in each call, from
  two variables that are zero in the file until its startup code sets them. `pe-emu` does it when it opens the file. In
  a program of Visual Studio 2019 16.2 or later a tie goes to the even digit, so `%.2f` gives `0.12` for 0.125, and in
  an older one it goes away from zero, to `0.13`.
- The math functions run on your machine, so the last bits of a result can differ, and so can the bits of a NaN.
- The DLLs of Windows print an infinity as `1.#INF`. When their code doesn't round to the nearest, that text is rounded
  too, and it can end in another character there.
- `swprintf` given by name is the old one, without the size of the buffer. For the one that takes it, give
  `_snwprintf`, which leaves out the NUL when the text doesn't fit.
- `free`, `HeapFree` and the others that release memory do nothing, so code that uses a block after that goes on, and a
  loop that allocates and frees reaches `--heap`.
- `VirtualProtect` can make memory writable and never takes that away. With `--pid`, it stops at a page that the process
  closed, such as a guard page, because nobody can read what it has.
- Thread storage has 64 slots, and Windows has 1024 more. With `--pid`, the ones that the process uses are taken from
  the start. Wine doesn't tell which they are, so `TlsAlloc` and `TlsFree` stop there.
- `FlsAlloc` doesn't know which slots the process uses, because current versions of Windows don't have that in the block
  of the process, so with `--pid` it can give one that is in use. The slots of `TlsAlloc` are others.
- `EncodePointer` returns the pointer as it is, except with `--pid`, which runs the one of the process.

## Calls

- There is no `vectorcall` convention. Move the arguments to their registers with a few instructions of your own, in a
  block of `emu.data`.
- The stack is new in every call, so what a script writes there before one is gone. Use a block of `emu.alloc`.
- `emu.call` of the address that an import had before `emu.on` runs the function that was there, also when a handler
  gets that address from the program. Calls from the program itself, and from built-in functions such as `qsort`, go to
  the handler.
- Opening a file takes for a moment about twice the memory of its image, which `--max-memory` doesn't count.

The list comes from running the same code here and on a Ryzen 5 5600, compiled by Visual C++ and MASM and from DLLs of
Windows. No Intel processor and no program of Delphi was part of it.
