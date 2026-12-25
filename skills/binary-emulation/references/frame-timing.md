# Behavior that depends on the frame rate

Read this when something happens only at high, low or uneven FPS, or to look for such code in a game, a simulation or
anything else that advances its state once per frame.

## Finding the timestep and the suspects

`AuditTimestep.java` runs in Ghidra. First let it find the timestep, then audit:

```sh
mkdir ghidra
analyzeHeadless ghidra app -import app.exe -scriptPath <this repo>/ghidra_scripts \
    -postScript AuditTimestep.java candidates.txt
analyzeHeadless ghidra app -process app.exe -noanalysis -readOnly -scriptPath <this repo>/ghidra_scripts \
    -postScript AuditTimestep.java audit.txt dt:0x512340 frame:0x512348
```

The first candidate is usually the timestep, a global that few functions write and many multiply by. Check it in the
function that writes it, which also shows its unit and its limits. Join several places with `+`, such as the same time
in seconds and in milliseconds. When the project already has the program, pass `-process app.exe -noanalysis` in the
first command in place of `-import app.exe`.

The search only lists globals that some code writes and multiplies soon after reading them. When no candidate fits,
the program may still keep its timestep in a global that it only divides by, or in an object, or pass it as an
argument. Start from a function that moves something, or from the one that reads the clock (`QueryPerformanceCounter`,
`timeGetTime`), and give the global or the parameter, `dt:0x402000@1` for the second parameter of that function.

32-bit code calls routines to make some integers, such as `_ftol` with x87 and `_ftol3` with SSE2. The audit finds them
by their code, or by their name when imported or known to Function ID, and says which ones it took in the notes at the
end of the report, in lines that start with `#`. `ftol:0x403000` gives one that it missed.

If the decompilers take gigabytes while the file is imported, as with a big interpreter inside a program, turn off two
analyses. Save this script as `NoDecompilerAnalysis.java` in a folder of its own:

```java
import ghidra.app.script.GhidraScript;

public class NoDecompilerAnalysis extends GhidraScript {
    @Override
    protected void run() throws Exception {
        setAnalysisOption(currentProgram, "Decompiler Switch Analysis", "false");
        setAnalysisOption(currentProgram, "Decompiler Parameter ID", "false");
    }
}
```

Import the file with it, and then find the timestep with the first command and `-process app.exe -noanalysis`:

```sh
analyzeHeadless ghidra app -import app.exe -scriptPath <that folder> -preScript NoDecompilerAnalysis.java
```

| List | What it means | How to confirm |
|---|---|---|
| DIV | divides by the timestep. If the dividend came from another frame, or holds a jump, a short frame multiplies it | one long frame among short ones, and very short frames |
| TRUNC | the time becomes an integer and every frame loses the fraction, so a timer runs slow or stops | the same total time at rates that don't divide 1000 |
| STEP | adds a constant or multiplies by one, once per call, in a function that uses the timestep | the same total time at two rates |
| NTH | acts on some frames only, or after a number of them | actions per second at two rates |
| FEEDBACK | takes a number with a fraction from its old value without the timestep, as in smoothing by a fixed factor or a velocity that gains a gravity. Less certain than the others | as STEP |
| FAILED | the decompiler gave up on the function, so no other list covers it. The handlers of an interpreter end here | read its assembly |

These are candidates. A loop counter, an event that happens once, a running total of data such as bytes copied, a
damping such as `v /= 1 + 4 * dt`, a ring buffer indexed by the frame counter and a remainder kept for the next frame
also appear. In a test program with 39 defects and 12 correct functions, compiled by Visual C++, the audit listed 31 or
32 of the defects and 4 of the correct functions.

The audit can't see:

- a constant added per call in a function that never touches the timestep
- an effect started once per call, such as a sound, a particle or damage
- smoothing in integers, and state rounded or compressed every frame
- an amount of one frame compared with a fixed threshold
- the timestep read back from a place that wasn't given, such as a copy in an object, or passed by pointer
- what a function called through a pointer does with it
- a division written as a shift or with an estimate of the reciprocal
- an argument of a 32-bit function that ends by jumping to the conversion, which Ghidra may take for a function without
  parameters
- a change more than 8 sums away from the old value, or more than 17 operations for `FEEDBACK`
- the conversions made by `_ftol2_fast`, `_ftoul2_fast`, `_ftol2_sat`, `_ftoi2_sat` and `_ftoul2_sat` of Visual C++,
  unless imported or known to Function ID

## Measuring

Call the function for the same two seconds at several rates, from the same start, and every line should print the same.
The addresses come from the audit, and the skill says how to find the fields that the function needs. Save it as
`rates.py` and run `pe-emu run app.exe rates.py`:

```python
DT, FRAME, UPDATE, FIELD = 0x512340, 0x512348, 0x401230, 0x08
obj = emu.alloc(0x100, 'obj')
emu.write(obj + 4, 'f32', 10)              # what the function needs, such as a speed
start = emu.snapshot()
for fps in (25, 30, 60, 75, 144, 240, 1000):
    emu.restore(start)
    for frame in range(2 * fps):
        emu.write(DT, 'f32', 1 / fps)      # in the unit of the program
        emu.write(FRAME, 'i32', frame)     # as its own loop counts it
        emu.call(UPDATE, this=obj)         # a method. emu.call(UPDATE, obj) when the object is an argument
    print(fps, emu.read(obj + FIELD, 'i32') / 2)
```

- When the time is a parameter, pass it in the call in place of the write. For `dt:0x401230@1` that is
  `emu.call(UPDATE, obj, 1 / fps)` in a function that isn't a method, and `emu.call(UPDATE, 1 / fps, this=obj)` in a
  method, where the object is parameter 0 of the signature that the audit prints.
- Keep rates that don't divide 1000. A timer in whole milliseconds loses nothing at 1000 FPS, 14% at 144, and stops
  above 1000. With frames of 1, 8 or 16 ms the defect doesn't show.
- When the program takes whole milliseconds, write `ms = (frame + 1) * 1000 // fps - frame * 1000 // fps`, so that
  every rate adds up to the same time. A rounded `1000 / fps` doesn't, and correct code then looks wrong.
- A constant rate hides some of these defects. Also run one long frame among short ones, since a value measured in one
  frame and divided by the time of another only shows there.
- Keep the order of the real loop, with the function of the program that advances the time when there is one. Animation,
  input and physics may use the time of different frames.
- For a value tuned at one rate, where `dt0` is the time of a frame there, the usual fix is `k ** (dt / dt0)` for a
  factor, `k * dt / dt0` for a sum, and keeping the lost fraction for a truncated timer.
