// Find code whose result depends on the frame rate. With only a file to write, list the globals that look
// like the timestep and the frame counter. With their places too, list the suspicious code:
//
// analyzeHeadless PROJECT_DIR PROJECT -process PROGRAM -noanalysis -readOnly \
//     -scriptPath ghidra_scripts -postScript AuditTimestep.java candidates.txt
// analyzeHeadless ... -postScript AuditTimestep.java audit.txt dt:0x512340 frame:0x512348
//
// dt and frame take one or more places joined by +. A place is the address of a global, or for dt a
// parameter of a function such as 0x402000@1, counted from 0 in the signature that the script prints. The
// timestep and the frame counter passed as arguments are followed into the function called, unless Function
// ID knows it as a library function. 32-bit code calls routines to make some integers, such as _ftol and
// @TRUNC with the number in ST0 and _ftol3 with it in XMM0. They are found by their code, or by their name when
// imported or known to Function ID, and ftol:ADDRESS gives one that neither shows. Addresses are hexadecimal,
// as Ghidra shows them.
//
// The report ends with the notes about the run, in lines that start with #.
//
//   DIV       divides by the timestep, so a short or uneven frame makes the result jump
//   TRUNC     makes an integer of the timestep or divides it in integers, which loses a fraction every frame
//   STEP      changes a value by a constant, without the timestep, in a function that uses it
//   NTH       acts on some frames only, chosen by the frame counter, or waits for a number of them
//   FEEDBACK  takes the new value of a number with a fraction from its old one without the timestep, as in
//             smoothing by a fixed factor or a velocity that gains a gravity. Less certain than the others
//   FAILED    could not be decompiled, so nothing above covers it. Among them are the handlers of an
//             interpreter, which the decompiler would follow from one to the next until the memory is gone
//
// Lines of a function with the same text are one line, with the number of places and the other addresses. These
// are candidates to check. A loop counter or an event that happens once also shows as STEP, a running total of
// data such as bytes copied as FEEDBACK, a damping such as v /= 1 + 4 * dt as DIV, a ring buffer indexed by the
// frame counter as NTH, and a remainder kept for the next frame as TRUNC. Not seen are a step in a function that
// never touches the timestep, smoothing in integers, an effect started once per call, state rounded every frame,
// an amount of one frame compared with a fixed value, a timestep read back from a place that wasn't given or
// passed by pointer, indirect calls, a division written as a shift or with an estimate of the reciprocal, and a
// conversion that a called function makes with a value it doesn't take as a parameter. Nor is the argument of a
// 32-bit function that ends by jumping to the conversion, which Ghidra may take for a function without parameters,
// or a conversion by _ftol2_fast, _ftoul2_fast, _ftol2_sat, _ftoi2_sat or _ftoul2_sat of Visual C++ that isn't
// imported or known to Function ID, or a change more than 8 sums away from the old value. FEEDBACK also leaves
// out a new value more than 17 operations away from the old one, and one computed from a call that shows no
// argument, or kept in a register that a call changes, since it may come from the timestep.
//@category Analysis

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Iterator;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.ConcurrentSkipListSet;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.stream.Collectors;

import ghidra.app.decompiler.DecompInterface;
import ghidra.app.decompiler.DecompileOptions;
import ghidra.app.decompiler.DecompileResults;
import ghidra.app.decompiler.parallel.DecompilerCallback;
import ghidra.app.decompiler.parallel.ParallelDecompiler;
import ghidra.app.script.GhidraScript;
import ghidra.program.model.address.Address;
import ghidra.program.model.address.AddressIterator;
import ghidra.program.model.address.AddressOutOfBoundsException;
import ghidra.program.model.data.AbstractFloatDataType;
import ghidra.program.model.data.DataType;
import ghidra.program.model.data.DoubleDataType;
import ghidra.program.model.data.Float10DataType;
import ghidra.program.model.data.FloatDataType;
import ghidra.program.model.data.LongLongDataType;
import ghidra.program.model.lang.Register;
import ghidra.program.model.listing.Bookmark;
import ghidra.program.model.listing.Function;
import ghidra.program.model.listing.Function.FunctionUpdateType;
import ghidra.program.model.listing.Instruction;
import ghidra.program.model.listing.ParameterImpl;
import ghidra.program.model.listing.ReturnParameterImpl;
import ghidra.program.model.listing.VariableStorage;
import ghidra.program.model.mem.MemoryAccessException;
import ghidra.program.model.mem.MemoryBlock;
import ghidra.program.model.pcode.HighFunction;
import ghidra.program.model.pcode.HighParam;
import ghidra.program.model.pcode.HighSymbol;
import ghidra.program.model.pcode.HighVariable;
import ghidra.program.model.pcode.PcodeOp;
import ghidra.program.model.pcode.PcodeOpAST;
import ghidra.program.model.pcode.Varnode;
import ghidra.program.model.scalar.Scalar;
import ghidra.program.model.symbol.FlowType;
import ghidra.program.model.symbol.Reference;
import ghidra.program.model.symbol.SourceType;
import ghidra.util.task.TaskMonitor;

public class AuditTimestep extends GhidraScript {
    private static final String USAGE = "usage: AuditTimestep.java OUT_FILE [dt:PLACE[+PLACE...]]"
        + " [frame:PLACE[+PLACE...]] [ftol:ADDRESS[+ADDRESS...]]";
    private static final List<String> KINDS = List.of("DIV", "TRUNC", "NTH", "STEP", "FEEDBACK", "FAILED");
    /** Vector divisions, which Ghidra keeps as operations of the processor. */
    private static final Pattern VECTOR_DIVISION = Pattern.compile("v?div[ps][sd](_.*)?");
    /** Routines of the C runtime that take a number on the x87 stack and return it as an integer. */
    private static final Pattern FTOL = Pattern.compile("_*fto(l2?|i2|ui2|ul2)(_sse(_excpt)?|_legacy|_fast|_sat)?");
    /** Those that take a float or a double in XMM0, as the first letter says. */
    private static final Pattern XMM_FTOL = Pattern.compile("_*([fd])to(l|i|ui|ul)3(_legacy|_fast|_sat)?");
    private static final Pattern ROUNDING = Pattern.compile("_*l{1,2}(round|rint)f?");
    private static final Set<String> X87_CONTROL = Set.of("FSTCW", "FNSTCW", "FLDCW", "FSTSW", "FNSTSW");
    /** The instructions that can be the first to use the number, besides FLD ST0 and a comparison with zero. */
    private static final Set<String> X87_TAKES = Set.of("FST", "FSTP", "FISTP", "FISTTP");
    /** The instructions that leave an integer that EAX got from the stack as the result. */
    private static final Set<String> CORRECTS = Set.of("ADD", "SUB", "ADC", "SBB");
    /** More instructions than any of those routines has. */
    private static final int ROUTINE_LENGTH = 160;
    /** The routines read as conversions that the note about them names. It counts the others. */
    private static final int NAMED_ROUTINES = 8;
    /** A function with no more instructions than this is short. */
    private static final int SHORT_BODY = 2000;
    /** The instructions that the decompiler may follow in a short function. Its own limit is 100000. */
    private static final int SHORT_FLOW = 5000;

    private final Set<Address> time = new HashSet<>();
    private final Set<Address> frame = new HashSet<>();
    /** Functions that read or write a time global. */
    private final Set<Function> touching = new HashSet<>();
    /** Parameters that receive the timestep or the frame counter. Only changed between rounds of decompilation. */
    private final Map<Function, Set<Integer>> timeParams = new ConcurrentHashMap<>();
    private final Map<Function, Set<Integer>> frameParams = new ConcurrentHashMap<>();
    private final Map<Function, Set<Integer>> givenParams = new ConcurrentHashMap<>();
    /** The conversion routines and what each takes, a long double in ST0, or a float or a double in XMM0. */
    private final Map<Function, DataType> ftol = new HashMap<>();
    private final Set<Param> passed = ConcurrentHashMap.newKeySet();
    private final Set<Row> rows = ConcurrentHashMap.newKeySet();
    /** What to say about the run, such as how the given parameters are read. */
    private final Set<String> notes = new ConcurrentSkipListSet<>();

    private record Param(Function function, int index, boolean step) { }

    private record Row(String kind, Function function, Address at, String detail) { }

    /** A place in memory, such as a global or a field at an offset from a base. */
    private record Place(Object base, long offset) { }

    /** A line of the report, which gathers the rows of a function with the same text. */
    private record Line(Function function, String detail) { }

    private record Term(Varnode value, boolean subtracted) { }

    private static class Slice {
        boolean time;
        boolean frame;
        /** A call that shows no argument, as maths routines of the runtime often do, so its inputs are unknown. */
        boolean hidden;
    }

    @Override
    protected void run() throws Exception {
        String[] args = getScriptArgs();
        if (args.length == 0 || args[0].matches("(?s)(dt|frame|ftol):.*")) {
            printerr(USAGE);
            return;
        }
        if (args.length == 1) {
            Files.writeString(Path.of(args[0]), candidates());
            return;
        }
        // Everything is read before the file is written, so a typing mistake leaves no partial report
        for (int i = 1; i < args.length; i++) {
            String problem = places(args[i]);
            if (problem != null) {
                printerr("AuditTimestep: " + problem);
                printerr(USAGE);
                return;
            }
        }

        // The signatures given to the conversion routines are undone at the end
        int transaction = currentProgram.startTransaction("AuditTimestep");
        Set<Function> audited = new HashSet<>();
        try {
            passValueToFtol();
            Set<Function> todo = new LinkedHashSet<>(timeParams.keySet());
            for (Address a : time) {
                readers(a, touching);
            }
            todo.addAll(touching);
            for (Address a : frame) {
                readers(a, todo);
            }
            while (!todo.isEmpty()) {
                audited.addAll(todo);
                decompile(todo);
                // A new parameter means its function has to be read again
                todo = new LinkedHashSet<>();
                for (Param p : passed) {
                    Map<Function, Set<Integer>> params = p.step ? timeParams : frameParams;
                    if (params.computeIfAbsent(p.function, k -> ConcurrentHashMap.newKeySet()).add(p.index)) {
                        todo.add(p.function);
                    }
                }
                passed.clear();
            }
        } finally {
            currentProgram.endTransaction(transaction, false);
        }

        notes.forEach(note -> println("AuditTimestep: " + note));
        Files.writeString(Path.of(args[0]), report());
        println("AuditTimestep: audited " + audited.size() + " functions, " + rows.size() + " places");
    }

    private String report() {
        // A quotient that is only used to find the remainder at the same place says nothing more
        rows.removeIf(r -> r.detail.startsWith("/ ")
            && rows.contains(new Row(r.kind, r.function, r.at, "%" + r.detail.substring(1))));
        StringBuilder out = new StringBuilder();
        for (String kind : KINDS) {
            Map<Line, TreeSet<Address>> lines = new HashMap<>();
            for (Row r : rows) {
                if (r.kind.equals(kind)) {
                    lines.computeIfAbsent(new Line(r.function, r.detail), k -> new TreeSet<>()).add(r.at);
                }
            }
            List<String> part = lines.entrySet().stream().map(e -> {
                Line line = e.getKey();
                String text = where(line.function, e.getValue().first())
                    + (line.detail.isEmpty() ? "" : "  " + line.detail);
                if (e.getValue().size() == 1) {
                    return text;
                }
                String others = e.getValue().stream().skip(1).map(a -> "0x" + a).collect(Collectors.joining(", "));
                return text + "  (" + e.getValue().size() + " places, also " + others + ")";
            }).sorted().toList();
            out.append(part.size()).append(' ').append(kind).append('\n');
            part.forEach(text -> out.append("  ").append(text).append('\n'));
        }
        notes.forEach(note -> out.append("# ").append(note).append('\n'));
        return out.toString();
    }

    // Arguments

    /** Takes one "dt:...", "frame:..." or "ftol:..." argument. Returns what is wrong with it, or null. */
    private String places(String argument) {
        String[] kv = argument.split(":", 2);
        if (kv.length != 2 || !List.of("dt", "frame", "ftol").contains(kv[0])) {
            return "expected dt:PLACE, frame:PLACE or ftol:ADDRESS, not " + argument;
        }
        boolean step = kv[0].equals("dt");
        for (String place : kv[1].split("\\+", -1)) {
            String[] at = place.split("@", -1);
            Address a = address(at[0]);
            if (a == null || at.length > 2) {
                return place + " is not an address of this program";
            }
            if (kv[0].equals("ftol")) {
                Function f = getFunctionAt(a);
                if (f == null || at.length != 1 || !x86()) {
                    return "expected the address where a routine of a 32-bit x86 program starts, not " + place;
                }
                ftol.put(real(f), takenBy(real(f)));
                continue;
            }
            if (at.length == 1) {
                if (!currentProgram.getMemory().contains(a)) {
                    return place + " is not in the memory of the program";
                }
                if (getInstructionAt(a) != null) {
                    return place + " is code, give " + (step ? "a parameter of the function as ADDRESS@NUMBER"
                        : "the address of a global");
                }
                if (getReferencesTo(a).length == 0) {
                    notes.add("no code refers to " + place);
                }
                (step ? time : frame).add(a);
                continue;
            }
            if (!step) {
                return "only dt takes a parameter, not " + place;
            }
            Function f = getFunctionAt(a);
            if (f == null || !at[1].matches("\\d{1,3}")) {
                return "expected FUNCTION@NUMBER with the address where a function starts, not " + place;
            }
            f = real(f);
            if (f.isExternal()) {
                return "the function at " + place + " is in another file";
            }
            int index = Integer.parseInt(at[1]);
            timeParams.computeIfAbsent(f, k -> ConcurrentHashMap.newKeySet()).add(index);
            givenParams.computeIfAbsent(f, k -> ConcurrentHashMap.newKeySet()).add(index);
        }
        return null;
    }

    private Address address(String text) {
        try {
            long offset = Long.parseUnsignedLong(text.replaceFirst("^0[xX]", ""), 16);
            return currentProgram.getAddressFactory().getDefaultAddressSpace().getAddress(offset);
        } catch (NumberFormatException | AddressOutOfBoundsException e) {
            return null;
        }
    }

    private static Function real(Function f) {
        return f.isThunk() ? f.getThunkedFunction(true) : f;
    }

    private boolean x86() {
        return currentProgram.getDefaultPointerSize() == 4 && currentProgram.getRegister("ST0") != null;
    }

    /** Gives the conversion routines a parameter in ST0 or XMM0, so that the decompiler shows what they convert. */
    private void passValueToFtol() throws Exception {
        if (!x86()) {
            return;
        }
        // A routine of another file, such as _ftol of msvcrt.dll, is called through a jump or a slot of the imports
        List<Function> functions = new ArrayList<>();
        currentProgram.getFunctionManager().getFunctions(true).forEach(functions::add);
        currentProgram.getFunctionManager().getExternalFunctions().forEach(functions::add);
        for (Function f : functions) {
            Function to = real(f);
            DataType taken = ftol.containsKey(to) ? null : conversion(to);
            if (taken != null) {
                ftol.put(to, taken);
            }
        }
        noteConversions();
        for (var routine : ftol.entrySet()) {
            DataType taken = routine.getValue();
            Register register = currentProgram.getRegister(taken == Float10DataType.dataType ? "ST0"
                : taken == FloatDataType.dataType ? "XMM0_Da" : "XMM0_Qa");
            VariableStorage in = new VariableStorage(currentProgram, register);
            VariableStorage out = new VariableStorage(currentProgram, currentProgram.getRegister("EDX"),
                currentProgram.getRegister("EAX"));
            routine.getKey().updateFunction(null, new ReturnParameterImpl(LongLongDataType.dataType, out,
                currentProgram), FunctionUpdateType.CUSTOM_STORAGE, true, SourceType.USER_DEFINED,
                new ParameterImpl("value", taken, in, currentProgram));
        }
    }

    private void noteConversions() {
        // A function of another file has no address here
        List<String> names = ftol.keySet().stream()
            .map(f -> f.isExternal() ? f.getName(true) : where(f, f.getEntryPoint())).sorted().toList();
        if (names.isEmpty()) {
            return;
        }
        int named = Math.min(names.size(), NAMED_ROUTINES);
        String others = names.size() > named ? " and " + (names.size() - named) + " more" : "";
        notes.add(String.join(", ", names.subList(0, named)) + others
            + (names.size() > 1 ? " are read as conversions" : " is read as a conversion") + " to an integer");
    }

    /** What a conversion routine takes, or null for other functions. */
    private DataType conversion(Function f) {
        // A function of the program with one of those names may be anything, so only its code tells
        if (f.isExternal() || library(f)) {
            Matcher xmm = XMM_FTOL.matcher(f.getName());
            if (xmm.matches()) {
                return xmm.group(1).equals("f") ? FloatDataType.dataType : DoubleDataType.dataType;
            }
            if (FTOL.matcher(f.getName()).matches()) {
                return Float10DataType.dataType;
            }
        }
        if (f.isExternal()) {
            return null;
        }
        return convertsSt0(f) ? Float10DataType.dataType : convertsXmm0(f);
    }

    /**
     * What a routine named with ftol: takes. When its name and code don't tell, it is XMM0 for a routine that reads
     * XMM0 before any x87 instruction, and ST0 otherwise.
     */
    private DataType takenBy(Function f) {
        DataType known = conversion(f);
        if (known != null) {
            return known;
        }
        for (Instruction i : currentProgram.getListing().getInstructions(f.getBody(), true)) {
            String name = i.getMnemonicString();
            if (name.startsWith("F")) {
                break;
            }
            if (registers(i.getInputObjects()).stream().anyMatch(AuditTimestep::isXmm0)) {
                return name.matches(".*(SD|PD|MOVQ).*") ? DoubleDataType.dataType : FloatDataType.dataType;
            }
        }
        return Float10DataType.dataType;
    }

    /**
     * Whether the code of a function converts the number in ST0 to an integer, as _ftol and __ftol2 of Visual C++
     * and @TRUNC and @ROUND of Delphi do. Every path takes ST0 before loading anything else, returns with the
     * number gone, EAX set and no argument to remove, in a short routine that calls nothing. At least one path
     * keeps the integer in the stack and returns it in EAX, read from there, 64 bits with FISTP or FISTTP, 32 with
     * FISTTP, or through CVTTSD2SI. It may correct it with ADD, SUB, ADC or SBB. Other paths of the same routine may
     * compute it from the bits of the number.
     */
    private boolean convertsSt0(Function f) {
        // taken once ST0 is used, converted once the integer is in the stack, read while EAX holds it
        record State(Address at, int depth, boolean taken, boolean converted, boolean read, boolean set) { }
        ArrayDeque<State> todo =
            new ArrayDeque<>(List.of(new State(f.getEntryPoint(), 0, false, false, false, false)));
        Set<State> seen = new HashSet<>();
        Set<Address> instructions = new HashSet<>();
        boolean found = false;
        while (!todo.isEmpty()) {
            State s = todo.pop();
            if (!seen.add(s)) {
                continue;
            }
            Instruction i = getInstructionAt(s.at);
            instructions.add(s.at);
            if (i == null || instructions.size() > ROUTINE_LENGTH) {
                return false;
            }
            String name = i.getMnemonicString();
            String target = operand(i, 0);
            String source = operand(i, 1);
            FlowType flow = flowOf(i);
            if (name.equals("RET")) {
                // The number that came in ST0 is gone, so nothing is returned there
                if (!target.isEmpty() || s.depth != -1 || !s.set) {
                    return false;
                }
                found |= s.read;
                continue;
            }
            if (flow.isCall() || flow.isComputed() || flow.isTerminal()) {
                return false;
            }
            int depth = s.depth;
            boolean taken = s.taken;
            if (name.startsWith("F") && !X87_CONTROL.contains(name)) {
                if (!taken && !takesNumber(i)) {
                    return false;
                }
                taken = true;
                // Any instruction not listed rules the routine out
                Integer change = switch (name) {
                    case "FLD", "FILD", "FLDZ", "FLD1" -> 1;
                    case "FST", "FRNDINT", "FABS", "FCOMI" -> 0;
                    case "FSTP", "FISTP", "FISTTP", "FADDP", "FSUBP", "FSUBRP", "FCOMP", "FUCOMIP" -> -1;
                    default -> null;
                };
                if (change == null) {
                    return false;
                }
                depth += change;
                if (depth < -1 || depth > 7) {
                    return false;
                }
            }
            boolean converted = s.converted || name.equals("CVTTSD2SI") && target.equals("EAX") || inStack(target)
                && (name.equals("FISTTP") || name.equals("FISTP") && target.startsWith("qword ptr"));
            boolean writesEax = registers(i.getResultObjects()).contains("EAX");
            boolean read = converted && target.equals("EAX")
                && (name.equals("CVTTSD2SI") || name.equals("POP") || name.equals("MOV") && inStack(source))
                || s.read && (!writesEax || CORRECTS.contains(name));
            boolean set = s.set || taken && writesEax;
            if (flow.isJump()) {
                for (Address to : i.getFlows()) {
                    todo.add(new State(to, depth, taken, converted, read, set));
                }
                if (!flow.isConditional()) {
                    continue;
                }
            }
            if (i.getFallThrough() == null) {
                return false;
            }
            todo.add(new State(i.getFallThrough(), depth, taken, converted, read, set));
        }
        return found;
    }

    /** Whether an x87 instruction uses the number in ST0, or compares it with a zero that it loads first. */
    private static boolean takesNumber(Instruction i) {
        String name = i.getMnemonicString();
        return X87_TAKES.contains(name) || name.equals("FLD") && operand(i, 0).equals("ST0")
            || name.equals("FLDZ") && i.getNext() != null && i.getNext().getMnemonicString().equals("FUCOMIP");
    }

    /**
     * The type that a function takes in XMM0 and converts to an integer, as _ftol3, _dtol3 and the other routines of
     * Visual C++ for SSE2 do, or null. One path converts XMM0, as it came in, into EAX with CVTTSS2SI or CVTTSD2SI
     * and returns at once, after at most a CDQ or a XOR of EDX. The routine is short, takes nothing else in ECX,
     * EDX or the stack and writes no memory outside it.
     */
    private DataType convertsXmm0(Function f) {
        // changed once XMM0 holds something else, converted is the type of a value that EAX has just got from it
        record State(Address at, boolean changed, boolean reserved, boolean ecx, boolean edx, DataType converted) { }
        ArrayDeque<State> todo =
            new ArrayDeque<>(List.of(new State(f.getEntryPoint(), false, false, false, false, null)));
        Set<State> seen = new HashSet<>();
        Set<Address> instructions = new HashSet<>();
        Set<DataType> found = new HashSet<>();
        while (!todo.isEmpty()) {
            State s = todo.pop();
            if (!seen.add(s)) {
                continue;
            }
            Instruction i = getInstructionAt(s.at);
            instructions.add(s.at);
            if (i == null || instructions.size() > ROUTINE_LENGTH) {
                return null;
            }
            String name = i.getMnemonicString();
            String target = operand(i, 0);
            String source = operand(i, 1);
            FlowType flow = flowOf(i);
            if (name.equals("RET")) {
                if (!target.isEmpty()) {
                    return null;
                }
                if (s.converted != null) {
                    found.add(s.converted);
                }
                continue;
            }
            Set<String> read = registers(i.getInputObjects());
            Set<String> written = registers(i.getResultObjects());
            // XOR and SBB of a register with itself don't need its value
            boolean clears = (name.equals("XOR") || name.equals("SBB")) && target.equals(source);
            boolean argument = !clears && !name.equals("PUSH")
                && (!s.ecx && read.contains("ECX") || !s.edx && read.contains("EDX"));
            for (String operand : List.of(target, source)) {
                argument |= operand.contains("[EBP + ") || !s.reserved && operand.contains("[ESP + ");
            }
            boolean stores = target.contains("[") && !inStack(target) && writesMemory(i);
            if (argument || stores || flow.isComputed() || flow.isTerminal()) {
                return null;
            }
            DataType converted = null;
            if (!s.changed && name.matches("V?CVTTS[SD]2SI") && target.equals("EAX") && source.equals("XMM0")) {
                converted = name.contains("SS2") ? FloatDataType.dataType : DoubleDataType.dataType;
            } else if (name.equals("CDQ") || clears && target.equals("EDX") || flow.isJump() && !flow.isConditional()) {
                converted = s.converted;
            }
            // A called function changes XMM0, ECX and EDX
            boolean call = flow.isCall();
            State next = new State(i.getFallThrough(), s.changed || call || written.stream().anyMatch(
                AuditTimestep::isXmm0), s.reserved || !call && written.contains("ESP"),
                s.ecx || call || written.contains("ECX"), s.edx || call || written.contains("EDX"), converted);
            if (flow.isJump()) {
                for (Address to : i.getFlows()) {
                    todo.add(new State(to, next.changed, next.reserved, next.ecx, next.edx, next.converted));
                }
                if (!flow.isConditional()) {
                    continue;
                }
            }
            if (next.at == null) {
                return null;
            }
            todo.add(next);
        }
        return found.size() == 1 ? found.iterator().next() : null;
    }

    /** The flow of the instruction as written, even where Ghidra reads a jump to a function as a call. */
    private static FlowType flowOf(Instruction i) {
        return i.getPrototype().getFlowType(i.getInstructionContext());
    }

    /** Whether the p-code of the instruction writes memory, which a CMP or a long NOP naming it doesn't. */
    private static boolean writesMemory(Instruction i) {
        return Arrays.stream(i.getPcode()).anyMatch(
            op -> op.getOpcode() == PcodeOp.STORE || op.getOutput() != null && op.getOutput().isAddress());
    }

    private static String operand(Instruction i, int n) {
        return i.getNumOperands() > n ? i.getDefaultOperandRepresentation(n) : "";
    }

    /** The registers among the objects that an instruction reads or writes, each by the one that holds it. */
    private static Set<String> registers(Object[] objects) {
        return Arrays.stream(objects).filter(Register.class::isInstance)
            .map(o -> ((Register) o).getBaseRegister().getName()).collect(Collectors.toSet());
    }

    /** XMM0 is the lower part of YMM0 and ZMM0. */
    private static boolean isXmm0(String register) {
        return register.matches("[XYZ]MM0.*");
    }

    private static boolean inStack(String operand) {
        return operand.contains("[ESP") || operand.contains("[EBP");
    }

    // Candidates

    private String candidates() throws Exception {
        record Candidate(int score, int functions, Set<Function> writers, Address at) { }
        List<Candidate> steps = new ArrayList<>();
        List<Candidate> counters = new ArrayList<>();
        AddressIterator it = currentProgram.getReferenceManager()
            .getReferenceDestinationIterator(currentProgram.getMinAddress(), true);
        while (it.hasNext()) {
            Address a = it.next();
            MemoryBlock block = currentProgram.getMemory().getBlock(a);
            if (block == null || block.isExecute() || !block.isWrite()) {
                continue;
            }
            Set<Function> readers = new HashSet<>();
            Set<Function> writers = new LinkedHashSet<>();
            int multiplications = 0;
            int choices = 0;
            for (Reference r : getReferencesTo(a)) {
                Instruction i = getInstructionAt(r.getFromAddress());
                Function f = getFunctionContaining(r.getFromAddress());
                if (i == null || f == null) {
                    continue;
                }
                if (r.getReferenceType().isWrite()) {
                    writers.add(f);
                }
                if (r.getReferenceType().isRead()) {
                    readers.add(f);
                    multiplications += multiplied(i) ? 1 : 0;
                    choices += masked(i) || divided(i) ? 1 : 0;
                }
            }
            if (multiplications > 0 && !writers.isEmpty()) {
                steps.add(new Candidate(multiplications, readers.size(), writers, a));
            }
            if (choices > 0 && !writers.isEmpty()) {
                counters.add(new Candidate(choices, readers.size(), writers, a));
            }
        }
        Comparator<Candidate> best = Comparator.<Candidate>comparingInt(c -> -c.score)
            .thenComparingInt(c -> -c.functions).thenComparing(c -> c.at);
        StringBuilder out = new StringBuilder("timestep candidates, by multiplications\n");
        steps.stream().sorted(best).limit(6).forEach(c -> out.append(String.format(
            "  0x%s  %d multiplications, read by %d functions, written by %d%n", c.at, c.score, c.functions,
            c.writers.size())));
        if (steps.size() > 6) {
            out.append(String.format("  and %d more%n", steps.size() - 6));
        }

        // A frame counter is added one somewhere. Telling needs the decompiler, so only the best are read
        out.append("frame counter candidates, by reads masked with 2^n-1 or divided\n");
        DecompInterface decompiler = new DecompInterface();
        try {
            decompiler.toggleCCode(false);
            decompiler.openProgram(currentProgram);
            Map<Function, Set<Place>> counted = new HashMap<>();
            Set<Function> failed = new LinkedHashSet<>();
            int listed = 0;
            int checked = 0;
            for (Candidate c : counters.stream().sorted(best).limit(40).toList()) {
                if (listed == 4) {
                    break;
                }
                checked++;
                Place place = new Place("ram", c.at.getOffset());
                if (c.writers.stream()
                    .anyMatch(f -> counted.computeIfAbsent(f, k -> addedOne(decompiler, k, failed)).contains(place))) {
                    listed++;
                    out.append(String.format("  0x%s  %d masked or divided reads, read by %d functions,"
                        + " written by %d%n", c.at, c.score, c.functions, c.writers.size()));
                }
            }
            if (checked < counters.size()) {
                out.append(String.format("  and %d more that were not checked for a sum of one%n",
                    counters.size() - checked));
            }
            for (Function f : failed) {
                out.append("  what " + where(f, f.getEntryPoint()) + " sums is not known, since it could not be"
                    + " decompiled\n");
            }
        } finally {
            decompiler.dispose();
        }
        return out.toString();
    }

    /** The places that a function adds one to. A function that could not be read goes to failed. */
    private Set<Place> addedOne(DecompInterface decompiler, Function f, Set<Function> failed) {
        Set<Place> places = new HashSet<>();
        decompiler.setOptions(options(isShort(f)));
        HighFunction h = decompiler.decompileFunction(f, 60, monitor).getHighFunction();
        if (h == null) {
            failed.add(f);
            return places;
        }
        Iterator<PcodeOpAST> it = h.getPcodeOps();
        while (it.hasNext()) {
            PcodeOpAST op = it.next();
            Place to = written(op);
            for (PcodeOp r : to == null ? Set.<PcodeOp>of() : results(op)) {
                if (r.getOpcode() == PcodeOp.INT_ADD && r.getInput(1).isConstant() && r.getInput(1).getOffset() == 1
                    && holdsOld(r.getInput(0), to, 0)) {
                    places.add(to);
                }
            }
        }
        return places;
    }

    private static String mnemonic(Instruction i) {
        return i.getMnemonicString().toUpperCase();
    }

    private static boolean multiplication(String mnemonic) {
        return mnemonic.startsWith("FMUL") || mnemonic.startsWith("FIMUL") || mnemonic.contains("MULS");
    }

    /** True when the instruction multiplies what it reads, or loads it and a multiplication of it follows. */
    private static boolean multiplied(Instruction i) {
        if (multiplication(mnemonic(i))) {
            return true;
        }
        boolean x87 = mnemonic(i).equals("FLD") || mnemonic(i).equals("FILD");
        Register loaded = x87 || i.getNumOperands() == 0 ? null : i.getRegister(0);
        for (int n = 0; n < 6 && (x87 || loaded != null); n++) {
            i = i.getNext();
            if (i == null || i.getFlowType().isCall() || i.getFlowType().isTerminal()) {
                break;
            }
            String m = mnemonic(i);
            if (x87) {
                if (multiplication(m)) {
                    return true;
                }
                if (m.startsWith("FST")) {
                    // A value stored and loaded again at once, as when a float is rounded or an integer converted
                    Instruction next = i.getNext();
                    if (next == null || !mnemonic(next).equals("FLD")
                        || !next.getDefaultOperandRepresentation(0).equals(i.getDefaultOperandRepresentation(0))) {
                        break;
                    }
                    i = next;
                }
                continue;
            }
            for (int k = 0; multiplication(m) && k < i.getNumOperands(); k++) {
                if (loaded.equals(i.getRegister(k))) {
                    return true;
                }
            }
            // An integer moved or converted into an XMM register, as cvtsi2ss xmm0, rax does with what went to EAX
            Register from = i.getNumOperands() > 1 ? i.getRegister(i.getNumOperands() - 1) : null;
            if (from != null && from.getBaseRegister().equals(loaded.getBaseRegister())
                && m.matches("V?(MOVD|CVTSI2S[SD])")) {
                loaded = i.getRegister(0);
                continue;
            }
            // A conversion of the register into itself, such as cvtdq2ps xmm1, xmm1, keeps the value
            if (i.getNumOperands() > 0 && loaded.equals(i.getRegister(0))
                && (m.contains("MOV") || m.contains("CVT") && !loaded.equals(i.getRegister(1)))) {
                break;
            }
        }
        return false;
    }

    /** True when the value read is soon combined with a mask such as 7, 15 or 31. */
    private static boolean masked(Instruction i) {
        for (int n = 0; n < 4 && i != null; n++, i = i.getNext()) {
            String m = mnemonic(i);
            if (m.equals("AND") || m.equals("TEST")) {
                for (int k = 0; k < i.getNumOperands(); k++) {
                    Scalar s = i.getScalar(k);
                    if (s != null && s.getUnsignedValue() > 0 && s.getUnsignedValue() < 0x400
                        && (s.getUnsignedValue() & s.getUnsignedValue() + 1) == 0) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    /**
     * True when the value read is soon divided. Compilers divide by a constant with a multiplication by a
     * large number, whose upper half is the quotient.
     */
    private static boolean divided(Instruction i) {
        Register loaded = mnemonic(i).startsWith("MOV") && i.getNumOperands() == 2 ? i.getRegister(0) : null;
        for (int n = 0; n < 5 && i != null; n++, i = i.getNext()) {
            String m = mnemonic(i);
            boolean wide = m.equals("MUL") || m.equals("IMUL") || m.equals("DIV") || m.equals("IDIV");
            Scalar factor = m.equals("IMUL") && i.getNumOperands() == 3 ? i.getScalar(2) : null;
            if (n == 0 ? wide && i.getNumOperands() == 1
                : wide && loaded != null && i.getNumOperands() == 1
                    && (loaded.equals(i.getRegister(0)) || m.endsWith("DIV") && loaded.getName().equals("EAX"))) {
                return true;
            }
            if (factor != null && factor.getUnsignedValue() >= 0x1000000) {
                return true;
            }
        }
        return false;
    }

    // Audit

    private void readers(Address a, Collection<Function> to) {
        for (Reference r : getReferencesTo(a)) {
            Function f = getFunctionContaining(r.getFromAddress());
            if (f != null) {
                to.add(f);
            }
        }
    }

    /**
     * In an interpreter each handler ends in a jump through a table, which takes the decompiler through all the
     * others, and its memory to gigabytes. So a short function gets a low limit of instructions to follow, and
     * one that asks for more is listed as FAILED.
     */
    private DecompileOptions options(boolean isShort) {
        DecompileOptions options = new DecompileOptions();
        if (isShort) {
            options.setMaxInstructions(SHORT_FLOW);
        }
        return options;
    }

    private boolean isShort(Function f) {
        int instructions = 0;
        for (Instruction i : currentProgram.getListing().getInstructions(f.getBody(), true)) {
            if (++instructions > SHORT_BODY) {
                return false;
            }
        }
        return true;
    }

    private void decompile(Collection<Function> functions) throws Exception {
        for (var group : functions.stream().collect(Collectors.partitioningBy(this::isShort)).entrySet()) {
            decompile(group.getValue(), group.getKey());
        }
    }

    private void decompile(List<Function> functions, boolean isShort) throws Exception {
        DecompilerCallback<Boolean> callback = new DecompilerCallback<>(currentProgram, d -> {
            d.setOptions(options(isShort));
            d.toggleCCode(false);
            d.setSimplificationStyle("decompile");
        }) {
            @Override
            public Boolean process(DecompileResults r, TaskMonitor m) {
                Function f = r.getFunction();
                if (r.getHighFunction() != null) {
                    audit(f, r.getHighFunction());
                } else {
                    rows.add(new Row("FAILED", f, f.getEntryPoint(), r.getErrorMessage().strip().replace('\n', ' ')));
                }
                return true;
            }
        };
        callback.setTimeout(60);
        try {
            ParallelDecompiler.decompileFunctions(callback, functions, monitor);
        } finally {
            callback.dispose();
        }
    }

    /** True for operations that only move a value or change its size. */
    private static boolean moves(int code) {
        return code == PcodeOp.CAST || code == PcodeOp.COPY || code == PcodeOp.FLOAT_FLOAT2FLOAT
            || code == PcodeOp.INT_ZEXT || code == PcodeOp.INT_SEXT || code == PcodeOp.SUBPIECE;
    }

    private static boolean addition(int code) {
        return code == PcodeOp.FLOAT_ADD || code == PcodeOp.INT_ADD
            || code == PcodeOp.FLOAT_SUB || code == PcodeOp.INT_SUB;
    }

    private static boolean floatingArithmetic(int code) {
        return code == PcodeOp.FLOAT_ADD || code == PcodeOp.FLOAT_SUB
            || code == PcodeOp.FLOAT_MULT || code == PcodeOp.FLOAT_DIV;
    }

    private static Varnode strip(Varnode v) {
        while (v.getDef() != null && moves(v.getDef().getOpcode())) {
            v = v.getDef().getInput(0);
        }
        return v;
    }

    private static Place pointer(Varnode v) {
        long offset = 0;
        while (true) {
            v = strip(v);
            PcodeOp d = v.getDef();
            if (v.isConstant()) {
                return new Place("ram", v.getOffset() + offset);
            }
            if (d == null) {
                break;
            }
            int code = d.getOpcode();
            if ((code == PcodeOp.PTRSUB || code == PcodeOp.INT_ADD) && d.getInput(1).isConstant()) {
                offset += d.getInput(1).getOffset();
            } else if (code == PcodeOp.PTRADD && d.getInput(1).isConstant()) {
                offset += d.getInput(1).getOffset() * d.getInput(2).getOffset();
            } else {
                break;
            }
            v = d.getInput(0);
        }
        HighVariable high = v.getHigh();
        return new Place(high != null ? high : v, offset);
    }

    private static boolean memory(Varnode v) {
        return v.isAddress() && v.getAddress().isMemoryAddress();
    }

    /** The place a value was read from, or null when it is not a read of memory. */
    private static Place source(Varnode v) {
        if (memory(v)) {
            return new Place("ram", v.getAddress().getOffset());
        }
        PcodeOp d = v.getDef();
        return d != null && d.getOpcode() == PcodeOp.LOAD ? pointer(d.getInput(1)) : null;
    }

    /** The place that an operation gives a new value, or null. */
    private static Place written(PcodeOp op) {
        if (op.getOpcode() == PcodeOp.STORE) {
            return pointer(op.getInput(1));
        }
        Varnode out = op.getOutput();
        return out != null && memory(out) ? new Place("ram", out.getAddress().getOffset()) : null;
    }

    /**
     * The arithmetic that gives a write its value. A value computed in a register and written after the
     * branches meet, as when a global is changed inside an if, shows as a choice between values.
     */
    private static Set<PcodeOp> results(PcodeOp write) {
        Set<PcodeOp> results = new LinkedHashSet<>();
        ArrayDeque<PcodeOp> todo = new ArrayDeque<>();
        Set<PcodeOp> seen = new HashSet<>();
        if (write.getOpcode() != PcodeOp.STORE) {
            todo.add(write);
        } else if (!memory(write.getInput(2)) && write.getInput(2).getDef() != null) {
            todo.add(write.getInput(2).getDef());
        }
        while (!todo.isEmpty()) {
            PcodeOp d = todo.pop();
            if (!seen.add(d)) {
                continue;
            }
            if (!moves(d.getOpcode()) && d.getOpcode() != PcodeOp.MULTIEQUAL) {
                results.add(d);
                continue;
            }
            for (Varnode in : d.getInputs()) {
                if (in.getDef() != null) {
                    todo.add(in.getDef());
                }
            }
        }
        return results;
    }

    /**
     * Whether the value is computed from the timestep or from the frame counter. Memory reads end the search,
     * and the result of a call counts as computed from its arguments.
     */
    private Slice backward(Function f, Varnode from) {
        Slice s = new Slice();
        Address end = from.getDef() == null ? null : from.getDef().getSeqnum().getTarget();
        Set<Varnode> seen = new HashSet<>();
        ArrayDeque<Varnode> todo = new ArrayDeque<>(List.of(from));
        while (!todo.isEmpty()) {
            Varnode x = todo.pop();
            if (x.isConstant() || !seen.add(x)) {
                continue;
            }
            if (seen.size() > 4000) {
                notes.add(where(f, f.getEntryPoint()) + " computes a value in too many steps to follow, so a use of the"
                    + " timestep or of the frame counter can be missing");
                break;
            }
            if (memory(x)) {
                s.time |= time.contains(x.getAddress());
                s.frame |= frame.contains(x.getAddress());
            }
            PcodeOp d = x.getDef();
            if (d == null) {
                if (x.getHigh() instanceof HighParam p) {
                    s.time |= timeParams.getOrDefault(f, Set.of()).contains(p.getSlot());
                    s.frame |= frameParams.getOrDefault(f, Set.of()).contains(p.getSlot());
                }
                continue;
            }
            // Maths routines take and return values in XMM registers, and the decompiler doesn't know that a call
            // changes them
            s.hidden |= end != null && lostInCall(x) && calls(d.getSeqnum().getTarget(), end);
            int code = d.getOpcode();
            if (code != PcodeOp.LOAD) {
                s.hidden |= code == PcodeOp.CALL && d.getNumInputs() == 1;
                // A global is read directly above. What a pointer reaches is not followed
                for (int i = code == PcodeOp.CALL || code == PcodeOp.CALLIND ? 1 : 0; i < d.getNumInputs(); i++) {
                    todo.add(d.getInput(i));
                }
            }
        }
        return s;
    }

    /** Whether the value is in an XMM register that a call may change: XMM0 to XMM7, and only to XMM5 on x64. */
    private boolean lostInCall(Varnode v) {
        if (!v.isRegister()) {
            return false;
        }
        Register register = currentProgram.getRegister(v.getAddress(), v.getSize());
        String last = currentProgram.getDefaultPointerSize() == 4 ? "7" : "5";
        return register != null && register.getName().matches("XMM[0-" + last + "](_.*)?");
    }

    /** Whether a call stands between two instructions, in the order of their addresses. */
    private boolean calls(Address from, Address to) {
        for (Instruction i : currentProgram.getListing().getInstructions(from, true)) {
            if (i.getAddress().compareTo(to) >= 0) {
                break;
            }
            if (i.getFlowType().isCall()) {
                return true;
            }
        }
        return false;
    }

    /** The address of a global. A sum of constants can pass the end of a 32-bit address space, and wraps there. */
    private Address global(Place p) {
        return currentProgram.getAddressFactory().getDefaultAddressSpace().getTruncatedAddress(p.offset(), false);
    }

    private static long signed(long value, int size) {
        int unused = 64 - 8 * Math.min(size, 8);
        return value << unused >> unused;
    }

    /** Value of an immediate, or of a global that no code writes. */
    private Double constant(Varnode v, boolean floating) {
        v = strip(v);
        if (v.isConstant()) {
            return !floating ? Double.valueOf(signed(v.getOffset(), v.getSize()))
                : v.getSize() == 4 ? Double.valueOf(Float.intBitsToFloat((int) v.getOffset()))
                : v.getSize() == 8 ? Double.valueOf(Double.longBitsToDouble(v.getOffset())) : null;
        }
        if (!memory(v) || v.getSize() != 4 && v.getSize() != 8) {
            return null;
        }
        for (Reference r : getReferencesTo(v.getAddress())) {
            if (r.getReferenceType().isWrite()) {
                return null;
            }
        }
        Address a = v.getAddress();
        boolean wide = v.getSize() == 8;
        try {
            if (floating) {
                return Double.valueOf(wide ? getDouble(a) : getFloat(a));
            }
            return Double.valueOf(wide ? getLong(a) : getInt(a));
        } catch (MemoryAccessException e) {
            return null;
        }
    }

    /** True when the old value of the place is the value, or one of the terms it sums. */
    private static boolean holdsOld(Varnode v, Place old, int depth) {
        while (true) {
            if (old.equals(source(v))) {
                return true;
            }
            PcodeOp d = v.getDef();
            if (d == null || memory(v) || depth > 8) {
                return false;
            }
            if (moves(d.getOpcode())) {
                v = d.getInput(0);
                continue;
            }
            // In k - x the old value is turned over, not changed by k
            int terms = d.getOpcode() == PcodeOp.FLOAT_SUB || d.getOpcode() == PcodeOp.INT_SUB ? 1
                : addition(d.getOpcode()) || d.getOpcode() == PcodeOp.MULTIEQUAL ? d.getNumInputs() : 0;
            for (int i = 0; i < terms; i++) {
                if (holdsOld(d.getInput(i), old, depth + 1)) {
                    return true;
                }
            }
            return false;
        }
    }

    private static void terms(Varnode v, boolean subtracted, List<Term> to, int depth) {
        Varnode x = v;
        while (!memory(x) && x.getDef() != null && moves(x.getDef().getOpcode())) {
            x = x.getDef().getInput(0);
        }
        PcodeOp d = x.getDef();
        if (memory(x) || d == null || !addition(d.getOpcode()) || depth > 8) {
            to.add(new Term(v, subtracted));
            return;
        }
        boolean minus = d.getOpcode() == PcodeOp.FLOAT_SUB || d.getOpcode() == PcodeOp.INT_SUB;
        terms(d.getInput(0), subtracted, to, depth + 1);
        terms(d.getInput(1), subtracted ^ minus, to, depth + 1);
    }

    /** Text such as "*= 0.99" when the operation scales the old value of the place by a constant. */
    private String scaled(PcodeOp d, Place old) {
        String sign = switch (d.getOpcode()) {
            case PcodeOp.FLOAT_MULT, PcodeOp.INT_MULT -> "*=";
            case PcodeOp.FLOAT_DIV, PcodeOp.INT_DIV, PcodeOp.INT_SDIV -> "/=";
            default -> null;
        };
        if (sign == null) {
            return null;
        }
        boolean floating = floatingArithmetic(d.getOpcode());
        // In a division only the divisor is a step, since k / x is not
        for (int i = sign.equals("*=") ? 0 : 1; i < 2; i++) {
            Double k = constant(d.getInput(i), floating);
            if (k != null && Math.abs(k) != 1 && holdsOld(d.getInput(1 - i), old, 0)) {
                return sign + " " + number(k, floating);
            }
        }
        return null;
    }

    private static String number(double k, boolean floating) {
        return floating ? String.valueOf((float) k) : String.valueOf((long) k);
    }

    /** Sign changes and turns of an angle, which don't depend on time. */
    private static boolean harmless(double k) {
        for (double turn : new double[] {Math.PI / 2, Math.PI, 2 * Math.PI, 180, 360, 65536}) {
            if (Math.abs(Math.abs(k) - turn) < 0.001 * turn) {
                return true;
            }
        }
        return k == 0;
    }

    /**
     * Lists the constant steps in the new value of a place, and tells whether there was one. timed says that
     * the value is computed from the timestep.
     */
    private boolean step(Function f, PcodeOp r, Place to, boolean timed) {
        String change = scaled(r, to);
        if (change != null) {
            row("STEP", f, r, show(to) + " " + change);
            return true;
        }
        if (!addition(r.getOpcode())) {
            return false;
        }
        boolean floating = floatingArithmetic(r.getOpcode());
        List<Term> terms = new ArrayList<>();
        terms(r.getInput(0), false, terms, 0);
        terms(r.getInput(1), r.getOpcode() == PcodeOp.FLOAT_SUB || r.getOpcode() == PcodeOp.INT_SUB, terms, 0);
        boolean found = false;
        // A constant summed to the old value. With the timestep in the sum, it may only restart a countdown
        if (!timed && terms.stream().anyMatch(t -> !t.subtracted && holdsOld(t.value, to, 0))) {
            for (Term t : terms) {
                Double k = constant(t.value, floating);
                if (k != null && !harmless(k)) {
                    String sign = t.subtracted ^ k < 0 ? "-=" : "+=";
                    row("STEP", f, r, show(to) + " " + sign + " " + number(Math.abs(k), floating));
                    found = true;
                }
            }
        }
        // The old value scaled and then integrated, as when friction is applied in the same expression
        boolean constants = terms.stream().filter(t -> constant(t.value, floating) == null).count() == 1;
        for (Term t : terms) {
            PcodeOp d = strip(t.value).getDef();
            if (floating && !t.subtracted && !memory(t.value) && d != null && (timed || constants)) {
                change = scaled(d, to);
                if (change != null) {
                    row("STEP", f, d, show(to) + " " + change);
                    found = true;
                }
            }
        }
        return found;
    }

    /** 0 when the old value doesn't reach the result, 1 when it does with nothing but constants, 2 otherwise. */
    private int mix(PcodeOp d, Place old, Set<Varnode> seen, int depth) {
        int code = d.getOpcode();
        int first = code == PcodeOp.CALL || code == PcodeOp.CALLIND || code == PcodeOp.CALLOTHER ? 1 : 0;
        int best = 0;
        for (int i = first; i < d.getNumInputs(); i++) {
            Varnode v = d.getInput(i);
            int found = 0;
            if (old.equals(source(v))) {
                found = 1;
            } else if (!memory(v) && v.getDef() != null && depth < 16 && seen.add(v)
                && v.getDef().getOpcode() != PcodeOp.LOAD && v.getDef().getOpcode() != PcodeOp.INDIRECT) {
                found = mix(v.getDef(), old, seen, depth + 1);
            }
            if (found == 1 && floatingArithmetic(code) && constant(d.getInput(1 - i), true) == null) {
                found = 2;
            }
            best = Math.max(best, found);
        }
        return best;
    }

    private static String where(Function f, Address at) {
        return f.getName(true) + " 0x" + at;
    }

    private void row(String kind, Function f, PcodeOp op, String detail) {
        rows.add(new Row(kind, f, op.getSeqnum().getTarget(), detail));
    }

    private static String show(Place p) {
        if ("ram".equals(p.base())) {
            return String.format("[0x%x]", p.offset());
        }
        String base = p.base() instanceof HighVariable h && h.getName() != null ? h.getName() : "?";
        return base + String.format("+0x%x", p.offset());
    }

    /** Says how the decompiler reads a function given with a parameter, and what looks wrong with it. */
    private void describe(Function f, HighFunction h) {
        int count = h.getLocalSymbolMap().getNumParams();
        List<String> params = new ArrayList<>();
        for (int i = 0; i < count; i++) {
            HighSymbol s = h.getLocalSymbolMap().getParamSymbol(i);
            params.add(s.getDataType().getDisplayName() + " " + s.getName());
        }
        String name = where(f, f.getEntryPoint());
        notes.add(name + " is " + h.getFunctionPrototype().getReturnType().getDisplayName() + " ("
            + String.join(", ", params) + ")");
        for (int index : givenParams.get(f)) {
            if (index >= count) {
                notes.add(name + " has no parameter " + index);
                continue;
            }
            HighSymbol s = h.getLocalSymbolMap().getParamSymbol(index);
            DataType type = s.getDataType();
            HighVariable v = s.getHighVariable();
            if (v == null || Arrays.stream(v.getInstances()).noneMatch(x -> x.getDescendants().hasNext())) {
                notes.add(name + " never uses parameter " + index);
            } else if (!(type instanceof AbstractFloatDataType)) {
                notes.add(name + " takes parameter " + index + " as " + type.getDisplayName()
                    + ", not as a floating point number");
            }
        }
    }

    /** True when Function ID recognized the function as part of a library. */
    private boolean library(Function f) {
        return Arrays.stream(currentProgram.getBookmarkManager().getBookmarks(f.getEntryPoint()))
            .map(Bookmark::getCategory).anyMatch("Function ID Analyzer"::equals);
    }

    /**
     * The function that starts at the address. A call through the import table gives the address of the slot, which
     * refers to the function of the other file.
     */
    private Function calledAt(Address a) {
        Function f = getFunctionAt(a);
        if (f != null) {
            return f;
        }
        return Arrays.stream(getReferencesFrom(a)).filter(Reference::isExternalReference)
            .map(r -> getFunctionAt(r.getToAddress())).filter(Objects::nonNull).findFirst().orElse(null);
    }

    private void call(Function f, PcodeOp op) {
        Function at = calledAt(op.getInput(0).getAddress());
        if (at == null) {
            return;
        }
        Function callee = real(at);
        boolean converts = ftol.containsKey(callee) || ROUNDING.matcher(callee.getName()).matches();
        if (!converts && (callee.isExternal() || library(callee))) {
            return;
        }
        for (int i = 1; i < op.getNumInputs(); i++) {
            if (op.getInput(i).isConstant()) {
                continue;
            }
            Slice s = backward(f, op.getInput(i));
            if (converts) {
                if (s.time) {
                    row("TRUNC", f, op, "");
                }
                continue;
            }
            if (s.time) {
                passed.add(new Param(callee, i - 1, true));
            }
            if (s.frame) {
                passed.add(new Param(callee, i - 1, false));
            }
        }
    }

    /** A comparison of the frames since a moment kept in memory with a constant, such as frame - last > 30. */
    private void waiting(Function f, PcodeOp op) {
        boolean orEqual = op.getOpcode() == PcodeOp.INT_LESSEQUAL || op.getOpcode() == PcodeOp.INT_SLESSEQUAL;
        for (int i = 0; i < 2; i++) {
            Varnode k = op.getInput(i);
            PcodeOp sub = strip(op.getInput(1 - i)).getDef();
            if (!k.isConstant() || sub == null || sub.getOpcode() != PcodeOp.INT_SUB) {
                continue;
            }
            // A remainder can also show as a subtraction, so only a moment kept in memory counts
            Place since = source(strip(sub.getInput(1)));
            if (since != null && backward(f, sub.getInput(0)).frame) {
                String sign = (i == 0 ? ">" : "<") + (orEqual ? "=" : "");
                row("NTH", f, op, "- " + show(since) + " " + sign + " " + signed(k.getOffset(), k.getSize()));
            }
        }
    }

    /** True when the quotient is multiplied by the divisor again, which is how a remainder is computed. */
    private static boolean remains(Varnode quotient, long divisor) {
        if (quotient == null) {
            return false;
        }
        for (Iterator<PcodeOp> it = quotient.getDescendants(); it.hasNext();) {
            PcodeOp d = it.next();
            if (moves(d.getOpcode()) && remains(d.getOutput(), divisor)) {
                return true;
            }
            for (Varnode in : d.getInputs()) {
                if (d.getOpcode() == PcodeOp.INT_MULT && in.isConstant()
                    && Math.abs(signed(in.getOffset(), in.getSize())) == Math.abs(divisor)) {
                    return true;
                }
            }
        }
        return false;
    }

    private void audit(Function f, HighFunction h) {
        if (givenParams.containsKey(f)) {
            describe(f, h);
        }
        boolean usesTime = touching.contains(f) || timeParams.containsKey(f);
        Iterator<PcodeOpAST> it = h.getPcodeOps();
        while (it.hasNext()) {
            PcodeOpAST op = it.next();
            int code = op.getOpcode();
            switch (code) {
                case PcodeOp.FLOAT_DIV -> {
                    if (backward(f, op.getInput(1)).time) {
                        row("DIV", f, op, "");
                    }
                }
                case PcodeOp.CALLOTHER -> {
                    String name = currentProgram.getLanguage().getUserDefinedOpName((int) op.getInput(0).getOffset());
                    if (name != null && VECTOR_DIVISION.matcher(name).matches()
                        && backward(f, op.getInput(op.getNumInputs() - 1)).time) {
                        row("DIV", f, op, "");
                    }
                }
                case PcodeOp.INT_DIV, PcodeOp.INT_SDIV -> {
                    if (op.getInput(1).isConstant() && backward(f, op.getInput(0)).frame) {
                        long k = signed(op.getInput(1).getOffset(), op.getInput(1).getSize());
                        row("NTH", f, op, (remains(op.getOutput(), k) ? "% " : "/ ") + k);
                    }
                    if (backward(f, op.getInput(1)).time) {
                        row("DIV", f, op, "");
                    } else if (backward(f, op.getInput(0)).time) {
                        row("TRUNC", f, op, "");
                    }
                }
                case PcodeOp.FLOAT_TRUNC, PcodeOp.FLOAT_ROUND -> {
                    if (backward(f, op.getInput(0)).time) {
                        row("TRUNC", f, op, "");
                    }
                }
                case PcodeOp.INT_AND, PcodeOp.INT_REM, PcodeOp.INT_SREM -> {
                    if (op.getInput(1).isConstant() && backward(f, op.getInput(0)).frame) {
                        long k = op.getInput(1).getOffset();
                        // A mask of 32 bits only extends a value and chooses no frames
                        if (code != PcodeOp.INT_AND) {
                            row("NTH", f, op, "% " + k);
                        } else if (k != 0xffffffffL) {
                            row("NTH", f, op, "& 0x" + Long.toHexString(k));
                        }
                    }
                }
                case PcodeOp.INT_LESS, PcodeOp.INT_SLESS, PcodeOp.INT_LESSEQUAL, PcodeOp.INT_SLESSEQUAL ->
                    waiting(f, op);
                case PcodeOp.CALL -> call(f, op);
                default -> { }
            }
            Place to = written(op);
            // The timestep and the frame counter change every frame on purpose
            if (!usesTime || to == null || "ram".equals(to.base())
                && (time.contains(global(to)) || frame.contains(global(to)))) {
                continue;
            }
            for (PcodeOp r : results(op)) {
                if (r.getOutput() == null) {
                    continue;
                }
                Slice s = backward(f, r.getOutput());
                if (!step(f, r, to, s.time) && !s.time && !s.hidden && floatingArithmetic(r.getOpcode())
                    && mix(r, to, new HashSet<>(), 0) == 2) {
                    row("FEEDBACK", f, r, show(to));
                }
            }
        }
    }
}
