// Write every function of the program as a "0xADDRESS Name" line, in address order. ApplyNames.java reads
// this list, and so does pe-emu --names. With a second file and addresses, also write the C of the
// functions that hold them, once each, after a comment with the callers of each one.
//
// analyzeHeadless PROJECT_DIR PROJECT -process PROGRAM -noanalysis -readOnly \
//     -scriptPath ghidra_scripts -postScript ExportFunctions.java functions.txt [code.c 0xADDRESS...]
//
// Addresses are hexadecimal, with or without 0x, as Ghidra shows them.
//@category Functions

import java.io.PrintWriter;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashSet;
import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;

import ghidra.app.decompiler.DecompInterface;
import ghidra.app.decompiler.DecompileResults;
import ghidra.app.decompiler.DecompiledFunction;
import ghidra.app.script.GhidraScript;
import ghidra.program.model.address.Address;
import ghidra.program.model.address.AddressOutOfBoundsException;
import ghidra.program.model.listing.Function;

public class ExportFunctions extends GhidraScript {
    private static final int CALLERS = 8;
    private static final int SECONDS = 60;

    @Override
    public void run() throws Exception {
        String[] args = getScriptArgs();
        if (args.length == 0 || args.length == 2) {
            printerr("usage: ExportFunctions.java FUNCTIONS_FILE [CODE_FILE 0xADDRESS...]");
            return;
        }
        // Every address is read before a file is written, so a typing mistake leaves no partial output
        List<Address> wanted = new ArrayList<>();
        for (int i = 2; i < args.length; i++) {
            Address a = address(args[i]);
            if (a == null) {
                printerr("ExportFunctions: " + args[i] + " is not an address of this program");
                return;
            }
            wanted.add(a);
        }
        int count = 0;
        try (PrintWriter out = new PrintWriter(args[0], "UTF-8")) {
            for (Function f : currentProgram.getFunctionManager().getFunctions(true)) {
                out.println(line(f));
                count++;
            }
            if (written(out, args[0])) {
                println("ExportFunctions: " + count + " functions");
            }
        }
        if (args.length > 1) {
            writeCode(args[1], wanted);
        }
    }

    private void writeCode(String path, List<Address> wanted) throws Exception {
        DecompInterface decompiler = new DecompInterface();
        try (PrintWriter out = new PrintWriter(path, "UTF-8")) {
            if (!decompiler.openProgram(currentProgram)) {
                printerr("ExportFunctions: the decompiler did not start, " + decompiler.getLastMessage());
                return;
            }
            Set<Function> done = new HashSet<>();
            for (Address a : wanted) {
                monitor.checkCancelled();
                Function f = getFunctionContaining(a);
                if (f == null) {
                    out.println("// no function holds " + hex(a));
                    continue;
                }
                if (!done.add(f)) {
                    continue;
                }
                out.println("// " + line(f) + callers(f));
                DecompileResults r = decompiler.decompileFunction(f, SECONDS, monitor);
                DecompiledFunction c = r.getDecompiledFunction();
                if (r.decompileCompleted() && c != null) {
                    out.println(c.getC().strip());
                } else {
                    String why = r.getErrorMessage().strip().replace("\n", "\n// ");
                    out.println("// not decompiled: " + why);
                    printerr("ExportFunctions: could not decompile " + line(f));
                }
            }
            written(out, path);
        } finally {
            decompiler.dispose();
        }
    }

    /** Closes a file and tells whether all of it was written. A PrintWriter only tells of a full disk when asked. */
    private boolean written(PrintWriter out, String path) {
        out.close();
        if (out.checkError()) {
            printerr("ExportFunctions: " + path + " is incomplete, because writing it failed");
            return false;
        }
        return true;
    }

    private Address address(String text) {
        try {
            long offset = Long.parseUnsignedLong(text.replaceFirst("^0[xX]", ""), 16);
            return currentProgram.getAddressFactory().getDefaultAddressSpace().getAddress(offset);
        } catch (NumberFormatException | AddressOutOfBoundsException e) {
            return null;
        }
    }

    /** Who calls the function, directly or through a thunk that jumps to it, as incremental linking makes. */
    private String callers(Function f) {
        Set<Function> found = new HashSet<>(f.getCallingFunctions(monitor));
        Address[] thunks = f.getFunctionThunkAddresses(true);
        for (Address at : thunks == null ? new Address[0] : thunks) {
            Function thunk = getFunctionAt(at);
            if (thunk != null) {
                found.addAll(thunk.getCallingFunctions(monitor));
            }
        }
        if (found.isEmpty()) {
            return "";
        }
        List<Function> all = new ArrayList<>(found);
        all.sort(Comparator.comparing(Function::getEntryPoint));
        String first = all.stream().limit(CALLERS).map(this::line).collect(Collectors.joining(", "));
        return ", called by " + first + (all.size() > CALLERS ? " and " + (all.size() - CALLERS) + " more" : "");
    }

    private static String hex(Address a) {
        return String.format("0x%08x", a.getOffset());
    }

    private String line(Function f) {
        return hex(f.getEntryPoint()) + " " + f.getName(true);
    }
}
