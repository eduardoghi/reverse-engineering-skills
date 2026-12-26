// Name functions from a file of "0xADDRESS Name" lines, such as the output of
// `bpl-xref vmt --names` or of ExportFunctions.java. A function that Ghidra
// doesn't have yet is created, because in Delphi executables the handlers reached
// only through a published method table are often missing after auto-analysis.
//
// analyzeHeadless PROJECT_DIR PROJECT -process PROGRAM -scriptPath ghidra_scripts \
//     -preScript ApplyNames.java names.txt
//
// As a pre-script the names are in place before analysis runs, so analysis
// also follows the calls inside the new functions.
//@category Delphi

import java.nio.file.Files;
import java.nio.file.Path;

import ghidra.app.script.GhidraScript;
import ghidra.program.model.listing.Function;
import ghidra.program.model.symbol.SourceType;

public class ApplyNames extends GhidraScript {
    @Override
    public void run() throws Exception {
        String[] args = getScriptArgs();
        if (args.length != 1) {
            printerr("usage: ApplyNames.java NAMES_FILE");
            return;
        }
        int renamed = 0, created = 0, unchanged = 0, failed = 0;
        for (String line : Files.readAllLines(Path.of(args[0]))) {
            if (line.isBlank()) {
                continue;
            }
            String[] parts = line.trim().split("\\s+", 2);
            try {
                if (parts.length < 2) {
                    throw new IllegalArgumentException("there is no name after the address");
                }
                var address = toAddr(address(parts[0]));
                Function function = getFunctionAt(address);
                if (function == null) {
                    if (createFunction(address, parts[1]) == null) {
                        throw new IllegalArgumentException("Ghidra can't create a function there");
                    }
                    created++;
                } else if (function.getName(true).equals(parts[1])) {
                    // Setting a full name again would repeat its namespace, as in A::A::b
                    unchanged++;
                } else {
                    function.setName(parts[1], SourceType.USER_DEFINED);
                    renamed++;
                }
            } catch (Exception e) {
                failed++;
                // Names of another build can all fail, and the last line counts them
                if (failed <= 20) {
                    printerr("ApplyNames: " + line.trim() + ": " + e.getMessage());
                }
            }
        }
        println("ApplyNames: renamed " + renamed + ", created " + created + ", unchanged " + unchanged
            + ", failed " + failed);
    }

    /** Long.decode refuses the upper half of a 64-bit address space, where drivers and kernels live. */
    private static long address(String text) {
        return text.startsWith("0x") || text.startsWith("0X")
            ? Long.parseUnsignedLong(text.substring(2), 16)
            : Long.decode(text);
    }
}
