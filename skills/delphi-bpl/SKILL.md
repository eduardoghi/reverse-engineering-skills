---
name: delphi-bpl
description: Reverse engineer 32-bit Delphi binaries, especially BPL runtime packages, by going from exported names and string literals to the code that uses them and decompiling it with rz-ghidra or Ghidra (ReVa). Use when you need to know what a function in a .bpl, Delphi .dll or Delphi .exe does, which code reads a field or string, or how a value is calculated.
---

# Delphi BPL reverse engineering

A BPL (Borland Package Library) is a regular 32-bit PE DLL built by Delphi or C++Builder. It exports
every symbol of every unit in the package with Borland name mangling, so most functions already have
their real names. Start from those names and from string literals, not from a blank disassembly.

Decompiled Delphi code is rougher than decompiled Java. Delphi's register calling convention, `Extended`
floats and string helpers confuse every decompiler, so read the output as a lead and check anything
important in the disassembly.

Tools: `bpl-xref` (from this repo's `bin/`, needs `python-pefile`), `rizin` with the `rz-ghidra`
plugin, and Ghidra 12.1.3 or newer with the ReVa extension for long sessions.

## Reference files

Read only the file that matches the problem. Each one is self-contained.

- **A crash log names a module and an address.** See
  [references/crash-logs.md](references/crash-logs.md).
- **The code runs, but data leaks, is lost or never changes.** See
  [references/bug-patterns.md](references/bug-patterns.md).
- **What changed between two builds.** See
  [references/comparing-builds.md](references/comparing-builds.md).
- **The program has to be inspected while it runs** (objects in memory, growth, time). See
  [references/running-process.md](references/running-process.md).
- **A file written by `TWriter` or read by `TReader`.** See
  [references/stream-formats.md](references/stream-formats.md).
- **The program keeps its rules in a database** (which screen edits a column, which query reads it,
  which setting wins). See [references/database-apps.md](references/database-apps.md).

## Method

1. **Read the exports and imports.** They cost about a second even on a 30 MB package.

   ```sh
   rz-bin -E app.bpl > exports.txt                       # vaddr in column 3, name last
   grep -i 'TOrder@' exports.txt | awk '{print $3, $NF}'
   rz-bin -l app.bpl                                     # other packages and DLLs it imports
   ```

   The imported packages tell you which BPLs hold the code it calls. Repeat step 1 on them when a call
   leaves the file.

2. **Go from a string to the code** when you know a field name, message, SQL fragment or key but not
   the function:

   ```sh
   bpl-xref str app.bpl 'CustomerName' 'Invalid order'
   ```

   A fragment works too. It is reported as `'Customer' in 'CustomerName' at 0x...`, with the references
   of the literal that holds it. For each match it prints the literal kind guessed from the bytes before it (AnsiString,
   UnicodeString, ShortString), every relocated pointer to it in code, the function that holds each
   reference and the exports around it. The function is the nearest known start (an export, a
   published or virtual method, the target of a call or a prologue) whose code reaches the
   reference. A block that a function jumps into isn't a start, even when a table points at it. When none
   does, it prints the nearest `push ebp; mov ebp, esp` instead, marked as not checked. Nested procedures are
   not exported and sit right before their parent, so when the reference is between two exports the
   "next" one is often the owner.

   A `ptr` line instead of `ref` means the pointer sits in a data section, usually a table (package
   names, resource strings, initialized records). The code reads the table slot, not the string, so
   run `bpl-xref calls` on the `ptr` address to reach it.

   Messages declared as `resourcestring` live in the string table resource as UTF-16 without a
   terminator, and code never points at the text. It loads a record of a module handle pointer and
   the string ID (`mov eax, offset rec; call LoadResString`). `str` also searches the string table,
   matching any string that contains the text, and prints `(resourcestring ID)`, the record with
   its exported name when there is one (`@Uorders@SInvalidOrder`) and the code that
   references the record. A record without references in a package is usually loaded by other
   packages through that export.

   An EXE usually has no exports, so there are no "prev"/"next" lines. Start from the entry point
   (`rz-bin -e app.exe`), from the import thunks, which `flags` names, and from the event handlers
   that `dfm --events` finds through the VMTs (step 3).

3. **Go from a screen to the code** when you know what the user clicks but not which method runs.
   Delphi stores each form as a binary DFM in an RCDATA resource named after the form class, and the
   form maps every event to a method name.

   ```sh
   bpl-xref dfm app.bpl                          # every form, its class and number of events
   bpl-xref dfm app.bpl TFORDEREDIT              # one form as text .dfm
   bpl-xref dfm --events app.bpl | grep -i -A1 'btnSave'
   bpl-xref dfm --json --no-geometry app.bpl     # every form as a component tree for a script
   ```

   Find the form by a caption or label in the text output, then take the component's `OnClick`,
   `OnChange` or other event. `--events` prints each handler with the exported method it names
   (`@Unit@TForm@BtnSaveClick$qqrp14System@TObject`), so the address is ready for steps 4 to 6.
   Events inside collection items show up as `Edit1.Buttons[0].OnClick`. Dataset events such as
   `BeforePost` and `AfterOpen` don't start with `On`, so a property counts as an event when it starts
   with `On` or when its value names a method of the form's class or an ancestor in this file. An
   event whose handler is only in another package and doesn't start with `On` is missed. Without an export, as in
   an EXE or for a handler an ancestor form declares, it looks the name up in the published method
   tables of the form's class and its ancestors and prints `0x... TFOrderEdit.BtnSaveClick
   (published)`. When the ancestry continues in another package it names the imported ancestor
   instead, and the method is in that package's exports. A handler marked `?` was found neither way,
   and every exported method with that name is listed as a candidate. A form whose class has no VMT
   in the file is usually one the linker kept after dropping its class, so no code runs it.

   `bpl-xref vmt` reads the same VMTs without exports, in the layout of Delphi 2 to 2007 or of Delphi
   2009 and later, which it picks from the file. Without a class it lists every class with its parent. With one it prints the published methods and the published
   fields with their offsets, so `mov eax, [ebx+0x3a0]` in a form method is `edtCustomer: TEdit`:

   ```sh
   bpl-xref vmt app.exe | grep -i order          # classes, parents, size of the published tables
   bpl-xref vmt app.exe TFOrderEdit              # methods, then +offset name: type for each field
   ```

   Only components with a field declared in the class show up. Pages of a `TNotebook` and
   components of an ancestor form from another package don't.

4. **Find who calls a function**, especially a nested procedure, which has no export and no name:

   ```sh
   bpl-xref calls app.bpl 0x0045a1c0 '@Uorders@TOrder@Post$qqrv'
   ```

   It takes hex addresses or exact export names and lists direct calls and jumps, conditional and
   short ones included, plus relocated pointers (VMT slots, event handler tables). The jumps come
   from a byte scan, so treat them as candidates and check each one with `pd 1 @ addr`. A
   conditional or short jump is kept only where the decoded code of its function starts an
   instruction, and is marked `?` when that can't be checked, which is always the case without
   capstone. Virtual and
   interface calls go through `call dword [reg + offset]` and don't show up. For those, find the VMT
   slot that points at the method (a `ptr` hit) and search for its offset.

   To go the other way, from a virtual or interface call to the methods it can reach, run
   `bpl-xref vcall app.bpl 0x0045b2c4 --with other.bpl`. It decodes the function by following its
   jumps, including the code the RTL enters through exception frames, and traces the object back
   through every instruction that can have set it on any path. A constructor gives the exact class,
   and a function result in `eax` is a class instance. A published field gives the field type.
   A field without published type info gets the classes the writes to that offset store, only when
   every write in the files that can reach the field has a known class, so a single write of unknown
   type leaves it open. A function result in `eax` gets the classes from all decoded returns.
   A return whose class can't be determined leaves the result open.
   `Self`, a parameter or a var parameter that gives an object back has the type in the mangled name.
   A local that the RTL handles as an interface is an interface. An object of a known class plus a
   constant that is the IOffset of an interface in the class's interface table is a reference to
   that interface, named by its GUID. A field filled through `add reg, offset` followed by
   `IntfCopy` counts as a write to the field, the same as through `lea`, and a write to a record on
   the function's own stack doesn't count. An object passed as `Self` to a
   static method is at least that class, but only when that call runs on every path to the virtual
   call and the object comes from code that runs once. When the paths bring different values, it
   lists the targets of each, and without a type every class counts. A static class that isn't
   defined in the given files doesn't narrow anything, so pass the packages of the base classes with
   `--with`. It assumes that no local is read before it's written, that a function result in
   `eax` isn't a `Pointer` hard-cast to an interface, and that a routine given the address of a local
   writes only inside that variable, so the address reaches at most the next variable the compiler
   finalizes. An object read from an imported global
   variable (`mov eax, [slot]; mov eax, [eax]`) gets the class of the instance methods the file
   calls directly on that variable. An array element gets the classes that indexed writes and
   constant-index writes inside the declaring class store. A write through an object of unknown
   class joins the result when its value has a known class, and doesn't count when the value can't
   be a reference (a setcc, an 8- or 16-bit value, a bit count, a shifted or multiplied constant,
   or a code address that isn't a class). Writes through objects of unknown class alone leave the
   field open, since the class's own writes went unseen, and `Self` of a constructor is the class
   it constructs. A field cleared with `IntfClear` whose address then goes on to another routine,
   the way the compiler passes an out parameter, leaves it open too.

   A VMT slot counts only up to the last slot of the class, which ends where the next table the
   VMT header points at or the next class begins. An interface stub that calls a virtual method
   through the VMT lists that method in the class and in every subclass, as `interface, VMT +0x38
   of TComponent`. A stub of any other shape is listed by its own address as `interface stub`. A
   slot read from a table that no known structure follows can lie past its end, and its target
   is marked `end of the table unknown`.

   A field of a record the function gets by reference, a parameter that every caller fills with the
   address of one of its own locals (`lea eax, [ebp - X]`), holds what that local holds in each
   caller before the call. When the caller hands the address of the record to another routine
   first, that routine is read too. The field keeps its value when the routine only reads the record
   or writes other bytes of it, directly, through FillChar or Move with a constant count, through
   `rep movs` with a constant `ecx`, or through a var parameter of known size such as a
   `ShortString[N]` (N + 1 bytes). A routine that keeps the address in a local or hands it on in a
   register is followed through it. Writing the field, storing the address anywhere else, or
   passing it to a routine whose code isn't in the given files leaves the field open. An import is
   read in the package that exports it, so pass that package with `--with`.

   A call on an interface pointer (`mov ebx, [eax]; call dword [ebx + 0x74]`) doesn't use the class
   VMT. Its slot holds a stub that adjusts `Self` and jumps to the method (`add eax, -0x1c; jmp
   Method`, or `add dword [esp+4], -0x18; jmp Method` for a stdcall method). When the method is
   virtual, the stub calls it through the VMT instead (`add eax, -0x1c; push eax; mov eax, [eax];
   mov eax, [eax + 0x38]; xchg [esp], eax; ret`, or `jmp dword [eax + 0x38]` after the stdcall
   adjustment), so the target depends on the class of the object. The tables of all
   the interfaces of a class sit one after another. To name the method behind an offset, take a
   method you know the interface has, find its stub (the `jmp` that `bpl-xref calls` lists for the
   method), then the pointer to the stub (a `ptr` hit), and walk back to the start of that table.
   The table starts with the stubs of `QueryInterface`, `AddRef` and `Release`, three in a row with
   one adjustment, and the offset in the call counts from the first of them. Walking back over
   everything that looks like a code pointer goes past it into the table of the previous interface
   and shifts every slot. One table read that way came out four entries off.

5. **Read the disassembly with names.** Plain `pd` shows `call 0x00401f30` and `mov edx, 0x0045c6fc`.
   Generate rizin flags for the import thunks and for the string literals the range uses, then save
   the disassembly to a file:

   ```sh
   bpl-xref flags app.bpl 0x0045a1c0 0x0045b000 > flags.rz
   rizin -e scr.color=0 -e asm.comments=false -e asm.lines=false -e asm.bytes=false -q \
       -i flags.rz -c 'pD 0xe40 @ 0x0045a1c0' app.bpl 2>rizin.err > func.asm
   ```

   The same lines then read `call thunk.Uorders_TOrder_Post_qqrv` and `mov edx, str.CustomerName`.
   Use the next export or the parent function's start as the end of the range, and give `pD` the
   size in bytes. A 3.5 KB function is about a thousand lines, so grep the file
   (`grep -n 'call\|0x4b8\]' func.asm`) or read it in pieces instead of printing it whole.

   Always pass `asm.comments=false` to `pd`/`pD` on large files. The comments rizin computes for
   each instruction get slower the longer the listing: on a 60 MB package, 4 KB took 10 s, 16 KB
   didn't finish in 5 minutes, and with comments off 93 KB took 7 s, most of it startup.
   `asm.lines=false` drops the jump arrows, which only get in the way of grep. Flag names are
   cut at 48 characters, and a literal of one or two characters gets a name that doesn't show the
   character (`str.` for a space, `str..` for a dot, `str.__1` for an asterisk). When the reading
   depends on which separator a `Pos` or a concatenation uses, print the bytes at the address
   instead of trusting the name. Print the full text of a literal with `ps ascii @ addr` (AnsiString),
   `psw @ addr` (UnicodeString) or `psp @ addr` (ShortString, from its length byte). Read
   `fcomp dword [addr]` style constants with `pf f @ addr` (Single) or `pf F @ addr` (Double).

   Without a range, `flags` names every literal in the file. A large package has hundreds of
   thousands, which adds about 7 s to each rizin start. Every start also parses all the exports
   (around 5 s for 60k), so batch addresses with several `-c` options or `-i cmds.rz` in one run.
   rizin warns `bin_file_strings: search interval size ... exceeds max region size` on large files.
   That warning is harmless, but stderr also carries real errors (a flags file that fails to parse,
   a bad command), so send it to a file instead of `/dev/null` and check it when the output is
   empty or the names are missing.

   For a quick look at a wide range without names, `objdump -d -M intel --no-show-raw-insn
   --start-address=0x0045a1c0 --stop-address=0x0045b000 app.bpl` takes a fraction of a second.

   Decoding a whole large package to look for a pattern is slow and uses a lot of memory.
   Search the bytes first (`A1` and the four bytes of an address is `mov eax, [address]`, `E8` a
   relative call) and decode only a few instructions around each hit. Capstone prints small
   displacements in decimal (`[ebp - 8]`) and larger ones in hex (`[ebp - 0x1c]`), so a regular
   expression over its text has to accept both.

6. **Decompile one function with rz-ghidra** when the control flow is hard to follow in the
   disassembly. A small function takes a few seconds, a 2,000-instruction one around 20.

   ```sh
   rizin -e scr.color=0 -e analysis.cc=borland -q \
       -c 'af @ 0x0045a1c0' -c 'pdg @ 0x0045a1c0' app.bpl 2>rizin.err
   ```

   `analysis.cc=borland` only changes `pdg`. `pd` and `pD` ignore it.

7. **Make register arguments visible.** Calls to other Delphi functions come out as `Foo()` with no
   arguments, because the arguments travel in `eax`, `edx` and `ecx`. Give the callee a signature with
   `afs`, keeping `-e analysis.cc=borland` on the command line:

   ```sh
   rizin -e scr.color=0 -e analysis.cc=borland -q \
       -c 'af @ 0x00401f30' \
       -c 'afs void set_value(int self, char *name, double v) @ 0x00401f30' \
       -c 'af @ 0x0045a1c0' -c 'pdg @ 0x0045a1c0' app.bpl 2>rizin.err
   ```

   The call then reads `set_value(self, "CustomerName")`. Both settings are needed. Without `afs` the
   arguments stay hidden, and `afs` without `analysis.cc=borland` reads them from the stack, which
   gives wrong values (`set_value(iVar3, (char *)iVar2, ...)`). `afc borland` adds nothing.
   rz-ghidra warns `Matching calling convention borland ... failed, args may be inaccurate`, which is
   expected. `double` arguments are still shown as two `uStack_*` stores before the call.

8. **Use Ghidra with ReVa for anything longer** than a few functions: cross-references across the
   whole file, call graphs, renaming as you go. See the Ghidra section for import and the time it
   takes.

9. **Confirm in the disassembly** when a conclusion depends on a branch, an offset, a constant or the
   argument order, and always when the decompiled output has `unkfloat10`, `in_EAX` or stack variables
   with no clear source. Quote the address and instruction for each conclusion.

10. **Check the conclusion against what the program does** when it depends on a runtime value (a
    setting, a record, a mode flag) or when someone will act on it. Look for the effect in the data the
    program writes, or run the smallest input that takes the branch in question. When the reading and
    the observed behaviour disagree, one of the assumptions is wrong. Say so and find which one instead
    of reporting either result.

    A branch that depends on a setting read by name needs two answers: where stored values come from
    and what the default is. The loader's query or file read gives the first. The default is usually
    an argument of the call that registers the setting, so search for the setting's name and read the
    arguments around that call. When no stored value exists, the default applies.

## Which file actually runs

An EXE can contain the units of a package that it never imports. The package is then a copy built from
the same source and loaded by something else, so analyzing or patching it changes nothing for the EXE.
Check this before reading any code.

- `rz-bin -l app.exe` lists the packages the EXE imports. A package missing from that list is not
  loaded by it.
- `bpl-xref vmt app.exe | grep -i ClassName` shows whether the classes you care about are inside the
  EXE. They then have their own VMT address in the EXE's range.
- The module named in a crash log or a profiler is the file that ran. An exception address inside
  `app.exe` for a class that you found in `lib.bpl` means the EXE has its own copy.
- On Linux or Wine, `/proc/PID/maps` lists the images that the process loaded. On Windows,
  `EnumProcessModulesEx` does (see [references/running-process.md](references/running-process.md)).

When both files hold the class, they share the logic, so a reading of one carries over to the other.
The copies are separate builds, so addresses and thunk targets differ and small details can too.
Find the same function in the file that runs and confirm the instructions there before patching.

**Naming functions in an EXE that embeds the units.** Such an EXE exports nothing, but its functions
have the same bytes as the package exports apart from addresses. Mask the 4 bytes of every relocation
and the operand of every `call`/`jmp rel32` on both sides, take the call targets and relocated code
pointers of the EXE as function starts, and compare the first bytes of each package export against
them. Overloads often share their first bytes. A unit keeps its layout, so place an ambiguous function
at the same distance from a uniquely matched neighbour and check the bytes there. Code that matches no
package belongs to units only the EXE has, and that is where its own behaviour lives.

Not every call target or relocated code pointer starts a function. Leave out the handler address of a
try block (`push ebp; push <handler>; push dword fs:[eax]`), the return address that a finally pushes
after restoring `fs:[0]` (`mov fs:[eax], edx; push <address>`), the entries of a case table, and an E8
target found by the byte scan inside data or inside another instruction. To spot the last kind,
disassemble from the previous start that has a frame prologue (`push ebp; mov ebp, esp`) and drop the
target when an instruction straddles it before any `ret` or `jmp`. Starting from a relocated pointer
is not safe, because it may point to a string or a VMT. A false start splits a function, and the second
half then seems to use locals and registers that nothing set. An EXE built with runtime packages still
imports the RTL through `jmp dword [import]` thunks. The thunk is a call target too, so name it after
the import, not as an unnamed start.

**Finding the class of a method in such an EXE.** Its own units have no names, but the code that
creates an object shows the class (`mov dl, 1; mov eax, [VMT]; call <constructor>`, with the result
stored in a local or a register). Every function called with that object in `eax` is a method of the
class, and so is every function those methods call with Self in `eax`. A nested procedure takes the
class of the function that calls it. With the methods grouped, a field that the constructor fills
with a literal can be read statically wherever a method reads it.

## Reading Delphi code

- **Mangled names.** `@Unit@TClass@Method$qqr<params>`. `$qqr` is the register convention, `$qqs`
  stdcall (COM methods). `$bctr` is a constructor, `$bdtr` a destructor. `@$xp$...` is RTTI and
  `@Unit@TClass@` (ending in `@`) is the class VMT, both data even when they sit in the code section.
  The return type is not encoded.
- **Parameter codes.** `x` const, `r` var (by reference), `p` pointer, `v` no parameters, `i` Integer,
  `o` Boolean, `us` Word, `uc` Byte, `d` Double, `g` Extended, and a length-prefixed type name such as
  `17System@AnsiString`. `$qqrx17System@AnsiStringd` is `(const s: AnsiString; d: Double)`. An open
  array parameter travels as two arguments, the pointer and the highest index.
  `px17System@AnsiStringxi` is `const a: array of AnsiString`, and `-1` as the index means an empty
  array. An open array built for a call shows up as `lea eax, [ebp - X]; push eax; push N`, and its
  elements are locals written just before. In a function without an `ebp` frame the locals are
  addressed through `esp`, which moves with every push, so add the bytes pushed between the write and
  the `lea` before matching them.
- **Register convention.** Self goes in `eax` for methods. The first three integer, pointer or string
  parameters go in `eax`, `edx`, `ecx`, and the rest are pushed left to right. `Double` and
  `Extended` always go on the stack, so the decompiler numbers them in reverse (`param_7` is the
  first one). Ordinal results come back in `eax`, floats in `ST(0)`, and strings and records through
  a hidden last `var` parameter. The callee removes its own stack parameters, so a call that builds
  an argument can sit between the pushes of the outer call, with pushes of its own that it removes.
  When you read pushed arguments, count them per call and account for `pop` into registers, or
  recognize the argument by its content. A prologue that zeroes many locals uses `ecx` as the loop
  counter (`push ecx; mov ecx, N; push 0; push 0; dec ecx; jne; xchg [ebp - 4], ecx`). The `xchg`
  puts the caller's `ecx` back, so when you trace a parameter back to the entry, stop there instead
  of reading `mov ecx, N` as its value. A class method gets the class reference in `eax`, and its
  mangled name lists it as the first parameter (`$qqrp17System@TMetaClass...`), so the parameters
  after it start in `edx`. A constructor takes the class in `eax` and the allocation flag in `dl`,
  and unlike a function it has no hidden result after its parameters. A few `push ecx` right after
  `mov ebp, esp` only make room for locals and don't pass `ecx` on.
- **Strings.** An AnsiString literal has a `-1` reference count and a 32-bit length right before the
  first character, and code points at that character. A UnicodeString literal (Delphi 2009 and later)
  is UTF-16 with the same layout plus a code page and element size. ShortString constants and RTTI
  names are referenced through their length byte. A ShortString argument is often built in a local
  before the call. A 4-byte immediate holds the length byte and up to three characters
  (`mov dword [ebp - X], 0x43424103` is `"\x03ABC"`), and a longer one is copied from a literal with
  `lea edi, [ebp - X]; mov esi, <literal>; movsd`. `LStrFromString` then turns it into an AnsiString.
  A literal passed as `PChar` or `PWideChar`, such as a registry key, a DLL name or the name for
  `GetProcAddress`, has no header, only the text and a terminating zero. `bpl-xref` finds those
  through the relocated pointers to them, so not in a file without a relocation table, and only
  with at least 4 ASCII or 3 Latin-1 UTF-16 characters. Search a shorter one with `str`.
  Exports such as `@System@@UStrCat` mean Delphi 2009
  or later, `@System@@LStrCat` alone means an older compiler.
- **Calls to other packages** go through a `jmp dword [import]` thunk. rizin names it
  `sub.<package>.bpl__<Unit>_<Func>`, so the thunk name is the callee.
- **`case` statements** compile to `jmp dword [eax*4 + table]` with the table of addresses inline
  after the jump. Linear disassembly reads the table as instructions and loses sync, so read the
  dwords at the table address and disassemble from each target. The jump is preceded by
  `cmp eax, N; ja <default>`, so values above the table go to the default branch. They are not unknown
  cases.
- **Two-level case.** When the values are sparse, the compiler maps the value through a byte table
  first (`mov al, byte [eax + bytes]`) and then jumps through the address table. `bpl-xref case
  FILE ADDR` reads both tables and groups the values by target. An export or a published method
  entry can establish the function start, even when decoding stops at an indirect jump after
  reaching the instructions of the case. A VMT slot or a relocated pointer can't, since a VMT
  ends only where the next known structure begins, which can leave data among its slots, and a
  relocated pointer can point into the middle of a function. If the start or flow is unverified,
  the report marks selector arithmetic as read from bytes when the byte windows agree, or as
  unknown otherwise. An immediate can hold bytes that read as `dec eax`.
- **Enumerations.** A `case` or `cmp` on a small number usually tests an enumeration. `bpl-xref enum
  FILE TType` prints the names of its values from the type info.
- **A value chosen in a `case` and passed on.** Code often assigns a literal to a local in each branch
  (`LStrLAsg` into `[ebp - X]`) and passes the local afterwards. Collect every literal assigned to that
  local in the function. When two locals are filled per branch, pair each value with the one assigned
  just before it in the same branch.
- **A name passed next to an id may be only a label.** A shared routine that gets both a text code and
  a number can select what runs by the number alone and use the text for messages. Before attributing
  a call to the owner of the text, read the callee to see which argument picks the action, then follow
  that argument back to every caller. A function whose callers all pass the id of another entry runs
  that entry, whatever its literal says.
- **Global variables.** An imported variable is read as `mov eax, [slot]; mov eax, [eax]`, and the
  import name of the slot says which one it is. An argument read from `Sysutils.EmptyStr` is an empty
  string, not a value you need to trace. An initialized typed constant is read as `mov edx, [address]`
  with a data address that holds a pointer to the literal, so it can be read statically.
  The declared type of an imported global object can be read from the instance methods called on it
  directly (`mov eax, [slot]; mov eax, [eax]; call TClass.Method`). It is that class or a
  descendant. A class method gets the class reference in `eax` instead, so it doesn't count.
- **Nested procedures** get the parent's frame pointer as a hidden parameter, pushed before their own
  stack parameters, so it sits at `[ebp + 8 + N]`, where N is the number of bytes the procedure's
  `ret N` removes (`[ebp+8]` when it takes none). A negative offset from a pointer loaded from there
  is a local of the enclosing function. A nested procedure can hand that pointer on to a sibling
  (`push dword [ebp+8+N]`), or hand its own `ebp` to a procedure nested in it, which reaches the
  outer frame two links up (`mov eax, [ebp+8]; mov eax, [eax+8]`). When you follow a value through
  a local, a call to a nested procedure in between may have changed it along any of these paths.
  `bpl-xref vcall` follows them and keeps the local when no procedure in the chain writes it. A
  positive offset from the same pointer is a stack parameter of the enclosing function, with
  `[parent + 8]` the last one pushed. When a nested procedure hands the address of a parent local to
  a routine that can't be read, that routine can write from there up to the next variable the
  compiler finalizes (the clears in the parent's finally block), so a local above that variable
  keeps its value.
- **Object fields** are offsets from Self (`[eax + 0x480]`). Ghidra may type Self as a pointer and
  scale the offset, so `(ushort *)p + 0x240` is byte offset `0x480`. Getter and setter exports
  (`GetFoo`/`SetFoo`) are a cheap way to map offsets to field names: decompile a few and read the
  offset each one touches.
- **Which class declares a field.** A class lays out its own fields between the instance size of
  its parent and its own (`vmtInstanceSize`, at VMT - 0x28 up to Delphi 2007 and VMT - 0x34 from
  Delphi 2009 on). The field at `+X` belongs to the first class, going up from the object's class,
  whose instance size is larger than X. This holds for fields declared in the class, not for memory
  the object allocates and points to.
- **Event assignments.** An event is a `TMethod`, a code pointer followed by a data pointer.
  `mov [obj + X + 4], Self` next to `mov [obj + X], <code address>` assigns a handler to the event
  field at X, so the address is a method, not an object reference.
- **Elements of a fixed array.** An array declared inside a class is written through an index
  register (`[obj + i*4 + X]`) and, when the index is a constant, as a plain field
  (`mov [obj + X + 8], eax` for element 2). To find every write to the array, search both forms, at
  offsets from X up to the end of the class that declares it.
- **Code without a Delphi prologue.** C object files linked into a package, such as zlib, have
  functions without `push ebp; mov ebp, esp`. A search for function starts by prologue misses them,
  and a byte pattern found inside them can't be confirmed by decoding from a known start.
- **Unit initialization** is in `@Unit@initialization$qqrv` and `@Unit@Finalization$qqrv`. Global
  registrations (class factories, lookup tables) often happen there.
- **try blocks** start with `xor eax, eax; push ebp; push <handler>; push dword fs:[eax];
  mov fs:[eax], esp` and end by restoring `fs:[0]`. The handler jumps to `@System@@HandleFinally`
  for try/finally and to `@System@@HandleAnyException` or `@System@@HandleOnException` for
  try/except. When a literal shows up only in the except block, usually in an error message that
  names the operation, the code you want is the protected block right before it. Script interpreters
  embedded in Delphi programs often dispatch built-in functions this way, so the function's name
  leads to its error handler and the implementation sits just above.
- **Handlers outside the function in Ghidra.** Ghidra doesn't follow the handler address that the
  `try` prologue pushes. The function body comes out as two ranges with the handler in the gap
  between them, the handler belongs to no function and its code isn't disassembled, so the
  decompiled code shows it only as `&LAB_<handler>` stored in a stack slot. An error message used
  only in the except block is missing from the decompiled code and Ghidra lists no references to
  it, while `bpl-xref str` still finds the reference. Disassemble from the `LAB_` address to read
  the handler. For `on E: EClass do` the handler is `jmp @System@@HandleOnException` followed by a
  count and pairs of class cell and branch address, so each branch starts at the address in its
  pair, not after the jump. Checked with Ghidra 12.1.4 on packages.
- **Floating point width.** `fld`/`fstp` with `tbyte` is `Extended` (10 bytes), `qword` is `Double`
  and `dword` is `Single`. A value that passes through a `Double` parameter or result is no longer
  equal to the same decimal literal held as `Extended`. Compare against a small range when a test
  checks a computed float.
- **Class references.** A `mov eax, [abs]` before a constructor, an `IsClass` or a factory call loads a
  class pointer from a cell. For an imported class the cell is the import slot. For a class defined in
  the package the cell is the `vmtSelfPtr` at VMT minus 0x4C (0x58 from Delphi 2009 on), which holds
  the VMT's own address, and the class name is the ShortString just before the VMT. The class pointer is the VMT address.
  `IsClass(obj, cls)` takes the object in `eax` and the class in `edx` and answers in `al`.
- **Which method a virtual call reaches.** `call dword [ecx + 0x34]` after `mov ecx, [eax]` calls slot 0x34 of
  the object's VMT. To list what that slot runs in each class, search the file for the address of each candidate
  method as a dword. The match is the VMT slot, and its offset is the match address minus the class VMT export
  (`@Unit@TClass@`). Methods that are only reached through a slot show no `call` references, so this is also how
  to find who runs them. The other way works too. To name the method behind a slot, read the dword at the class
  VMT export plus the slot offset and look the address up in the exports. When the class comes from another
  package, do this in that package, where its VMT and methods are exported. `bpl-xref vcall` does this search
  for one call and keeps only the classes the type of the object allows.
- **An interface never comes back in `eax`.** A function that returns an interface takes the result in a hidden
  var parameter. An object used right after a call, straight from `eax`, is a class instance, and a call on it
  goes through the VMT, not through an interface table.
- **Which classes can share a process.** A package doesn't load into an EXE that already contains one of its
  units, nor when it requires a package that does, because the RTL rejects duplicate units. Read the
  `PACKAGEINFO` resource of each file (the units it contains and the packages it requires) before listing the
  targets of a virtual call. A class that only exists in a server EXE is never the object of a call made in a
  package.
- **Interface table stubs and VMT slots are different targets.** At the same offset, the VMT of a class and the
  table of an interface point at different methods. Count only the interface stubs when the object came from
  an interface reference (`IntfCopy`, `IntfClear` or a `DelphiInterface` parameter), and only the VMT when it
  is a class instance.
- **Follow a value through every path.** Walking back in a straight line from a use finds the nearest assignment
  above it, which at the end of an `if`, at the top of a loop or in a finally block is only one of the ways into
  that point. Look for every jump that lands between the assignment and the use, and for the handlers an
  exception frame pushes (`push offset handler` before `push dword ptr fs:[eax]`, and the address pushed after
  `mov fs:[eax], edx` that the finally block returns to). A call inside an `if` (`if obj is TA then TA(obj).Foo`)
  says nothing about the object after the `if`.
- **A local can change without a write in the function.** A `lea` of it, or of a record or ShortString that
  contains it, passed to a routine lets that routine write it, and a nested procedure (called after `push ebp`)
  can write any local of its parent. The RTL helpers write only the variable they get (a string or interface is
  4 bytes, a Variant 16), and `InitializeRecord` and `FinalizeRecord` only touch the managed fields.
- **`TTreeNode.MoveTo` expands the new parent.** After the move it calls `SetChildren(True)` and
  `SetExpanded(True)` on the destination, which fires the tree's `OnExpanding`. In a program that asks for a
  password or loads data on expansion, that runs for every node moved. Switch the event off during the moves
  and collapse again the nodes that were closed before.
- **Code that finds nodes by position.** Before removing or moving nodes of a `TTreeView`, read how the
  program finds them. Getters like `GetFirstNode` followed by `getNextSibling`, and event handlers that
  compare the selected node with them, break or dereference nil when a group node disappears.

## Ghidra and ReVa

- **Use Ghidra 12.1.3 or newer.** Up to 12.1.2 the PE loader read the export ordinal table as signed
  16-bit values, so every name whose index is 32768 or above came out unnamed. A package with 63k
  exports lost almost half its names. Re-import files loaded by an older version, since upgrading the
  project keeps the wrong symbols.
- Import headless and let Ghidra pick the `borlanddelphi` compiler spec on its own. The script is
  `ghidra-analyzeHeadless` in the Arch package and `support/analyzeHeadless` in the release zip.

  ```sh
  ghidra-analyzeHeadless ~/ghidra-projects/app app -import app.bpl -loader PeLoader \
      -analysisTimeoutPerFile 7200
  ```

  A 30 MB BPL with 63k exports took about 5 minutes to import and 15 to analyze on 20 cores, and the
  project used 700 MB. Name matching in the PE loader grows with the square of the export count, so
  import time climbs fast with very large packages. Reopening an analyzed project with
  `-process app.bpl -noanalysis -readOnly` takes seconds.
- **ReVa in assistant mode** (Ghidra GUI open, ReVa Application Plugin enabled, MCP server on
  `http://localhost:8080/mcp/message`) works on the persistent, already analyzed project. That's the
  mode to use for large packages.

  ```sh
  claude mcp add --scope user --transport http ReVa -- http://localhost:8080/mcp/message
  ```

- **ReVa in headless/stdio mode** (`mcp-reva`) creates a temporary project for every session and has
  to import and analyze from scratch. With a large BPL the import passes its 120 s default timeout and
  ReVa falls back to another loader, which yields a 16-bit MZ program at `0x1000:0000`. If you see
  that address, the import is wrong. Fine for small DLLs, not for big packages.
- ReVa's `run-script` only works when Ghidra was started through PyGhidra (`pyghidra` in the Arch
  package, `support/pyghidraRun` in the release zip), not through the plain `ghidra` launcher.

## Other tools

- **pefile** stops at 8192 exports and calls the rest corrupt. Pass the limit to the constructor,
  `pefile.PE(path, max_symbol_exports=1 << 20)`. Changing `pefile.MAX_SYMBOL_EXPORT_COUNT` has no
  effect, because the constructor reads it only as a default. Its import list is also incomplete for
  large BPLs. It stops after 8192 symbols and silently drops names with characters such as `%`,
  which Delphi uses in `System@%SmallString$iuc$255%`. The 8192-symbol cut drops whole DLL
  descriptors, not just names. A script that walks `pe.DIRECTORY_ENTRY_IMPORT` and reads each thunk
  table by hand still misses every DLL after the cut. Walk the descriptors from the import data
  directory instead, as `bpl-xref` does.
- **IDR** (Interactive Delphi Reconstructor) recovers class and form data from EXEs, but it's
  GUI-only on Windows and supports up to Delphi XE4. For BPLs the exports already give the names it
  would recover. Dhrake needs IDR's output.
- `strings -a` and `strings -el` (UTF-16) are quick to check that a literal exists before running
  `bpl-xref str`.

Keep binaries, Ghidra projects and decompiled output out of git repositories.
