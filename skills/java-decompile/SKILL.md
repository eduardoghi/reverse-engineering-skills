---
name: java-decompile
description: Decompile Java JAR and .class files to readable source with Vineflower, using CFR as a second opinion and javap bytecode as the tie-breaker. Use when you need to know how methods in a JAR are implemented, compare two versions of a JAR, or find SQL, URLs and constants inside Java code. Prefer it over javap alone for anything beyond signatures.
---

# Java decompilation

Decompiled code is a reconstruction, not the original source. Local variable names, loop shapes and
`if`/`else` order may differ from what was written, and some methods come out wrong. Treat it as a strong
lead and confirm anything important in the bytecode.

Tools: `java-decompile` (wraps Vineflower, from this repo's `bin/`), `cfr`, and `javap`/`jar` from the JDK.
Run `java-decompile --check` if any of them seems to be missing.

## Method

1. **Look at the layout first.**

   ```sh
   jar tf app.jar | sed 's#/[^/]*$##' | sort | uniq -c | sort -rn | head -30
   ```

   Find the vendor's own packages and note whether they sit at the root, under `BOOT-INF/classes/`
   (Spring Boot) or under `WEB-INF/classes/` (WAR). Nested JARs under `BOOT-INF/lib/` or `WEB-INF/lib/` are
   separate inputs: extract the one you need and decompile it on its own.
   `META-INF/maven/*/*/pom.properties` gives the product version and the bundled libraries.

2. **Check for real source.** A `*-sources.jar` next to the binary, a public repository for the version in
   `pom.properties`, or source files inside the JAR beat any decompiler. Use them when they exist.

3. **Decompile with Vineflower**, limited to the vendor package. `--only` takes the slash-separated class
   name (`com/vendor/product`), without any `BOOT-INF/classes/` prefix:

   ```sh
   java-decompile --only=com/vendor/product app.jar /tmp/app-src
   ```

   Vineflower still copies every non-class resource in the JAR (`.properties`, `.xml`, `.txt`) into the
   output. Only the classes under the prefix are decompiled. Kotlin classes come out as `.kt` files.

4. **Get a second opinion from CFR** when `java-decompile` exits with 1 and says that the output is
   incomplete, and when a method looks wrong: missing bodies, `<unknown>` types or tangled control flow.
   `--jarfilter` is a regex over dotted class names:

   ```sh
   cfr app.jar --outputdir /tmp/app-src-cfr --jarfilter '^com\.vendor\.product\.Foo$'
   ```

   CFR also exits with 0 when it fails, so search its output. `This method has failed to decompile`,
   `Exception decompiling`, `Decompilation failed`, `Analysis utterly failed` and `Unable to fully
   structure code` (followed by `** GOTO` lines) mean that the method is missing or isn't valid Java. A
   `WARNING -` comment or `** MonitorExit` says that the code may not behave like the bytecode.

5. **Confirm in the bytecode** when a conclusion depends on a branch, a constant, the exact method called
   or the order of operations, and always when Vineflower and CFR disagree:

   ```sh
   javap -c -p -v -cp app.jar com.vendor.product.Foo
   ```

   For classes under `BOOT-INF/classes/`, extract them first (`unzip app.jar 'BOOT-INF/classes/*' -d /tmp/x`)
   and use `-cp /tmp/x/BOOT-INF/classes`. The bytecode decides.

`javap -p` alone is fine for a quick look at signatures and `javap -v` for the constant pool. Don't stop
there when you need to know what a method does.

## Shell tips

- Print one method from the bytecode instead of the whole class. The range ends at the blank line after
  the method, after its exception table:

  ```sh
  javap -c -p -cp app.jar com.vendor.product.Foo | awk '/ methodName\(/,/^$/'
  ```

- Signed JARs list a digest for every entry in `MANIFEST.MF`, which can be tens of thousands of lines.
  Print only the main section. The file uses CRLF, hence the `\r`:

  ```sh
  unzip -p app.jar META-INF/MANIFEST.MF | sed '/^\r\?$/q'
  ```

- `grep` treats `.class` files as binary and lists nothing for `-l`. Add `-a` to search strings in
  extracted classes (`grep -rla 'X-Api-Key' classes/`).

## java-decompile behaviour

- The exit status says whether the output is whole. It is 1, with the sources written, when stderr says
  `incomplete`:
  - methods or classes that Vineflower couldn't decompile (`$VF: Couldn't be decompiled`,
    `$VF: Unable to decompile class`), and the class of a Kotlin lambda or function reference that it left
    out (`<unrepresentable>.INSTANCE` where it is used);
  - classes that Vineflower lost and that were decompiled again without their members with the synthetic or
    bridge flag. It loses a whole Kotlin class for one method with a type like `Function1<*, R>`. Read the
    members that are missing with `javap -c -p`;
  - code that Vineflower marks as wrong or unfinished (`$VF: Variable merging failed`,
    `$VF: Made invalid labels!` and others of this kind);
  - classes that are in the input more than once, of which one copy was decompiled. The copies can be the
    same, as in a build folder that has the classes and their JAR, so compare them before you rely on one;
  - classes that have no source in the output. Two names that differ only in case share a file on a file
    system that ignores case. A name with a slash at the end, `p/B.class/`, is one that Java loads and
    Vineflower, CFR and `jar xf` take for a folder, so treat the archive as hostile and extract that entry
    with `unzip -p`;
  - other errors in Vineflower's log, such as a file that it couldn't copy.

  Don't draw a conclusion from a method that is listed there before reading it in CFR or in `javap`.
  Other `$VF:` comments, such as `Could not inline inconsistent finally blocks`, leave code that does the
  same and don't change the exit status.
- A warning in stderr, with exit status 0, says what wasn't decompiled by design: archives inside the
  input, classes under `META-INF/versions`, and the inner classes of a `.class` file given on its own,
  which Java keeps in files next to it.
- Some code is left out without a word and with exit status 0. On code that you don't trust, look for it:
  - anonymous and local classes that no code creates by name. `-- --decompile-inner=false` writes every class
    to a source of its own, such as `p/A$1.java`;
  - constants of a string concatenation that have the characters U+0001 or U+0002, which `javap -v` shows;
  - classes that the program keeps under another name and loads by itself, such as the `.SCL.lombok` files of
    Lombok. They are copied like any other file.
- Members with the synthetic flag and methods with the bridge flag are written, with a `$VF: synthetic` or
  `$VF: bridge method` comment in Java sources, because an obfuscator can set either flag on any method.
  Compilers add such methods too. A bridge that a compiler added calls the method of the same name with
  other types, so `return this.getTree();` in one isn't a recursion. `javap -c` shows which method it
  calls. For code that you trust, `-- --remove-synthetic=true --remove-bridge=true` leaves them all out.
- The log of Vineflower is printed when it ends, so a long run shows nothing until then.
- Without an output directory it creates a new `${TMPDIR:-/tmp}/<jar name>-src.XXXXXX` with `mktemp`
  and prints the final path. Read the path from the output instead of guessing it.
- Every output directory it creates, or finds empty and starts using, gets a `.java-decompile-output`
  marker file.
- A non-empty output directory is refused. `--clean` empties it (keeping the directory) only if it has
  the marker. Any other non-empty folder is never cleaned. Delete it by hand if you really want to
  reuse it.
- `--clean` accepts a marked directory even if it was used for another input, since it empties it
  first. For version comparisons, still use one directory per version.
- When the input is a directory of classes, the output can't be the same directory or inside it.
- Before Vineflower runs, it reads the entry names of the input, and of each `.jar` and `.zip` inside an
  input directory, and refuses an archive with a name that could be written outside of the output, such
  as one with `..`. Treat such an archive as hostile. To read it, extract it with `jar xf` in an empty
  directory and use that directory as the input. An input added after `--` isn't checked.
- Vineflower skips the classes under `META-INF/versions` of a multi-release JAR, which newer versions of
  Java can run in place of the others. A warning says how many there are. To read them, extract the JAR
  with `jar xf` and decompile `META-INF/versions/<number>`.
- An output path that is a symlink, a regular file or a directory owned by another user is refused, and
  so are `/`, `$HOME` and the current directory.
- If `--only` fails or finds nothing in a JAR (Vineflower 1.12.0 crashes with `NoSuchFileException` on
  classes under `BOOT-INF/classes/`), it extracts the matching classes from the root, `BOOT-INF/classes/`
  and `WEB-INF/classes/` with `jar` into a temporary directory and decompiles them from there. The
  output paths are the same as a direct run.
- Extra Vineflower options go after `--`, e.g. `java-decompile app.jar out -- --thread-count=4`. The
  script passes them before `--only`, because Vineflower 1.12.0 treats anything after `--only=` as an
  input path and ignores it with `warn: missing '...'`. Keep that order if you call Vineflower directly.
- A full decompile of a 15 MB fat JAR takes minutes. Use `--only` whenever you know the package.

## Comparing two versions of a JAR

1. Use separate, new output directories for each version. Never decompile the second version into the
   first one's directory.
2. Compare the class lists before decompiling anything:

   ```sh
   jar tf old.jar | grep '\.class$' | sort > old.txt
   jar tf new.jar | grep '\.class$' | sort > new.txt
   diff old.txt new.txt
   ```

3. Find the classes that changed by hashing the `.class` files (unzip both, then `sha256sum` per file and
   join on the path). Bytecode can change with the same source when the compiler or build changes, so a
   different hash means "look at it", not "the logic changed".
4. Check `META-INF/maven/*/*/pom.properties` in both for version bumps of the product and its libraries.
5. Decompile only the changed vendor classes, with the same tool and options on both sides, and
   `diff -ru old-src new-src`.
6. Ignore differences that are only formatting, renamed local variables (`var1` vs `var2`), or reordered
   synthetic members (`lambda$foo$3`, `access$000`, bridge methods). Their names and numbering shift when
   unrelated code moves.
7. For quick triage, `javap -p` signatures and the string constants from `javap -v` often show the change
   (new SQL, new endpoint, new parameter name) before you read any method.
8. Confirm each change you report in the bytecode of both versions.

Keep decompiled output out of git repositories.
