// Lists and exports what is in the paks of an Unreal Engine game with CUE4Parse. The unreal-engine skill says how
// to build it.
//
// ue-export [--aes KEY] GAME_DIR EGAME list PATTERN...       file paths that contain a pattern
// ue-export [--aes KEY] GAME_DIR EGAME json OUTDIR PATH...   exports of each package as JSON, with bytecode
// ue-export [--aes KEY] GAME_DIR EGAME raw OUTDIR PATTERN... decompressed bytes of matching files
//
// Exits with 1 when something can't be read or written, after giving the rest, and says what on stderr. raw also
// exits with 1 when no pattern matches anything. A wrong command line exits with 2.
using CUE4Parse;
using CUE4Parse.Compression;
using CUE4Parse.Encryption.Aes;
using CUE4Parse.FileProvider;
using CUE4Parse.UE4.IO;
using CUE4Parse.UE4.Objects.Core.Misc;
using CUE4Parse.UE4.Pak;
using CUE4Parse.UE4.Pak.Objects;
using CUE4Parse.UE4.Versions;
using CUE4Parse.UE4.VirtualFileSystem;
using Newtonsoft.Json;
using Serilog;
using Serilog.Core;
using Serilog.Events;

FAesKey? aes = null;
EGame game;
try
{
    if (args is ["--aes", var hex, ..])
        (aes, args) = (new FAesKey(hex), args[2..]);
    if (args is not ([_, _, "list", _, ..] or [_, _, "json" or "raw", _, _, ..]))
        throw new ArgumentException("needs [--aes KEY] GAME_DIR EGAME, then list PATTERN..., json OUTDIR PATH... " +
            "or raw OUTDIR PATTERN...");
    game = Enum.Parse<EGame>(args[1]);
}
catch (Exception e) when (e is ArgumentException or FormatException)
{
    Console.Error.WriteLine($"ue-export: {e.Message}");
    return 2;
}
var (dir, cmd, rest) = (args[0], args[2], args[3..]);
// Downloads oodle-data-shared.dll next to the program on the first run.
OodleHelper.Initialize(Path.Combine(AppContext.BaseDirectory, OodleHelper.OodleFileName));
// CUE4Parse only logs much of what it fails to read, and goes on.
var warnings = new Warnings();
CUE4ParseLog.UseLogger(new LoggerConfiguration().WriteTo.Sink(warnings).CreateLogger());
Globals.LogVfsMounts = false; // its only warning is about an odd mount point, which loses nothing

var provider = new DefaultFileProvider(dir, SearchOption.AllDirectories, new VersionContainer(game),
    StringComparer.OrdinalIgnoreCase);
provider.ReadScriptData = true; // without it functions come out with no ScriptBytecode
provider.Initialize();
provider.Mount();

// The key is only used after it opened an encrypted index, the one check of it that is made here. With a wrong one,
// the encrypted files of a pak with an open index would come out as garbage.
var opened = aes == null ? 0 : provider.SubmitKey(new FGuid(), aes);
if (opened > 0)
    foreach (var vfs in provider.MountedVfs.Where(v => v.EncryptionKeyGuid == new FGuid()))
        vfs.AesKey = aes;

// A pak that needs a key or is damaged is left out with all its files.
var mounted = provider.MountedVfs.Select(vfs => vfs.Path).ToHashSet();
var containers = new DirectoryInfo(dir).EnumerateFiles("*", SearchOption.AllDirectories)
    .Where(f => f.Extension.ToLower() is ".pak" or ".utoc").ToList();
// Games that embed Chromium ship its .pak files, which aren't Unreal's and start with their version.
bool Chromium(FileInfo file)
{
    try { using var reader = new BinaryReader(file.OpenRead()); return reader.ReadUInt32() is 4 or 5; }
    catch (Exception) { return false; }
}
var foreign = containers.Where(Chromium).Select(f => f.FullName).ToList();
// A game with its own encryption fails to mount without the key, and then mounts with it. The name in that warning
// is made as CUE4Parse makes it, which on Windows gives the whole path.
var late = provider.MountedVfs
    .Select(vfs => $"Uncaught exception while loading file \"{vfs.Path.Split('/')[^1]}\"").ToList();
warnings.RemoveAll(w => foreign.Any(w.Text.Contains) || late.Any(w.Text.StartsWith));
// The unloaded ones also count those inside an .apk or .obb. The global container has no files, so it isn't mounted.
bool Global(string name) => name.ToLower() is "global.utoc" or "global_console_win.utoc";
var unread = containers.Where(f => !mounted.Contains(f.FullName)).Select(f => f.FullName)
    .Union(provider.UnloadedVfs.Select(vfs => vfs.Path)).Where(path => !foreign.Contains(path))
    .Select(path => Path.GetFileName(path)).Where(name => !Global(name)).ToList();
// And CUE4Parse reads zeros past the end of a .ucas or .pak.
bool Cut(IAesVfsReader vfs) => vfs is IoStoreReader io
    ? io.TocResource.CompressionBlocks.Any(block =>
    {
        var (offset, size) = ((ulong)block.Offset, io.TocResource.Header.PartitionSize);
        return size == 0 || offset / size >= (ulong)io.ContainerStreams.Count
            || offset % size + block.CompressedSize > (ulong)io.ContainerStreams[(int)(offset / size)].Length;
    })
    : vfs is PakFileReader pak
        && pak.Files.Values.OfType<FPakEntry>().Any(e => e.Offset > pak.Length - e.CompressedSize);
unread.AddRange(provider.MountedVfs.Concat(provider.UnloadedVfs.Where(vfs => Global(vfs.Name))).Where(Cut)
    .Select(vfs => vfs.Name));
var failed = 0;

// A name with a line break or an escape sequence would pass for other lines.
string Shown(string text) =>
    string.Concat(text.Select(c => char.IsControl(c) ? $"\\x{(int)c:x2}" : c.ToString()));

bool Matches(string path, IEnumerable<string> patterns) =>
    patterns.Any(p => path.Contains(p, StringComparison.OrdinalIgnoreCase));
var patterns = cmd == "list" ? rest : cmd == "raw" ? rest[1..] : [];
var absent = patterns.Where(p => !provider.Files.Keys.Any(path => Matches(path, [p]))).ToList();

// The paks aren't trusted, so a name in them must not write outside OUTDIR, nor over the file of another name.
var written = new Dictionary<string, string>(StringComparer.OrdinalIgnoreCase);
string Destination(string name)
{
    var root = Path.GetFullPath(rest[0]);
    if (!Path.EndsInDirectorySeparator(root))
        root += Path.DirectorySeparatorChar;
    var dest = Path.GetFullPath(Path.Combine(root, name.TrimStart('/')));
    if (!dest.StartsWith(root, StringComparison.Ordinal))
        throw new IOException("the name leads outside OUTDIR");
    // On Windows a.txt::$DATA is a.txt, and a:b a stream of a. No name of Unreal has a colon.
    if (OperatingSystem.IsWindows() && name.Contains(':'))
        throw new IOException("the name has a colon, which Windows takes for a stream");
    if (!written.TryAdd(dest, name) && !written[dest].Equals(name, StringComparison.OrdinalIgnoreCase))
        throw new IOException($"{written[dest]} was already written to the same file");
    Directory.CreateDirectory(Path.GetDirectoryName(dest)!);
    return dest;
}

switch (cmd)
{
    case "list":
        foreach (var path in provider.Files.Keys.Where(p => Matches(p, rest)).Order())
            Console.WriteLine(Shown(path));
        break;
    case "json":
        foreach (var path in rest[1..])
        {
            var before = warnings.Lost;
            try
            {
                var dest = Destination(path + ".json");
                var exports = provider.LoadPackage(path).GetExports();
                File.WriteAllText(dest, JsonConvert.SerializeObject(exports, Formatting.Indented));
                Console.WriteLine($"{(warnings.Lost == before ? "ok" : "PARTIAL")} {Shown(path)}");
            }
            catch (Exception e)
            {
                failed++;
                Console.WriteLine(Shown($"FAIL {path}: {e.Message.Split('\r', '\n')[0]}"));
            }
        }
        break;
    case "raw":
        // A patch pak repeats paths, and the indexer gives the newest.
        var matching = provider.Files.Keys.Where(p => Matches(p, patterns)).Distinct(StringComparer.OrdinalIgnoreCase);
        foreach (var path in matching)
        {
            try
            {
                File.WriteAllBytes(Destination(path), provider.Files[path].Read());
                Console.WriteLine(Shown(path));
            }
            catch (Exception e)
            {
                failed++;
                Console.WriteLine(Shown($"FAIL {path}: {e.Message.Split('\r', '\n')[0]}"));
            }
        }
        break;
}

if (aes != null && opened == 0)
    Console.Error.WriteLine("ue-export: the key of --aes opened no encrypted index, so it wasn't used");
if (absent.Count > 0)
    Console.Error.WriteLine(
        $"ue-export: none of the {provider.Files.Count} paths contains {string.Join(", nor ", absent)}");
if (unread.Count > 0)
    Console.Error.WriteLine($"ue-export: {unread.Count} paks or containers can't be read (no key or a wrong one, " +
        "no index of names, damaged or cut), so their files are missing or zeros: " +
        Shown(string.Join(", ", unread.Take(5))));
foreach (var kind in warnings.GroupBy(w => w.Kind))
    Console.Error.WriteLine(Shown($"ue-export: CUE4Parse warning, {kind.Count()}x: {kind.First().Text}"));
if (failed > 0)
    Console.Error.WriteLine($"ue-export: {failed} not written, see the FAIL lines");
var nothingFound = cmd == "raw" && absent.Count > 0 && absent.Count == patterns.Length;
return failed > 0 || unread.Count > 0 || warnings.Lost > 0 || nothingFound ? 1 : 0;

class Warnings : List<(string Kind, string Text)>, ILogEventSink
{
    // A reference to a package that isn't in the paks comes out null. It is said, but nothing they hold was lost.
    public int Lost => this.Count(w => !w.Kind.StartsWith("Missing {0} import"));

    public void Emit(LogEvent e)
    {
        var kind = e.MessageTemplate.Text;
        // The two left out lose nothing. A file that needs a key fails when it is read.
        if (e.Level >= LogEventLevel.Warning && !kind.Contains("so we are good")
            && !kind.Contains("contains encrypted files"))
            lock (this)
                Add((kind, $"{e.RenderMessage()} {e.Exception?.Message}".Split('\r', '\n')[0]));
    }
}
