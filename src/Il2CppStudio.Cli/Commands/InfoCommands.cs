using System.CommandLine;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Cli.Commands;

/// <summary><c>metadata</c>, <c>pe</c> and <c>disasm</c>: structural inspection of the metadata and the native binary.</summary>
internal static class InfoCommands
{
    public static Command Metadata(Option<bool> verbose, Option<bool> json)
    {
        var path = new Argument<string>("path") { Description = "Game folder, *_Data folder, or global-metadata.dat." };
        var types = new Option<int>("--types") { Description = "Print the first N types with members.", DefaultValueFactory = _ => 0 };
        var filter = new Option<string?>("--filter") { Description = "Only print types whose full name contains this text." };
        var xorKey = new Option<string?>("--metadata-xor-key") { Description = "Hex XOR key to decrypt obfuscated global-metadata.dat (e.g. 5A or DEADBEEF)." };
        var cmd = new Command("metadata", "Parse global-metadata.dat (v16-v112) and report its structure.") { path, types, filter, xorKey };
        cmd.SetAction(pr => CliHost.Run(pr.GetValue(verbose), sink =>
        {
            var files = GameFolderLocator.Locate(pr.GetValue(path)!, sink);
            if (files.MetadataPath is null) { files.Archive?.Dispose(); return 2; }
            byte[]? parsedXorKey = null;
            if (pr.GetValue(xorKey) is { Length: > 0 } rawHexKey)
            {
                if (!MetadataDecryptor.TryParseHexKey(rawHexKey, out parsedXorKey, out var keyErr))
                {
                    files.Archive?.Dispose();
                    sink.Error(DiagnosticCategory.Metadata, DiagnosticCodes.MetadataPossiblyEncrypted, keyErr!, new() { File = files.MetadataPath });
                    return 2;
                }
            }
            using var archiveOwner = files.Archive;
            using var md = files.Archive?.Metadata is { } metaBuf
                ? GlobalMetadata.Load(metaBuf, sink, parsedXorKey)
                : GlobalMetadata.Load(files.MetadataPath, sink, parsedXorKey);
            var model = MetadataModel.Build(md, sink);
            if (pr.GetValue(json))
            {
                var asms = model.Assemblies.Select(a => new CliMetadataAssembly(a.Name, a.Version, a.TypeCount, a.References)).ToList();
                CliHost.WriteJson(new CliMetadataOutput(CliGameFiles.From(files), model.Statistics, md.SectionReports, asms), CliHost.JsonContext.CliMetadataOutput);
                return sink.HasErrors ? 1 : 0;
            }
            var s = model.Statistics;
            Console.WriteLine($"File      : {md.Path}");
            Console.WriteLine($"Version   : v{s.Version} ({s.UnityRange})  size {s.FileSize:N0} bytes");
            Console.WriteLine($"Images {s.Images}, assemblies {s.Assemblies}, types {s.Types:N0}, methods {s.Methods:N0}, fields {s.Fields:N0}, params {s.Parameters:N0}");
            Console.WriteLine($"Properties {s.Properties:N0}, events {s.Events:N0}, generic containers {s.GenericContainers:N0}, string literals {s.StringLiterals:N0}, vtable slots {s.VTableSlots:N0}");
            Console.WriteLine();
            Console.WriteLine($"{"Section",-40} {"Offset",10} {"Size",12} {"Elem",5} {"Count",9}  OK");
            foreach (var r in md.SectionReports.OrderBy(r => r.Offset))
                Console.WriteLine($"{r.Name,-40} 0x{r.Offset,8:X} {r.Size,12:N0} {r.ElementSize,5} {r.ElementCount,9:N0}  {(r.InBounds && r.Aligned ? "yes" : "NO")}");
            Console.WriteLine();
            Console.WriteLine("Assemblies:");
            foreach (var a in model.Assemblies.OrderByDescending(a => a.TypeCount))
                Console.WriteLine($"  {a.Name,-45} v{a.Version,-14} {a.TypeCount,6:N0} types");

            var n = pr.GetValue(types);
            var f = pr.GetValue(filter);
            if (n > 0 || f is not null)
            {
                Console.WriteLine();
                var selected = model.Types.Where(t => f is null || t.FullName.Contains(f, StringComparison.OrdinalIgnoreCase));
                foreach (var t in n > 0 ? selected.Take(n) : selected)
                {
                    Console.WriteLine($"[{t.ImageName}] {t.Kind} {t.FullName}{(t.GenericParameters.Count > 0 ? $"<{string.Join(", ", t.GenericParameters)}>" : "")}  token 0x{t.Token:X8}");
                    foreach (var fl in t.Fields) Console.WriteLine($"    field  {fl.Name}");
                    foreach (var p in t.Properties) Console.WriteLine($"    prop   {p.Name} {{ {(p.GetterName is null ? "" : "get; ")}{(p.SetterName is null ? "" : "set; ")}}}");
                    foreach (var m in t.Methods) Console.WriteLine($"    method {m.Access} {(m.IsStatic ? "static " : "")}{m.DisplaySignature}  token 0x{m.Token:X8} slot {(m.Slot == ushort.MaxValue ? "-" : m.Slot)}");
                }
            }
            return sink.HasErrors ? 1 : 0;
        }));
        return cmd;
    }

    public static Command Pe(Option<bool> verbose, Option<bool> json)
    {
        var path = new Argument<string>("path") { Description = "Game folder or GameAssembly.dll." };
        var cmd = new Command("pe", "Inspect GameAssembly.dll headers, sections, exports and compiler fingerprint.") { path };
        cmd.SetAction(pr => CliHost.Run(pr.GetValue(verbose), sink =>
        {
            var files = GameFolderLocator.Locate(pr.GetValue(path)!, sink);
            if (files.BinaryPath is null) return 2;
            if (!files.BinaryPath.EndsWith(".dll", StringComparison.OrdinalIgnoreCase))
            {
                sink.Error(DiagnosticCategory.Binary, DiagnosticCodes.BinaryFormatUnsupported, "Only Windows PE (GameAssembly.dll) is supported.", new() { File = files.BinaryPath });
                return 2;
            }
            using var pe = PeBinaryImage.Load(files.BinaryPath, sink);
            var exports = pe.GetExports();
            var imports = pe.GetImports();
            var cv = pe.GetCodeView();
            var rich = RichHeader.TryParse(pe.Data.Span);
            if (pr.GetValue(json))
            {
                CliHost.WriteJson(new CliPeOutput(pe.Headers, pe.Architecture, pe.Sections, cv, rich, imports,
                    exports.Count(e => e.Name?.StartsWith("il2cpp_") == true), exports.Count, pe.GetRuntimeFunctions().Count),
                    CliHost.JsonContext.CliPeOutput);
                return sink.HasErrors ? 1 : 0;
            }
            var h = pe.Headers;
            Console.WriteLine($"File        : {pe.Path}");
            Console.WriteLine($"Machine     : {h.Machine} ({pe.Architecture}, {(pe.Is64Bit ? "PE32+" : "PE32")})  image base 0x{h.ImageBase:X}");
            Console.WriteLine($"Linker      : {h.LinkerVersion}   timestamp 0x{h.TimeDateStamp:X8}   subsystem {h.Subsystem}");
            Console.WriteLine($"PDB         : {(cv is null ? "none" : $"{cv.PdbPath}  guid {cv.Guid} age {cv.Age}")}");
            Console.WriteLine($"Exports     : {exports.Count} ({exports.Count(e => e.Name?.StartsWith("il2cpp_") == true)} il2cpp_* API functions)");
            Console.WriteLine($"Functions   : {pe.GetRuntimeFunctions().Count:N0} (.pdata, chained fragments merged)");
            Console.WriteLine($"Imports     : {string.Join(", ", imports.Select(i => i.Name))}");
            Console.WriteLine();
            Console.WriteLine($"{"Section",-10} {"RVA",10} {"VSize",12} {"FileOff",10} {"RawSize",12}  Flags");
            foreach (var sec in pe.Sections)
                Console.WriteLine($"{sec.Name,-10} 0x{sec.Rva,8:X} {sec.VirtualSize,12:N0} 0x{sec.FileOffset,8:X} {sec.RawSize,12:N0}  {(sec.IsReadable ? "R" : "-")}{(sec.IsWritable ? "W" : "-")}{(sec.IsExecutable ? "X" : "-")}");
            if (rich is not null)
            {
                Console.WriteLine();
                Console.WriteLine($"Rich header (checksum {(rich.ChecksumValid ? "valid" : "INVALID")}):");
                foreach (var e in rich.Entries.OrderByDescending(e => e.Count))
                    Console.WriteLine($"  0x{e.ProductId:X4} build {e.BuildNumber,5} x{e.Count,6}  {e.ProductName,-34} {e.ToolsetGuess}");
                Console.WriteLine($"  => LTCG objects present: {rich.Entries.Any(e => e.IsLtcg)} (Unity 'Master' C++ configuration enables LTCG; 'Release' does not)");
            }
            return sink.HasErrors ? 1 : 0;
        }));
        return cmd;
    }

    public static Command Helpers(Option<bool> verbose, Option<bool> json)
    {
        var path = new Argument<string>("folder-path");
        var unclassified = new Option<int>("--unclassified") { Description = "Also list the N most-called unclassified targets with raw statistics.", DefaultValueFactory = _ => 0 };
        var binOv = BinaryOverrideOptions.Create();
        var signatures = new Option<string?>("--signatures") { Description = "User-generated helper signature library (generate-signatures output)." };
        var signaturesClosest = new Option<bool>("--signatures-closest") { Description = "Explicit closest-Unity-version signature fallback (stated, never silent)." };
        var cmd = new Command("helpers", "Identify IL2CPP runtime helpers (write barrier, object_new, casts, raise…) and show the evidence.") { path, unclassified, signatures, signaturesClosest };
        binOv.AddTo(cmd);
        cmd.SetAction(pr => CliHost.Run(pr.GetValue(verbose), sink =>
        {
            if (!binOv.TryParse(pr, out var isDump, out var imgBase, out var arch, out var codeReg, out var metaReg, out var parseErr))
            { Console.Error.WriteLine(parseErr); return 2; }
            using var ws = CliHost.Load(pr.GetValue(path)!, sink, substituteBcl: true,
                isMemoryDump: isDump, imageBaseOverride: imgBase, archOverride: arch, codeRegVa: codeReg, metaRegVa: metaReg,
                signaturesPath: pr.GetValue(signatures), signaturesClosest: pr.GetValue(signaturesClosest));
            var map = ws.RuntimeHelpers;
            if (map is null)
            {
                // Native code exists; the x64 helper-discovery stack does not apply to this
                // architecture. Report what identification surface does exist instead of
                // claiming there is no native code.
                if (ws.Binary is null) { Console.Error.WriteLine("No native code available."); return 2; }
                var binArch = ws.Binary.Architecture;
                var symbols = ws.Binary.GetSymbols();
                if (pr.GetValue(json))
                {
                    CliHost.WriteJson(symbols.Select(s => new CliHelperEntry($"0x{s.Rva:X}", Core.Lifting.Runtime.RuntimeHelperKind.Unknown, 0, s.Name)).ToList(),
                        CliHost.JsonContext.ListCliHelperEntry);
                    return 0;
                }
                Console.WriteLine($"Architecture: {binArch}. x64 helper discovery is not applicable; " +
                    (binArch == CpuArchitecture.Arm64
                        ? "the ARM64 lifter classifies helpers by body shape and symbol name " +
                          "(NoReturn, WriteBarrier, ClassInit, ObjectNew, ArrayCheck, Unbox, MathfRoundToInt, Vector3Distance)."
                        : "helper classification for this architecture is body-shape based in its lifter."));
                Console.WriteLine($"Named symbols (exports + PLT imports): {symbols.Count:N0}");
                foreach (var s in symbols.OrderBy(s => s.Name, StringComparer.Ordinal))
                    Console.WriteLine($"sub_{s.Rva:X8}  {s.Name}");
                if (ws.Arm64TraitCensus() is { } trait)
                {
                    Console.WriteLine();
                    Console.WriteLine($"Trait census ({Core.Lifting.Arm64.Arm64TraitCensus.RuleSetVersion}, census-only, no emission change): " +
                        $"{trait.Candidates.Count(c => !c.Ambiguous)} candidate(s) in {trait.CandidateKinds} kind(s), " +
                        $"{trait.Candidates.Count(c => c.Ambiguous)} ambiguous (declined), " +
                        $"{trait.CandidateSites:N0}/{trait.TotalSites:N0} call sites candidate-covered; " +
                        $"anchor cross-check {trait.AnchorChecked} checked, {trait.WrongRole} wrong-role.");
                    foreach (var c in trait.Candidates)
                        Console.WriteLine($"sub_{c.Va - ws.Binary.ImageBase:X8}  {c.Kind,-16} {c.Sites,6} sites  " +
                            $"{(c.AnchorConflict ? "anchor-conflict: " : c.Ambiguous ? "ambiguous: " : c.Singleton ? "singleton: " : "family: ")}{c.Evidence}");
                    var candidateVas = trait.Candidates.Select(c => c.Va).ToHashSet();
                    Console.WriteLine("Top non-candidate targets (trait raw counts):");
                    foreach (var (va, s) in trait.Stats.Where(kv => !candidateVas.Contains(kv.Key))
                                 .OrderByDescending(kv => kv.Value.Sites).Take(15))
                        Console.WriteLine($"sub_{va - ws.Binary.ImageBase:X8}  {s.Sites,6} sites  store {s.StoreBefore} x0glob {s.X0FromGlobalLoad} " +
                            $"x0addr {s.X0GlobalAddress} x0load {s.X0FromLoad} x1glob {s.X1FromGlobalLoad} x1set {s.X1SetBefore} guard {s.GuardBranch} trap {s.FollowedByTrap} " +
                            $"resUsed {s.ResultUsedAfter} resDisc {s.ResultDiscarded} fp {s.FpArgBefore}");
                }
                return 0;
            }
            var rows = map.Helpers.OrderBy(h => h.Kind).ThenByDescending(h => h.CallSites).ToList();
            if (pr.GetValue(json))
            {
                CliHost.WriteJson(rows.Select(h => new CliHelperEntry($"0x{h.Va - ws.Binary!.ImageBase:X}", h.Kind, h.CallSites, h.Evidence)).ToList(),
                    CliHost.JsonContext.ListCliHelperEntry);
                return 0;
            }
            foreach (var h in rows) Console.WriteLine($"sub_{h.Va - ws.Binary!.ImageBase:X8}  {h.Kind,-16} {h.CallSites,6} sites  {h.Evidence}");
            var discovery = map.Discovery.Values;
            var identifiedSites = discovery.Where(d => d.Status == Core.Lifting.Runtime.HelperDiscoveryStatus.Identified).Sum(d => (long)d.CallSites);
            var totalSites = discovery.Sum(d => (long)d.CallSites);
            Console.WriteLine($"Discovery: {discovery.Count(d => d.Status == Core.Lifting.Runtime.HelperDiscoveryStatus.Identified)} identified, " +
                $"{discovery.Count(d => d.Status == Core.Lifting.Runtime.HelperDiscoveryStatus.Ambiguous)} ambiguous, " +
                $"{discovery.Count(d => d.Status == Core.Lifting.Runtime.HelperDiscoveryStatus.InsufficientEvidence)} insufficient-evidence; " +
                $"{identifiedSites:N0}/{totalSites:N0} call sites role-identified ({(totalSites == 0 ? 0 : 100.0 * identifiedSites / totalSites):F1}%)");
            if (pr.GetValue(signatures) is not null)
                Console.WriteLine($"Signatures: {map.SignatureIdentified} identified, {map.SignatureAmbiguous} ambiguous (declined), {map.SignatureNoMatch} no match");
            if (pr.GetValue(unclassified) is var n and > 0)
            {
                Console.WriteLine($"\n{"target",-13} {"sites",6} {"wbar",6} {"int3",6} {"rcxSet",6} {"rdxTI",6} {"leaUse",6} {"raxUse",6} {"deref",6} {"rdx0",6} {"r8c",6} {"leaStk",6} {"gNull",6} {"gBnd",6} {"alloc",6} {"icall",6} {"slotA",6}  top next call");
                foreach (var (va, s) in map.Stats.Where(k => map.KindOf(k.Key) == Core.Lifting.Runtime.RuntimeHelperKind.Unknown).OrderByDescending(k => k.Value.Sites).Take(n))
                {
                    var next = s.NextCalls.OrderByDescending(x => x.Value).FirstOrDefault();
                    Console.WriteLine($"sub_{va - ws.Binary!.ImageBase:X8} {s.Sites,6} {s.WriteBarrierShape,6} {s.FollowedByInt3,6} {s.RcxSetJustBefore,6} {s.RdxFromTypeInfo,6} {s.RcxLeaUsage,6} {s.RaxUsedAfter,6} {s.ResultDerefAfter,6} {s.RdxConstZero,6} {s.R8Const,6} {s.RcxLeaStackWindow,6} {s.GuardNullThrow,6} {s.GuardBoundsThrow,6} {s.AllocatorPattern,6} {s.IcallResolverPattern,6} {s.SlotAddressArg,6}  " +
                        (next.Key == 0 ? "-" : $"sub_{next.Key - ws.Binary.ImageBase:X} x{next.Value}") +
                        $"  {map.DiscoveryOf(va)?.Describe() ?? "no discovery record"}");
                }
            }
            ShapeCounters.DumpToStderr();
            return 0;
        }));
        return cmd;
    }

    public static Command Disasm(Option<bool> verbose, Option<bool> json)
    {
        var path = new Argument<string>("folder-path");
        var type = new Option<string?>("--type") { Description = "Type to disassemble (required unless --rva is used)." };
        var method = new Option<string?>("--method");
        var rva = new Option<string?>("--rva") { Description = "Disassemble code starting at this RVA instead of a method (runtime helpers have no metadata method)." };
        var binOv = BinaryOverrideOptions.Create();
        var cmd = new Command("disasm", "Annotated x86-64 disassembly of a method, a type, or code at an RVA.") { path, type, method, rva };
        binOv.AddTo(cmd);
        cmd.SetAction(pr => CliHost.Run(pr.GetValue(verbose), sink =>
        {
            if (!binOv.TryParse(pr, out var isDump, out var imgBase, out var arch, out var codeReg, out var metaReg, out var parseErr))
            { Console.Error.WriteLine(parseErr); return 2; }
            using var ws = CliHost.Load(pr.GetValue(path)!, sink, substituteBcl: true,
                isMemoryDump: isDump, imageBaseOverride: imgBase, archOverride: arch, codeRegVa: codeReg, metaRegVa: metaReg);
            if (pr.GetValue(rva) is { Length: > 0 } rvaText)
            {
                if (ws.Binary is null || !TryParseRva(rvaText, out var rvaValue)) { Console.Error.WriteLine($"Cannot parse RVA '{rvaText}'."); return 2; }
                var va = ws.Binary.ImageBase + rvaValue;
                Console.WriteLine($"; ===== RVA 0x{rvaValue:X}");
                Console.WriteLine(ws.DisassembleVa(va) ?? "; no code at this RVA");
                return 0;
            }
            if (pr.GetValue(type) is not { Length: > 0 } typeName) { Console.Error.WriteLine("Pass --type or --rva."); return 2; }
            if (!CliHost.TryResolve(ws, typeName, pr.GetValue(method), out var t, out var methods)) return 2;
            foreach (var m in methods.Count > 0 ? methods : t.Methods)
            {
                Console.WriteLine($"; ===== {t.FullName}::{m.DisplaySignature}  RVA 0x{ws.GetMethodRva(m):X}");
                Console.WriteLine(ws.DisassembleMethod(m) ?? "; no native code");
            }
            return 0;
        }));
        return cmd;
    }

    private static bool TryParseRva(string text, out ulong rva) =>
        ulong.TryParse(text.StartsWith("0x", StringComparison.OrdinalIgnoreCase) ? text[2..] : text,
            System.Globalization.NumberStyles.HexNumber, System.Globalization.CultureInfo.InvariantCulture, out rva);
}
