using System.Text;
using System.Text.Json;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.CodeGen;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Workspace;

public sealed record ScriptMethodEntry(ulong Address, string Name, string Signature, string TypeSignature = "");
public sealed record ScriptStringEntry(ulong Address, string Value);
public sealed record ScriptMetadataEntry(ulong Address, string Name, string Signature = "");
public sealed record ScriptMetadataMethodEntry(ulong Address, string Name, ulong MethodAddress);
public sealed record Il2CppScriptJson(
    IReadOnlyList<ScriptMethodEntry> ScriptMethod,
    IReadOnlyList<ScriptStringEntry> ScriptString,
    IReadOnlyList<ScriptMetadataEntry> ScriptMetadata,
    IReadOnlyList<ScriptMetadataMethodEntry> ScriptMetadataMethod,
    IReadOnlyList<ulong> Addresses);
public sealed record StringLiteralJsonEntry(string value, string address);

public sealed record ScriptExportSummary(
    string OutputDirectory,
    string? IdaScriptPath,
    string? GhidraScriptPath,
    int MethodCount,
    int StringLiteralCount,
    int MetadataSymbolCount,
    int TypeCommentCount,
    string? HeaderPath = null,
    string? ScriptJsonPath = null,
    string? StringLiteralJsonPath = null,
    int StructCount = 0);

/// <summary>
/// Clean-room MIT exporter generating IDA Pro (<c>ida_il2cpp.py</c>), Ghidra (<c>ghidra_il2cpp.py</c>),
/// C header (<c>il2cpp.h</c>), and Il2CppDumper-compatible JSON sidecars (<c>script.json</c>, <c>stringliteral.json</c>).
/// </summary>
public static class AnnotationScriptExporter
{
    private sealed record MethodEntry(ulong Rva, string SymbolName, string Comment, string TypeSignature, string CSignature);
    private sealed record LabelEntry(ulong Rva, string SymbolName, string Comment, bool IsTypeComment, MetadataUsageKind Kind = MetadataUsageKind.Invalid, int Index = -1, string CType = "");

    public static ScriptExportSummary Export(
        Il2CppWorkspace ws,
        string outputDir,
        bool exportIda = true,
        bool exportGhidra = true,
        bool exportHeader = true,
        bool exportJsonSidecars = true)
    {
        ArgumentNullException.ThrowIfNull(ws);
        ArgumentException.ThrowIfNullOrWhiteSpace(outputDir);
        Directory.CreateDirectory(outputDir);

        var (methods, strings, metadataSyms, typeCommentCount) = CollectEntries(ws);

        string? idaPath = null;
        string? ghidraPath = null;
        string? headerPath = null;
        string? scriptJsonPath = null;
        string? stringLiteralJsonPath = null;
        var structCount = 0;

        if (exportIda)
        {
            idaPath = Path.Combine(outputDir, "ida_il2cpp.py");
            File.WriteAllText(idaPath, GenerateIdaScript(ws, methods, strings, metadataSyms), new UTF8Encoding(encoderShouldEmitUTF8Identifier: false));
            ws.Sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.ExportCompleted,
                $"IDA Pro annotation script written: {idaPath} ({methods.Count:N0} methods, {strings.Count:N0} strings).",
                new() { File = idaPath });
        }

        if (exportGhidra)
        {
            ghidraPath = Path.Combine(outputDir, "ghidra_il2cpp.py");
            File.WriteAllText(ghidraPath, GenerateGhidraScript(ws, methods, strings, metadataSyms), new UTF8Encoding(encoderShouldEmitUTF8Identifier: false));
            ws.Sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.ExportCompleted,
                $"Ghidra annotation script written: {ghidraPath} ({methods.Count:N0} methods, {strings.Count:N0} strings).",
                new() { File = ghidraPath });
        }

        if (exportHeader)
        {
            headerPath = Path.Combine(outputDir, "il2cpp.h");
            var header = Il2CppHeaderGenerator.Generate(ws);
            structCount = header.StructCount;
            File.WriteAllText(headerPath, header.Content, new UTF8Encoding(encoderShouldEmitUTF8Identifier: false));
            ws.Sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.ExportCompleted,
                $"C header written: {headerPath} ({header.TypeCount:N0} types, {header.StructCount:N0} structs).",
                new() { File = headerPath });
        }

        if (exportJsonSidecars)
        {
            scriptJsonPath = Path.Combine(outputDir, "script.json");
            var scriptJson = BuildScriptJson(ws, methods, strings, metadataSyms);
            File.WriteAllText(scriptJsonPath, JsonSerializer.Serialize(scriptJson, WorkspaceSerializer.JsonContext.Il2CppScriptJson),
                new UTF8Encoding(encoderShouldEmitUTF8Identifier: false));

            stringLiteralJsonPath = Path.Combine(outputDir, "stringliteral.json");
            var litEntries = BuildStringLiteralJson(ws, strings);
            File.WriteAllText(stringLiteralJsonPath, JsonSerializer.Serialize(litEntries, WorkspaceSerializer.JsonContext.ListStringLiteralJsonEntry),
                new UTF8Encoding(encoderShouldEmitUTF8Identifier: false));

            ws.Sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.ExportCompleted,
                $"JSON sidecars written: script.json, stringliteral.json ({litEntries.Count:N0} string literals).",
                new() { File = outputDir });
        }

        return new ScriptExportSummary(
            outputDir,
            idaPath,
            ghidraPath,
            methods.Count,
            strings.Count,
            metadataSyms.Count,
            typeCommentCount,
            headerPath,
            scriptJsonPath,
            stringLiteralJsonPath,
            structCount);
    }

    private static Il2CppScriptJson BuildScriptJson(
        Il2CppWorkspace ws,
        IReadOnlyList<MethodEntry> methods,
        IReadOnlyList<LabelEntry> strings,
        IReadOnlyList<LabelEntry> metadataSyms)
    {
        var map = ws.AddressMap;
        var imageBase = ws.Registration?.Reader.ImageBase ?? 0UL;
        var scriptMethods = new List<ScriptMethodEntry>(methods.Count);
        var addrs = new SortedSet<ulong>();
        foreach (var m in methods)
        {
            scriptMethods.Add(new ScriptMethodEntry(m.Rva, m.SymbolName, m.CSignature, m.TypeSignature));
            addrs.Add(m.Rva);
        }

        var scriptStrings = new List<ScriptStringEntry>(strings.Count);
        foreach (var s in strings)
        {
            var fullVal = s.Index >= 0 && s.Index < ws.Metadata.StringLiterals.Length
                ? ws.Metadata.GetStringLiteral(s.Index)
                : s.Comment;
            scriptStrings.Add(new ScriptStringEntry(s.Rva, fullVal));
        }

        var scriptMeta = new List<ScriptMetadataEntry>(metadataSyms.Count);
        var scriptMetaMethods = new List<ScriptMetadataMethodEntry>();
        foreach (var md in metadataSyms)
        {
            if (md.Kind is MetadataUsageKind.MethodDef or MetadataUsageKind.MethodRef && map is not null)
            {
                var methodVa = md.Kind == MetadataUsageKind.MethodDef
                    ? map.GetMethodVa(md.Index)
                    : 0UL;
                var methodRva = methodVa >= imageBase && methodVa != 0 ? methodVa - imageBase : 0UL;
                scriptMetaMethods.Add(new ScriptMetadataMethodEntry(md.Rva, md.SymbolName, methodRva));
            }
            else
            {
                scriptMeta.Add(new ScriptMetadataEntry(md.Rva, md.SymbolName, md.CType));
            }
        }

        return new Il2CppScriptJson(scriptMethods, scriptStrings, scriptMeta, scriptMetaMethods, [.. addrs]);
    }

    private static List<StringLiteralJsonEntry> BuildStringLiteralJson(Il2CppWorkspace ws, IReadOnlyList<LabelEntry> strings)
    {
        var list = new List<StringLiteralJsonEntry>(strings.Count);
        foreach (var s in strings)
        {
            var fullVal = s.Index >= 0 && s.Index < ws.Metadata.StringLiterals.Length
                ? ws.Metadata.GetStringLiteral(s.Index)
                : s.Comment;
            list.Add(new StringLiteralJsonEntry(fullVal, $"0x{s.Rva:X}"));
        }
        return list;
    }

    private static (List<MethodEntry> Methods, List<LabelEntry> Strings, List<LabelEntry> MetadataSyms, int TypeCommentCount)
        CollectEntries(Il2CppWorkspace ws)
    {
        var md = ws.Metadata;
        var model = ws.Model;
        var names = ws.Names;
        var reg = ws.Registration;
        var map = ws.AddressMap;
        var imageBase = reg?.Reader.ImageBase ?? 0;
        var typeNames = Il2CppHeaderGenerator.BuildTypeNameMap(ws);

        var methodLookup = new Dictionary<int, (TypeModel Type, MethodModel Method)>();
        foreach (var t in model.Types)
            foreach (var m in t.Methods)
                methodLookup[m.Index] = (t, m);

        var usedNames = new HashSet<string>(StringComparer.Ordinal);
        string UniqueName(string raw, ulong rva)
        {
            var baseName = SanitizeIdentifier(raw);
            if (usedNames.Add(baseName)) return baseName;
            var suffixed = $"{baseName}_{rva:X}";
            if (usedNames.Add(suffixed)) return suffixed;
            for (var n = 2; ; n++)
            {
                var numbered = $"{suffixed}_{n}";
                if (usedNames.Add(numbered)) return numbered;
            }
        }

        // 1. Group methods by RVA
        var groupedMethods = new SortedDictionary<ulong, List<(string RawName, string Sig, uint Token, bool IsGeneric, TypeModel? DeclType, MethodModel? Method)>>();
        if (map is not null)
        {
            for (var ti = 0; ti < model.Types.Count; ti++)
            {
                var t = model.Types[ti];
                foreach (var m in t.Methods)
                {
                    var va = map.GetMethodVa(m.Index);
                    if (va == 0 || va < imageBase) continue;
                    var rva = va - imageBase;
                    if (!groupedMethods.TryGetValue(rva, out var list))
                        groupedMethods[rva] = list = [];
                    list.Add(($"{t.Name}_{m.Name}", FormatMethodSignature(t, m, names), m.Token, false, t, m));
                }
            }

            foreach (var sym in map.Symbols.Values)
            {
                if (sym.Va < imageBase) continue;
                var rva = sym.Va - imageBase;
                if (groupedMethods.ContainsKey(rva)) continue;
                var mToken = (uint)sym.MethodIndex < (uint)md.Methods.Length ? md.Methods[sym.MethodIndex].Token : 0u;
                var hasModel = methodLookup.TryGetValue(sym.MethodIndex, out var mm);
                groupedMethods[rva] = [(sym.DisplayName, sym.DisplayName, mToken, sym.MethodSpecIndex >= 0, hasModel ? mm.Type : null, hasModel ? mm.Method : null)];
            }
        }

        var methodEntries = new List<MethodEntry>(groupedMethods.Count);
        foreach (var (rva, list) in groupedMethods)
        {
            var primary = list[0];
            var symName = UniqueName(primary.RawName, rva);
            var sb = new StringBuilder();
            sb.Append(primary.Sig);
            if (primary.Token != 0)
                sb.Append($" [token 0x{primary.Token:X8}]");
            if (list.Count > 1)
            {
                sb.Append($" (+{list.Count - 1} folded: ");
                sb.Append(string.Join(", ", list.Skip(1).Take(4).Select(x => x.Sig)));
                if (list.Count > 5) sb.Append(", ...");
                sb.Append(')');
            }
            var cSig = primary.DeclType is not null && primary.Method is not null
                ? Il2CppHeaderGenerator.FormatMethodCSignature(primary.DeclType, primary.Method, symName, reg, names, model, typeNames)
                : $"void {symName}(const MethodInfo* method);";
            methodEntries.Add(new MethodEntry(rva, symName, sb.ToString(), primary.Sig, cSig));
        }

        // 2. String literals & metadata usages + type layout comments
        var stringEntries = new List<LabelEntry>();
        var metaEntries = new List<LabelEntry>();
        var typeCommentCount = 0;

        if (reg is not null)
        {
            foreach (var (va, u) in reg.MetadataUsages.OrderBy(kv => kv.Key))
            {
                if (va < imageBase) continue;
                var rva = va - imageBase;

                if (u.Kind == MetadataUsageKind.StringLiteral)
                {
                    var val = md.GetStringLiteral(u.Index);
                    var preview = val.Length > 160 ? val[..160] + "..." : val;
                    var symName = UniqueName($"StringLiteral_{u.Index}", rva);
                    stringEntries.Add(new LabelEntry(rva, symName, $"\"{preview}\"", false, u.Kind, u.Index, "Il2CppString*"));
                    continue;
                }

                var desc = ws.Symbolizer?.DescribeUsage(u) ?? $"{u.Kind}_{u.Index}";
                var label = UniqueName(desc, rva);
                if (u.Kind == MetadataUsageKind.TypeInfo
                    && reg.TryGetType(u.Index, out var tr)
                    && names.ResolveTypeDefIndex(tr) is var td
                    && (uint)td < (uint)model.Types.Count)
                {
                    var typeComment = BuildTypeComment(model.Types[td], reg, names);
                    var cType = Il2CppHeaderGenerator.FormatMetadataGlobalCType(u.Kind, td, typeNames);
                    metaEntries.Add(new LabelEntry(rva, label, typeComment, true, u.Kind, u.Index, cType));
                    typeCommentCount++;
                }
                else
                {
                    var cType = Il2CppHeaderGenerator.FormatMetadataGlobalCType(u.Kind, -1, typeNames);
                    metaEntries.Add(new LabelEntry(rva, label, desc, false, u.Kind, u.Index, cType));
                }
            }
        }

        return (methodEntries, stringEntries, metaEntries, typeCommentCount);
    }

    private static string BuildTypeComment(TypeModel t, Il2CppRegistration reg, TypeNameService names)
    {
        var sb = new StringBuilder();
        var size = reg.GetInstanceSize(t.Index);
        sb.Append($"{descKind(t)} {t.FullName}");
        if (size > 0) sb.Append($" (size 0x{size:X})");
        const int maxFields = 24;
        var shown = 0;
        for (var i = 0; i < t.Fields.Count && shown < maxFields; i++)
        {
            var f = t.Fields[i];
            var off = reg.GetFieldOffset(t.Index, i);
            var isStat = reg.TryGetType(f.TypeIndex, out var ft) && (ft.Attrs & 0x10) != 0;
            var offStr = off >= 0 ? $"0x{off:X}" : "?";
            sb.Append($"\n  {(isStat ? "[static] " : "+")}{offStr} {names.CSharpName(f.TypeIndex)} {f.Name}");
            shown++;
        }
        if (t.Fields.Count > maxFields)
            sb.Append($"\n  ... ({t.Fields.Count - maxFields} more fields)");
        return sb.ToString();

        static string descKind(TypeModel tm) => tm.Kind;
    }

    private static string FormatMethodSignature(TypeModel t, MethodModel m, TypeNameService names)
    {
        var ret = names.CSharpName(m.ReturnTypeIndex);
        var parms = new string[m.ParameterTypeIndices.Count];
        for (var i = 0; i < m.ParameterTypeIndices.Count; i++)
        {
            var pt = names.CSharpName(m.ParameterTypeIndices[i]);
            var pn = i < m.ParameterNames.Count ? m.ParameterNames[i] : $"arg{i}";
            parms[i] = $"{pt} {pn}";
        }
        var gp = m.GenericParameters.Count > 0 ? $"<{string.Join(", ", m.GenericParameters)}>" : "";
        return $"{ret} {t.FullName}::{m.Name}{gp}({string.Join(", ", parms)})";
    }

    private static string GenerateIdaScript(
        Il2CppWorkspace ws,
        IReadOnlyList<MethodEntry> methods,
        IReadOnlyList<LabelEntry> strings,
        IReadOnlyList<LabelEntry> metadataSyms)
    {
        var sb = new StringBuilder(Math.Max(4096, methods.Count * 96));
        sb.AppendLine("# -*- coding: utf-8 -*-");
        sb.AppendLine("# Generated by Il2CppStudio (MIT License)");
        sb.AppendLine($"# Target: {SanitizeCommentLine(ws.ModeLabel)}  Unity: {SanitizeCommentLine(ws.Environment.UnityVersion ?? "unknown")}");
        sb.AppendLine($"# Methods: {methods.Count}, String Literals: {strings.Count}, Metadata Symbols: {metadataSyms.Count}");
        sb.AppendLine();
        sb.AppendLine("import idaapi");
        sb.AppendLine("import ida_auto");
        sb.AppendLine("import ida_funcs");
        sb.AppendLine("import ida_name");
        sb.AppendLine("import idc");
        sb.AppendLine("try:");
        sb.AppendLine("    import ida_typeinf");
        sb.AppendLine("except ImportError:");
        sb.AppendLine("    ida_typeinf = None");
        sb.AppendLine();
        sb.AppendLine("METHODS = [");
        foreach (var m in methods)
            sb.AppendLine($"    (0x{m.Rva:X}, {PyStr(m.SymbolName)}, {PyStr(m.Comment)}, {PyStr(m.CSignature)}),");
        sb.AppendLine("]");
        sb.AppendLine();
        sb.AppendLine("STRINGS = [");
        foreach (var s in strings)
            sb.AppendLine($"    (0x{s.Rva:X}, {PyStr(s.SymbolName)}, {PyStr(s.Comment)}, {PyStr(s.CType)}),");
        sb.AppendLine("]");
        sb.AppendLine();
        sb.AppendLine("METADATA = [");
        foreach (var md in metadataSyms)
            sb.AppendLine($"    (0x{md.Rva:X}, {PyStr(md.SymbolName)}, {PyStr(md.Comment)}, {PyStr(md.CType)}),");
        sb.AppendLine("]");
        sb.AppendLine();
        sb.AppendLine("def _set_name(ea, name):");
        sb.AppendLine("    flags = getattr(ida_name, \"SN_NOWARN\", 0) | getattr(ida_name, \"SN_NOCHECK\", 0)");
        sb.AppendLine("    if not ida_name.set_name(ea, name, flags):");
        sb.AppendLine("        ida_name.set_name(ea, name, flags | getattr(ida_name, \"SN_FORCE\", 0))");
        sb.AppendLine();
        sb.AppendLine("def _has_il2cpp_types():");
        sb.AppendLine("    if ida_typeinf is not None:");
        sb.AppendLine("        try:");
        sb.AppendLine("            tif = ida_typeinf.tinfo_t()");
        sb.AppendLine("            if tif.get_named_type(None, \"Il2CppObject\"):");
        sb.AppendLine("                return True");
        sb.AppendLine("        except Exception:");
        sb.AppendLine("            pass");
        sb.AppendLine("    return False");
        sb.AppendLine();
        sb.AppendLine("def _apply_signature(ea, c_sig):");
        sb.AppendLine("    try:");
        sb.AppendLine("        if idc.SetType(ea, c_sig):");
        sb.AppendLine("            return True");
        sb.AppendLine("    except Exception:");
        sb.AppendLine("        pass");
        sb.AppendLine("    if ida_typeinf is not None:");
        sb.AppendLine("        try:");
        sb.AppendLine("            if ida_typeinf.apply_cdecl(None, ea, c_sig, getattr(ida_typeinf, \"PT_SIL\", 1)):");
        sb.AppendLine("                return True");
        sb.AppendLine("        except Exception:");
        sb.AppendLine("            pass");
        sb.AppendLine("    return False");
        sb.AppendLine();
        sb.AppendLine("def _apply_global_type(ea, name, c_type):");
        sb.AppendLine("    return _apply_signature(ea, \"%s %s;\" % (c_type, name))");
        sb.AppendLine();
        sb.AppendLine("def main():");
        sb.AppendLine("    image_base = idaapi.get_imagebase()");
        sb.AppendLine("    has_types = _has_il2cpp_types()");
        sb.AppendLine("    if not has_types:");
        sb.AppendLine("        print(\"[Il2CppStudio] Hint: Parse il2cpp.h first (File -> Load file -> Parse C header file...) to auto-apply function signatures and global types; falling back to names and comments.\")");
        sb.AppendLine("    named = 0");
        sb.AppendLine("    typed_fns = 0");
        sb.AppendLine("    typed_globals = 0");
        sb.AppendLine("    for rva, name, comment, c_sig in METHODS:");
        sb.AppendLine("        ea = image_base + rva");
        sb.AppendLine("        if ida_funcs.get_func(ea) is None:");
        sb.AppendLine("            ida_funcs.add_func(ea)");
        sb.AppendLine("        _set_name(ea, name)");
        sb.AppendLine("        fn = ida_funcs.get_func(ea)");
        sb.AppendLine("        if fn is not None:");
        sb.AppendLine("            ida_funcs.set_func_cmt(fn, comment, True)");
        sb.AppendLine("        else:");
        sb.AppendLine("            idc.set_cmt(ea, comment, 1)");
        sb.AppendLine("        if has_types and c_sig and _apply_signature(ea, c_sig):");
        sb.AppendLine("            typed_fns += 1");
        sb.AppendLine("        named += 1");
        sb.AppendLine("    for rva, name, comment, c_type in STRINGS:");
        sb.AppendLine("        ea = image_base + rva");
        sb.AppendLine("        _set_name(ea, name)");
        sb.AppendLine("        idc.set_cmt(ea, comment, 1)");
        sb.AppendLine("        if has_types and c_type and _apply_global_type(ea, name, c_type):");
        sb.AppendLine("            typed_globals += 1");
        sb.AppendLine("    for rva, name, comment, c_type in METADATA:");
        sb.AppendLine("        ea = image_base + rva");
        sb.AppendLine("        _set_name(ea, name)");
        sb.AppendLine("        idc.set_cmt(ea, comment, 1)");
        sb.AppendLine("        if has_types and c_type and _apply_global_type(ea, name, c_type):");
        sb.AppendLine("            typed_globals += 1");
        sb.AppendLine("    ida_auto.auto_wait()");
        sb.AppendLine("    print(\"[Il2CppStudio] Annotated %d methods (%d typed), %d strings, %d metadata symbols (%d globals typed).\" % (named, typed_fns, len(STRINGS), len(METADATA), typed_globals))");
        sb.AppendLine();
        sb.AppendLine("if __name__ == \"__main__\":");
        sb.AppendLine("    main()");
        return sb.ToString();
    }

    private static string GenerateGhidraScript(
        Il2CppWorkspace ws,
        IReadOnlyList<MethodEntry> methods,
        IReadOnlyList<LabelEntry> strings,
        IReadOnlyList<LabelEntry> metadataSyms)
    {
        var sb = new StringBuilder(Math.Max(4096, methods.Count * 96));
        sb.AppendLine("# -*- coding: utf-8 -*-");
        sb.AppendLine("# Annotate IL2CPP methods, string literals, and metadata types");
        sb.AppendLine("# @author Il2CppStudio (MIT License)");
        sb.AppendLine("# @category Il2CppStudio");
        sb.AppendLine("# @menupath Tools.Il2CppStudio.Apply Annotations");
        sb.AppendLine($"# Target: {SanitizeCommentLine(ws.ModeLabel)}  Unity: {SanitizeCommentLine(ws.Environment.UnityVersion ?? "unknown")}");
        sb.AppendLine();
        sb.AppendLine("from __future__ import print_function");
        sb.AppendLine("from ghidra.app.util.cparser.C import CParserUtils");
        sb.AppendLine("from ghidra.app.cmd.function import ApplyFunctionSignatureCmd");
        sb.AppendLine("from ghidra.program.model.symbol import SourceType");
        sb.AppendLine("from ghidra.program.model.data import DataUtilities, PointerDataType");
        sb.AppendLine();
        sb.AppendLine("METHODS = [");
        foreach (var m in methods)
            sb.AppendLine($"    (0x{m.Rva:X}, {PyStr(m.SymbolName)}, {PyStr(m.Comment)}, {PyStr(m.CSignature)}),");
        sb.AppendLine("]");
        sb.AppendLine();
        sb.AppendLine("STRINGS = [");
        foreach (var s in strings)
            sb.AppendLine($"    (0x{s.Rva:X}, {PyStr(s.SymbolName)}, {PyStr(s.Comment)}, {PyStr(s.CType)}),");
        sb.AppendLine("]");
        sb.AppendLine();
        sb.AppendLine("METADATA = [");
        foreach (var md in metadataSyms)
            sb.AppendLine($"    (0x{md.Rva:X}, {PyStr(md.SymbolName)}, {PyStr(md.Comment)}, {PyStr(md.CType)}),");
        sb.AppendLine("]");
        sb.AppendLine();
        sb.AppendLine("def _resolve_type(dtm, c_type):");
        sb.AppendLine("    if not c_type:");
        sb.AppendLine("        return None");
        sb.AppendLine("    t = c_type.strip()");
        sb.AppendLine("    ptr_depth = 0");
        sb.AppendLine("    while t.endswith(\"*\"):");
        sb.AppendLine("        ptr_depth += 1");
        sb.AppendLine("        t = t[:-1].strip()");
        sb.AppendLine("    if not t:");
        sb.AppendLine("        return None");
        sb.AppendLine("    matches = getDataTypes(t)");
        sb.AppendLine("    if not matches:");
        sb.AppendLine("        return None");
        sb.AppendLine("    dt = matches[0]");
        sb.AppendLine("    for _ in range(ptr_depth):");
        sb.AppendLine("        dt = PointerDataType(dt)");
        sb.AppendLine("    return dt");
        sb.AppendLine();
        sb.AppendLine("def _apply_global_type(dtm, addr, c_type):");
        sb.AppendLine("    try:");
        sb.AppendLine("        dt = _resolve_type(dtm, c_type)");
        sb.AppendLine("        if dt is None:");
        sb.AppendLine("            return False");
        sb.AppendLine("        DataUtilities.createData(currentProgram, addr, dt, -1, False, DataUtilities.ClearDataMode.CLEAR_ALL_CONFLICT_DATA)");
        sb.AppendLine("        return True");
        sb.AppendLine("    except Exception:");
        sb.AppendLine("        return False");
        sb.AppendLine();
        sb.AppendLine("def run():");
        sb.AppendLine("    image_base = currentProgram.getImageBase()");
        sb.AppendLine("    dtm = currentProgram.getDataTypeManager()");
        sb.AppendLine("    has_il2cpp_types = len(getDataTypes(\"Il2CppObject\")) > 0");
        sb.AppendLine("    if not has_il2cpp_types:");
        sb.AppendLine("        print(\"[Il2CppStudio] Hint: Parse il2cpp.h first (File -> Parse C Source...) to auto-apply function signatures and global types; falling back to names and comments.\")");
        sb.AppendLine("    fn_count = 0");
        sb.AppendLine("    sig_count = 0");
        sb.AppendLine("    typed_globals = 0");
        sb.AppendLine("    for rva, name, comment, c_sig in METHODS:");
        sb.AppendLine("        addr = image_base.add(rva)");
        sb.AppendLine("        try:");
        sb.AppendLine("            fn = getFunctionAt(addr)");
        sb.AppendLine("            if fn is None:");
        sb.AppendLine("                fn = createFunction(addr, name)");
        sb.AppendLine("            if fn is not None:");
        sb.AppendLine("                fn.setName(name, SourceType.USER_DEFINED)");
        sb.AppendLine("            else:");
        sb.AppendLine("                createLabel(addr, name, True)");
        sb.AppendLine("            setPlateComment(addr, comment)");
        sb.AppendLine("            if has_il2cpp_types and c_sig:");
        sb.AppendLine("                try:");
        sb.AppendLine("                    func_sig = CParserUtils.parseSignature(dtm, currentProgram, c_sig.rstrip(\";\"))");
        sb.AppendLine("                    if func_sig is not None:");
        sb.AppendLine("                        cmd = ApplyFunctionSignatureCmd(addr, func_sig, SourceType.USER_DEFINED)");
        sb.AppendLine("                        if cmd.applyTo(currentProgram, monitor):");
        sb.AppendLine("                            sig_count += 1");
        sb.AppendLine("                except Exception:");
        sb.AppendLine("                    pass");
        sb.AppendLine("            fn_count += 1");
        sb.AppendLine("        except Exception:");
        sb.AppendLine("            pass");
        sb.AppendLine("    for rva, name, comment, c_type in STRINGS:");
        sb.AppendLine("        addr = image_base.add(rva)");
        sb.AppendLine("        try:");
        sb.AppendLine("            createLabel(addr, name, True)");
        sb.AppendLine("            setEOLComment(addr, comment)");
        sb.AppendLine("            if has_il2cpp_types and c_type and _apply_global_type(dtm, addr, c_type):");
        sb.AppendLine("                typed_globals += 1");
        sb.AppendLine("        except Exception:");
        sb.AppendLine("            pass");
        sb.AppendLine("    for rva, name, comment, c_type in METADATA:");
        sb.AppendLine("        addr = image_base.add(rva)");
        sb.AppendLine("        try:");
        sb.AppendLine("            createLabel(addr, name, True)");
        sb.AppendLine("            setPlateComment(addr, comment)");
        sb.AppendLine("            if has_il2cpp_types and c_type and _apply_global_type(dtm, addr, c_type):");
        sb.AppendLine("                typed_globals += 1");
        sb.AppendLine("        except Exception:");
        sb.AppendLine("            pass");
        sb.AppendLine("    print(\"[Il2CppStudio] Annotated %d methods (%d signatures applied), %d strings, %d metadata symbols (%d globals typed).\" % (fn_count, sig_count, len(STRINGS), len(METADATA), typed_globals))");
        sb.AppendLine();
        sb.AppendLine("run()");
        return sb.ToString();
    }

    internal static string SanitizeIdentifier(string raw)
    {
        if (string.IsNullOrWhiteSpace(raw)) return "sub_unknown";
        var sb = new StringBuilder(raw.Length);
        foreach (var ch in raw)
        {
            if (char.IsAsciiLetterOrDigit(ch) || ch == '_')
                sb.Append(ch);
            else
                sb.Append('_');
        }
        if (sb.Length == 0 || char.IsAsciiDigit(sb[0]))
            sb.Insert(0, '_');
        return sb.ToString();
    }

    internal static string PyStr(string value)
    {
        var sb = new StringBuilder(value.Length + 8);
        sb.Append('"');
        foreach (var ch in value)
        {
            switch (ch)
            {
                case '\\': sb.Append(@"\\"); break;
                case '"': sb.Append("\\\""); break;
                case '\n': sb.Append(@"\n"); break;
                case '\r': sb.Append(@"\r"); break;
                case '\t': sb.Append(@"\t"); break;
                default:
                    if (ch >= 0x20 && ch <= 0x7E)
                        sb.Append(ch);
                    else if (ch <= 0xFF)
                        sb.Append($"\\x{(int)ch:x2}");
                    else
                        sb.Append($"\\u{(int)ch:x4}");
                    break;
            }
        }
        sb.Append('"');
        return sb.ToString();
    }

    private static string SanitizeCommentLine(string value) =>
        value.Replace('\r', ' ').Replace('\n', ' ');
}
