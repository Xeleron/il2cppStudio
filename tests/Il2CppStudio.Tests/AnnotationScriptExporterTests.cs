using System.Text.RegularExpressions;
using Il2CppStudio.Core.CodeGen;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

[Collection(TemplateBuildCollection.Name)]
public sealed class AnnotationScriptExporterTests(TemplateBuildFixture fx)
{
    [Fact]
    public void Export_GeneratesValidIdaAndGhidraAnnotationScripts()
    {
        var ws = fx.Workspace;
        var outDir = Path.Combine(Path.GetTempPath(), $"il2cpp_scripts_{Guid.NewGuid():N}");
        try
        {
            var summary = AnnotationScriptExporter.Export(ws, outDir);

            Assert.NotNull(summary.IdaScriptPath);
            Assert.NotNull(summary.GhidraScriptPath);
            Assert.NotNull(summary.HeaderPath);
            Assert.NotNull(summary.ScriptJsonPath);
            Assert.NotNull(summary.StringLiteralJsonPath);
            Assert.True(File.Exists(summary.IdaScriptPath));
            Assert.True(File.Exists(summary.GhidraScriptPath));
            Assert.True(File.Exists(summary.HeaderPath));
            Assert.True(File.Exists(summary.ScriptJsonPath));
            Assert.True(File.Exists(summary.StringLiteralJsonPath));
            Assert.True(summary.StructCount > 100);
            Assert.True(summary.MethodCount > 100);
            Assert.True(summary.StringLiteralCount > 10);
            Assert.True(summary.TypeCommentCount > 10);

            var header = File.ReadAllText(summary.HeaderPath);
            Assert.Contains("struct Il2CppObject {", header);
            Assert.Contains("struct Il2CppClass {", header);
            var scriptJson = System.Text.Json.JsonDocument.Parse(File.ReadAllText(summary.ScriptJsonPath));
            Assert.True(scriptJson.RootElement.TryGetProperty("ScriptMethod", out var sm) && sm.GetArrayLength() == summary.MethodCount);
            var strLitJson = System.Text.Json.JsonDocument.Parse(File.ReadAllText(summary.StringLiteralJsonPath));
            Assert.Equal(summary.StringLiteralCount, strLitJson.RootElement.GetArrayLength());

            // Collect all typedef names declared in il2cpp.h plus built-in C primitives.
            var declaredTypes = new HashSet<string>(StringComparer.Ordinal)
            {
                "void", "int8_t", "uint8_t", "int16_t", "uint16_t", "int32_t", "uint32_t",
                "int64_t", "uint64_t", "intptr_t", "uintptr_t", "size_t", "float", "double", "char",
                "Il2CppChar", "Il2CppObject", "Il2CppString", "Il2CppArray", "Il2CppClass",
                "Il2CppType", "MethodInfo", "FieldInfo", "PropertyInfo", "EventInfo",
            };
            foreach (Match tm in Regex.Matches(header, @"typedef\s+struct\s+[A-Za-z_][A-Za-z0-9_]*\s+([A-Za-z_][A-Za-z0-9_]*)\s*;"))
                declaredTypes.Add(tm.Groups[1].Value);

            // Verify every ScriptMethod C signature ends cleanly with const MethodInfo* method);
            // and every referenced type identifier exists in il2cpp.h.
            foreach (var entry in sm.EnumerateArray())
            {
                var sig = entry.GetProperty("Signature").GetString() ?? "";
                Assert.EndsWith("const MethodInfo* method);", sig);
                var mSig = Regex.Match(sig, @"^([A-Za-z_][A-Za-z0-9_]*)\s*\**\s+[A-Za-z_][A-Za-z0-9_]*\((.*)\);$");
                Assert.True(mSig.Success, $"Invalid C signature syntax: {sig}");
                Assert.True(declaredTypes.Contains(mSig.Groups[1].Value), $"Undefined return type '{mSig.Groups[1].Value}' in: {sig}");
                var paramList = mSig.Groups[2].Value;
                foreach (var rawParam in paramList.Split(','))
                {
                    var p = rawParam.Trim();
                    if (p.StartsWith("const ", StringComparison.Ordinal)) p = p[6..].Trim();
                    var pm = Regex.Match(p, @"^([A-Za-z_][A-Za-z0-9_]*)\s*\**\s+[A-Za-z_][A-Za-z0-9_]*$");
                    Assert.True(pm.Success, $"Invalid parameter syntax '{rawParam}' in: {sig}");
                    Assert.True(declaredTypes.Contains(pm.Groups[1].Value), $"Undefined param type '{pm.Groups[1].Value}' in: {sig}");
                }
            }

            Assert.True(scriptJson.RootElement.TryGetProperty("ScriptMetadata", out var smd));
            var sawTypedClass = false;
            var sawFieldInfo = false;
            foreach (var entry in smd.EnumerateArray())
            {
                var mType = entry.GetProperty("Signature").GetString() ?? "";
                if (string.IsNullOrEmpty(mType)) continue;
                var baseType = mType.TrimEnd('*').Trim();
                Assert.True(declaredTypes.Contains(baseType), $"Undefined metadata global type '{mType}'");
                if (mType.EndsWith("_c*", StringComparison.Ordinal) || mType == "Il2CppClass*") sawTypedClass = true;
                if (mType == "FieldInfo*") sawFieldInfo = true;
            }
            Assert.True(sawTypedClass, "Expected at least one *_c* or Il2CppClass* metadata global type.");
            _ = sawFieldInfo;

            var ida = File.ReadAllText(summary.IdaScriptPath);
            Assert.Contains("idaapi.get_imagebase()", ida);
            Assert.Contains("ida_funcs.add_func(ea)", ida);
            Assert.Contains("ida_name.set_name", ida);
            Assert.Contains("ida_funcs.set_func_cmt", ida);
            Assert.Contains("idc.SetType", ida);
            Assert.Contains("ida_typeinf.apply_cdecl", ida);
            Assert.Contains("Parse C header file", ida);
            Assert.Contains("YouWonScript_Update", ida);
            Assert.Contains("StringLiteral_", ida);

            var ghidra = File.ReadAllText(summary.GhidraScriptPath);
            Assert.Contains("# @category Il2CppStudio", ghidra);
            Assert.Contains("from ghidra.program.model.symbol import SourceType", ghidra);
            Assert.Contains("CParserUtils.parseSignature", ghidra);
            Assert.Contains("ApplyFunctionSignatureCmd", ghidra);
            Assert.Contains("DataUtilities.createData", ghidra);
            Assert.Contains("File -> Parse C Source...", ghidra);
            Assert.Contains("createFunction(addr, name)", ghidra);
            Assert.Contains("createLabel(addr, name, True)", ghidra);
            Assert.Contains("setPlateComment(addr, comment)", ghidra);
            Assert.Contains("YouWonScript_Update", ghidra);
            Assert.Contains("StringLiteral_", ghidra);
        }
        finally
        {
            if (Directory.Exists(outDir))
                Directory.Delete(outDir, recursive: true);
        }
    }

    [Fact]
    public void PyStr_And_SanitizeIdentifier_HandleSpecialAndUnicodeCharactersSafely()
    {
        var escaped = AnnotationScriptExporter.PyStr("a\"b\\c\nd\te\u00e9\u3042");
        Assert.Equal("\"a\\\"b\\\\c\\nd\\te\\xe9\\u3042\"", escaped);

        Assert.Equal("_123_Foo_Bar", AnnotationScriptExporter.SanitizeIdentifier("123.Foo<Bar"));
    }

    [Fact]
    public void FormatMethodCSignature_SanitizesReservedKeywordAndCollidingParamNames()
    {
        var ws = fx.Workspace;
        var typeNames = Il2CppHeaderGenerator.BuildTypeNameMap(ws);
        var declType = ws.Model.Types.First(t => !t.Raw.IsEnum && !t.Raw.IsInterface && t.Methods.Any(m => !m.IsStatic));
        var baseMethod = declType.Methods.First(m => !m.IsStatic);
        var intTypeIdx = ws.Model.Types.SelectMany(t => t.Fields).First(f => ws.Names.CSharpName(f.TypeIndex) == "int").TypeIndex;
        var fakeMethod = new MethodModel
        {
            Index = baseMethod.Index,
            Name = baseMethod.Name,
            Token = baseMethod.Token,
            Flags = baseMethod.Flags,
            ImplFlags = baseMethod.ImplFlags,
            Slot = baseMethod.Slot,
            GenericParameters = baseMethod.GenericParameters,
            ReturnTypeIndex = baseMethod.ReturnTypeIndex,
            ParameterTypeIndices = [intTypeIdx, intTypeIdx, intTypeIdx],
            ParameterNames = ["class", "method", "__this"],
        };
        var sig = Il2CppHeaderGenerator.FormatMethodCSignature(declType, fakeMethod, "MyType_Test", ws.Registration, ws.Names, ws.Model, typeNames);
        Assert.Contains("int32_t class_,", sig);
        Assert.Contains("int32_t method_1,", sig);
        Assert.Contains("int32_t __this_2,", sig);
        Assert.EndsWith("const MethodInfo* method);", sig);
    }

    [Fact]
    public void Export_SyntheticFixture_MatchesHeaderTypedefsAndAutoSignatures()
    {
        using var build = SyntheticWorkspaceFixture.WriteFolder(
            SyntheticWorkspaceFixture.BinaryKind.PeX64, new MetadataVersion(31));
        var sink = new Il2CppStudio.Core.Diagnostics.DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var ws = Il2CppWorkspace.Load(build.Root, sink, new WorkspaceOptions { UseBuildBackup = false });
        WorkspaceSetup.Attach(ws);

        var outDir = Path.Combine(Path.GetTempPath(), $"il2cpp_scripts_parity_{Guid.NewGuid():N}");
        try
        {
            var summary = AnnotationScriptExporter.Export(ws, outDir);
            Assert.NotNull(summary.HeaderPath);
            Assert.NotNull(summary.ScriptJsonPath);
            Assert.NotNull(summary.GhidraScriptPath);
            Assert.NotNull(summary.IdaScriptPath);

            var header = File.ReadAllText(summary.HeaderPath);
            var declaredTypes = new HashSet<string>(StringComparer.Ordinal)
            {
                "void", "int8_t", "uint8_t", "int16_t", "uint16_t", "int32_t", "uint32_t",
                "int64_t", "uint64_t", "intptr_t", "uintptr_t", "size_t", "float", "double", "char",
                "Il2CppChar", "Il2CppObject", "Il2CppString", "Il2CppArray", "Il2CppClass",
                "Il2CppType", "MethodInfo", "FieldInfo", "PropertyInfo", "EventInfo",
            };
            foreach (Match tm in Regex.Matches(header, @"typedef\s+struct\s+[A-Za-z_][A-Za-z0-9_]*\s+([A-Za-z_][A-Za-z0-9_]*)\s*;"))
                declaredTypes.Add(tm.Groups[1].Value);

            var scriptJson = System.Text.Json.JsonDocument.Parse(File.ReadAllText(summary.ScriptJsonPath));
            var sm = scriptJson.RootElement.GetProperty("ScriptMethod");
            Assert.Equal(2, summary.MethodCount);
            Assert.Equal(1, summary.StringLiteralCount);
            Assert.Equal(2, sm.GetArrayLength());
            Assert.Equal(
                ["Player_CallRun", "Player_Run"],
                sm.EnumerateArray().Select(e => e.GetProperty("Name").GetString()).OrderBy(n => n, StringComparer.Ordinal));
            foreach (var entry in sm.EnumerateArray())
            {
                var sig = entry.GetProperty("Signature").GetString() ?? "";
                Assert.EndsWith("const MethodInfo* method);", sig);
                var mSig = Regex.Match(sig, @"^([A-Za-z_][A-Za-z0-9_]*)\s*\**\s+[A-Za-z_][A-Za-z0-9_]*\((.*)\);$");
                Assert.True(mSig.Success, $"Invalid C signature syntax: {sig}");
                Assert.True(declaredTypes.Contains(mSig.Groups[1].Value), $"Undefined return type '{mSig.Groups[1].Value}' in: {sig}");
                foreach (var rawParam in mSig.Groups[2].Value.Split(','))
                {
                    var p = rawParam.Trim();
                    if (p.StartsWith("const ", StringComparison.Ordinal)) p = p[6..].Trim();
                    var pm = Regex.Match(p, @"^([A-Za-z_][A-Za-z0-9_]*)\s*\**\s+[A-Za-z_][A-Za-z0-9_]*$");
                    Assert.True(pm.Success, $"Invalid parameter syntax '{rawParam}' in: {sig}");
                    Assert.True(declaredTypes.Contains(pm.Groups[1].Value), $"Undefined param type '{pm.Groups[1].Value}' in: {sig}");
                }
            }

            foreach (var entry in scriptJson.RootElement.GetProperty("ScriptMetadata").EnumerateArray())
            {
                var mType = entry.GetProperty("Signature").GetString() ?? "";
                if (string.IsNullOrEmpty(mType)) continue;
                var baseType = mType.TrimEnd('*').Trim();
                Assert.True(declaredTypes.Contains(baseType), $"Undefined metadata global type '{mType}'");
            }

            var typeNames = Il2CppHeaderGenerator.BuildTypeNameMap(ws);
            var declType = ws.Model.Types.First(t => !t.Raw.IsEnum && !t.Raw.IsInterface && t.Methods.Any(m => !m.IsStatic));
            var baseMethod = declType.Methods.First(m => !m.IsStatic);
            var intTypeIdx = ws.Model.Types.SelectMany(t => t.Fields).First(f => ws.Names.CSharpName(f.TypeIndex) == "int").TypeIndex;
            var fakeMethod = new MethodModel
            {
                Index = baseMethod.Index,
                Name = baseMethod.Name,
                Token = baseMethod.Token,
                Flags = baseMethod.Flags,
                ImplFlags = baseMethod.ImplFlags,
                Slot = baseMethod.Slot,
                GenericParameters = baseMethod.GenericParameters,
                ReturnTypeIndex = baseMethod.ReturnTypeIndex,
                ParameterTypeIndices = [intTypeIdx, intTypeIdx, intTypeIdx],
                ParameterNames = ["class", "method", "__this"],
            };
            var sanSig = Il2CppHeaderGenerator.FormatMethodCSignature(declType, fakeMethod, "MyType_Test", ws.Registration, ws.Names, ws.Model, typeNames);
            Assert.Contains("int32_t class_,", sanSig);
            Assert.Contains("int32_t method_1,", sanSig);
            Assert.Contains("int32_t __this_2,", sanSig);
        }
        finally
        {
            if (Directory.Exists(outDir))
                Directory.Delete(outDir, recursive: true);
        }
    }
}
