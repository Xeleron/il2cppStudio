using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Coroutines;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Provenance;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

public sealed class RegressionV261Tests
{
    private static string WriteSyntheticCorlib(string dir, string fileName, bool includeModernApis, bool includeFormatterServices)
    {
        Directory.CreateDirectory(dir);
        var path = Path.Combine(dir, fileName);
        var mod = new ModuleDefinition(fileName, new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var cor = mod.CorLibTypeFactory;

        var objType = new TypeDefinition("System", "Object", TypeAttributes.Public, null);
        var sysType = new TypeDefinition("System", "Type", TypeAttributes.Public | TypeAttributes.Abstract, objType);
        var bitConv = new TypeDefinition("System", "BitConverter", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, objType);
        var rtHelpers = new TypeDefinition("System.Runtime.CompilerServices", "RuntimeHelpers", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, objType);

        if (includeModernApis)
        {
            bitConv.Methods.Add(new MethodDefinition("SingleToInt32Bits", MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(cor.Int32, [cor.Single])));
            bitConv.Methods.Add(new MethodDefinition("Int32BitsToSingle", MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(cor.Single, [cor.Int32])));
            bitConv.Methods.Add(new MethodDefinition("DoubleToInt64Bits", MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(cor.Int64, [cor.Double])));
            bitConv.Methods.Add(new MethodDefinition("Int64BitsToDouble", MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(cor.Double, [cor.Int64])));
            rtHelpers.Methods.Add(new MethodDefinition("GetUninitializedObject", MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(cor.Object, [sysType.ToTypeSignature(false)])));
        }

        mod.TopLevelTypes.Add(objType);
        mod.TopLevelTypes.Add(sysType);
        mod.TopLevelTypes.Add(bitConv);
        mod.TopLevelTypes.Add(rtHelpers);

        if (includeFormatterServices)
        {
            var fmt = new TypeDefinition("System.Runtime.Serialization", "FormatterServices", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, objType);
            fmt.Methods.Add(new MethodDefinition("GetUninitializedObject", MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(cor.Object, [sysType.ToTypeSignature(false)])));
            mod.TopLevelTypes.Add(fmt);
        }

        mod.Write(path);
        return path;
    }

    private static string Render(SyntaxTree tree)
    {
        var sw = new StringWriter();
        tree.AcceptVisitor(new InsertParenthesesVisitor { InsertParenthesesForReadability = true });
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        return sw.ToString();
    }

    private static SyntaxTree TreeOf(MethodDeclaration method)
    {
        var type = new TypeDeclaration { Name = "C", ClassType = ClassType.Class };
        type.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(type);
        return tree;
    }

    private static TypeReferenceExpression DottedType(params string[] parts)
    {
        AstType t = new SimpleType(parts[0]);
        for (var i = 1; i < parts.Length; i++) t = new MemberType(t, parts[i]);
        return new TypeReferenceExpression(t);
    }

    [Fact]
    public void ProjectFileWriter_EmitsCorlibPolyfills_OnlyWhenCorlibLacksApis()
    {
        var root = Path.Combine(Path.GetTempPath(), "il2cpp-v261-poly-" + Guid.NewGuid().ToString("N"));
        try
        {
            var legacyDir = Path.Combine(root, "legacy");
            var legacyRef = WriteSyntheticCorlib(Path.Combine(legacyDir, "_refs"), "mscorlib.dll", includeModernApis: false, includeFormatterServices: true);
            ProjectFileWriter.Write(legacyDir, "TestAsm", [legacyRef]);
            var legacyShim = File.ReadAllText(Path.Combine(legacyDir, "Il2CppStudio.Native.cs"));
            Assert.Contains("internal static class CorlibPolyfills", legacyShim, StringComparison.Ordinal);
            Assert.Contains("SingleToInt32Bits(float value)", legacyShim, StringComparison.Ordinal);
            Assert.Contains("Int32BitsToSingle(int value)", legacyShim, StringComparison.Ordinal);
            Assert.Contains("DoubleToInt64Bits(double value)", legacyShim, StringComparison.Ordinal);
            Assert.Contains("Int64BitsToDouble(long value)", legacyShim, StringComparison.Ordinal);
            Assert.Contains("global::System.Runtime.Serialization.FormatterServices.GetUninitializedObject(type)", legacyShim, StringComparison.Ordinal);

            var noFmtDir = Path.Combine(root, "nofmt");
            var noFmtRef = WriteSyntheticCorlib(Path.Combine(noFmtDir, "_refs"), "mscorlib.dll", includeModernApis: false, includeFormatterServices: false);
            ProjectFileWriter.Write(noFmtDir, "TestAsm", [noFmtRef]);
            var noFmtShim = File.ReadAllText(Path.Combine(noFmtDir, "Il2CppStudio.Native.cs"));
            Assert.Contains("throw new global::System.NotSupportedException(\"GetUninitializedObject\")", noFmtShim, StringComparison.Ordinal);

            var modernDir = Path.Combine(root, "modern");
            var modernRef = WriteSyntheticCorlib(Path.Combine(modernDir, "_refs"), "mscorlib.dll", includeModernApis: true, includeFormatterServices: true);
            ProjectFileWriter.Write(modernDir, "TestAsm", [modernRef]);
            var modernShim = File.ReadAllText(Path.Combine(modernDir, "Il2CppStudio.Native.cs"));
            Assert.DoesNotContain("CorlibPolyfills", modernShim, StringComparison.Ordinal);
        }
        finally
        {
            if (Directory.Exists(root)) Directory.Delete(root, true);
        }
    }

    [Fact]
    public void RewriteMissingCorlibApis_RewritesOnlyMissingMethods()
    {
        var root = Path.Combine(Path.GetTempPath(), "il2cpp-v261-corlib-" + Guid.NewGuid().ToString("N"));
        try
        {
            var legacyRef = WriteSyntheticCorlib(root, "mscorlib.dll", includeModernApis: false, includeFormatterServices: true);
            using (var legacyStream = new MemoryStream(File.ReadAllBytes(legacyRef)))
            using (var legacyPe = new PEFile(legacyRef, legacyStream))
            {
                var legacyResolver = new UniversalAssemblyResolver(null, false, ".NETFramework,Version=v4.7.2");
                var legacyComp = new DecompilerTypeSystem(legacyPe, legacyResolver);

                var legacyTree = TreeOf(new MethodDeclaration
                {
                    Name = "M",
                    ReturnType = new PrimitiveType("void"),
                    Body = new BlockStatement
                    {
                        new VariableDeclarationStatement(new PrimitiveType("int"), "a",
                            new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("BitConverter"), "SingleToInt32Bits"), new IdentifierExpression("f"))),
                        new VariableDeclarationStatement(new PrimitiveType("float"), "b",
                            new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("BitConverter"), "Int32BitsToSingle"), new IdentifierExpression("i"))),
                        new VariableDeclarationStatement(new PrimitiveType("object"), "c",
                            new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("RuntimeHelpers"), "GetUninitializedObject"), new TypeOfExpression(new SimpleType("C")))),
                        new VariableDeclarationStatement(new PrimitiveType("long"), "e",
                            new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("BitConverter"), "DoubleToInt64Bits"), new IdentifierExpression("d"))),
                        new VariableDeclarationStatement(new PrimitiveType("double"), "g",
                            new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("BitConverter"), "Int64BitsToDouble"), new IdentifierExpression("l"))),
                        new VariableDeclarationStatement(new PrimitiveType("int"), "d",
                            new InvocationExpression(new MemberReferenceExpression(DottedType("System", "BitConverter"), "SingleToInt32Bits"), new IdentifierExpression("f"))),
                    },
                });
                CompileFixups.RewriteMissingCorlibApis(legacyTree, legacyComp);
                var legacyText = Render(legacyTree);
                Assert.Contains("global::Il2CppStudio.Native.CorlibPolyfills.SingleToInt32Bits(f)", legacyText, StringComparison.Ordinal);
                Assert.Contains("global::Il2CppStudio.Native.CorlibPolyfills.Int32BitsToSingle(i)", legacyText, StringComparison.Ordinal);
                Assert.Contains("global::Il2CppStudio.Native.CorlibPolyfills.DoubleToInt64Bits(d)", legacyText, StringComparison.Ordinal);
                Assert.Contains("global::Il2CppStudio.Native.CorlibPolyfills.Int64BitsToDouble(l)", legacyText, StringComparison.Ordinal);
                Assert.Contains("global::Il2CppStudio.Native.CorlibPolyfills.GetUninitializedObject(typeof(C))", legacyText, StringComparison.Ordinal);
                Assert.DoesNotContain("BitConverter.SingleToInt32Bits", legacyText, StringComparison.Ordinal);
                Assert.DoesNotContain("BitConverter.Int32BitsToSingle", legacyText, StringComparison.Ordinal);
                Assert.DoesNotContain("RuntimeHelpers.GetUninitializedObject", legacyText, StringComparison.Ordinal);
            }

            // Modern corlib (.NET 11): leaves all three calls untouched.
            using var modernPe = new PEFile(typeof(RegressionV261Tests).Assembly.Location);
            var modernResolver = new UniversalAssemblyResolver(modernPe.FileName, false, ".NETCoreApp,Version=v11.0");
            var modernComp = new DecompilerTypeSystem(modernPe, modernResolver);
            var modernTree = TreeOf(new MethodDeclaration
            {
                Name = "M",
                ReturnType = new PrimitiveType("void"),
                Body = new BlockStatement
                {
                    new VariableDeclarationStatement(new PrimitiveType("int"), "a",
                        new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("BitConverter"), "SingleToInt32Bits"), new IdentifierExpression("f"))),
                    new VariableDeclarationStatement(new PrimitiveType("float"), "b",
                        new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("BitConverter"), "Int32BitsToSingle"), new IdentifierExpression("i"))),
                    new VariableDeclarationStatement(new PrimitiveType("object"), "c",
                        new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("RuntimeHelpers"), "GetUninitializedObject"), new TypeOfExpression(new SimpleType("C")))),
                },
            });
            CompileFixups.RewriteMissingCorlibApis(modernTree, modernComp);
            var modernText = Render(modernTree);
            Assert.DoesNotContain("CorlibPolyfills", modernText, StringComparison.Ordinal);
            Assert.Contains("BitConverter.SingleToInt32Bits(f)", modernText, StringComparison.Ordinal);
            Assert.Contains("BitConverter.Int32BitsToSingle(i)", modernText, StringComparison.Ordinal);
            Assert.Contains("RuntimeHelpers.GetUninitializedObject(typeof(C))", modernText, StringComparison.Ordinal);
        }
        finally
        {
            if (Directory.Exists(root)) Directory.Delete(root, true);
        }
    }

    [Fact]
    public void NativeEscapeSanitizer_And_CompileFixups_UnwrapAddressOf_WithoutNullAmbiguity()
    {
        // Build:
        //   GetPressedInput(out *(int*)(&pressedKey));
        //   GetPressedInput(out *(int*)(&0));
        //   ((object*)(&((object[])arr)))->ToString();
        var intPtr = new ComposedType { BaseType = new PrimitiveType("int"), PointerRank = 1 };
        var objPtr = new ComposedType { BaseType = new PrimitiveType("object"), PointerRank = 1 };
        var objArr = new ComposedType { BaseType = new PrimitiveType("object") };
        objArr.ArraySpecifiers.Add(new ArraySpecifier());
        var tree = TreeOf(new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new SimpleType("IEnumerator"),
            Body = new BlockStatement
            {
                new ExpressionStatement(new InvocationExpression(
                    new IdentifierExpression("GetPressedInput"),
                    new DirectionExpression(FieldDirection.Out,
                        new UnaryOperatorExpression(UnaryOperatorType.Dereference,
                            new CastExpression(intPtr.Clone(),
                                new ParenthesizedExpression(new UnaryOperatorExpression(UnaryOperatorType.AddressOf, new IdentifierExpression("pressedKey")))))))),
                new ExpressionStatement(new InvocationExpression(
                    new IdentifierExpression("GetPressedInput"),
                    new DirectionExpression(FieldDirection.Out,
                        new UnaryOperatorExpression(UnaryOperatorType.Dereference,
                            new CastExpression(intPtr.Clone(),
                                new ParenthesizedExpression(new UnaryOperatorExpression(UnaryOperatorType.AddressOf, new PrimitiveExpression(0)))))))),
                new ExpressionStatement(new InvocationExpression(
                    new PointerReferenceExpression
                    {
                        Target = new CastExpression(objPtr,
                            new ParenthesizedExpression(new UnaryOperatorExpression(UnaryOperatorType.AddressOf,
                                new ParenthesizedExpression(new CastExpression(objArr, new IdentifierExpression("arr")))))),
                        MemberName = "ToString",
                    })),
                new YieldBreakStatement(),
            },
        });
        NativeEscapeSanitizer.Apply(tree);
        CompileFixups.Apply(tree);
        var output = Render(tree);
        Assert.DoesNotContain("(&pressedKey)", output, StringComparison.Ordinal);
        Assert.DoesNotContain("(&0)", output, StringComparison.Ordinal);
        Assert.DoesNotContain("&((object[])arr)", output, StringComparison.Ordinal);
        Assert.Contains("AsRef<int>(pressedKey)", output, StringComparison.Ordinal);
        Assert.Contains("AsRef<int>(0)", output, StringComparison.Ordinal);
        Assert.Contains("AsRef<object>((object[])arr)", output, StringComparison.Ordinal);

        // Verify NativeShim still allows AsRef<T>(null) without CS0121 ambiguity.
        var gate = CompileGate.Check(new Dictionary<string, string>
        {
            ["Il2CppStudio.Native.cs"] = ProjectFileWriter.NativeShim,
            ["Caller.cs"] = """
                using Il2CppStudio.Native;
                class Caller
                {
                    void Take(out int x) { x = 0; }
                    void Test()
                    {
                        var r = NativeIntrinsics.AsRef<int>(null);
                        Take(out r);
                    }
                }
                """,
        });
        Assert.True(gate.CompilerAvailable);
        Assert.Equal(0, gate.SyntaxErrors);
        Assert.Equal(0, gate.BindingErrors);
        Assert.Empty(gate.ErrorsByCode);
    }

    [Fact]
    public void FactoryCallSites_Collapse_FoldsParenthesizedStateZeroStore_AndLeavesOtherMembers()
    {
        Expression MakeAlloc() => new CastExpression(
            new SimpleType("_Display_d__15"),
            new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("RuntimeHelpers"), "GetUninitializedObject"),
                new TypeOfExpression(new SimpleType("_Display_d__15"))));

        var outer = new TypeDeclaration { Name = "Owner", ClassType = ClassType.Class };
        outer.Members.Add(new MethodDeclaration
        {
            Name = "Start",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new ExpressionStatement(new AssignmentExpression(
                    new MemberReferenceExpression(new ParenthesizedExpression(MakeAlloc()), StateMachineInfo.StateField),
                    new PrimitiveExpression(0))),
                new ExpressionStatement(new AssignmentExpression(
                    new MemberReferenceExpression(new ParenthesizedExpression(MakeAlloc()), "otherField"),
                    new PrimitiveExpression(1))),
            },
        });
        var factory = new MethodDeclaration
        {
            Name = "Display",
            ReturnType = new SimpleType("IEnumerator"),
            Body = new BlockStatement { new YieldBreakStatement() },
        };
        outer.Members.Add(factory);
        var tree = new SyntaxTree();
        tree.Members.Add(outer);
        var collapsed = FactoryCallSites.Collapse(outer, "_Display_d__15", factory);
        Assert.Equal(1, collapsed);
        var output = Render(tree);
        Assert.Contains("Display();", output, StringComparison.Ordinal);
        Assert.DoesNotContain("(Display()).<>1__state", output, StringComparison.Ordinal);
        Assert.DoesNotContain("(Display()).otherField", output, StringComparison.Ordinal);
        Assert.Contains("otherField = 1;", output, StringComparison.Ordinal);
    }

    [Fact]
    public void Wasm6000_3_UseItem_LiftsWithoutStackSlotStoreFailure()
    {
        var root = TemplateBuildFixture.RepositoryRoot;
        var path = root is null ? null : Path.Combine(root, "testdata", "template", "6000329f1", "webgl", "disabled", "webasm");
        if (path is null || !Directory.Exists(path))
            Assert.Skip("WebGL test fixture 'testdata/template/6000329f1/webgl/disabled/webasm' not found.");
        using var ws = Il2CppWorkspace.Load(path!, NullDiagnosticSink.Instance, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);
        var td = ws.Model.Types.FirstOrDefault(t => t.FullName == "GameControllerScript");
        Assert.NotNull(td);
        var cs = ws.Decompiler.DecompileType(td!);
        Assert.DoesNotContain("cannot store into stack slot", cs, StringComparison.Ordinal);
        Assert.DoesNotContain("gap: body not reconstructed", cs, StringComparison.Ordinal);
        Assert.Contains("UseItem", cs, StringComparison.Ordinal);
    }
}
