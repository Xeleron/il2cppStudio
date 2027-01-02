using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Lifting.Runtime;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Provenance;
using MethodAttributes = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using TypeAttributes = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;

namespace Il2CppStudio.Tests;

/// <summary>Synthetic fixtures for late binding repairs and census/DLL reconciliation.</summary>
public sealed class BindingRepairTests
{
    [Fact]
    public void FlattenedExplicitName_SplitsOnlyOnExactFlattening()
    {
        var parts = BindingRepair.FlattenedExplicitName(
            "Synthetic.Widgets.IWidget.Current", "Synthetic_Widgets_IWidget_Current");
        Assert.NotNull(parts);
        Assert.Equal("Synthetic.Widgets.IWidget", parts!.Value.Interface);
        Assert.Equal("Current", parts.Value.Name);

        Assert.Null(BindingRepair.FlattenedExplicitName("Current", "Current"));
        Assert.Null(BindingRepair.FlattenedExplicitName(
            "Synthetic.Widgets.IWidget.Current", "Other_IWidget_Current"));
        Assert.Null(BindingRepair.FlattenedExplicitName(
            "Synthetic.Widgets.IWidget.Current", "Current"));
    }

    [Fact]
    public void DowncastPair_OnlyWhenTargetDerivesFromSource()
    {
        using var pe = new PEFile(typeof(BindingRepairTests).Assembly.Location);
        var compilation = new DecompilerTypeSystem(pe,
            new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        IType Find(string ns, string name) => compilation.Modules
            .Select(m => m.GetTypeDefinition(new TopLevelTypeName(ns, name)))
            .First(t => t is not null)!;
        var exception = Find("System", "Exception");
        var obj = Find("System", "Object");
        var disposable = Find("System", "IDisposable");
        var stream = Find("System.IO", "Stream");

        // Interface/base source into derived target needs the explicit cast.
        Assert.True(BindingRepair.IsDowncastPair(obj, exception));
        Assert.True(BindingRepair.IsDowncastPair(disposable, stream));
        // The implicit direction and the identity pair must not gain a cast.
        Assert.False(BindingRepair.IsDowncastPair(exception, obj));
        Assert.False(BindingRepair.IsDowncastPair(exception, exception));
        Assert.False(BindingRepair.IsDowncastPair(stream, disposable));
    }

    [Fact]
    public void DowncastArgumentsAndReturns_RestoreCastFromResolvedTarget()
    {
        using var pe = new PEFile(typeof(BindingRepairTests).Assembly.Location);
        var compilation = new DecompilerTypeSystem(pe,
            new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        IType Find(string ns, string name) => compilation.Modules
            .Select(m => m.GetTypeDefinition(new TopLevelTypeName(ns, name)))
            .First(t => t is not null)!;
        var exception = Find("System", "Exception");
        var obj = Find("System", "Object");
        var capture = Find("System.Runtime.ExceptionServices", "ExceptionDispatchInfo")
            .GetMethods(m => m.Name == "Capture").Single();

        var invocation = new InvocationExpression(
            new IdentifierExpression("Capture"), new IdentifierExpression("value"));
        var method = new MethodDeclaration
        {
            ReturnType = new SimpleType("Exception"),
            Name = "Convert",
            Parameters =
            {
                new ParameterDeclaration { Type = new SimpleType("object"), Name = "value" },
            },
            Body = new BlockStatement
            {
                Statements =
                {
                    new ExpressionStatement(invocation),
                    new ReturnStatement(new IdentifierExpression("value")),
                },
            },
        };
        var tree = new SyntaxTree
        {
            Members =
            {
                new TypeDeclaration
                {
                    ClassType = ClassType.Class,
                    Name = "Synthetic",
                    Members = { method },
                },
            },
        };
        method.ReturnType.AddAnnotation(new TypeResolveResult(exception));
        invocation.AddAnnotation(new InvocationResolveResult(null, capture));
        invocation.Arguments.Single().AddAnnotation(new ResolveResult(obj));
        tree.Descendants.OfType<ReturnStatement>().Single().Expression!
            .AddAnnotation(new ResolveResult(obj));

        BindingRepair.Apply(tree, compilation);

        Assert.Equal(2, tree.Descendants.OfType<CastExpression>().Count());
    }

    [Fact]
    public void WrongDirectionCast_OnlyWhenOuterDisjointFromParameter()
    {
        using var pe = new PEFile(typeof(BindingRepairTests).Assembly.Location);
        var compilation = new DecompilerTypeSystem(pe,
            new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        IType Find(string ns, string name) => compilation.Modules
            .Select(m => m.GetTypeDefinition(new TopLevelTypeName(ns, name)))
            .First(t => t is not null)!;
        var exception = Find("System", "Exception");
        var obj = Find("System", "Object");
        var stream = Find("System.IO", "Stream");
        var disposable = Find("System", "IDisposable");

        // Innermost already exact parameter type, outer unrelated: strip.
        Assert.True(BindingRepair.IsWrongDirectionCast(exception, stream, exception));
        // Outer derived from parameter could be a real check: keep.
        Assert.False(BindingRepair.IsWrongDirectionCast(obj, exception, obj));
        // Outer is a base of the parameter: keep.
        Assert.False(BindingRepair.IsWrongDirectionCast(exception, obj, exception));
        // Outer implements/is implemented: related, keep.
        Assert.False(BindingRepair.IsWrongDirectionCast(stream, disposable, stream));
        // Innermost not the parameter type: not this shape.
        Assert.False(BindingRepair.IsWrongDirectionCast(stream, exception, obj));
        // Identity cast: keep.
        Assert.False(BindingRepair.IsWrongDirectionCast(exception, exception, exception));
    }

    [Fact]
    public void InterfaceReceiverCast_OnlyForSiblingInterface()
    {
        using var pe = new PEFile(typeof(BindingRepairTests).Assembly.Location);
        var compilation = new DecompilerTypeSystem(pe,
            new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        IType Find(string ns, string name) => compilation.Modules
            .Select(m => m.GetTypeDefinition(new TopLevelTypeName(ns, name)))
            .First(t => t is not null)!;
        var disposable = Find("System", "IDisposable");
        var stream = Find("System.IO", "Stream");
        var exception = Find("System", "Exception");
        var comparable = Find("System", "IComparable");

        // Sibling interface receiver: cast needed to bind.
        Assert.True(BindingRepair.NeedsInterfaceReceiverCast(comparable, disposable));
        // Class not implementing the declaring interface: cast is the
        // dispatch-proven route.
        Assert.True(BindingRepair.NeedsInterfaceReceiverCast(exception, disposable));
        // Already inherits the declaring interface: binds as printed.
        Assert.False(BindingRepair.NeedsInterfaceReceiverCast(stream, disposable));
        Assert.False(BindingRepair.NeedsInterfaceReceiverCast(disposable, disposable));
        // Declaring type is not an interface: not this shape.
        Assert.False(BindingRepair.NeedsInterfaceReceiverCast(comparable, exception));
    }

    [Fact]
    public void ObsoleteErrorUseInSameFile_DowngradesAttributeWithComment()
    {
        var code = """
            using System;
            public class Widget
            {
                [Obsolete("Not used anymore", true)]
                protected bool m_Legacy;
                public void Reset() { m_Legacy = true; }
            }
            """;
        var scrubbed = OutputScrubber.Scrub(code, "Synthetic.dll", null);
        Assert.Contains("obsolete-as-error", scrubbed);
        Assert.Contains("m_Legacy = true;", scrubbed);
        Assert.Contains("[Obsolete(\"Not used anymore\")]", scrubbed);
        Assert.DoesNotContain(", true)]", scrubbed);
    }

    [Fact]
    public void ObsoleteErrorDeclarationWithoutUse_IsUnchanged()
    {
        var code = """
            using System;
            public class Widget
            {
                [Obsolete("Not used anymore", true)]
                protected bool m_Legacy;
            }
            """;
        Assert.Equal(code, OutputScrubber.Scrub(code, "Synthetic.dll", null));
    }

    [Fact]
    public void MatcherBounds_SkipOnlyWhatDisassemblyWouldDecline()
    {
        Assert.True(InlineCopyMatcher.BoundsMayMatch(100, minBodyBytes: 10));
        Assert.True(InlineCopyMatcher.BoundsMayMatch(InlineCopyMatcher.MaxBodyBytes, minBodyBytes: 10));
        Assert.False(InlineCopyMatcher.BoundsMayMatch(InlineCopyMatcher.MaxBodyBytes + 1, minBodyBytes: 10));
        Assert.False(InlineCopyMatcher.BoundsMayMatch(5, minBodyBytes: 10));
    }

    [Fact]
    public void Reconcile_JoinsCensusAndDllByToken()
    {
        var module = new ModuleDefinition("Synthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
        new AssemblyDefinition("Synthetic", new Version(1, 0, 0, 0)).Modules.Add(module);
        var corlib = module.CorLibTypeFactory;
        var type = new TypeDefinition("Synthetic", "Widget",
            TypeAttributes.Public | TypeAttributes.Class, corlib.Object.Type);
        module.TopLevelTypes.Add(type);

        MethodDefinition Add(string name, params CilInstruction[] instructions)
        {
            var method = new MethodDefinition(name,
                MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(corlib.Int32));
            method.CilMethodBody = new CilMethodBody();
            foreach (var ins in instructions) method.CilMethodBody.Instructions.Add(ins);
            type.Methods.Add(method);
            return method;
        }

        var real = Add("Compute",
            new CilInstruction(CilOpCodes.Ldc_I4_1), new CilInstruction(CilOpCodes.Ldc_I4_2),
            new CilInstruction(CilOpCodes.Add), new CilInstruction(CilOpCodes.Ret));
        var empty = new MethodDefinition("Reset",
            MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(corlib.Void));
        empty.CilMethodBody = new CilMethodBody();
        empty.CilMethodBody.Instructions.Add(new CilInstruction(CilOpCodes.Ret));
        type.Methods.Add(empty);
        // Round-trip so metadata tokens are real RIDs, as in a written DLL.
        var stream = new MemoryStream();
        module.Write(stream);
        module = ModuleDefinition.FromBytes(stream.ToArray());
        var written = module.GetAllTypes().Single(t => t.Name == "Widget").Methods.ToList();
        real = written.Single(m => m.Name == "Compute");
        empty = written.Single(m => m.Name == "Reset");

        CensusMethod Census(MethodDefinition method, CensusCategory category) =>
            new(new MethodIdentity("Synthetic", "Widget", method.Name!,
                    "int Compute()", $"0x{method.MetadataToken.ToUInt32():X8}"),
                category, [], new Dictionary<string, int>(), 0, 4,
                LedgerBuilder.FromCounts(null, 10, 0, 0, 0));

        var report = CensusClassifier.BuildReport(
        [
            ("Synthetic", Census(real, CensusCategory.Restored)),
            ("Synthetic", Census(empty, CensusCategory.LegitEmpty)),
        ]);
        var reconciliation = RebuiltAssemblyCensus.Reconcile(report, module);

        Assert.True(reconciliation.Matrix.TryGetValue("restored|real", out var restoredReal)
            && restoredReal == 1, reconciliation.SummaryText());
        Assert.True(reconciliation.Matrix.TryGetValue("legit-empty|empty", out var legitEmpty)
            && legitEmpty == 1, reconciliation.SummaryText());
        Assert.Equal(0, reconciliation.CensusOnly);
        Assert.Equal(2, reconciliation.IntrinsicAgree);
        Assert.Equal(0, reconciliation.IntrinsicMismatch);
        Assert.Contains("restored real", reconciliation.SummaryText());
    }
}
