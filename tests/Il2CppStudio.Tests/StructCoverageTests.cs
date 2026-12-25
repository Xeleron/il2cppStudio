using AsmResolver;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using AsmResolver.DotNet.Code.Cil;
using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic fixtures: struct full-coverage reconstruction. A chunk
/// that provably covers a whole struct value or exactly one field emits that
/// value at a typed consumer asking for the exact type; a partial chunk, or a
/// consumer asking for any other type, stays visible native residue. Generic
/// shapes only; no sample-derived data.
/// </summary>
public sealed class StructCoverageTests
{
    private static (EmitContext Ctx, CilInstructionCollection Il, ModuleDefinition Module) NewEmitContext()
    {
        var module = new ModuleDefinition("StructCoverage", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var intrinsicsType = new TypeDefinition("NativeIntrinsics", "Il2CppStudio.Native",
            TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, corlib.Object.Type);
        MethodDefinition Dummy(string name, MethodSignature sig)
        {
            var m = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static, sig);
            intrinsicsType.Methods.Add(m);
            return m;
        }
        var reinterpret = Dummy("Reinterpret",
            MethodSignature.CreateStatic(new GenericParameterSignature(GenericParameterType.Method, 0), 1, [corlib.Object]));
        reinterpret.GenericParameters.Add(new GenericParameter("T"));
        var intrinsics = new NativeIntrinsics
        {
            Type = intrinsicsType,
            Asm = Dummy("Asm", MethodSignature.CreateStatic(corlib.Int64, 0, [corlib.String])),
            Stmt = Dummy("Stmt", MethodSignature.CreateStatic(corlib.Void, 0, [corlib.String])),
            CallNative = Dummy("CallNative", MethodSignature.CreateStatic(corlib.Int64, 0,
                [corlib.String, corlib.Int64, corlib.Int64, corlib.Int64, corlib.Int64])),
            Reinterpret = reinterpret,
            AsRef = Dummy("AsRef",
                MethodSignature.CreateStatic(new GenericParameterSignature(GenericParameterType.Method, 0), 1, [corlib.Object])),
        };
        module.TopLevelTypes.Add(intrinsicsType);
        var il = new CilInstructionCollection(new CilMethodBody());
        return (new EmitContext(il, module, intrinsics), il, module);
    }

    private static TypeSignature StructType(ModuleDefinition module) =>
        new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "DateTime")
            .ToTypeSignature(isValueType: true);

    [Fact]
    public void WholeStructChunk_ExactTypeConsumer_EmitsProvenValue()
    {
        var (ctx, il, module) = NewEmitContext();
        var local = new LocalExpr(new CilLocalVariable(StructType(module)));
        var chunk = new StructChunkExpr(local, 0, 16) { ProvenValue = local, Coverage = "whole" };

        Expr.EmitAs(ctx, chunk, StructType(module));

        Assert.Single(il);
        Assert.Equal(CilCode.Ldloc, il[0].OpCode.Code);
    }

    [Fact]
    public void WholeStructChunk_OtherTypeConsumer_StaysNativeResidue()
    {
        var (ctx, il, module) = NewEmitContext();
        var local = new LocalExpr(new CilLocalVariable(StructType(module)));
        var chunk = new StructChunkExpr(local, 0, 16) { ProvenValue = local, Coverage = "whole" };

        Expr.EmitAs(ctx, chunk, module.CorLibTypeFactory.Int64);

        Assert.Contains(il, i => i.OpCode.Code == CilCode.Call);
    }

    [Fact]
    public void PartialStructChunk_ExactTypeConsumer_StaysNativeResidue()
    {
        var (ctx, il, module) = NewEmitContext();
        var local = new LocalExpr(new CilLocalVariable(StructType(module)));
        // Half of a 16-byte struct: no proven value, reconstructing would invent bytes.
        var chunk = new StructChunkExpr(local, 0, 8) { Coverage = "partial" };

        Expr.EmitAs(ctx, chunk, StructType(module));

        Assert.Contains(il, i => i.OpCode.Code == CilCode.Call);
    }

    [Fact]
    public void ExactFieldChunk_FieldTypeConsumer_EmitsProvenFieldValue()
    {
        var (ctx, il, module) = NewEmitContext();
        var structLocal = new LocalExpr(new CilLocalVariable(StructType(module)));
        var fieldValue = new LocalExpr(new CilLocalVariable(module.CorLibTypeFactory.Int32));
        var chunk = new StructChunkExpr(structLocal, 4, 4) { ProvenValue = fieldValue, Coverage = "field" };

        Expr.EmitAs(ctx, chunk, module.CorLibTypeFactory.Int32);

        Assert.Single(il);
        Assert.Equal(CilCode.Ldloc, il[0].OpCode.Code);
    }

    [Fact]
    public void WholeStructChunk_BareValueConsumer_StaysNativeResidue()
    {
        var (ctx, il, module) = NewEmitContext();
        var local = new LocalExpr(new CilLocalVariable(StructType(module)));
        var chunk = new StructChunkExpr(local, 0, 16) { ProvenValue = local, Coverage = "whole" };

        // A bare consumer has no proven target type: the chunk bits are not the
        // struct value, so residue stays visible. Only EmitAs with the exact
        // proven type substitutes.
        chunk.Emit(ctx);

        Assert.Contains(il, i => i.OpCode.Code == CilCode.Call);
    }

    [Fact]
    public void PartialStructChunk_BareValueConsumer_StaysNativeResidue()
    {
        var (ctx, il, module) = NewEmitContext();
        var local = new LocalExpr(new CilLocalVariable(StructType(module)));
        var chunk = new StructChunkExpr(local, 0, 8) { Coverage = "partial" };

        chunk.Emit(ctx);

        Assert.Contains(il, i => i.OpCode.Code == CilCode.Call);
    }
}
