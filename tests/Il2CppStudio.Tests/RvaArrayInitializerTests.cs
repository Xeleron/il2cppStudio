using AsmResolver;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Lifting;
using Xunit;

namespace Il2CppStudio.Tests;

public sealed class RvaArrayInitializerTests
{
    [Fact]
    public void SeparatedAllocation_EmitsExactBytesAfterInterveningWork()
    {
        byte[] bytes = [0, 7, 128, 255];
        var (ctx, target, local, argumentStart) = Fixture(bytes);
        var prefix = ctx.IL.Take(argumentStart).ToArray();

        Assert.True(RvaArrayInitializer.TryEmit(ctx, target, argumentStart));

        Assert.Equal(prefix, ctx.IL.Take(argumentStart));
        Assert.Equal(argumentStart + bytes.Length * 4, ctx.IL.Count);
        for (var index = 0; index < bytes.Length; index++)
        {
            var start = argumentStart + index * 4;
            Assert.Equal(CilCode.Ldloc, ctx.IL[start].OpCode.Code);
            Assert.Same(local, ctx.IL[start].Operand);
            Assert.Equal(index, ctx.IL[start + 1].GetLdcI4Constant());
            Assert.Equal(bytes[index], ctx.IL[start + 2].GetLdcI4Constant());
            Assert.Equal(CilCode.Stelem_I1, ctx.IL[start + 3].OpCode.Code);
        }
    }

    [Theory]
    [InlineData("adjacent")]
    [InlineData("missing-payload")]
    [InlineData("missing-rva-flag")]
    [InlineData("mismatched-size")]
    [InlineData("nonliteral-length")]
    [InlineData("non-byte-array")]
    [InlineData("large-payload")]
    [InlineData("different-target")]
    [InlineData("different-signature")]
    [InlineData("block-boundary")]
    [InlineData("control-transfer")]
    [InlineData("reassigned")]
    [InlineData("exposed-array")]
    [InlineData("address-taken")]
    public void UnprovenOrAlreadyRecognizableCall_LeavesArgumentsUnchanged(string variation)
    {
        var (ctx, target, _, argumentStart) = Fixture(variation == "large-payload" ? new byte[33] : [1, 2, 3, 4], variation);
        var before = ctx.IL.ToArray();

        Assert.False(RvaArrayInitializer.TryEmit(ctx, target, argumentStart));

        Assert.Equal(before, ctx.IL);
    }

    private static (EmitContext Context, MemberReference Target, CilLocalVariable Local, int ArgumentStart)
        Fixture(byte[] bytes, string? variation = null)
    {
        var module = new ModuleDefinition("Fixture", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var body = new CilMethodBody();
        var il = body.Instructions;
        var context = new EmitContext(il, module, null!);
        var element = variation == "non-byte-array" ? corlib.SByte : corlib.Byte;
        var local = new CilLocalVariable(new SzArrayTypeSignature(element));
        body.LocalVariables.Add(local);
        var scope = variation == "different-target" ? module : corlib.CorLibScope;
        var helper = new TypeReference(module, scope, "System.Runtime.CompilerServices", "RuntimeHelpers");
        var array = new TypeReference(module, corlib.CorLibScope, "System", "Array").ToTypeSignature(false);
        var handle = new TypeReference(module, corlib.CorLibScope, "System", "RuntimeFieldHandle").ToTypeSignature(true);
        var signature = MethodSignature.CreateStatic(corlib.Void, [array, variation == "different-signature" ? corlib.IntPtr : handle]);
        var target = new MemberReference(helper, "InitializeArray", signature);
        var flags = FieldAttributes.Static | (variation == "missing-rva-flag" ? 0 : FieldAttributes.HasFieldRva);
        var payload = new FieldDefinition("Payload", flags, corlib.Int32)
        {
            FieldRva = variation == "missing-payload" ? null : new DataSegment(bytes),
        };

        il.Add(CilOpCodes.Nop);
        if (variation == "nonliteral-length") il.Add(CilOpCodes.Ldarg_0);
        else il.Add(CilInstruction.CreateLdcI4(bytes.Length + (variation == "mismatched-size" ? 1 : 0)));
        il.Add(CilOpCodes.Newarr, Expr.TypeToken(element));
        il.Add(CilOpCodes.Stloc, local);
        switch (variation)
        {
            case "adjacent":
                break;
            case "block-boundary":
                il.Add(CilOpCodes.Nop);
                break;
            case "control-transfer":
                il.Add(CilOpCodes.Throw);
                break;
            case "reassigned":
                il.Add(CilOpCodes.Ldnull);
                il.Add(CilOpCodes.Stloc, local);
                il.Add(CilOpCodes.Ldc_I4_0);
                il.Add(CilOpCodes.Pop);
                break;
            case "exposed-array":
                il.Add(CilOpCodes.Ldloc, local);
                il.Add(CilOpCodes.Pop);
                break;
            case "address-taken":
                il.Add(CilOpCodes.Ldloca, local);
                il.Add(CilOpCodes.Pop);
                break;
            default:
                il.Add(CilOpCodes.Ldarg_0);
                il.Add(CilOpCodes.Ldc_I4_1);
                il.Add(CilOpCodes.Add);
                il.Add(CilOpCodes.Pop);
                break;
        }
        var argumentStart = il.Count;
        il.Add(CilOpCodes.Ldloc, local);
        il.Add(CilOpCodes.Ldtoken, payload);
        return (context, target, local, argumentStart);
    }
}
