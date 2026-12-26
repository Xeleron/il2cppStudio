using AsmResolver;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic fixtures: a spill/join local proven zero on every store
/// in the completed body is exactly the null reference at a reference
/// consumer, so the boxed-zero reinterpretation rewrites to
/// <c>ldnull</c>. Any non-zero or unclassified store, an
/// address-taken local, a jump into the sequence, or a value-type
/// target declines and keeps the visible residue. Generic shapes
/// only.
/// </summary>
public sealed class ProvenNullLocalTests
{
    private sealed class Fixture
    {
        public required ModuleDefinition Module { get; init; }
        public required NativeIntrinsics Intrinsics { get; init; }
        public required CilMethodBody Body { get; init; }
        public CorLibTypeFactory CorLib => Module.CorLibTypeFactory;

        public CilLocalVariable AddLocal(TypeSignature type)
        {
            var local = new CilLocalVariable(type);
            Body.LocalVariables.Add(local);
            return local;
        }

        public void EmitReinterpretOf(CilLocalVariable local, TypeSignature target)
        {
            Body.Instructions.Add(CilOpCodes.Ldloc, local);
            Body.Instructions.Add(CilOpCodes.Box, CorLib.Int64.Type);
            Body.Instructions.Add(CilOpCodes.Call, new MethodSpecification(
                Intrinsics.Reinterpret, new GenericInstanceMethodSignature([target])));
        }
    }

    private static Fixture NewFixture(bool initializeLocals = true)
    {
        var module = new ModuleDefinition("ProvenNullLocal", KnownCorLibs.SystemRuntime_v8_0_0_0);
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
        return new Fixture
        {
            Module = module,
            Intrinsics = intrinsics,
            Body = new CilMethodBody { InitializeLocals = initializeLocals },
        };
    }

    [Fact]
    public void ZeroOnlyStores_RewriteToLdnull()
    {
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int64);
        // Two zero arms of a join, one through a conversion.
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I4_0);
        f.Body.Instructions.Add(CilOpCodes.Conv_I8);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.EmitReinterpretOf(local, f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, ProvenNullLocals.Apply(f.Body, f.Intrinsics));
        Assert.Contains(f.Body.Instructions, i => i.OpCode.Code == CilCode.Ldnull);
        Assert.DoesNotContain(f.Body.Instructions, i => i.OpCode.Code == CilCode.Call);
    }

    [Fact]
    public void NeverStoredLocal_RewriteToLdnull()
    {
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int64);
        f.EmitReinterpretOf(local, f.CorLib.String);
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, ProvenNullLocals.Apply(f.Body, f.Intrinsics));
        Assert.Contains(f.Body.Instructions, i => i.OpCode.Code == CilCode.Ldnull);
    }

    [Fact]
    public void GenericParameterTarget_RewriteToLdnullUnboxAny()
    {
        var f = NewFixture();
        var local = f.AddLocal(f.CorLib.Int64);
        f.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        f.Body.Instructions.Add(CilOpCodes.Stloc, local);
        f.EmitReinterpretOf(local, new GenericParameterSignature(GenericParameterType.Type, 0));
        f.Body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, ProvenNullLocals.Apply(f.Body, f.Intrinsics));
        Assert.Contains(f.Body.Instructions, i => i.OpCode.Code == CilCode.Ldnull);
        Assert.Contains(f.Body.Instructions, i => i.OpCode.Code == CilCode.Unbox_Any);
        Assert.DoesNotContain(f.Body.Instructions, i => i.OpCode.Code == CilCode.Call);
    }

    [Fact]
    public void NonZeroOrUnclassifiedStore_Declines()
    {
        var nonZero = NewFixture();
        var a = nonZero.AddLocal(nonZero.CorLib.Int64);
        nonZero.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        nonZero.Body.Instructions.Add(CilOpCodes.Stloc, a);
        nonZero.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0x1234L);
        nonZero.Body.Instructions.Add(CilOpCodes.Stloc, a);
        nonZero.EmitReinterpretOf(a, nonZero.CorLib.String);
        nonZero.Body.Instructions.Add(CilOpCodes.Ret);
        Assert.Equal(0, ProvenNullLocals.Apply(nonZero.Body, nonZero.Intrinsics));
        Assert.Contains(nonZero.Body.Instructions, i => i.OpCode.Code == CilCode.Call);

        var unclassified = NewFixture();
        var b = unclassified.AddLocal(unclassified.CorLib.Int64);
        var other = unclassified.AddLocal(unclassified.CorLib.Int64);
        unclassified.Body.Instructions.Add(CilOpCodes.Ldloc, other);
        unclassified.Body.Instructions.Add(CilOpCodes.Stloc, b);
        unclassified.EmitReinterpretOf(b, unclassified.CorLib.String);
        unclassified.Body.Instructions.Add(CilOpCodes.Ret);
        Assert.Equal(0, ProvenNullLocals.Apply(unclassified.Body, unclassified.Intrinsics));
    }

    [Fact]
    public void AddressTakenOrUninitializedOrValueTarget_Declines()
    {
        var addressed = NewFixture();
        var a = addressed.AddLocal(addressed.CorLib.Int64);
        addressed.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        addressed.Body.Instructions.Add(CilOpCodes.Stloc, a);
        addressed.Body.Instructions.Add(CilOpCodes.Ldloca, a);
        addressed.Body.Instructions.Add(CilOpCodes.Pop);
        addressed.EmitReinterpretOf(a, addressed.CorLib.String);
        addressed.Body.Instructions.Add(CilOpCodes.Ret);
        Assert.Equal(0, ProvenNullLocals.Apply(addressed.Body, addressed.Intrinsics));

        var uninitialized = NewFixture(initializeLocals: false);
        var b = uninitialized.AddLocal(uninitialized.CorLib.Int64);
        uninitialized.EmitReinterpretOf(b, uninitialized.CorLib.String);
        uninitialized.Body.Instructions.Add(CilOpCodes.Ret);
        Assert.Equal(0, ProvenNullLocals.Apply(uninitialized.Body, uninitialized.Intrinsics));

        var valueTarget = NewFixture();
        var c = valueTarget.AddLocal(valueTarget.CorLib.Int64);
        valueTarget.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        valueTarget.Body.Instructions.Add(CilOpCodes.Stloc, c);
        valueTarget.EmitReinterpretOf(c, valueTarget.CorLib.Int64);
        valueTarget.Body.Instructions.Add(CilOpCodes.Ret);
        Assert.Equal(0, ProvenNullLocals.Apply(valueTarget.Body, valueTarget.Intrinsics));
    }

    [Fact]
    public void JumpIntoSequenceOrStore_Declines()
    {
        var intoSequence = NewFixture();
        var a = intoSequence.AddLocal(intoSequence.CorLib.Int64);
        intoSequence.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        intoSequence.Body.Instructions.Add(CilOpCodes.Stloc, a);
        intoSequence.EmitReinterpretOf(a, intoSequence.CorLib.String);
        var box = intoSequence.Body.Instructions[3];
        intoSequence.Body.Instructions.Add(CilOpCodes.Br, new CilInstructionLabel { Instruction = box });
        intoSequence.Body.Instructions.Add(CilOpCodes.Ret);
        Assert.Equal(0, ProvenNullLocals.Apply(intoSequence.Body, intoSequence.Intrinsics));

        var intoStore = NewFixture();
        var b = intoStore.AddLocal(intoStore.CorLib.Int64);
        intoStore.Body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
        var store = intoStore.Body.Instructions.Add(CilOpCodes.Stloc, b);
        intoStore.EmitReinterpretOf(b, intoStore.CorLib.String);
        intoStore.Body.Instructions.Add(CilOpCodes.Br, new CilInstructionLabel { Instruction = store });
        intoStore.Body.Instructions.Add(CilOpCodes.Ret);
        Assert.Equal(0, ProvenNullLocals.Apply(intoStore.Body, intoStore.Intrinsics));
    }
}
