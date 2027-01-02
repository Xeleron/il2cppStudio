using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic fixtures: the add-first struct field store
/// (<c>add rcx, fieldOffset; mov [rcx], value; jmp write-barrier</c>) and the
/// ledger naming of stores whose target stays unproven. Generic shapes only.
/// </summary>
public sealed class StructFieldAddressStoreTests
{
    private static (EmitContext Ctx, CilInstructionCollection Il, ModuleDefinition Module) NewEmitContext()
    {
        var module = new ModuleDefinition("Synthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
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

    private static MemoryResolver NewResolver(ModuleDefinition module) =>
        new(null!, null!, null!, null!, null!, module, [], pointerSize: 8);

    [Fact]
    public void StoreThroughStructFieldAddress_EmitsProvenFieldStoreWithoutMarker()
    {
        // The shape ResolveFieldAddress now produces for an add-adjusted struct
        // `this`: the address of a reference field. Storing through it at
        // displacement 0 is the proven field assignment, not a marker.
        var (ctx, il, module) = NewEmitContext();
        var corlib = module.CorLibTypeFactory;
        var widget = new TypeDefinition("Synthetic", "Widget",
            TypeAttributes.Public | TypeAttributes.Sealed,
            corlib.CorLibScope.CreateTypeReference("System", "ValueType"));
        var field = new FieldDefinition("Value", FieldAttributes.Public, new FieldSignature(corlib.String));
        widget.Fields.Add(field);
        module.TopLevelTypes.Add(widget);
        var thisStruct = new ThisStructExpr(widget.ToTypeSignature(isValueType: true));
        var fieldAddress = new AddressExpr(new FieldExpr(thisStruct, field, corlib.String));
        var value = new LocalExpr(new CilLocalVariable(corlib.String));

        var stored = NewResolver(module).Store(ctx, fieldAddress, null, 1, 0, 8, value);

        Assert.True(stored);
        Assert.Equal(
            [CilCode.Ldarg_0, CilCode.Ldflda, CilCode.Ldloc, CilCode.Stind_Ref],
            il.Select(i => i.OpCode.Code).ToArray());
        Assert.Same(field, il[1].Operand);
    }

    [Fact]
    public void ResolveFieldAddress_StructAddressWithoutLayout_Declines()
    {
        // No metadata layout for the struct type: the add-adjusted address must
        // decline, not guess a field.
        var (_, _, module) = NewEmitContext();
        var structType = new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "Synthetic", "Widget")
            .ToTypeSignature(isValueType: true);
        var thisAddress = new AddressExpr(new ThisStructExpr(structType));

        Assert.Null(NewResolver(module).ResolveFieldAddress(thisAddress, 8));
    }

    [Theory]
    [InlineData("same", null)]
    [InlineData("sret", "return-buffer")]
    [InlineData("float", "return-class")]
    [InlineData("parameter", "argument-class")]
    public void RebindingClassifiesTheFirstLayoutDifference(string mutation, string? expected)
    {
        using var abi = ArgumentLocations.Push(NativeAbi.Win64);
        var (_, _, module) = NewEmitContext();
        var types = module.CorLibTypeFactory;
        var original = new MethodShape(0, false, false, false, types.Int32, [types.Int32]);
        var candidate = original with
        {
            HasReturnBuffer = mutation == "sret",
            ReturnType = mutation == "float" ? types.Single : types.Int32,
            Parameters = [mutation == "parameter" ? types.Double : types.Int32],
        };
        Assert.Equal(expected, CallEmitter.Win64LayoutDifference(original, candidate, NewResolver(module)));
    }

    [Fact]
    public void UnprovenStore_RecordsFallbackSiteForLedgerNaming()
    {
        // A store through an untracked native base stays a visible marker, and
        // its site is recorded so the ledger can name it unresolved instead of
        // booking the visited instruction as reconstructed.
        var (ctx, il, module) = NewEmitContext();
        var body = il.Owner;
        var regs = new RegisterTracker(body, module.CorLibTypeFactory);
        var writer = new OperandWriter(regs, new StructSlotTable(regs), NewResolver(module));
        regs.Set(Iced.Intel.Register.RCX, new NativeExpr("native base"));
        var mov = Iced.Intel.Instruction.Create(
            Iced.Intel.Code.Mov_rm64_r64,
            new Iced.Intel.MemoryOperand(Iced.Intel.Register.RCX, 0L),
            Iced.Intel.Register.RDX);
        mov.IP = 0x1000;

        static long Unknown() => ShapeCounters.Snapshot().FirstOrDefault(p => p.Key == "unresolved-store:marker:unknown-base").Value;
        var before = Unknown();
        writer.Write(ctx, mov, new ConstExpr(1, ValueKind.I8));

        Assert.True(Unknown() >= before + (ShapeCounters.Enabled ? 1 : 0));
        Assert.Equal(1, writer.Fallbacks);
        Assert.Equal([0x1000UL], writer.FallbackSites);
        Assert.Contains(il, i => i.OpCode.Code == CilCode.Call);
    }

    [Fact]
    public void MarkerOnlyStoreBody_CensusNamesUnresolvedStoreTarget()
    {
        // Regression shape: native=3, one statement marker, nothing else. With
        // the store booked unresolved the census reason names why; the body can
        // no longer present as ledger-clean.
        var identity = new MethodIdentity("Synthetic", "Widget", "SetValue", "void SetValue(string)",
            "0x06000001", "0x1000");
        var ledger = LedgerBuilder.Build(identity, 3,
        [
            new LedgerEntry(LedgerDisposition.Reconstructed, 1),
            new LedgerEntry(LedgerDisposition.BoilerplateElided, 1,
                ProofRuleId: LedgerProofRules.RuntimeHelperCall),
            new LedgerEntry(LedgerDisposition.Unresolved, 1, LedgerReasonCodes.UnresolvedStoreTarget,
                Evidence: new LedgerEvidence(Target: "mov [rcx], rdx", SiteRva: "0x1004",
                    MissingProof: "store target was not proven to be a field, element or local")),
        ]);
        var method = CensusClassifier.Classify(new CensusMethodInput(
            identity, ledger, LiftAttempted: true, LiftSucceeded: true, LiftError: null,
            HasBody: true, IsPlaceholderBody: false, IsTrivialBody: false,
            CilInstructions: 3, NonMarkerInstructions: 0,
            IntrinsicCounts: new Dictionary<string, int> { ["Stmt"] = 1 },
            IsDeclarationOnly: false, IsSubstitutedAssembly: false));

        Assert.Equal(CensusCategory.MarkerOnly, method.Category);
        Assert.Contains(LedgerReasonCodes.UnresolvedStoreTarget, method.ReasonCodes);
        Assert.Equal(1, method.Ledger.CountOf(LedgerDisposition.Unresolved));
    }
}
