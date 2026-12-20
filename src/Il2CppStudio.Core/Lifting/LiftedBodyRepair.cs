using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Post-lift repair: anchor dangling branch/switch/handler labels instead of
/// discarding the whole body. A label dangles when it references no instruction
/// in its body — typically a conditional branch or switch case targeting a join
/// block that was inlined into its other predecessors and therefore never got a
/// Nop anchor. Pointing such edges at an explicit terminal
/// (<c>nop; ldnull; throw</c>) keeps 99% of the lifted body instead of
/// quarantining the entire method, and the broken edge shows up in decompiled
/// C# as a plain <c>throw null;</c>.
/// </summary>
public static class LiftedBodyRepair
{
    /// <summary>Anchors every dangling label to a terminal throw. Returns the repair count.</summary>
    public static int AnchorDanglingLabels(CilMethodBody body)
    {
        var owned = new HashSet<CilInstruction>(body.Instructions);
        // Labels with no instruction compare equal to each other (both have offset 0), so a value-equality
        // set would collapse them and leave all but one dangling. Track the label instances themselves.
        var dangling = new HashSet<CilInstructionLabel>(ReferenceEqualityComparer.Instance);
        foreach (var ins in body.Instructions)
        {
            switch (ins.Operand)
            {
                case CilInstructionLabel single:
                    if (!IsOwned(single, owned)) dangling.Add(single);
                    break;
                case IList<ICilLabel> cases:
                    foreach (var l in cases)
                        if (l is CilInstructionLabel il && !IsOwned(il, owned)) dangling.Add(il);
                    break;
                case IList<CilInstructionLabel> cases:
                    foreach (var l in cases)
                        if (!IsOwned(l, owned)) dangling.Add(l);
                    break;
            }
        }
        foreach (var h in body.ExceptionHandlers)
        {
            // Handler boundaries are ICilLabel; only instruction labels can be judged pre-write.
            if (h.TryStart is CilInstructionLabel l1 && !IsOwned(l1, owned)) dangling.Add(l1);
            if (h.TryEnd is CilInstructionLabel l2 && !IsOwned(l2, owned)) dangling.Add(l2);
            if (h.HandlerStart is CilInstructionLabel l3 && !IsOwned(l3, owned)) dangling.Add(l3);
            if (h.HandlerEnd is CilInstructionLabel l4 && !IsOwned(l4, owned)) dangling.Add(l4);
            if (h.FilterStart is CilInstructionLabel l5 && !IsOwned(l5, owned)) dangling.Add(l5);
        }
        if (dangling.Count == 0) return 0;
        var anchor = body.Instructions.Add(CilOpCodes.Nop);
        body.Instructions.Add(CilOpCodes.Ldnull);
        body.Instructions.Add(CilOpCodes.Throw);
        foreach (var l in dangling) l.Instruction = anchor;
        return dangling.Count;
    }

    /// <summary>
    /// A conversion operator is exported with a by-value operand (C# has no by-ref conversion operators), but IL2CPP
    /// passes that operand by reference, so the lifted call still takes the address of a temporary. Against the
    /// by-value signature the address is meaningless and ILSpy prints it as <c>(T)(&amp;expr)</c>, which is not C#.
    /// Loading the operand itself keeps the call well-typed.
    /// </summary>
    public static int DropByRefConversionOperandAddresses(CilMethodBody body)
    {
        var repaired = 0;
        for (var i = 1; i < body.Instructions.Count; i++)
        {
            var call = body.Instructions[i];
            if (call.OpCode.Code is not (CilCode.Call or CilCode.Callvirt)) continue;
            if (call.Operand is not IMethodDescriptor method
                || (method.Name != "op_Implicit" && method.Name != "op_Explicit")) continue;
            if (method.Signature is not { ParameterTypes.Count: 1 } sig || sig.ParameterTypes[0] is ByReferenceTypeSignature)
                continue;
            var operand = body.Instructions[i - 1];
            switch (operand.OpCode.Code)
            {
                case CilCode.Ldloca:
                case CilCode.Ldloca_S:
                    operand.OpCode = CilOpCodes.Ldloc;
                    break;
                case CilCode.Ldarga:
                case CilCode.Ldarga_S:
                    operand.OpCode = CilOpCodes.Ldarg;
                    break;
                case CilCode.Ldflda:
                    operand.OpCode = CilOpCodes.Ldfld;
                    break;
                default:
                    continue;
            }
            repaired++;
        }
        return repaired;
    }

    private static bool IsOwned(CilInstructionLabel? label, HashSet<CilInstruction> owned) =>
        label?.Instruction is { } target && owned.Contains(target);
}
