using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// A spill/join local whose every store in the completed body writes a
/// zero constant (or which is never stored at all, so local
/// initialisation leaves it zero) and whose address is never taken
/// holds exactly the null reference when it flows into a reference
/// slot. The register value was a proven null arm of a join (or a
/// cleared register) that lost its identity when it was spilled into
/// an integer-typed local, so the consumer emitted a reinterpretation
/// of a boxed zero instead of <c>ldnull</c>. Rewriting that one
/// pattern is exact: the bits are proven zero on every path that
/// reaches the consumer, because every assignment in the whole body
/// is accounted for here, including loop back-edges and handler
/// regions the emission order had not reached yet. Any non-zero or
/// unclassified store, any address-taken use, and any value-type or
/// by-reference target decline and keep the visible residue.
/// </summary>
public static class ProvenNullLocals
{
    /// <summary>
    /// Rewrites <c>ldloc L; box; call Reinterpret&lt;T&gt;</c> (T a
    /// reference type) to <c>ldnull</c> in place when L is proven
    /// zero as described above. In-place mutation leaves
    /// <c>nop</c>s so branch targets and handler boundaries inside
    /// the sequence stay anchored. Returns the rewrite count.
    /// </summary>
    public static int Apply(CilMethodBody body, NativeIntrinsics intrinsics)
    {
        if (EnvSwitches.IsOn(EnvSwitches.NoProvenNullLocal))
            return 0;
        var instructions = body.Instructions;
        var jumpTargets = JumpTargets(body);
        var provenZero = new Dictionary<CilLocalVariable, bool>();
        var rewritten = 0;
        for (var i = 0; i + 2 < instructions.Count; i++)
        {
            var load = instructions[i];
            var box = instructions[i + 1];
            var call = instructions[i + 2];
            if (box.OpCode.Code != CilCode.Box || call.OpCode.Code != CilCode.Call)
                continue;
            if (!IsReinterpretCall(call, intrinsics, out var target) || target is null)
                continue;
            if (target.IsValueType || target is ByReferenceTypeSignature)
                continue;
            // A jump into the middle of the sequence would execute the
            // box/reinterpretation on a different stack value.
            if (jumpTargets.Contains(box) || jumpTargets.Contains(call))
                continue;
            var producerIsZero = IsZeroConstant(load)
                || LocalOf(body, load) is { } local && IsProvenZero(body, local, jumpTargets, provenZero);
            if (!producerIsZero) continue;

            load.OpCode = CilOpCodes.Ldnull;
            load.Operand = null;
            if (target is GenericParameterSignature)
            {
                box.OpCode = CilOpCodes.Unbox_Any;
                box.Operand = Expr.TypeToken(target);
            }
            else
            {
                box.OpCode = CilOpCodes.Nop;
                box.Operand = null;
            }
            call.OpCode = CilOpCodes.Nop;
            call.Operand = null;
            rewritten++;
            ShapeCounters.Hit($"proven-null-local:target={target.ElementType}");
        }
        return rewritten;
    }

    private static bool IsReinterpretCall(CilInstruction call, NativeIntrinsics intrinsics,
        out TypeSignature? target)
    {
        target = null;
        if (call.Operand is not MethodSpecification spec
            || !ReferenceEquals(spec.Method, intrinsics.Reinterpret)
            || spec.Signature is not GenericInstanceMethodSignature generic
            || generic.TypeArguments.Count != 1)
            return false;
        target = generic.TypeArguments[0];
        return true;
    }

    private static CilLocalVariable? LocalOf(CilMethodBody body, CilInstruction ins) =>
        ins.OpCode.Code switch
        {
            CilCode.Ldloc or CilCode.Ldloc_S => ins.Operand as CilLocalVariable,
            CilCode.Ldloc_0 => LocalAt(body, 0),
            CilCode.Ldloc_1 => LocalAt(body, 1),
            CilCode.Ldloc_2 => LocalAt(body, 2),
            CilCode.Ldloc_3 => LocalAt(body, 3),
            _ => null,
        };

    private static CilLocalVariable? LocalAt(CilMethodBody? body, int index) =>
        body is not null && index < body.LocalVariables.Count
            ? body.LocalVariables[index] : null;

    private static bool IsProvenZero(CilMethodBody body, CilLocalVariable local,
        HashSet<CilInstruction> jumpTargets, Dictionary<CilLocalVariable, bool> cache)
    {
        if (cache.TryGetValue(local, out var cached)) return cached;
        var proven = ScanProvenZero(body, local, jumpTargets);
        cache[local] = proven;
        return proven;
    }

    private static bool ScanProvenZero(CilMethodBody body, CilLocalVariable local,
        HashSet<CilInstruction> jumpTargets)
    {
        // Local initialisation is part of the proof for a never-stored
        // local; without it the value would be indeterminate.
        if (!body.InitializeLocals) return false;
        var instructions = body.Instructions;
        for (var i = 0; i < instructions.Count; i++)
        {
            var ins = instructions[i];
            if (IsAddressOf(ins, body, local)) return false;
            if (!IsStoreTo(ins, body, local)) continue;
            if (!StoreWritesZero(instructions, i, jumpTargets)) return false;
        }
        return true;
    }

    private static bool StoreWritesZero(CilInstructionCollection instructions, int storeIndex,
        HashSet<CilInstruction> jumpTargets)
    {
        // A jump to the store or to a conversion in front of it would
        // store a different stack value than the constant behind it.
        if (jumpTargets.Contains(instructions[storeIndex])) return false;
        // Walk back through numeric conversions: the value on top of
        // the stack at the store is the converted zero constant.
        var i = storeIndex - 1;
        while (i >= 0 && IsNumericConversion(instructions[i].OpCode.Code))
        {
            if (jumpTargets.Contains(instructions[i])) return false;
            i--;
        }
        return i >= 0 && IsZeroConstant(instructions[i]);
    }

    private static HashSet<CilInstruction> JumpTargets(CilMethodBody body)
    {
        var targets = new HashSet<CilInstruction>();
        void Add(ICilLabel? label)
        {
            if (label is CilInstructionLabel { Instruction: { } instruction }) targets.Add(instruction);
        }
        foreach (var ins in body.Instructions)
        {
            if (ins.Operand is CilInstructionLabel label) Add(label);
            else if (ins.Operand is CilInstructionLabel[] labels)
                foreach (var entry in labels) Add(entry);
        }
        foreach (var handler in body.ExceptionHandlers)
        {
            Add(handler.TryStart);
            Add(handler.TryEnd);
            Add(handler.HandlerStart);
            Add(handler.HandlerEnd);
            Add(handler.FilterStart);
        }
        return targets;
    }

    private static bool IsNumericConversion(CilCode code) => code is
        CilCode.Conv_I or CilCode.Conv_U or CilCode.Conv_I1 or CilCode.Conv_U1
        or CilCode.Conv_I2 or CilCode.Conv_U2 or CilCode.Conv_I4 or CilCode.Conv_U4
        or CilCode.Conv_I8 or CilCode.Conv_U8 or CilCode.Conv_R4 or CilCode.Conv_R8
        or CilCode.Conv_R_Un;

    private static bool IsZeroConstant(CilInstruction ins) => ins.OpCode.Code switch
    {
        CilCode.Ldnull or CilCode.Ldc_I4_0 => true,
        CilCode.Ldc_I4 => ins.Operand is int i32 && i32 == 0,
        CilCode.Ldc_I4_S => ins.Operand is sbyte sb && sb == 0,
        CilCode.Ldc_I8 => ins.Operand is long i64 && i64 == 0,
        // +0.0 only: -0.0 has the sign bit set and is not a null pointer.
        CilCode.Ldc_R4 => ins.Operand is float f && BitConverter.SingleToInt32Bits(f) == 0,
        CilCode.Ldc_R8 => ins.Operand is double d && BitConverter.DoubleToInt64Bits(d) == 0,
        _ => false,
    };

    private static bool IsStoreTo(CilInstruction ins, CilMethodBody body, CilLocalVariable local) =>
        ins.OpCode.Code switch
        {
            CilCode.Stloc or CilCode.Stloc_S => ReferenceEquals(ins.Operand, local),
            CilCode.Stloc_0 => ReferenceEquals(LocalAt(body, 0), local),
            CilCode.Stloc_1 => ReferenceEquals(LocalAt(body, 1), local),
            CilCode.Stloc_2 => ReferenceEquals(LocalAt(body, 2), local),
            CilCode.Stloc_3 => ReferenceEquals(LocalAt(body, 3), local),
            _ => false,
        };

    private static bool IsAddressOf(CilInstruction ins, CilMethodBody body, CilLocalVariable local) =>
        ins.OpCode.Code switch
        {
            CilCode.Ldloca or CilCode.Ldloca_S => ReferenceEquals(ins.Operand, local),
            _ => false,
        };
}
