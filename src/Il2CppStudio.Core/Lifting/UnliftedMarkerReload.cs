using Iced.Intel;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Proves that an unlifted block leaves a register holding the same metadata marker as the already-lifted paths:
/// the last definite write to the register is a pointer-sized RIP-relative metadata-usage load whose value equals
/// the expected marker, with no conditional write, call clobber or later write in between.
/// </summary>
internal static class UnliftedMarkerReload
{
    internal static bool Matches(IReadOnlyList<Instruction> instructions, IReadOnlySet<int> elided,
        NativeBlock block, Register register, Expr expected,
        Func<ulong, MetadataUsage?> usageAt, Func<MetadataUsage, Expr> usageValue)
    {
        if (expected is not MarkerExpr expectedMarker) return false;
        var full = BlockGraph.Normalize(register);
        if (full == Register.None || !full.IsGPR64()) return false;
        if (ArgumentLocations.Abi != NativeAbi.Win64) return false;
        var isVolatile = Array.IndexOf(CallEmitter.Volatile, full) >= 0;
        var factory = new InstructionInfoFactory();
        var end = Math.Min(block.End, instructions.Count);
        for (var index = end - 1; index >= Math.Max(0, block.Start); index--)
        {
            if (elided.Contains(index)) continue;
            var ins = instructions[index];
            if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                if (isVolatile) return false;
                continue;
            }
            var definiteWrite = false;
            foreach (var use in factory.GetInfo(ins).GetUsedRegisters())
            {
                if (use.Register.GetFullRegister() != full) continue;
                if (use.Access is OpAccess.CondWrite or OpAccess.ReadCondWrite) return false;
                if (use.Access is OpAccess.Write or OpAccess.ReadWrite) definiteWrite = true;
            }
            if (!definiteWrite) continue;
            if (ins is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                    MemorySize: MemorySize.UInt64, MemoryIndex: Register.None, SegmentPrefix: Register.None,
                    IsIPRelativeMemoryOperand: true }
                || ins.Op0Register != full)
                return false;
            var usage = usageAt(ins.IPRelativeMemoryAddress);
            if (usage is null) return false;
            return usageValue(usage.Value) is MarkerExpr marker
                && RegisterTracker.AreStructurallyEqual(marker, expectedMarker);
        }
        return false;
    }
}
