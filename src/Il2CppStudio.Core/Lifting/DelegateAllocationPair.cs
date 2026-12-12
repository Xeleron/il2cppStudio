using Iced.Intel;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Recognizes a fresh allocation passed to a folded delegate constructor and then to a typed consumer.</summary>
internal static class DelegateAllocationPair
{
    internal readonly record struct Site(int Constructor, Register SavedDelegate, Register TargetReceiver, ulong MethodInfo,
        ulong Consumer, Register ConsumerReceiver);

    internal static Site? Match(IReadOnlyList<Instruction> code, IReadOnlySet<int> elided, int start, int end, int index,
        Func<ulong, bool> isTrap)
    {
        if (index <= start || index + 10 >= end || !LoadsGlobal(code[index - 1], Register.RCX)) return null;

        var save = code[index + 1];
        var method = code[index + 3];
        var target = code[index + 4];
        var ctor = code[index + 6];
        if (!Move(save, save.Op0Register, Register.RAX) || !IsSaved(save.Op0Register)
            || !Clears(code[index + 2], Register.R9D) || !LoadsGlobal(method, Register.R8)
            || !Move(target, Register.RDX, target.Op1Register) || !IsSaved(target.Op1Register)
            || target.Op1Register == save.Op0Register || !Move(code[index + 5], Register.RCX, Register.RAX)
            || !IsDirectCall(ctor))
            return null;

        var next = index + 7;
        var test = code[next];
        if (test is { Mnemonic: Mnemonic.Test, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            && test.Op0Register == test.Op1Register && IsSaved(test.Op0Register))
        {
            if (next + 5 >= end || code[next + 1].Mnemonic != Mnemonic.Je
                || !isTrap(code[next + 1].NearBranchTarget))
                return null;
            next += 2;
        }

        var consumerReceiver = code[next + 2].Op1Register;
        var consumer = code[next + 3];
        if (!Clears(code[next], Register.R8D) || !Move(code[next + 1], Register.RDX, save.Op0Register)
            || !IsSaved(consumerReceiver) || consumerReceiver == save.Op0Register
            || !Move(code[next + 2], Register.RCX, consumerReceiver) || !IsDirectCall(consumer)
            || Enumerable.Range(index - 1, next - index + 5).Any(elided.Contains))
            return null;

        return new Site(index + 6, save.Op0Register, target.Op1Register, method.IPRelativeMemoryAddress,
            consumer.NearBranchTarget, consumerReceiver);
    }

    private static bool IsSaved(Register register) =>
        register is Register.RBX or Register.RBP or Register.RSI or Register.RDI or >= Register.R12 and <= Register.R15;

    private static bool Move(in Instruction ins, Register destination, Register source) =>
        ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
        && ins.Op0Register == destination && ins.Op1Register == source;

    private static bool LoadsGlobal(in Instruction ins, Register destination) =>
        ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory, SegmentPrefix: Register.None }
        && ins.Op0Register == destination && ins.IsIPRelativeMemoryOperand && ins.MemorySize.GetSize() == 8;

    private static bool Clears(in Instruction ins, Register register) =>
        ins is { Mnemonic: Mnemonic.Xor, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
        && ins.Op0Register == register && ins.Op1Register == register;

    private static bool IsDirectCall(in Instruction ins) =>
        ins is { FlowControl: FlowControl.Call, Op0Kind: OpKind.NearBranch64 };
}
