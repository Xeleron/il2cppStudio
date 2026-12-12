using Iced.Intel;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Proves that a lookup result supplies both fields of the next indirect call in the same block.</summary>
internal static class InterfaceInvokePair
{
    private enum Value { Unknown, Saved, InvokeData, MethodPointer, MethodInfo }

    internal static int FindCall(IReadOnlyList<Instruction> instructions, IReadOnlySet<int> elided,
        int start, int end, int arity, Span<Register> sources)
    {
        var values = new Dictionary<Register, (Value Kind, Register Source)> { [Register.RAX] = (Value.InvokeData, Register.None) };
        var methodInfoRegister = ArgumentLocations.IntArg(arity + 1, NativeAbi.Win64);
        for (var i = start; i < Math.Min(end, start + 12); i++)
        {
            if (elided.Contains(i)) return -1;
            var ins = instructions[i];
            if (ins.FlowControl == FlowControl.IndirectCall)
            {
                var target = ins.Op0Kind switch
                {
                    OpKind.Register => Read(ins.Op0Register).Kind,
                    OpKind.Memory => Load(ins).Kind,
                    _ => Value.Unknown,
                };
                if (target != Value.MethodPointer || Read(methodInfoRegister).Kind != Value.MethodInfo) return -1;
                for (var pos = 0; pos <= arity; pos++)
                {
                    var source = Read(ArgumentLocations.IntArg(pos, NativeAbi.Win64));
                    if (source.Kind != Value.Saved) return -1;
                    sources[pos] = source.Source;
                }
                return i;
            }

            if (ins.Mnemonic == Mnemonic.Nop) continue;
            if (ins is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register } || !IsVolatile(ins.Op0Register))
                return -1;
            var value = ins.Op1Kind switch
            {
                OpKind.Register => Read(ins.Op1Register),
                OpKind.Memory => Load(ins),
                _ => default,
            };
            if (value.Kind == Value.Unknown) return -1;
            values[ins.Op0Register] = value;
        }
        return -1;

        (Value Kind, Register Source) Read(Register register) =>
            register is Register.RBX or Register.RBP or Register.RSI or Register.RDI or >= Register.R12 and <= Register.R15
                ? (Value.Saved, register)
                : values.GetValueOrDefault(register);

        (Value Kind, Register Source) Load(in Instruction ins)
        {
            if (ins.SegmentPrefix != Register.None || ins.MemoryIndex != Register.None || ins.MemorySize.GetSize() != 8
                || Read(ins.MemoryBase).Kind != Value.InvokeData) return default;
            return ins.MemoryDisplacement64 switch
            {
                0 => (Value.MethodPointer, Register.None),
                8 => (Value.MethodInfo, Register.None),
                _ => default,
            };
        }
    }

    private static bool IsVolatile(Register register) =>
        register is Register.RAX or Register.RCX or Register.RDX or Register.R8 or Register.R9 or Register.R10 or Register.R11;
}
