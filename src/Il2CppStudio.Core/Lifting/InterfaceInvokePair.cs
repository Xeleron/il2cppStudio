using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Proves that a lookup result supplies both fields of the next indirect call in the same block.</summary>
internal static class InterfaceInvokePair
{
    private enum Value { Unknown, Saved, InvokeData, MethodPointer, MethodInfo }

    /// <summary>Proves the exact interface instantiation and slot are present on the receiver's native class.</summary>
    internal static bool HasRegisteredSlot(NativeSymbolizer sym, CallEmitter emitter, TypeSignature receiver,
        TypeSignature interfaceType, int slot)
    {
        if (receiver is not TypeDefOrRefSignature { IsValueType: false } concrete) return false;
        var td = emitter.Mem.TypeDefOf(receiver);
        var comparer = SignatureComparer.Default;
        if ((uint)td >= (uint)sym.Metadata.TypeDefinitions.Length
            || !comparer.Equals(emitter.Stubs.TypeRefFor(emitter.Module, td), concrete.Type))
            return false;

        var owner = sym.Metadata.TypeDefinitions[td];
        if (owner.GenericContainerIndex >= 0 || owner.InterfaceOffsetsStart < 0
            || owner.InterfaceOffsetsStart > sym.Metadata.InterfaceOffsets.Length - owner.InterfaceOffsetsCount)
            return false;
        for (var i = 0; i < owner.InterfaceOffsetsCount; i++)
        {
            var entry = sym.Metadata.InterfaceOffsets[owner.InterfaceOffsetsStart + i];
            if (entry.Offset >= 0 && entry.Offset < owner.VtableCount - slot
                && comparer.Equals(emitter.Stubs.ToSig(emitter.Module, entry.InterfaceTypeIndex), interfaceType))
                return true;
        }
        return false;
    }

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

/// <summary>Retains the interface dispatch even if the concrete type has a same-named member.</summary>
internal sealed class InterfaceCastExpr(Expr receiver, TypeSignature interfaceType) : Expr
{
    public override ValueKind Kind => ValueKind.Ref;
    public override TypeSignature Type => interfaceType;

    public override void Emit(EmitContext ctx)
    {
        receiver.Emit(ctx);
        ctx.IL.Add(CilOpCodes.Castclass, TypeToken(interfaceType));
    }
}
