using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Proves that a lookup result supplies both fields of the next indirect call in the same block.</summary>
internal static class InterfaceInvokePair
{
    private enum Value { Unknown, Saved, Literal, InvokeData, MethodPointer, MethodInfo, ReturnBuffer }

    internal readonly record struct StackAddress(Register Base, long Displacement);
    internal readonly record struct ArgumentSource(Register SavedRegister, uint Bits = 0, int KnownBytes = 0);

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
        int start, int end, int arity, bool hasReturnBuffer, Span<ArgumentSource> sources, out StackAddress? returnBuffer) =>
        FindCall(instructions, elided, start, end, arity, hasReturnBuffer, default, sources, out returnBuffer);

    internal static int FindCall(IReadOnlyList<Instruction> instructions, IReadOnlySet<int> elided,
        int start, int end, int arity, bool hasReturnBuffer, ReadOnlySpan<bool> parameterIsFloat,
        Span<ArgumentSource> sources, out StackAddress? returnBuffer)
    {
        returnBuffer = null;
        if (sources.Length < arity + 1) return -1;
        var firstArgument = hasReturnBuffer ? 1 : 0;
        var methodInfoPosition = firstArgument + arity + 1;
        var methodInfoStackOffset = methodInfoPosition >= 4 ? 0x20 + 8L * (methodInfoPosition - 4) : -1;
        var stackMethodInfo = new HashSet<long>();
        var stackValues = new Dictionary<long, ArgumentSource>();

        var values = new Dictionary<Register, (Value Kind, ArgumentSource Source)> { [Register.RAX] = (Value.InvokeData, default) };
        var methodInfoRegister = methodInfoPosition < 4
            ? ArgumentLocations.IntArg(methodInfoPosition, NativeAbi.Win64) : Register.None;
        StackAddress? bufferAddress = null;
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
                var methodInfoOk = methodInfoPosition < 4
                    ? Read(methodInfoRegister).Kind == Value.MethodInfo
                    : stackMethodInfo.Contains(methodInfoStackOffset);
                if (target != Value.MethodPointer || !methodInfoOk
                    || hasReturnBuffer && Read(Register.RCX).Kind != Value.ReturnBuffer)
                    return -1;
                for (var pos = 0; pos <= arity; pos++)
                {
                    var nativePos = firstArgument + pos;
                    (Value Kind, ArgumentSource Source) source;
                    if (nativePos >= 4)
                    {
                        source = stackValues.TryGetValue(0x20 + 8L * (nativePos - 4), out var sv)
                            ? (Value.Saved, sv) : default;
                    }
                    else
                    {
                        var isFloat = pos > 0 && parameterIsFloat.Length > pos - 1 && parameterIsFloat[pos - 1];
                        var reg = isFloat ? FloatArg(nativePos) : ArgumentLocations.IntArg(nativePos, NativeAbi.Win64);
                        source = Read(reg);
                    }
                    if (source.Kind != Value.Saved && (pos == 0 || source.Kind != Value.Literal)) return -1;
                    sources[pos] = source.Source;
                }
                returnBuffer = bufferAddress;
                return i;
            }

            if (ins.Mnemonic == Mnemonic.Nop) continue;
            if (hasReturnBuffer && bufferAddress is null
                && ins is { Mnemonic: Mnemonic.Lea, Op0Kind: OpKind.Register, Op0Register: Register.RCX,
                    Op1Kind: OpKind.Memory, MemoryIndex: Register.None, SegmentPrefix: Register.None }
                && (ins.MemoryBase == Register.RSP || IsSaved(ins.MemoryBase)))
            {
                bufferAddress = new StackAddress(ins.MemoryBase, unchecked((long)ins.MemoryDisplacement64));
                values[Register.RCX] = (Value.ReturnBuffer, default);
                continue;
            }
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Memory && ins.Op1Kind == OpKind.Register
                && ins.MemoryBase == Register.RSP && ins.MemoryIndex == Register.None && ins.SegmentPrefix == Register.None
                && ins.MemorySize.GetSize() == 8)
            {
                var disp = unchecked((long)ins.MemoryDisplacement64);
                var stored = Read(ins.Op1Register);
                if (stored.Kind == Value.MethodInfo) { stackMethodInfo.Add(disp); continue; }
                if (stored.Kind is Value.Saved or Value.Literal) { stackValues[disp] = stored.Source; continue; }
                return -1;
            }
            if (ins.Op0Kind == OpKind.Register && ins.Op0Register.IsXMM() && ins.Op1Kind == OpKind.Register && ins.Op1Register.IsXMM()
                && ins.Mnemonic is Mnemonic.Movaps or Mnemonic.Movapd or Mnemonic.Movss or Mnemonic.Movsd
                    or Mnemonic.Movups or Mnemonic.Movupd or Mnemonic.Movdqa or Mnemonic.Movdqu or Mnemonic.Mov)
            {
                if (!IsVolatile(ins.Op0Register)) return -1;
                var xmmValue = Read(ins.Op1Register);
                if (xmmValue.Kind == Value.Unknown) return -1;
                values[ins.Op0Register] = xmmValue;
                values[ins.Op0Register.GetFullRegister()] = xmmValue;
                continue;
            }
            if (ins is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register }) return -1;
            var destination = ins.Op0Register;
            var fullRegister = destination.GetFullRegister();
            if (!IsVolatile(fullRegister)) return -1;
            if (ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate16 or OpKind.Immediate32
                && destination is not (>= Register.AH and <= Register.BH) && destination.GetSize() <= 4)
            {
                // A narrow write proves the low bytes only. In particular it cannot replace a pointer read.
                values[fullRegister] = (Value.Literal, new ArgumentSource(Register.None, (uint)ins.GetImmediate(1), destination.GetSize()));
                continue;
            }
            if (destination != fullRegister)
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

        (Value Kind, ArgumentSource Source) Read(Register register) =>
            IsSaved(register)
                ? (Value.Saved, new ArgumentSource(register))
                : values.GetValueOrDefault(register);

        (Value Kind, ArgumentSource Source) Load(in Instruction ins)
        {
            if (ins.SegmentPrefix != Register.None || ins.MemoryIndex != Register.None || ins.MemorySize.GetSize() != 8
                || Read(ins.MemoryBase).Kind != Value.InvokeData) return default;
            return ins.MemoryDisplacement64 switch
            {
                0 => (Value.MethodPointer, default),
                8 => (Value.MethodInfo, default),
                _ => default,
            };
        }
    }

    private static Register FloatArg(int position) => position switch
    {
        0 => Register.XMM0, 1 => Register.XMM1, 2 => Register.XMM2, _ => Register.XMM3,
    };

    private static bool IsVolatile(Register register) =>
        register is Register.RAX or Register.RCX or Register.RDX or Register.R8 or Register.R9 or Register.R10 or Register.R11
        || (register.IsXMM() || register.IsYMM() || register.IsZMM()) && register.GetNumber() <= 5;

    private static bool IsSaved(Register register) =>
        register is Register.RBX or Register.RBP or Register.RSI or Register.RDI or >= Register.R12 and <= Register.R15
        || (register.IsXMM() || register.IsYMM() || register.IsZMM()) && register.GetNumber() >= 6;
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
