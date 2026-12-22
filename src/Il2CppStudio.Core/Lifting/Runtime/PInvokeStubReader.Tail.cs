using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Runtime;

public static partial class PInvokeStubReader
{
    internal static int TailParameterCount(Il2CppMethodDefinition method, NativeAbi abi) =>
        abi == NativeAbi.Win64 && (method.Flags & (ushort)MethodAttributes.Static) != 0
            && (method.IFlags & (ushort)MethodImplAttributes.PreserveSig) != 0
            && method.GenericContainerIndex < 0 ? method.ParameterCount : -1;

    internal static int TailArgumentMask(GlobalMetadata metadata, Il2CppRegistration registration, int index, NativeAbi abi,
        out ulong stackArrays)
    {
        stackArrays = 0;
        var method = metadata.Methods[index];
        var count = TailParameterCount(method, abi);
        if (count < 0 || !registration.TryGetType(method.ReturnType, out var result)
            || (result.Type != Il2CppTypeEnum.Void && TailWidth(result) == 0)) return -1;
        // Reference-typed return (string/array/class): registers are forwarded verbatim, treat as width 8.
        if (count == 0) return 0;
        if (method.ParameterStart < 0 || method.ParameterStart > metadata.Parameters.Length - count) return -1;
        var mask = (1 << Math.Min(count, 4)) - 1;
        for (var ordinal = 0; ordinal < count; ordinal++)
        {
            if (!registration.TryGetType(metadata.Parameters[method.ParameterStart + ordinal].TypeIndex, out var parameter)
                || TailWidth(parameter) is not (> 0 and var width)) return -1;
            if (width == 8 && ordinal < 4) mask |= 1 << (ordinal + 4);
            if (ordinal is >= 4 and < 64 && parameter is { Type: Il2CppTypeEnum.SzArray, ByRef: false })
                stackArrays |= 1UL << ordinal;
        }
        return mask;
    }

    internal static int TailWidth(Il2CppTypeRecord type) => type.ByRef ? 8 : type.Type switch
    {
        Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or Il2CppTypeEnum.I or Il2CppTypeEnum.U
            or Il2CppTypeEnum.Ptr or Il2CppTypeEnum.FnPtr => 8,
        >= Il2CppTypeEnum.Boolean and <= Il2CppTypeEnum.U4 => 4,
        // Reference params (array/string/class/`ref T`) forward as a pointer-sized register.
        Il2CppTypeEnum.Class or Il2CppTypeEnum.String or Il2CppTypeEnum.SzArray or Il2CppTypeEnum.Array
            or Il2CppTypeEnum.Object => 8,
        _ => 0,
    };

    private static int? NativeTailJump(VirtualReader reader, IReadOnlyList<Instruction> insns, int resolver, int storeIndex,
        long arguments, int argumentMask, ulong stackArrays)
    {
        var store = insns[storeIndex];
        if (!reader.IsExecutable(insns[resolver].NearBranchTarget)
            || !reader.IsWritableData(store.IPRelativeMemoryAddress)
            || !reader.IsWritableData(store.IPRelativeMemoryAddress + 7)) return null;

        var proof = new TailFrame(stackArrays);
        var cached = Register.None;
        for (var index = 0; index + 1 < resolver && index <= ProbeScanLimit; index++)
        {
            var ins = insns[index];
            if (cached == Register.None && ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
                && proof.CanHoldTarget(ins.Op0Register) && IsCell(ins) && ins.IPRelativeMemoryAddress == store.IPRelativeMemoryAddress)
                cached = ins.Op0Register;
            else if (cached != Register.None && ins.Mnemonic == Mnemonic.Test && ins.Op0Register == cached && ins.Op1Register == cached
                && insns[index + 1] is { Mnemonic: Mnemonic.Jne } branch && branch.NearBranchTarget == store.NextIP
                && proof.ContainsArguments(arguments))
            {
                if (cached == Register.RAX ? storeIndex != resolver + 1
                    : storeIndex != resolver + 2 || !CopiesTarget(insns[resolver + 1], cached, Register.RAX)) return null;
                for (var cold = index + 2; cold < resolver; cold++)
                    if (!proof.IsResolverSetup(insns[cold], arguments)) return null;
                proof.FrameScratch = null;
                var target = cached;
                for (var tail = storeIndex + 1; tail < insns.Count; tail++)
                {
                    var step = insns[tail];
                    if (step is { Mnemonic: Mnemonic.Jmp, Op0Kind: OpKind.Register })
                        return step.Op0Register == target && proof.IsRestored(argumentMask) ? tail : null;
                    if (target != Register.RAX && CopiesTarget(step, Register.RAX, target))
                    {
                        proof.ForgetValue(Register.RAX);
                        target = Register.RAX;
                        continue;
                    }
                    if (step.Op0Kind == OpKind.Register && step.Op0Register.GetFullRegister() == target
                        && step.Mnemonic != Mnemonic.Test) return null;
                    if (proof.TryStackArrayMarshal(step)) continue;
                    // Marshal an argument before the tail jump: `mov rcx,rbx`, `lea rcx,[rbx+20h]`
                    // (array data pointer), `cmove rcx,rdi` (null if array is null). These keep the
                    // forwarded-register mask intact and touch no memory outside the frame.
                    if (proof.IsArgumentMarshal(step)) { proof.NoteForwarded(step); continue; }
                    if (!proof.Epilogue(insns[tail])) return null;
                }
                return null;
            }
            else if ((cached != Register.None && ins.Op0Kind == OpKind.Register && ins.Op0Register.GetFullRegister() == cached)
                || !proof.Prologue(ins)) return null;
        }
        return null;
    }

    private static bool CopiesTarget(in Instruction ins, Register destination, Register source) =>
        ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
        && ins.Op0Register == destination && ins.Op1Register == source;

    private sealed class TailFrame(ulong stackArrays)
    {
        private readonly Dictionary<long, Register> _saved = new();
        private readonly Dictionary<Register, (Register Arg, int Width)> _staged = new();
        private readonly HashSet<Register> _zero = new();
        private readonly Dictionary<Register, (long Slot, ArrayForm Form)> _stackValues = new();
        private readonly HashSet<long> _arrayStores = new();
        private long? _testedArray;
        private int _forwarded;
        private long _stack;
        public long? FrameScratch { get; set; }

        private enum ArrayForm { Object, Data, NullableData }

        public bool CanHoldTarget(Register register) => register.IsGPR64() && register is not (Register.RSP or Register.R11)
            && ArgumentBit(register) == 0 && (!IsNonVolatile(register) || _saved.ContainsValue(register));

        public bool ContainsArguments(long offset) => offset >= _stack + 32 && offset <= -0x2D
            && !_saved.Keys.Any(saved => saved < offset + 0x2D && offset < saved + 8);

        public bool IsRestored(int argumentMask) => _stack == 0 && _saved.Count == 0
            && (_forwarded & 15) == (argumentMask & 15) && (_forwarded & argumentMask) == argumentMask;

        public bool Prologue(in Instruction ins)
        {
            if (ins.Mnemonic == Mnemonic.Nop) return true;
            if (ins is { Mnemonic: Mnemonic.Push, Op0Kind: OpKind.Register } && IsNonVolatile(ins.Op0Register))
                return Save(_stack -= 8, ins.Op0Register);
            if (ins is { Mnemonic: Mnemonic.Sub, Op0Register: Register.RSP } && TryImmediate(ins, 1, out var size)
                && size is > 0 and <= 4096 && (size & 7) == 0)
            {
                _stack -= size;
                return true;
            }
            if (ins is { Mnemonic: Mnemonic.Mov, Op0Register: Register.R11, Op1Register: Register.RSP })
            {
                FrameScratch = _stack;
                return true;
            }
            if (ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, Op1Kind: OpKind.Register }
                && IsNonVolatile(ins.Op1Register) && StackAddress(ins) is >= 8 and <= 32 and var save && (save & 7) == 0)
                return Save(save, ins.Op1Register);

            var holding = ins.Op0Register.GetFullRegister();
            if (!_saved.ContainsValue(holding)) return false;
            if (ins.Mnemonic == Mnemonic.Xor && ins.Op0Register == ins.Op1Register && ins.Op0Register.GetSize() is 4 or 8)
            {
                _staged.Remove(holding);
                _zero.Add(holding);
                return true;
            }
            var argument = ins.Op1Register.GetFullRegister();
            if (ins.Mnemonic != Mnemonic.Mov || ArgumentBit(argument) == 0 || ins.Op0Register.GetSize() is not (4 or 8))
                return false;
            _zero.Remove(holding);
            _staged[holding] = (argument, ins.Op0Register.GetSize());
            return true;
        }

        public bool IsResolverSetup(in Instruction ins, long arguments)
        {
            if (ins.Mnemonic == Mnemonic.Nop) return true;
            if (ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory } && StackAddress(ins) is { } address)
            {
                var size = ins.MemorySize.GetSize();
                return size > 0 && address >= arguments && address <= arguments + 0x2D - size;
            }
            if (ins.Op0Kind != OpKind.Register || !Volatile.Contains(ins.Op0Register.GetFullRegister())
                || ins.Op0Register.GetFullRegister() == Register.R11) return false;
            return ins.Mnemonic switch
            {
                Mnemonic.Mov => ins.Op1Kind == OpKind.Register || TryImmediate(ins, 1, out _),
                Mnemonic.Lea => ins.IsIPRelativeMemoryOperand || StackAddress(ins) is not null,
                Mnemonic.Xor => ins.Op0Register == ins.Op1Register,
                _ => false,
            };
        }

        public bool Epilogue(in Instruction ins)
        {
            if (ins.Mnemonic == Mnemonic.Nop) return true;
            if (ins is { Mnemonic: Mnemonic.Add, Op0Register: Register.RSP } && TryImmediate(ins, 1, out var delta)
                && delta is > 0 and <= 4096 && (delta & 7) == 0 && _stack + delta <= 0)
            {
                _stack += delta;
                return true;
            }
            if (ins is { Mnemonic: Mnemonic.Pop, Op0Kind: OpKind.Register } && _stack < 0 && Restore(_stack, ins.Op0Register))
            {
                _stack += 8;
                return true;
            }
            if (ins is { Mnemonic: Mnemonic.Lea, Op0Register: Register.R11 } && StackAddress(ins) is { } offset)
            {
                FrameScratch = offset;
                return true;
            }
            if (ins is { Mnemonic: Mnemonic.Mov, Op0Register: Register.RSP, Op1Register: Register.R11 }
                && FrameScratch is <= 0 and var next && next >= _stack)
            {
                _stack = next;
                return true;
            }
            if (ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
                && IsNonVolatile(ins.Op0Register) && StackAddress(ins) is { } slot)
                return Restore(slot, ins.Op0Register);

            var target = ins.Op0Register.GetFullRegister();
            var source = ins.Op1Register.GetFullRegister();
            var bit = ArgumentBit(target);
            if (ins.Mnemonic != Mnemonic.Mov || bit == 0 || !_staged.TryGetValue(source, out var stage)
                || stage != (target, ins.Op0Register.GetSize())) return false;
            _forwarded |= stage.Width == 8 ? bit | (bit << 4) : bit;
            return true;
        }

        /// <summary>Argument marshalling before a tail jump: pointer/data moves into an argument register,
        /// optionally guarded by a null-check conditional move (array → data pointer). Touches only registers
        /// derived from staged/saved values or constants; no memory writes.</summary>
        public bool IsArgumentMarshal(in Instruction ins)
        {
            if (ins.Mnemonic == Mnemonic.Test && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register)
                return true;
            if (ins.Mnemonic == Mnemonic.Cmove && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register)
                return ArgumentBit(ins.Op0Register.GetFullRegister()) != 0;
            if (ins.Mnemonic == Mnemonic.Lea && ins.Op0Kind == OpKind.Register
                && ArgumentBit(ins.Op0Register.GetFullRegister()) != 0 && ins.Op1Kind == OpKind.Memory
                && ins.MemoryIndex == Register.None && ins.SegmentPrefix == Register.None)
                return true;
            // A frame home-slot rewrite/load of a stack-passed argument (e.g. the 7th bool re-read
            // `movzx ecx,[rsp+home]; mov [rsp+home],ecx` before the tail jump): the PInvokeArguments
            // struct is dead past the resolver, so touching the caller's own frame slot is inert here.
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Memory && ins.Op1Kind == OpKind.Register
                && StackAddress(ins) is { } slot && !IsStackArray(slot)
                && !_stackValues.ContainsKey(ins.Op1Register.GetFullRegister()))
                return true;
            if (ins.Mnemonic is Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx && ins.Op0Kind == OpKind.Register
                && ArgumentBit(ins.Op0Register.GetFullRegister()) != 0)
            {
                if (ins.Op1Kind == OpKind.Register) return true;
                if (ins.Op1Kind == OpKind.Memory && ins.MemoryIndex == Register.None
                    && ins.SegmentPrefix == Register.None)
                {
                    if (StackAddress(ins) is not null) return true;   // stack-passed argument home slot
                    // a data-pointer load through a base register the marshaller holds; frame loads are epilogue restores
                    var b = ins.MemoryBase.GetFullRegister();
                    return b != Register.RSP && b != Register.RBP && ins.MemoryBase != Register.RIP && !ins.IsIPRelativeMemoryOperand;
                }
                if (TryImmediate(ins, 1, out _)) return true;
            }
            return false;
        }

        public void ForgetValue(Register register)
        {
            _zero.Remove(register);
            _stackValues.Remove(register);
        }

        private bool IsStackArray(long slot) => slot is >= 40 and < 520 && (slot & 7) == 0
            && (stackArrays & (1UL << (int)((slot - 8) / 8))) != 0;

        public bool TryStackArrayMarshal(in Instruction ins)
        {
            if (stackArrays == 0) return false;
            if (ins.Mnemonic == Mnemonic.Test && ins.Op0Register == ins.Op1Register && ins.Op0Register.IsGPR64())
            {
                _testedArray = _stackValues.TryGetValue(ins.Op0Register, out var input) && input.Form == ArrayForm.Object
                    ? input.Slot : null;
                return false;
            }
            if ((ins.RflagsModified & RflagsBits.ZF) != 0) _testedArray = null;
            if (ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, Op1Kind: OpKind.Register }
                && StackAddress(ins) is { } store && _stackValues.TryGetValue(ins.Op1Register, out var projected)
                && projected == (store, ArrayForm.NullableData))
                return _arrayStores.Add(store);
            if (ins.Op0Kind != OpKind.Register) return false;

            var destination = ins.Op0Register.GetFullRegister();
            _stackValues.TryGetValue(destination, out var prior);
            ForgetValue(destination);
            if (!ins.Op0Register.IsGPR64() || destination == Register.RSP
                || (IsNonVolatile(destination) && !_saved.ContainsValue(destination))) return false;
            if (ins is { Mnemonic: Mnemonic.Mov, Op1Kind: OpKind.Memory } && StackAddress(ins) is { } slot
                && IsStackArray(slot) && !_arrayStores.Contains(slot))
                _stackValues[destination] = (slot, ArrayForm.Object);
            else if (ins is { Mnemonic: Mnemonic.Lea, Op1Kind: OpKind.Memory, MemoryIndex: Register.None, SegmentPrefix: Register.None }
                && ins.MemoryDisplacement64 == 0x20 && (ins.MemoryBase == destination
                    ? prior.Form == ArrayForm.Object && IsStackArray(prior.Slot)
                    : _stackValues.TryGetValue(ins.MemoryBase, out prior) && prior.Form == ArrayForm.Object))
                _stackValues[destination] = (prior.Slot, ArrayForm.Data);
            else if (ins is { Mnemonic: Mnemonic.Cmove, Op1Kind: OpKind.Register } && prior.Form == ArrayForm.Data
                && _testedArray == prior.Slot && _zero.Contains(ins.Op1Register))
                _stackValues[destination] = (prior.Slot, ArrayForm.NullableData);
            else return false;
            var bit = ArgumentBit(destination);
            _forwarded &= ~(bit | (bit << 4));
            if (destination == Register.R11) FrameScratch = null;
            return true;
        }

        public void NoteForwarded(in Instruction ins)
        {
            if (ins.Mnemonic is Mnemonic.Test or Mnemonic.Cmove) return;
            var bit = ArgumentBit(ins.Op0Register.GetFullRegister());
            if (bit == 0) return;
            // A 32-bit move only proves the low word was forwarded; a 64-bit move proves both.
            _forwarded &= ~(bit << 4);
            _forwarded |= ins.Op0Register.GetSize() >= 8 ? bit | (bit << 4) : bit;
        }

        private bool Save(long slot, Register register) => !_saved.ContainsValue(register) && _saved.TryAdd(slot, register);

        private bool Restore(long slot, Register register)
        {
            if (!_saved.TryGetValue(slot, out var original) || original != register) return false;
            _staged.Remove(register);
            return _saved.Remove(slot);
        }

        private long? StackAddress(in Instruction ins)
        {
            if (ins.MemoryIndex != Register.None || ins.SegmentPrefix != Register.None) return null;
            return ins.MemoryBase switch
            {
                Register.RSP => _stack + (long)ins.MemoryDisplacement64,
                Register.R11 => FrameScratch + (long)ins.MemoryDisplacement64,
                _ => null,
            };
        }

        private static bool IsNonVolatile(Register register) => register is Register.RBX or Register.RBP or Register.RSI
            or Register.RDI or Register.R12 or Register.R13 or Register.R14 or Register.R15;

        private static int ArgumentBit(Register register) => register switch
        {
            Register.RCX => 1, Register.RDX => 2, Register.R8 => 4, Register.R9 => 8, _ => 0,
        };
    }
}
