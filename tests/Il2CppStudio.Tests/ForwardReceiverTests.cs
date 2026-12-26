using Iced.Intel;
using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic instruction sequences for the forward receiver-type scan: a
/// folded struct constructor on an untyped stack slot is identified by a
/// later same-block use of the slot address at a typed call position, and
/// every intervening store, escape, or untyped use declines.
/// </summary>
public sealed class ForwardReceiverTests
{
    private const ulong LaterCallVa = 0x180002000;
    private const long SlotKey = -0x40;   // lea rcx, [rsp+0x40] at rspDelta 0x80
    private const long RspDelta = 0x80;
    private const int ProvenType = 7;

    private static Instruction Lea(Register reg, long disp) =>
        Instruction.Create(Code.Lea_r64_m, reg, new MemoryOperand(Register.RSP, disp));

    private static Instruction Call(ulong target = LaterCallVa) =>
        Instruction.CreateBranch(Code.Call_rel32_64, target);

    private static int Scan(IReadOnlyList<Instruction> instructions, int provenType = ProvenType) =>
        CallDispatcher.ScanForwardReceiverType(
            instructions, index: 0, blockEnd: instructions.Count, SlotKey,
            candidateDecls: [ProvenType, 9],
            initialRegAddr: new Dictionary<Register, long> { [Register.RCX] = SlotKey },
            rspDelta: RspDelta,
            // -2 mirrors the real prover: the slot sits in the outgoing area
            // but is not an argument of an intervening call, so it survives.
            proveCallType: (target, positions) =>
                target != LaterCallVa ? -2
                : positions.Contains(0) ? provenType : -1);

    [Fact]
    public void LaterTypedUse_ProvesReceiverType()
    {
        // call ctor; lea rcx, [rsp+0x40]; call typed-use
        var instructions = new[] { Call(0x180001000), Lea(Register.RCX, 0x40), Call() };
        Assert.Equal(ProvenType, Scan(instructions));
    }

    [Fact]
    public void WholeStructCopy_ThenTypedUse_ProvesReceiverType()
    {
        // movups xmm0, [rsp+0x40]; movups [rsp+0x60], xmm0; lea rcx, [rsp+0x60]; call
        var instructions = new[]
        {
            Call(0x180001000),
            Instruction.Create(Code.Movups_xmm_xmmm128, Register.XMM0, new MemoryOperand(Register.RSP, 0x40)),
            Instruction.Create(Code.Movups_xmmm128_xmm, new MemoryOperand(Register.RSP, 0x60), Register.XMM0),
            Lea(Register.RCX, 0x60),
            Call(),
        };
        Assert.Equal(ProvenType, Scan(instructions));
    }

    [Fact]
    public void InterveningStoreToSlot_Declines()
    {
        // mov dword ptr [rsp+0x40], eax overwrites the constructed value.
        var instructions = new[]
        {
            Call(0x180001000),
            Instruction.Create(Code.Mov_rm32_r32, new MemoryOperand(Register.RSP, 0x40), Register.EAX),
            Lea(Register.RCX, 0x40),
            Call(),
        };
        Assert.Equal(-1, Scan(instructions));
    }

    [Fact]
    public void AddressStoredToMemory_Declines()
    {
        // mov [rsp+0x70], rcx lets the slot address escape.
        var instructions = new[]
        {
            Call(0x180001000),
            Instruction.Create(Code.Mov_rm64_r64, new MemoryOperand(Register.RSP, 0x70), Register.RCX),
            Lea(Register.RCX, 0x40),
            Call(),
        };
        Assert.Equal(-1, Scan(instructions));
    }

    [Fact]
    public void UntypedLaterCall_Declines()
    {
        var instructions = new[] { Call(0x180001000), Lea(Register.RCX, 0x40), Call() };
        Assert.Equal(-1, Scan(instructions, provenType: -1));
    }

    [Fact]
    public void TypeNoCandidateDeclares_Declines()
    {
        var instructions = new[] { Call(0x180001000), Lea(Register.RCX, 0x40), Call() };
        Assert.Equal(-1, Scan(instructions, provenType: 42));
    }

    [Fact]
    public void TypedUseInSuccessorBlock_ProvesReceiverType()
    {
        // call ctor; je successor; (fallthrough returns); successor: lea + call.
        // The typed use on the branch path proves the type even though the
        // other path never uses the slot.
        var instructions = new[]
        {
            Call(0x180001000),
            Instruction.CreateBranch(Code.Je_rel32_64, 0x180001100),
            Instruction.Create(Code.Retnq),
            Lea(Register.RCX, 0x40),
            Call(),
        };
        var proven = CallDispatcher.ScanForwardReceiverType(
            instructions, index: 0, blockEnd: 2, SlotKey,
            candidateDecls: [ProvenType, 9],
            initialRegAddr: new Dictionary<Register, long> { [Register.RCX] = SlotKey },
            rspDelta: RspDelta,
            proveCallType: (target, positions) =>
                target == LaterCallVa && positions.Contains(0) ? ProvenType : -1,
            successorsOf: end => end == 2 ? [(2, 3), (3, 5)] : []);
        Assert.Equal(ProvenType, proven);
    }

    [Fact]
    public void AddressStoredToOutgoingArea_ProvesAsStackArgument()
    {
        // mov [rsp+0x20], rcx; call typed-use with the slot at position 4.
        var instructions = new[]
        {
            Call(0x180001000),
            Instruction.Create(Code.Mov_rm64_r64, new MemoryOperand(Register.RSP, 0x20), Register.RCX),
            Call(),
        };
        var proven = CallDispatcher.ScanForwardReceiverType(
            instructions, index: 0, blockEnd: instructions.Length, SlotKey,
            candidateDecls: [ProvenType, 9],
            initialRegAddr: new Dictionary<Register, long> { [Register.RCX] = SlotKey },
            rspDelta: RspDelta,
            proveCallType: (target, positions) =>
                target == LaterCallVa && positions.Contains(4) ? ProvenType : -1);
        Assert.Equal(ProvenType, proven);
    }

    [Fact]
    public void WholeCopyStoredToTypedField_ProvesReceiverType()
    {
        // movups xmm0, [rsp+0x40]; movups [rbx+0x30], xmm0 with rbx a typed
        // object whose field at 0x30 is the proven struct type.
        var instructions = new[]
        {
            Call(0x180001000),
            Instruction.Create(Code.Movups_xmm_xmmm128, Register.XMM0, new MemoryOperand(Register.RSP, 0x40)),
            Instruction.Create(Code.Movups_xmmm128_xmm, new MemoryOperand(Register.RBX, 0x30), Register.XMM0),
        };
        var proven = CallDispatcher.ScanForwardReceiverType(
            instructions, index: 0, blockEnd: instructions.Length, SlotKey,
            candidateDecls: [ProvenType, 9],
            initialRegAddr: new Dictionary<Register, long> { [Register.RCX] = SlotKey },
            rspDelta: RspDelta,
            proveCallType: (_, _) => -1,
            proveFieldStore: (baseType, disp, size, valueOffset) =>
                baseType == 55 && disp == 0x30 && size == 16 && valueOffset == 0 ? ProvenType : -1,
            initialRegType: new Dictionary<Register, int> { [Register.RBX] = 55 });
        Assert.Equal(ProvenType, proven);
    }

    [Fact]
    public void CallWithoutSlotAddress_DoesNotBlockLaterProof()
    {
        // An intervening call that never receives the address cannot touch
        // the slot; the typed use after it still proves the type.
        var instructions = new[]
        {
            Call(0x180001000),
            Instruction.Create(Code.Xor_r32_rm32, Register.ECX, Register.ECX),
            Call(0x180003000),
            Lea(Register.RCX, 0x40),
            Call(),
        };
        Assert.Equal(ProvenType, Scan(instructions));
    }
}
