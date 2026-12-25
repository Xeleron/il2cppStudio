using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Registration;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic fixtures: catch typing from handler-funclet dispatch code.
/// One TypeInfo tested once against the exception object, with the
/// catch-object slot read and a rethrow path, is the narrowest proven
/// dispatch; a missing test, a second clause or a missing rethrow
/// declines. Generic shapes only.
/// </summary>
public sealed class ExceptionDispatchTests
{
    private const ulong BaseVa = 0x180001000;
    private const ulong TypeInfoVa = 0x180100000;
    private const ulong TestHelperVa = 0x180002000;
    private const ulong RaiseVa = 0x180003000;

    private static List<Instruction> Dispatch(bool withTest = true, bool withRethrow = true)
    {
        var asm = new Assembler(64);
        var handler = asm.CreateLabel();
        var done = asm.CreateLabel();
        asm.mov(rax, __qword_ptr[rbp + 0x20]);          // catch-object slot
        asm.mov(rdx, __qword_ptr[rax]);                 // exception klass
        asm.AddInstruction(Instruction.Create(Code.Mov_r64_rm64, Register.RCX,
            new MemoryOperand(Register.RIP, (long)TypeInfoVa)));   // catch type
        if (withTest)
        {
            asm.call(TestHelperVa);
            asm.test(al, al);
            asm.je(handler);
        }
        if (withRethrow) asm.call(RaiseVa);             // no match: rethrow
        asm.jmp(done);
        asm.Label(ref handler);
        asm.nop();
        asm.Label(ref done);
        asm.ret();
        var stream = new MemoryStream();
        asm.Assemble(new StreamCodeWriter(stream), BaseVa);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(stream.ToArray()), BaseVa);
        var instructions = new List<Instruction>();
        while (decoder.IP < BaseVa + (ulong)stream.Length)
        {
            decoder.Decode(out var ins);
            if (ins.IsInvalid) break;
            instructions.Add(ins);
        }
        return instructions;
    }

    private static ExceptionDispatchEvidence Analyze(List<Instruction> instructions) =>
        ExceptionDispatchRecovery.Analyze(
            instructions,
            new X64CatchClause(0x1000, CatchObjectDisplacement: 0x20, TypeDescriptorRva: 0x2000, Adjectives: 0),
            va => va == TypeInfoVa
                ? new MetadataUsage(va, MetadataUsageKind.TypeInfo, 7)
                : null,
            va => va == RaiseVa ? RuntimeHelperKind.Raise : RuntimeHelperKind.Unknown,
            imageBase: 0x180000000);

    [Fact]
    public void SingleTestedCatchTypeWithSlotAndRethrowIsProven()
    {
        var evidence = Analyze(Dispatch());
        Assert.True(evidence.IsProvenSingleCatch);
        Assert.Single(evidence.CatchTypeUsages);
        Assert.Equal(7, evidence.CatchTypeUsages[0].Index);
    }

    [Fact]
    public void MissingAssignableTestDeclines()
    {
        var evidence = Analyze(Dispatch(withTest: false));
        Assert.False(evidence.IsProvenSingleCatch);
        Assert.Equal("no-assignable-test", evidence.DeclineReason);
    }

    [Fact]
    public void RethrowShapeProvesWithoutHelperClassification()
    {
        // The no-match path raises the exception local itself: slot load,
        // lea of the raise-site argument, call to an unclassified helper,
        // then only epilogue padding. The shape is the proof.
        var asm = new Assembler(64);
        var handler = asm.CreateLabel();
        asm.mov(rax, __qword_ptr[rbp + 0x20]);
        asm.mov(rdx, __qword_ptr[rax]);
        asm.AddInstruction(Instruction.Create(Code.Mov_r64_rm64, Register.RCX,
            new MemoryOperand(Register.RIP, (long)TypeInfoVa)));
        asm.call(TestHelperVa);
        asm.test(al, al);
        asm.je(handler);
        asm.mov(rcx, __qword_ptr[rbp + 0x20]);          // exception local
        asm.AddInstruction(Instruction.Create(Code.Lea_r64_m, Register.RDX,
            new MemoryOperand(Register.RIP, 0x1000)));   // raise-site argument
        asm.call(RaiseVa);                              // unclassified here
        asm.nop();
        asm.Label(ref handler);
        asm.ret();
        var stream = new MemoryStream();
        asm.Assemble(new StreamCodeWriter(stream), BaseVa);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(stream.ToArray()), BaseVa);
        var instructions = new List<Instruction>();
        while (decoder.IP < BaseVa + (ulong)stream.Length)
        {
            decoder.Decode(out var ins);
            if (ins.IsInvalid) break;
            instructions.Add(ins);
        }
        var evidence = ExceptionDispatchRecovery.Analyze(
            instructions,
            new X64CatchClause(0x1000, CatchObjectDisplacement: 0x20, TypeDescriptorRva: 0x2000, Adjectives: 0),
            va => va == TypeInfoVa ? new MetadataUsage(va, MetadataUsageKind.TypeInfo, 7) : null,
            _ => RuntimeHelperKind.Unknown,
            imageBase: 0x180000000);
        Assert.True(evidence.IsProvenSingleCatch);
    }

    [Fact]
    public void MissingRethrowDeclines()
    {
        var evidence = Analyze(Dispatch(withRethrow: false));
        Assert.False(evidence.IsProvenSingleCatch);
        Assert.Equal("no-rethrow", evidence.DeclineReason);
    }
}
