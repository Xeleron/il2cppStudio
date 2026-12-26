using AsmArm64;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Arm64;
using ElementType = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic ARM64 place-typed access classification: field width and
/// signedness against the exact load form, pair proof, writeback slot
/// keys, index extension and atomic forms. Generic shapes only; every
/// mismatch that cannot be named honestly must decline or cast, never
/// silently reinterpret the place.
/// </summary>
public sealed class Arm64PlaceTypedTests
{
    [Theory]
    // Exact field-type matches: the place value is the load.
    [InlineData(1, false, false, ValueKind.I4, ElementType.Boolean, 1, "Exact")]
    [InlineData(1, false, false, ValueKind.I4, ElementType.U1, 1, "Exact")]
    [InlineData(1, true, false, ValueKind.I4, ElementType.I1, 1, "Exact")]
    [InlineData(2, true, false, ValueKind.I4, ElementType.I2, 2, "Exact")]
    [InlineData(2, false, false, ValueKind.I4, ElementType.Char, 2, "Exact")]
    [InlineData(4, true, false, ValueKind.I4, ElementType.I4, 4, "Exact")]
    [InlineData(4, false, false, ValueKind.I4, ElementType.I4, 4, "Exact")]
    [InlineData(8, false, false, ValueKind.I8, ElementType.I8, 8, "Exact")]
    [InlineData(4, false, true, ValueKind.R4, ElementType.R4, 4, "Exact")]
    [InlineData(8, false, true, ValueKind.R8, ElementType.R8, 8, "Exact")]
    // Signedness mismatches below the register width are explicit casts/masks.
    [InlineData(1, true, false, ValueKind.I4, ElementType.U1, 1, "SignCast")]
    [InlineData(2, true, false, ValueKind.I4, ElementType.U2, 2, "SignCast")]
    [InlineData(4, true, false, ValueKind.I4, ElementType.U4, 4, "SignCast")]
    [InlineData(1, false, false, ValueKind.I4, ElementType.I1, 1, "ZeroMask")]
    [InlineData(2, false, false, ValueKind.I4, ElementType.I2, 2, "ZeroMask")]
    // Narrow access into a wider integer place masks the low bytes read.
    [InlineData(1, false, false, ValueKind.I4, ElementType.I4, 4, "NarrowMask")]
    [InlineData(2, false, false, ValueKind.I8, ElementType.I8, 8, "NarrowMask")]
    // Float/integer kind mismatch at the same width is a bit move.
    [InlineData(4, false, false, ValueKind.R4, ElementType.R4, 4, "BitMove")]
    [InlineData(8, false, false, ValueKind.R8, ElementType.R8, 8, "BitMove")]
    [InlineData(4, false, true, ValueKind.I4, ElementType.I4, 4, "BitMove")]
    [InlineData(8, false, true, ValueKind.I8, ElementType.I8, 8, "BitMove")]
    // Negatives: reference/struct places and width growth are never guessed.
    [InlineData(8, false, false, ValueKind.Ref, ElementType.Class, 8, "Leave")]
    [InlineData(8, false, false, ValueKind.Struct, ElementType.ValueType, 8, "Leave")]
    [InlineData(4, false, false, ValueKind.I4, ElementType.U1, 1, "Leave")]
    [InlineData(16, false, true, ValueKind.Struct, ElementType.ValueType, 16, "Leave")]
    [InlineData(4, true, false, ValueKind.I4, ElementType.ValueType, 4, "Leave")]
    public void LoadExtensionClassificationIsExact(
        int size, bool signExtend, bool isFloat, ValueKind loadedKind,
        ElementType loadedElement, int loadedSize, string expected) =>
        Assert.Equal(expected, Arm64PlaceAccess.ClassifyLoad(
            size, signExtend, isFloat, loadedKind, loadedElement, loadedSize).ToString());

    [Theory]
    [InlineData(true, true, "Both")]
    [InlineData(true, false, "Partial")]
    [InlineData(false, true, "Partial")]
    [InlineData(false, false, "None")]
    public void PairProofRequiresBothHalves(bool first, bool second, string expected) =>
        Assert.Equal(expected, Arm64PlaceAccess.ClassifyPair(first, second).ToString());

    [Fact]
    public void WritebackStoreSlotKeyAppliesImmediateOnce()
    {
        // stp x0, x1, [sp, #-16]! at entry: slots at -16 and -8, not the
        // double-counted -32/-24 a pre-adjusted SP delta would produce.
        Assert.Equal(-16, Arm64PlaceAccess.StackStoreSlotKey(-16, 0, spDeltaBefore: 0));
        Assert.Equal(-8, Arm64PlaceAccess.StackStoreSlotKey(-16, 8, spDeltaBefore: 0));
        // A later pre-index store inside a 32-byte frame.
        Assert.Equal(-48, Arm64PlaceAccess.StackStoreSlotKey(-16, 0, spDeltaBefore: 32));
        // Plain offset store: no writeback, immediate is the displacement.
        Assert.Equal(-24, Arm64PlaceAccess.StackStoreSlotKey(8, 0, spDeltaBefore: 32));
    }

    [Theory]
    [InlineData(Arm64Mnemonic.LDAR, "VolatileRead")]
    [InlineData(Arm64Mnemonic.LDARB, "VolatileRead")]
    [InlineData(Arm64Mnemonic.STLRH, "VolatileWrite")]
    [InlineData(Arm64Mnemonic.CAS, "CompareExchange")]
    [InlineData(Arm64Mnemonic.CASAL, "CompareExchange")]
    [InlineData(Arm64Mnemonic.CASAB, "CompareExchange")]
    [InlineData(Arm64Mnemonic.SWP, "Exchange")]
    [InlineData(Arm64Mnemonic.SWPALH, "Exchange")]
    [InlineData(Arm64Mnemonic.LDADD, "Add")]
    [InlineData(Arm64Mnemonic.LDADDAL, "Add")]
    [InlineData(Arm64Mnemonic.LDXR, "ExclusiveDecline")]
    [InlineData(Arm64Mnemonic.LDAXRH, "ExclusiveDecline")]
    [InlineData(Arm64Mnemonic.STXR, "ExclusiveDecline")]
    [InlineData(Arm64Mnemonic.STLXRB, "ExclusiveDecline")]
    [InlineData(Arm64Mnemonic.LDR, "None")]
    [InlineData(Arm64Mnemonic.LDP, "None")]
    public void AtomicFormClassification(Arm64Mnemonic mnemonic, string expected) =>
        Assert.Equal(expected, Arm64PlaceAccess.ClassifyAtomic(mnemonic).ToString());

    [Theory]
    [InlineData(Arm64Mnemonic.CASB, true, 1)]
    [InlineData(Arm64Mnemonic.CASH, true, 2)]
    [InlineData(Arm64Mnemonic.CAS, false, 4)]
    [InlineData(Arm64Mnemonic.CAS, true, 8)]
    [InlineData(Arm64Mnemonic.LDAR, false, 4)]
    public void AtomicAccessWidth(Arm64Mnemonic mnemonic, bool register64, int expected) =>
        Assert.Equal(expected, Arm64PlaceAccess.AtomicAccessSize(mnemonic, register64));

    [Theory]
    [InlineData("UXTW", "ZeroExtend32")]
    [InlineData("SXTW", "SignExtend32")]
    [InlineData("UXTB", "ZeroExtendNarrow")]
    [InlineData("SXTH", "SignExtendNarrow")]
    [InlineData("LSL", "Shift")]
    [InlineData("SXTX", "Shift")]
    [InlineData(null, "None")]
    [InlineData("other", "None")]
    public void IndexExtendClassification(string? kind, string expected) =>
        Assert.Equal(expected, Arm64PlaceAccess.ClassifyIndexExtend(kind).ToString());

    [Theory]
    [InlineData(0xA9410440u, Arm64Mnemonic.LDP)]    // ldp x0, x1, [x2, #16]
    [InlineData(0xA8410440u, Arm64Mnemonic.LDNP)]   // ldnp x0, x1, [x2, #16]
    [InlineData(0x69410440u, Arm64Mnemonic.LDPSW)]  // ldpsw x0, x1, [x2, #16]
    [InlineData(0xA8010440u, Arm64Mnemonic.STNP)]   // stnp x0, x1, [x2, #16]
    [InlineData(0xA9BF7BFDu, Arm64Mnemonic.STP)]    // stp x29, x30, [sp, #-16]!
    [InlineData(0xF8410C20u, Arm64Mnemonic.LDR)]    // ldr x0, [x1, #16]!
    [InlineData(0xF8410420u, Arm64Mnemonic.LDR)]    // ldr x0, [x1], #16
    public void PairAndWritebackFormsDecode(uint word, Arm64Mnemonic expected) =>
        Assert.Equal(expected, Arm64Instruction.Decode(word).Mnemonic);

    [Fact]
    public void PreIndexWritebackAccessorCarriesImmediate()
    {
        var ins = Arm64Instruction.Decode(0xF8410C20u); // ldr x0, [x1, #16]!
        var mem = (Arm64MemoryOperand)ins.GetOperand(1);
        Assert.True(mem.Accessor.IsPreIncrement);
        Assert.Equal(16, mem.Accessor.Immediate);
    }

    [Fact]
    public void PostIndexWritebackIsSeparateImmediateOperand()
    {
        var ins = Arm64Instruction.Decode(0xF8410420u); // ldr x0, [x1], #16
        var mem = (Arm64MemoryOperand)ins.GetOperand(1);
        Assert.False(mem.Accessor.IsPreIncrement);
        Assert.Equal(3, ins.OperandCount);
        Assert.Equal(Arm64OperandKind.Immediate, ins.GetOperand(2).Kind);
    }

    [Theory]
    [InlineData(0xF8626820u, "LSL")]  // ldr x0, [x1, x2]
    [InlineData(0xF8624820u, "UXTW")] // ldr x0, [x1, w2, uxtw]
    [InlineData(0xF862C820u, "SXTW")] // ldr x0, [x1, w2, sxtw]
    public void RegisterOffsetLoadsDecodeWithExtend(uint word, string extendKind)
    {
        var ins = Arm64Instruction.Decode(word);
        Assert.True(ins.Mnemonic == Arm64Mnemonic.LDR, $"{word:X8} decoded as {ins.Mnemonic}: {ins}");
        var mem = (Arm64MemoryOperand)ins.GetOperand(1);
        Assert.True(mem.Accessor.HasIndexRegister);
        Assert.True(mem.Accessor.HasExtend, $"{ins} extend kind={mem.Accessor.Extend.Kind} amount={mem.Accessor.Extend.Amount}");
        Assert.Equal(extendKind, mem.Accessor.Extend.Kind.ToString());
    }
}
