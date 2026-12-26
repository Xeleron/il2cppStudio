using AsmArm64;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using ElementType = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting.Arm64;

/// <summary>How a resolved place value must be adjusted to match the exact
/// ARM64 load that read it. A load is only the field itself when width,
/// signedness and float/integer kind all match the field type; anything
/// else is an explicit cast, mask or bit move in the reconstruction, never
/// a silent reinterpretation of the place.</summary>
internal enum Arm64LoadExtensionAction
{
    /// <summary>Width, signedness and kind match: the place value is the load.</summary>
    Exact,
    /// <summary>Sign-extending load of an unsigned narrow place: cast to the signed narrow type.</summary>
    SignCast,
    /// <summary>Zero-extending load of a signed narrow place: mask to the access width.</summary>
    ZeroMask,
    /// <summary>Access narrower than the integer place: mask the low bytes the load actually read.</summary>
    NarrowMask,
    /// <summary>Float place read into an integer register or the reverse, same width: bit move.</summary>
    BitMove,
    /// <summary>No proven adjustment; keep the existing resolution (reference/struct places).</summary>
    Leave,
}

/// <summary>Whether a pair access split into two proven places.</summary>
internal enum Arm64PairProof
{
    None,
    Partial,
    Both,
}

/// <summary>Atomic access form, by the managed operation it can honestly name.</summary>
internal enum Arm64AtomicForm
{
    None,
    VolatileRead,
    VolatileWrite,
    CompareExchange,
    Exchange,
    Add,
    /// <summary>Exclusive load/store: the loop that gives it meaning spans
    /// instructions, so a single instruction declines to residue.</summary>
    ExclusiveDecline,
}

/// <summary>Index register extension form in a register-offset access.</summary>
internal enum Arm64IndexExtend
{
    None,
    ZeroExtend32,
    SignExtend32,
    ZeroExtendNarrow,
    SignExtendNarrow,
    Shift,
}

internal static class Arm64PlaceAccess
{
    internal static Arm64LoadExtensionAction ClassifyLoad(
        int size, bool signExtend, bool isFloat,
        ValueKind loadedKind, ElementType? loadedElement, int loadedSize)
    {
        if (size is not (1 or 2 or 4 or 8)) return Arm64LoadExtensionAction.Leave;
        if (isFloat)
        {
            if (loadedKind is ValueKind.R4 or ValueKind.R8)
                return loadedSize == size ? Arm64LoadExtensionAction.Exact : Arm64LoadExtensionAction.Leave;
            return loadedKind is ValueKind.I4 or ValueKind.I8 && loadedSize == size
                ? Arm64LoadExtensionAction.BitMove
                : Arm64LoadExtensionAction.Leave;
        }
        if (loadedKind is ValueKind.R4 or ValueKind.R8)
            return loadedSize == size ? Arm64LoadExtensionAction.BitMove : Arm64LoadExtensionAction.Leave;
        if (loadedKind is not (ValueKind.I4 or ValueKind.I8)) return Arm64LoadExtensionAction.Leave;
        if (loadedSize > size) return Arm64LoadExtensionAction.NarrowMask;
        if (loadedSize < size) return Arm64LoadExtensionAction.Leave;
        // Same width: signedness decides. Enum places arrive as ValueType
        // with the underlying width already checked; their signedness is not
        // visible here, so a sign-extending load of an enum place is left
        // to the existing resolution rather than guessed.
        var signed = loadedElement switch
        {
            ElementType.I1 or ElementType.I2 or ElementType.I4 or ElementType.I8 => true,
            ElementType.Boolean or ElementType.Char or ElementType.U1 or ElementType.U2
                or ElementType.U4 or ElementType.U8 => false,
            _ => (bool?)null,
        };
        if (signed is null) return Arm64LoadExtensionAction.Leave;
        if (signExtend == signed.Value) return Arm64LoadExtensionAction.Exact;
        // A full-width zero-extending load (LDR W of an int place, LDR X
        // of a long place) moves the exact bits; extension only differs
        // from the place value below the register width, or when a
        // sign-extending form widens an unsigned place.
        if (!signExtend && size >= 4) return Arm64LoadExtensionAction.Exact;
        return signExtend ? Arm64LoadExtensionAction.SignCast : Arm64LoadExtensionAction.ZeroMask;
    }

    internal static Arm64PairProof ClassifyPair(bool firstExact, bool secondExact) =>
        firstExact && secondExact ? Arm64PairProof.Both
        : firstExact || secondExact ? Arm64PairProof.Partial
        : Arm64PairProof.None;

    /// <summary>
    /// Stack slot key for a store through SP. The pre-index form addresses
    /// the slot at the updated stack pointer, so the key is the immediate
    /// applied to the pre-instruction delta exactly once; applying the
    /// writeback to the delta before computing the key (the mutation-order
    /// bug this guards) would double-count the immediate.
    /// </summary>
    internal static long StackStoreSlotKey(long immediate, int extraDisp, long spDeltaBefore) =>
        immediate + extraDisp - spDeltaBefore;

    internal static Arm64AtomicForm ClassifyAtomic(Arm64Mnemonic mnemonic) => mnemonic switch
    {
        Arm64Mnemonic.LDAR or Arm64Mnemonic.LDARB or Arm64Mnemonic.LDARH => Arm64AtomicForm.VolatileRead,
        Arm64Mnemonic.STLR or Arm64Mnemonic.STLRB or Arm64Mnemonic.STLRH => Arm64AtomicForm.VolatileWrite,
        Arm64Mnemonic.CAS or Arm64Mnemonic.CASA or Arm64Mnemonic.CASL or Arm64Mnemonic.CASAL
            or Arm64Mnemonic.CASB or Arm64Mnemonic.CASAB or Arm64Mnemonic.CASLB or Arm64Mnemonic.CASALB
            or Arm64Mnemonic.CASH or Arm64Mnemonic.CASAH or Arm64Mnemonic.CASLH or Arm64Mnemonic.CASALH
            => Arm64AtomicForm.CompareExchange,
        Arm64Mnemonic.SWP or Arm64Mnemonic.SWPA or Arm64Mnemonic.SWPL or Arm64Mnemonic.SWPAL
            or Arm64Mnemonic.SWPB or Arm64Mnemonic.SWPAB or Arm64Mnemonic.SWPLB or Arm64Mnemonic.SWPALB
            or Arm64Mnemonic.SWPH or Arm64Mnemonic.SWPAH or Arm64Mnemonic.SWPLH or Arm64Mnemonic.SWPALH
            => Arm64AtomicForm.Exchange,
        Arm64Mnemonic.LDADD or Arm64Mnemonic.LDADDA or Arm64Mnemonic.LDADDL or Arm64Mnemonic.LDADDAL
            or Arm64Mnemonic.LDADDB or Arm64Mnemonic.LDADDAB or Arm64Mnemonic.LDADDLB or Arm64Mnemonic.LDADDALB
            or Arm64Mnemonic.LDADDH or Arm64Mnemonic.LDADDAH or Arm64Mnemonic.LDADDLH or Arm64Mnemonic.LDADDALH
            => Arm64AtomicForm.Add,
        Arm64Mnemonic.LDXR or Arm64Mnemonic.LDXRB or Arm64Mnemonic.LDXRH
            or Arm64Mnemonic.LDAXR or Arm64Mnemonic.LDAXRB or Arm64Mnemonic.LDAXRH
            or Arm64Mnemonic.STXR or Arm64Mnemonic.STXRB or Arm64Mnemonic.STXRH
            or Arm64Mnemonic.STLXR or Arm64Mnemonic.STLXRB or Arm64Mnemonic.STLXRH
            => Arm64AtomicForm.ExclusiveDecline,
        _ => Arm64AtomicForm.None,
    };

    /// <summary>Access width of an atomic form: byte/halfword suffixes are
    /// explicit, otherwise the register width decides.</summary>
    internal static int AtomicAccessSize(Arm64Mnemonic mnemonic, bool register64)
    {
        var name = mnemonic.ToString();
        if (name.EndsWith('B')) return 1;
        if (name.EndsWith('H')) return 2;
        return register64 ? 8 : 4;
    }

    internal static Arm64IndexExtend ClassifyIndexExtend(string? extendKind) => extendKind switch
    {
        null or "" => Arm64IndexExtend.None,
        "UXTW" => Arm64IndexExtend.ZeroExtend32,
        "SXTW" => Arm64IndexExtend.SignExtend32,
        "UXTB" or "UXTH" => Arm64IndexExtend.ZeroExtendNarrow,
        "SXTB" or "SXTH" => Arm64IndexExtend.SignExtendNarrow,
        "LSL" or "SXTX" or "UXTX" => Arm64IndexExtend.Shift,
        _ => Arm64IndexExtend.None,
    };
}

/// <summary>
/// A same-width float/integer bit move (<c>BitConverter.SingleToInt32Bits</c>
/// and kin): the register holds the place's raw bits, which is a different
/// value from a numeric conversion and must not be emitted as one.
/// </summary>
internal sealed class Arm64BitMoveExpr(Expr operand, TypeSignature target) : Expr
{
    public Expr Operand => operand;
    public override TypeSignature Type => target;
    public override ValueKind Kind => KindOf(target);
    public override string Describe() => $"bits({operand.Describe()})";
    public override void Emit(EmitContext ctx)
    {
        operand.Emit(ctx);
        EmitBitReinterpret(ctx, operand.Kind, Kind);
    }
}
