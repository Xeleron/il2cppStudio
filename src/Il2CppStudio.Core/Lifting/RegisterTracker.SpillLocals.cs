using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Diagnostics;
using ElementType = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting;

public sealed partial class RegisterTracker
{
    /// <summary>Locals each lifted block reads its live-in registers from (decided in <see cref="EnterBlock"/>).</summary>
    private readonly Dictionary<NativeBlock, Dictionary<Register, CilLocalVariable>> _entryLocals = [];

    private readonly Dictionary<NativeBlock, Dictionary<Register, (CilLocalVariable Lo, CilLocalVariable Hi)>> _entryFloatPairs = [];

    private readonly Dictionary<NativeBlock, Dictionary<Register, (CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3)>> _entryFloat4s = [];

    private readonly Dictionary<NativeBlock, Dictionary<Register, (CilLocalVariable Lo, CilLocalVariable Hi)>> _entryIntPairs = [];

    private CilLocalVariable SpillLaneLocalFor(Register register, int totalSize, PackedLane part, TypeSignature type)
    {
        var key = (register, totalSize, part.Offset, part.Width);
        if (!_spillLanes.TryGetValue(key, out var locals)) _spillLanes[key] = locals = [];
        if (locals.FirstOrDefault(local => SignatureComparer.Default.Equals(local.VariableType, type)) is { } existing)
            return existing;
        var created = NewLocal(type);
        locals.Add(created);
        return created;
    }

    private bool TryProjectPackedZero(NativeBlock block, Register register, Expr value, out PackedLanesExpr packed)
    {
        packed = null!;
        if (value is not (FloatExpr { FullXmmZero: true } or Const128Expr { Lo: 0, Hi: 0 })
            || block.Successors is not [var successor]
            || !_deferredPackedEntries.TryGetValue((successor, register), out var target)
            || target.TotalSize != 16)
            return false;

        var parts = new List<PackedLane>(target.Parts.Count);
        foreach (var part in target.Parts)
        {
            if (part.Value is not LocalExpr local) return false;
            Expr? zero = (local.Type.ElementType, part.Width) switch
            {
                (ElementType.I4, 4) => new ConstExpr(0, ValueKind.I4),
                (ElementType.I8, 8) => new ConstExpr(0, ValueKind.I8),
                (ElementType.I or ElementType.U, 8) when ArgumentLocations.PointerSize == 8 =>
                    new ConvExpr(new ConstExpr(0, ValueKind.I4), local.Type),
                _ => null,
            };
            if (zero is null) return false;
            parts.Add(part with { Value = zero });
        }
        packed = new PackedLanesExpr(parts, target.TotalSize);
        return true;
    }

    private (CilLocalVariable Lo, CilLocalVariable Hi) SpillFloatPairFor(Register r, TypeSignature single)
    {
        if (_spillFloatPairs.TryGetValue(r, out var existing)) return existing;
        var created = (NewLocal(single), NewLocal(single));
        _spillFloatPairs[r] = created;
        return created;
    }

    private (CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3) SpillFloat4For(Register r, TypeSignature single)
    {
        if (_spillFloat4s.TryGetValue(r, out var existing)) return existing;
        var created = (NewLocal(single), NewLocal(single), NewLocal(single), NewLocal(single));
        _spillFloat4s[r] = created;
        return created;
    }

    private (CilLocalVariable Lo, CilLocalVariable Hi) SpillIntPairFor(Register r)
    {
        if (_spillIntPairs.TryGetValue(r, out var existing)) return existing;
        var created = (NewLocal(corlib.Int32), NewLocal(corlib.Int32));
        _spillIntPairs[r] = created;
        return created;
    }

    /// <summary>
    /// Pre-creates or retrieves the spill local of a register for a specific type. 32- and 64-bit integers share one
    /// local per register: x86-64 freely mixes <c>eax</c>/<c>rax</c> writes of the same variable (mov eax, [x] …
    /// movsxd rax, [x]), and separate locals would let a join read a stale width.
    /// </summary>
    public bool IsSpillLocal(CilLocalVariable local) => _spillLocalSet.Contains(local);

    public CilLocalVariable SpillLocalFor(Register r, TypeSignature type)
    {
        if (!_spillLocals.TryGetValue(r, out var list)) _spillLocals[r] = list = [];
        if (list.FirstOrDefault(l => SignatureComparer.Default.Equals(l.VariableType, type)) is { } existing) return existing;
        if (ArgumentLocations.Abi == NativeAbi.SysV && IsInteger(type) && list.FirstOrDefault(l => IsInteger(l.VariableType)) is { } sameRegisterInteger)
            return sameRegisterInteger;   // Clang mixes eax/rax widths across joins; MSVC output keeps one local per type (distinct variables stay distinct)
        var created = NewLocal(type);
        list.Add(created);
        _spillLocalSet.Add(created);
        return created;
    }

    private static bool IsInteger(TypeSignature t) => t.ElementType is AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I4 or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I8;

    private TypeSignature SpillType(Expr e) =>
        // A chunk proven to be a whole struct spills as that struct, not as
        // a long: the successor then reads the typed value, and no native
        // chunk residue is emitted for the spill.
        e is StructChunkExpr { ProvenValue.Type: { } provenType }
            && Expr.KindOf(provenType) == ValueKind.Struct
            ? provenType
            : e.Type ?? e.Kind switch
    {
        ValueKind.I4 => corlib.Int32,
        ValueKind.R4 => corlib.Single,
        ValueKind.R8 => corlib.Double,
        ValueKind.Ref => corlib.Object,
        ValueKind.Native => corlib.IntPtr,
        _ => corlib.Int64,
    };

}
