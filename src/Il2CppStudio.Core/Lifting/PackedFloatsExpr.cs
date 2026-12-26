using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Two floats packed into the low 64 bits of an XMM register by <c>unpcklps a, b</c> (lanes a₀, b₀). MSVC builds
/// Vector2 values and the x/y half of Vector3 this way before an 8-byte <c>movsd</c>/<c>movq</c> store.
/// As a scalar it is lane 0 (exactly what a 4-byte read of the register sees); 8-byte stores are split by
/// <see cref="OperandWriter"/> into two float stores at +0 and +4.
/// </summary>
public sealed class PackedFloatsExpr(Expr lane0, Expr lane1, TypeSignature single, Expr? wholeSource = null) : Expr
{
    public Expr Lane0 => lane0;
    public Expr Lane1 => lane1;
    public Expr? WholeSource => wholeSource;

    /// <summary>
    /// The 128-bit register image's upper lanes are provably zero (an
    /// 8-byte memory load into XMM zeroes them), so lane 2/3 reads are
    /// exact zeros rather than unknown residue.
    /// </summary>
    public bool UpperZero { get; init; }

    public override ValueKind Kind => ValueKind.R4;
    public override TypeSignature Type => single;
    public override string Describe() => $"pack({lane0.Describe()}, {lane1.Describe()})";
    public override void Emit(EmitContext ctx) => EmitAs(ctx, lane0, single);
}

/// <summary>
/// Four 32-bit floats packed across a 16-byte XMM register or stack slot (e.g. an inlined
/// <c>Quaternion</c>/<c>Vector4</c> loaded via <c>movups</c>/<c>movaps</c>). Scalar reads see <see cref="Lane0"/>;
/// 16-byte stores split back into four scalar float stores at offsets +0, +4, +8, +12.
/// </summary>
public sealed class PackedFloat4Expr(Expr lane0, Expr lane1, Expr lane2, Expr lane3, TypeSignature single, Expr? wholeSource = null) : Expr
{
    public Expr Lane0 => lane0;
    public Expr Lane1 => lane1;
    public Expr Lane2 => lane2;
    public Expr Lane3 => lane3;
    public Expr? WholeSource => wholeSource;
    public override ValueKind Kind => ValueKind.R4;
    public override TypeSignature Type => single;
    public override string Describe() => $"float4({lane0.Describe()}, {lane1.Describe()}, {lane2.Describe()}, {lane3.Describe()})";
    public override void Emit(EmitContext ctx) => lane0.Emit(ctx);
}

/// <summary>
/// Two 32-bit integers/enums packed into the low/high halves of a 64-bit register or stack slot (e.g., an 8-byte
/// two-int struct such as <c>InputBinding</c>). Scalar narrowing to 32 bits sees <see cref="Lo"/>; 8-byte stores
/// and struct parameters unpack both halves cleanly without <c>NativeIntrinsics.Reinterpret&lt;T&gt;</c>.
/// </summary>
public sealed class PackedIntsExpr(Expr lo, Expr hi, Expr? wholeSource = null) : Expr
{
    public Expr Lo => lo;
    public Expr Hi => hi;
    public Expr? WholeSource => wholeSource;
    public override ValueKind Kind => ValueKind.I8;
    public override string Describe() => $"packed_i32({lo.Describe()}, {hi.Describe()})";

    public override void Emit(EmitContext ctx)
    {
        var f = ctx.Module.CorLibTypeFactory;
        EmitAs(ctx, lo, f.UInt32);
        ctx.IL.Add(CilOpCodes.Conv_U8);
        EmitAs(ctx, hi, f.UInt32);
        ctx.IL.Add(CilOpCodes.Conv_U8);
        ctx.IL.Add(CilOpCodes.Ldc_I4, 32);
        ctx.IL.Add(CilOpCodes.Shl);
        ctx.IL.Add(CilOpCodes.Or);
    }
}

/// <summary>Two 8-bit fields packed into a 16-bit register or stack slot (e.g. a 2-byte struct such as <c>SimulatedKeyState</c>).</summary>
public sealed class PackedBytesExpr(Expr lo, Expr hi) : Expr
{
    public Expr Lo => lo;
    public Expr Hi => hi;
    public override ValueKind Kind => ValueKind.I4;
    public override string Describe() => $"packed_u8({lo.Describe()}, {hi.Describe()})";

    public override void Emit(EmitContext ctx)
    {
        var f = ctx.Module.CorLibTypeFactory;
        EmitAs(ctx, lo, f.Int32);
        ctx.IL.Add(CilOpCodes.Ldc_I4, 0xFF);
        ctx.IL.Add(CilOpCodes.And);
        EmitAs(ctx, hi, f.Int32);
        ctx.IL.Add(CilOpCodes.Ldc_I4, 0xFF);
        ctx.IL.Add(CilOpCodes.And);
        ctx.IL.Add(CilOpCodes.Ldc_I4, 8);
        ctx.IL.Add(CilOpCodes.Shl);
        ctx.IL.Add(CilOpCodes.Or);
    }
}

/// <summary>One proven non-overlapping byte slice inside a multi-lane value.</summary>
public readonly record struct PackedLane(int Offset, int Width, Expr Value);

/// <summary>
/// Non-overlapping scalar/pointer parts packed across a wide XMM register or stack slot (for example a
/// 16-byte <c>Span&lt;T&gt;</c> / <c>ReadOnlySpan&lt;T&gt;</c> reloaded via <c>movaps</c>/<c>movups</c>/<c>movdqa</c>
/// with pointer at +0 and length at +8). Uncovered bytes are intentionally omitted rather than guessed.
/// </summary>
public sealed class PackedLanesExpr : Expr
{
    public IReadOnlyList<PackedLane> Parts { get; }
    public int TotalSize { get; }

    public PackedLanesExpr(IReadOnlyList<PackedLane> parts, int totalSize = 16)
    {
        Parts = parts;
        TotalSize = totalSize;
    }

    public override ValueKind Kind => ValueKind.I8;
    public override string Describe() =>
        $"lanes{TotalSize}({string.Join(", ", Parts.Select(p => $"@{p.Offset}:{p.Width}={p.Value.Describe()}"))})";

    public override void Emit(EmitContext ctx)
    {
        // A whole-value lane set of at most eight scalar bytes has exact
        // packed-bits semantics; reference/native lanes (pointer bits) and
        // uncovered bytes stay native residue.
        if (TotalSize <= 8 && CoversWholeValue()
            && Parts.All(part => part.Value.Kind is ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8)
            && Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_PACKED_LANES_EMIT") != "1")
        {
            ShapeCounters.Hit($"packed-lanes-emit:size{TotalSize}:lanes{Parts.Count}");
            new PackedChunkExpr(Parts, TotalSize).Emit(ctx);
            return;
        }
        ShapeCounters.Hit($"packed-lanes-native:size{TotalSize}:lanes{Parts.Count}");
        ctx.Native(Describe());
    }

    internal bool CoversWholeValue()
    {
        var covered = 0;
        foreach (var part in Parts)
        {
            if (part.Offset != covered || part.Width <= 0) return false;
            covered += part.Width;
        }
        return covered == TotalSize;
    }

    /// <summary>Reads lane 0 at the requested width without guessing across missing or narrower coverage.</summary>
    public Expr? TryReadLane0(int width, CorLibTypeFactory corlib)
    {
        if (Parts.Count == 0 || Parts[0].Offset != 0) return null;
        var first = Parts[0];
        if (first.Width == width) return first.Value;
        if (width == 4 && first.Width == 8 && first.Value.Kind is ValueKind.I8 or ValueKind.Native)
            return new ConvExpr(first.Value, corlib.Int32);
        return null;
    }

    /// <summary>
    /// Shifts lanes right by <paramref name="shift"/> bytes (matching <c>psrldq</c>).
    /// Returns <c>null</c> if any part straddles the shift boundary or no proven lanes remain.
    /// </summary>
    public PackedLanesExpr? ShiftRight(int shift)
    {
        if (shift <= 0 || shift >= TotalSize) return null;
        List<PackedLane>? shifted = null;
        foreach (var part in Parts)
        {
            if (part.Offset < shift && part.Offset + part.Width > shift)
                return null;
            if (part.Offset < shift)
                continue;
            shifted ??= [];
            shifted.Add(new PackedLane(part.Offset - shift, part.Width, part.Value));
        }
        return shifted is { Count: > 0 } ? new PackedLanesExpr(shifted, TotalSize - shift) : null;
    }

    public bool HasSameLayout(PackedLanesExpr other)
    {
        if (TotalSize != other.TotalSize || Parts.Count != other.Parts.Count) return false;
        for (var i = 0; i < Parts.Count; i++)
            if (Parts[i].Offset != other.Parts[i].Offset || Parts[i].Width != other.Parts[i].Width)
                return false;
        return true;
    }
}

/// <summary>
/// Exact packed bits of a struct chunk whose every byte is covered by a proven
/// scalar field (integral, enum, bool/char, or float field, possibly nested):
/// each lane contributes its masked bits shifted to its byte offset. Reference
/// and pointer lanes never enter this form — their bits are not a managed
/// value — and a gap, overlap, or straddling field declines the whole chunk
/// to visible residue at creation time.
/// </summary>
public sealed class PackedChunkExpr(IReadOnlyList<PackedLane> lanes, int totalSize) : Expr
{
    public IReadOnlyList<PackedLane> Lanes => lanes;
    public int TotalSize => totalSize;
    public override ValueKind Kind => ValueKind.I8;
    public override string Describe() =>
        $"packed_fields{totalSize}({string.Join(", ", lanes.Select(l => $"@{l.Offset}:{l.Width}={l.Value.Describe()}"))})";

    public override void Emit(EmitContext ctx)
    {
        var f = ctx.Module.CorLibTypeFactory;
        var first = true;
        foreach (var lane in lanes.OrderBy(l => l.Offset))
        {
            // Float lanes move as raw bits; integral lanes truncate to the
            // lane width. Both are exact for the field's native bytes.
            EmitAs(ctx, lane.Value, lane.Width == 8 ? f.Int64 : f.Int32);
            ctx.IL.Add(CilOpCodes.Conv_U8);
            if (lane.Width < 8)
            {
                ctx.IL.Add(CilOpCodes.Ldc_I8, (1L << (lane.Width * 8)) - 1);
                ctx.IL.Add(CilOpCodes.And);
            }
            if (lane.Offset > 0)
            {
                ctx.IL.Add(CilOpCodes.Ldc_I4, lane.Offset * 8);
                ctx.IL.Add(CilOpCodes.Shl);
            }
            if (!first) ctx.IL.Add(CilOpCodes.Or);
            first = false;
        }
        if (first) ctx.IL.Add(CilOpCodes.Ldc_I8, 0L);
    }
}
