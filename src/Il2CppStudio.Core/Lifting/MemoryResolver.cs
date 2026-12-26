using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using ElementType = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Address of an lvalue (struct local / argument / field), i.e. ldloca / ldarga / ldflda / ldsflda.</summary>
public sealed class AddressExpr(Expr target) : Expr
{
    public Expr Target => target;
    public override ValueKind Kind => ValueKind.Native;
    public override void Emit(EmitContext ctx)
    {
        switch (target)
        {
            case LocalExpr l when l.Type is ByReferenceTypeSignature: ctx.IL.Add(CilOpCodes.Ldloc, l.Local); break;
            case LocalExpr l: ctx.IL.Add(CilOpCodes.Ldloca, l.Local); break;
            case ArgExpr a when a.Type is ByReferenceTypeSignature: ctx.IL.Add(CilOpCodes.Ldarg, a.Parameter); break;
            case ArgExpr a: ctx.IL.Add(CilOpCodes.Ldarga, a.Parameter); break;
            case ThisStructExpr: ctx.IL.Add(CilOpCodes.Ldarg_0); break;   // value-type `this` is already a managed pointer
            case IndirectStructExpr i: i.Address.Emit(ctx); break;
            case FieldExpr f:
                if (f.Instance.Kind == ValueKind.Struct && f.Instance is LocalExpr or ArgExpr or ThisStructExpr or IndirectStructExpr or FieldExpr or StaticFieldExpr or ArrayElementExpr)
                    new AddressExpr(f.Instance).Emit(ctx);
                else
                    f.Instance.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Ldflda, f.Field);
                break;
            case StaticFieldExpr s: ctx.IL.Add(CilOpCodes.Ldsflda, s.Field); break;
            case ArrayElementExpr ae:
                ae.Array.Emit(ctx);
                Expr.EmitAs(ctx, ae.Index, ctx.Module.CorLibTypeFactory.Int32);
                ctx.IL.Add(CilOpCodes.Ldelema, ae.Type.ToTypeDefOrRef());
                break;
            default: ctx.Native("&" + target.Describe()); break;
        }
    }
}

/// <summary>
/// An 8/16-byte chunk of a struct moved through a GPR/XMM register (struct copy idiom).
/// When the chunk provably covers a whole value — the entire struct at offset 0, or one
/// field exactly — <see cref="ProvenValue"/> carries that value and a typed consumer
/// (<see cref="Expr.EmitAs"/>) emits it instead of native residue. A chunk that covers
/// only part of a value, straddles a field, or whose layout is unproven keeps
/// <see cref="ProvenValue"/> null and stays visible residue: reconstructing it would
/// invent the uncovered bytes.
/// </summary>
public sealed class StructChunkExpr(Expr source, int offset, int size) : Expr
{
    public Expr Source => source;
    public int Offset => offset;
    public int Size => size;

    /// <summary>Whole-struct or exact-field value this chunk covers, when proven at creation.</summary>
    public Expr? ProvenValue { get; init; }

    /// <summary>
    /// Exact packed bits when every chunk byte is covered by a proven scalar
    /// field; a numeric consumer emits this instead of native residue.
    /// </summary>
    public Expr? PackedValue { get; init; }

    /// <summary>Generic coverage class for shape counters: whole/field/fields/partial/unknown.</summary>
    public string Coverage { get; init; } = "unknown";

    public override ValueKind Kind => ValueKind.I8;
    public override void Emit(EmitContext ctx)
    {
        ShapeCounters.Hit($"struct-chunk-emit:source={source.GetType().Name}/{source.Kind}:offset{offset}:size{size}:coverage={Coverage}");
        if (ShapeCounters.Enabled && Coverage is "whole" or "field")
        {
            // Ceiling instrument: which typed consumer shape still emits a
            // full-coverage chunk bare (our own method names only).
            var frames = new System.Diagnostics.StackTrace(1, false).GetFrames()
                .Select(f => System.Diagnostics.DiagnosticMethodInfo.Create(f)?.Name ?? "?").Take(4);
            ShapeCounters.Hit($"struct-chunk-emit-caller:coverage={Coverage}:{string.Join(">", frames)}");
        }
        if (PackedValue is not null
            && Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_STRUCT_PACKED_CHUNK") != "1")
        {
            ShapeCounters.Hit($"struct-chunk-packed-emit:size{size}:coverage={Coverage}");
            PackedValue.Emit(ctx);
            return;
        }
        ctx.Native($"struct_chunk({source.Describe()}+0x{offset:X}, {size})");
    }
}

/// <summary>A field matched by native offset, with its declaring type definition index.</summary>
public readonly record struct ResolvedField(int FieldIndex, int DeclaringTypeDef, int Offset, int TypeIndex, bool IsStatic);

/// <summary>
/// Resolves native memory operands against IL2CPP object layouts: instance fields (fieldOffsets, with the
/// 16-byte header removed for unboxed value types), static fields (Il2CppClass::static_fields + offset),
/// arrays (max_length at 0x18, data at 0x20), strings (length at 0x10), the klass pointer at [obj+0] and the
/// vtable (VirtualInvokeData[] at klass+0x138).
/// </summary>
public sealed partial class MemoryResolver
{
    public const int StaticFieldsOffset64 = 0xB8;
    public const int StaticFieldsOffset64V108 = 0x98;
    public const int VTableOffset64 = 0x138;
    public const int VTableOffset64V108 = 0x130;

    /// <summary>Il2CppClass::element_class (after image, gc_desc, name, namespaze, byval_arg, this_arg) on 64-bit v24+.</summary>
    public const int ElementClassOffset64 = 0x40;
    public const int ArrayLengthOffset64 = 0x18;
    public const int ArrayDataOffset64 = 0x20;
    public const int StringLengthOffset64 = 0x10;

    private readonly int _ptr;

    /// <summary>Pointer width of the image being lifted (8 for x64/ARM64, 4 for wasm32/ARMv7/x86).</summary>
    public int PointerSize => _ptr;

    // Il2CppClass/Il2CppObject/Il2CppArray/Il2CppString layouts differ with pointer width (and v108 reordered Il2CppClass).
    public int StaticFieldsOffset => StaticFieldsOffsetFor(_ptr, _md.Version.Major);
    internal static int StaticFieldsOffsetFor(int pointerSize, int majorVersion) => pointerSize == 8
        ? (majorVersion >= 108 ? StaticFieldsOffset64V108 : StaticFieldsOffset64)
        : (majorVersion >= 108 ? 0x4C : majorVersion < 21 ? 0x50 : 0x5C);
    public int RgctxDataOffset => StaticFieldsOffset + _ptr;
    public int MethodInfoKlassOffset => _ptr == 8
        ? (_md.Version.Major >= 29 ? 0x20 : 0x18)
        : (_md.Version.Major >= 29 ? 0x10 : 0x0C);
    public int MethodInfoRgctxOffset => _ptr == 8 ? 0x38 : 0x1C;
    public int VTableOffset => _ptr == 8
        ? (_md.Version.Major >= 108 && !_hasTypeObjectField ? VTableOffset64V108 : VTableOffset64)
        : (_md.Version.Major >= 29 ? 0xC0 : 0xB8);
    internal static ulong TypeHierarchyOffset64For(int metadataMajor) =>
        metadataMajor >= 108 ? 0xA8UL : metadataMajor == 107 ? 0xB0UL : 0xC8UL;
    internal static ulong TypeHierarchyDepthOffset64For(int metadataMajor, bool hasTypeObjectField) =>
        metadataMajor >= 108 && !hasTypeObjectField ? 0x128UL : 0x130UL;
    public ulong TypeHierarchyOffset64 => TypeHierarchyOffset64For(_md.Version.Major);
    public ulong TypeHierarchyDepthOffset64 => TypeHierarchyDepthOffset64For(_md.Version.Major, _hasTypeObjectField);
    public int VTableEntrySize => _ptr * 2;
    public int ElementClassOffset => _ptr == 8 ? ElementClassOffset64 : (_md.Version.Major < 21 ? 0x18 : 0x20);
    public int ArrayLengthOffset => _ptr == 8 ? ArrayLengthOffset64 : 0x0C;
    public int ArrayDataOffset => _ptr == 8 ? ArrayDataOffset64 : 0x10;
    public int StringLengthOffset => _ptr == 8 ? StringLengthOffset64 : 0x08;
    /// <summary>Il2CppString chars follow klass/monitor/length: 0x14 on 64-bit, 0x0C on 32-bit.</summary>
    public int StringCharsOffset => StringLengthOffset + 4;
    public int ObjectHeaderSize => _ptr * 2;

    private readonly GlobalMetadata _md;
    private readonly MetadataModel _model;
    private readonly Il2CppRegistration _reg;
    private readonly TypeNameService _names;
    private readonly StubAssemblyBuilder _stubs;
    private readonly ModuleDefinition _module;
    private readonly Dictionary<string, int> _typeDefByName;
    private readonly Dictionary<int, List<ResolvedField>> _fieldsCache = [];
    private readonly Dictionary<(int TypeDef, string OwnerFullName), List<ResolvedField>> _genericFieldsCache = [];
    public Action<EmitContext, Expr, Expr>? BeforeFieldStored { get; set; }
    public Action<Expr, Expr>? OnFieldStored { get; set; }
    internal int CurrentMethodIndex { get; init; } = -1;

    /// <summary>Unique spill origin of a local, when the lifter recorded one (affine index expansion).</summary>
    internal Func<AsmResolver.DotNet.Code.Cil.CilLocalVariable, Expr?>? SpillOriginResolver { get; set; }

    private readonly bool _hasTypeObjectField;

    public MemoryResolver(GlobalMetadata md, MetadataModel model, Il2CppRegistration reg, TypeNameService names, StubAssemblyBuilder stubs,
        ModuleDefinition module, Dictionary<string, int> typeDefByName, int? pointerSize = null, bool hasTypeObjectField = false)
    {
        _md = md; _model = model; _reg = reg; _names = names; _stubs = stubs; _module = module; _typeDefByName = typeDefByName;
        _ptr = pointerSize ?? reg.Ptr;
        _hasTypeObjectField = hasTypeObjectField;
    }

    public static Dictionary<string, int> BuildTypeIndex(MetadataModel model)
    {
        var d = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var t in model.Types) d.TryAdd(t.FullName, t.Index);
        return d;
    }

}

/// <summary>string[index] via String::get_Chars.</summary>
public sealed class StringCharExpr(Expr str, Expr index) : Expr
{
    public Expr String => str;
    public Expr Index => index;
    public override ValueKind Kind => ValueKind.I4;
    public override void Emit(EmitContext ctx)
    {
        str.Emit(ctx);
        EmitAs(ctx, index, ctx.Module.CorLibTypeFactory.Int32);
        var f = ctx.Module.CorLibTypeFactory;
        ctx.IL.Add(CilOpCodes.Callvirt, new MemberReference((IMemberRefParent)f.String.Type, "get_Chars",
            MethodSignature.CreateInstance(f.Char, [f.Int32])));
    }
}

/// <summary>string.Length via String::get_Length.</summary>
public sealed class StringLengthExpr(Expr str) : Expr
{
    public Expr String => str;
    public override ValueKind Kind => ValueKind.I4;
    public override void Emit(EmitContext ctx)
    {
        str.Emit(ctx);
        var f = ctx.Module.CorLibTypeFactory;
        ctx.IL.Add(CilOpCodes.Callvirt, new MemberReference((IMemberRefParent)f.String.Type, "get_Length", MethodSignature.CreateInstance(f.Int32)));
    }
}

public sealed class SystemArrayLengthExpr(Expr array, TypeSignature arrayType) : Expr
{
    public Expr Array => array;
    public override ValueKind Kind => ValueKind.I4;
    public override void Emit(EmitContext ctx)
    {
        array.Emit(ctx);
        var f = ctx.Module.CorLibTypeFactory;
        ctx.IL.Add(CilOpCodes.Callvirt, new MemberReference(arrayType.ToTypeDefOrRef(), "get_Length", MethodSignature.CreateInstance(f.Int32)));
    }
}
