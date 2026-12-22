using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;

namespace Il2CppStudio.Core.Lifting;

public sealed partial class MemoryResolver
{
    internal FieldExpr? ProjectPointerCarrier(ArgExpr argument, TypeSignature owner) =>
        PointerCarrier.Project(argument, owner, _ptr, ReadPointerCarrierLayout);

    private PointerCarrier.Layout? ReadPointerCarrierLayout(TypeSignature type)
    {
        if (_md.Version.HasTypeInlineArrays || DefinitionIndexOf(type) is not (>= 0 and var typeDef)) return null;
        var definition = _md.TypeDefinitions[typeDef];
        if (!definition.IsValueType || definition.IsEnum || definition.IsByRefLike || definition.FieldCount is not (1 or 2)
            || definition.FieldStart < 0 || definition.FieldStart > _md.Fields.Length - definition.FieldCount)
            return null;
        if (definition.GenericContainerIndex >= 0
            ? type is not GenericInstanceTypeSignature generic || (uint)definition.GenericContainerIndex >= (uint)_md.GenericContainers.Length
                || _md.GenericContainers[definition.GenericContainerIndex].TypeArgc != generic.TypeArguments.Count
            : type is GenericInstanceTypeSignature) return null;

        var fields = new PointerCarrier.Field[definition.FieldCount];
        for (var ordinal = 0; ordinal < fields.Length; ordinal++)
        {
            var fieldIndex = definition.FieldStart + ordinal;
            var typeIndex = _md.Fields[fieldIndex].TypeIndex;
            if (!_reg.TryGetType(typeIndex, out var nativeType) || (nativeType.Attrs & 0x50) != 0) return null;
            var reportedOffset = _reg.GetFieldOffset(typeDef, ordinal);
            int? offset = reportedOffset == 0 && type is GenericInstanceTypeSignature ? null : reportedOffset - ObjectHeaderSize;
            var field = new ResolvedField(fieldIndex, typeDef, offset ?? 0, typeIndex, false);
            if (FieldRef(field, type) is not { } member) return null;
            fields[ordinal] = new(offset, member, FieldType(field, type));
        }

        const uint defaultSizeAndPacking = (1u << 10) | (1u << 11);
        return new((TypeAttributes)definition.Flags & TypeAttributes.LayoutMask,
            (definition.Bitfield & defaultSizeAndPacking) == defaultSizeAndPacking, _reg.GetValueTypeSize(typeDef), fields);
    }
}

internal static class PointerCarrier
{
    internal readonly record struct Field(int? Offset, IFieldDescriptor Member, TypeSignature Type);

    internal sealed record Layout(TypeAttributes Kind, bool DefaultSizeAndPacking, int ReportedSize, Field[] Fields);

    internal static FieldExpr? Project(ArgExpr argument, TypeSignature owner, int pointerSize, Func<TypeSignature, Layout?> readLayout)
    {
        if (pointerSize != 8 || argument.Parameter.Index < 0
            || argument.Type is not GenericInstanceTypeSignature { IsValueType: true, TypeArguments.Count: 1 } carrier
            || !SignatureComparer.Default.Equals(argument.Parameter.ParameterType, carrier)
            || !owner.IsValueType || CallEmitter.HasOpenGenericParam(owner)
            || !SignatureComparer.Default.Equals(carrier.TypeArguments[0], owner)) return null;

        if (readLayout(carrier) is not { Kind: TypeAttributes.SequentialLayout, DefaultSizeAndPacking: true,
                ReportedSize: 0 or 8, Fields: [{ Offset: null or 0, Type: TypeDefOrRefSignature { IsValueType: true } payloadType } payload] }
            || readLayout(payloadType) is not { Kind: TypeAttributes.ExplicitLayout, ReportedSize: 8,
                Fields: [{ Offset: 0 } first, { Offset: 0 } second] }) return null;

        if (second.Type is PointerTypeSignature) (first, second) = (second, first);
        return first.Type is PointerTypeSignature { BaseType.ElementType: ElementType.Void or ElementType.U1 }
            && second.Type.ElementType is ElementType.I8 or ElementType.U8
            ? new FieldExpr(new FieldExpr(argument, payload.Member, payloadType), first.Member, first.Type)
            : null;
    }
}
