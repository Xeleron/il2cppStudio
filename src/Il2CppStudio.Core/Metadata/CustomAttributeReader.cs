using System.Buffers.Binary;
using System.Text;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Metadata;

public readonly record struct DecodedAttrValue(
    Il2CppTypeEnum TypeCode,
    int TypeIndex,
    Il2CppTypeEnum ArrayElementTypeCode,
    int ArrayElementTypeIndex,
    object? Value);

public readonly record struct DecodedAttrNamedArg(
    bool IsField,
    int DeclaringTypeDef,
    int MemberOffsetInType,
    DecodedAttrValue Value);

public readonly record struct DecodedCustomAttribute(
    int CtorMethodIndex,
    IReadOnlyList<DecodedAttrValue> FixedArgs,
    IReadOnlyList<DecodedAttrNamedArg> NamedArgs);

/// <summary>
/// Decodes IL2CPP v29+ <c>attributeData</c> blobs (and v27 <c>attributesInfo</c> type lists) using the
/// exact serialization layout in Unity's <c>CustomAttributeDataReader.cpp</c> / <c>BlobReader.cpp</c>.
/// </summary>
public sealed class CustomAttributeReader
{
    private readonly GlobalMetadata _md;
    private readonly Il2CppRegistration? _reg;
    private readonly Dictionary<(int ImageIndex, uint Token), (uint Start, uint End)> _dataRanges = [];
    private readonly Dictionary<(int ImageIndex, uint Token), (int Start, int Count)> _typeRanges = [];
    private readonly Dictionary<int, int> _byvalToTypeDef = [];

    public CustomAttributeReader(GlobalMetadata md, Il2CppRegistration? reg)
    {
        _md = md;
        _reg = reg;
        for (var i = 0; i < md.TypeDefinitions.Length; i++)
        {
            var bt = md.TypeDefinitions[i].ByvalTypeIndex;
            if (bt >= 0) _byvalToTypeDef.TryAdd(bt, i);
        }

        var blobLen = md.Header.TryGet("attributeData", out _) ? (uint)md.GetSectionBytes("attributeData").Length : 0u;
        if (md.AttributeDataRanges.Length > 0 && blobLen > 0)
        {
            for (var imgIdx = 0; imgIdx < md.Images.Length; imgIdx++)
            {
                var img = md.Images[imgIdx];
                var start = img.CustomAttributeStart;
                if (start < 0 || start >= md.AttributeDataRanges.Length) continue;
                var count = (int)Math.Min((long)img.CustomAttributeCount, md.AttributeDataRanges.Length - start);
                for (var i = 0; i < count; i++)
                {
                    var r = md.AttributeDataRanges[start + i];
                    var nextOff = start + i + 1 < md.AttributeDataRanges.Length
                        ? md.AttributeDataRanges[start + i + 1].StartOffset
                        : blobLen;
                    if (nextOff < r.StartOffset || nextOff > blobLen) nextOff = blobLen;
                    if (r.Token != 0 && nextOff > r.StartOffset)
                        _dataRanges[(imgIdx, r.Token)] = (r.StartOffset, nextOff);
                }
            }
        }
        else if (md.AttributeTypeRanges.Length > 0 && md.Version.HasImageAttributeRanges)
        {
            for (var imgIdx = 0; imgIdx < md.Images.Length; imgIdx++)
            {
                var img = md.Images[imgIdx];
                var start = img.CustomAttributeStart;
                if (start < 0 || start >= md.AttributeTypeRanges.Length) continue;
                var count = (int)Math.Min((long)img.CustomAttributeCount, md.AttributeTypeRanges.Length - start);
                for (var i = 0; i < count; i++)
                {
                    var r = md.AttributeTypeRanges[start + i];
                    if (r.Token != 0 && r.Count > 0 && r.Start >= 0)
                        _typeRanges[(imgIdx, r.Token)] = (r.Start, r.Count);
                }
            }
        }
    }

    public IReadOnlyList<DecodedCustomAttribute> ReadForToken(int imageIndex, uint token)
    {
        if (token == 0) return [];
        if (_dataRanges.TryGetValue((imageIndex, token), out var range))
            return DecodeBlob(range.Start, range.End);

        if (_typeRanges.TryGetValue((imageIndex, token), out var tr))
        {
            if (tr.Start < 0 || tr.Start >= _md.AttributeTypes.Length || tr.Count <= 0) return [];
            var maxCount = Math.Min(tr.Count, _md.AttributeTypes.Length - tr.Start);
            var list = new List<DecodedCustomAttribute>(maxCount);
            for (var i = 0; i < maxCount; i++)
            {
                var typeIdx = _md.AttributeTypes[tr.Start + i];
                var td = ResolveTypeDef(typeIdx);
                if ((uint)td >= (uint)_md.TypeDefinitions.Length) continue;
                var def = _md.TypeDefinitions[td];
                if (def.MethodStart < 0) continue;
                for (var m = 0; m < def.MethodCount; m++)
                {
                    var mi = (long)def.MethodStart + m;
                    if (mi >= _md.Methods.Length) break;
                    var meth = _md.Methods[(int)mi];
                    if (meth.ParameterCount == 0 && _md.GetString(meth.NameIndex) == ".ctor")
                    {
                        list.Add(new DecodedCustomAttribute((int)mi, [], []));
                        break;
                    }
                }
            }
            return list;
        }
        return [];
    }

    private IReadOnlyList<DecodedCustomAttribute> DecodeBlob(uint startOff, uint endOff)
    {
        if (!_md.Header.TryGet("attributeData", out _)) return [];
        var all = _md.GetSectionBytes("attributeData").Span;
        if (endOff > (uint)all.Length || startOff >= endOff) return [];
        var span = all[(int)startOff..(int)endOff];
        var pos = 0;
        if (!TryReadCompressedUInt32(span, ref pos, out var rawCount)) return [];
        var count = (int)rawCount;
        if (count <= 0 || count > 256 || pos + (long)count * 4 > span.Length) return [];

        var ctorIndices = new int[count];
        for (var i = 0; i < count; i++)
        {
            ctorIndices[i] = BinaryPrimitives.ReadInt32LittleEndian(span.Slice(pos, 4));
            pos += 4;
        }

        var result = new List<DecodedCustomAttribute>(count);
        for (var i = 0; i < count; i++)
        {
            var ctorIdx = ctorIndices[i];
            if ((uint)ctorIdx >= (uint)_md.Methods.Length) return result;
            var ctorDeclTd = _md.Methods[ctorIdx].DeclaringType;

            if (!TryReadCompressedUInt32(span, ref pos, out var argCountRaw)
                || !TryReadCompressedUInt32(span, ref pos, out var fieldCountRaw)
                || !TryReadCompressedUInt32(span, ref pos, out var propCountRaw))
                return result;

            var argCount = (int)argCountRaw;
            var fieldCount = (int)fieldCountRaw;
            var propCount = (int)propCountRaw;
            if (argCount < 0 || fieldCount < 0 || propCount < 0 || argCount > 64 || fieldCount > 64 || propCount > 64)
                return result;

            var fixedArgs = new List<DecodedAttrValue>(argCount);
            for (var a = 0; a < argCount; a++)
            {
                if (!TryReadAttrValue(span, ref pos, out var av)) return result;
                fixedArgs.Add(av);
            }

            var namedArgs = new List<DecodedAttrNamedArg>(fieldCount + propCount);
            for (var f = 0; f < fieldCount; f++)
            {
                if (!TryReadAttrValue(span, ref pos, out var val) || !TryReadNamedMember(span, ref pos, ctorDeclTd, out var declTd, out var memberOff))
                    return result;
                namedArgs.Add(new DecodedAttrNamedArg(true, declTd, memberOff, val));
            }
            for (var p = 0; p < propCount; p++)
            {
                if (!TryReadAttrValue(span, ref pos, out var val) || !TryReadNamedMember(span, ref pos, ctorDeclTd, out var declTd, out var memberOff))
                    return result;
                namedArgs.Add(new DecodedAttrNamedArg(false, declTd, memberOff, val));
            }

            result.Add(new DecodedCustomAttribute(ctorIdx, fixedArgs, namedArgs));
        }
        return result;
    }

    private static bool TryReadNamedMember(ReadOnlySpan<byte> s, ref int pos, int attrDeclTd, out int declTd, out int memberOff)
    {
        declTd = attrDeclTd;
        memberOff = 0;
        if (!TryReadCompressedInt32(s, ref pos, out var idx)) return false;
        if (idx >= 0) { memberOff = idx; return true; }
        memberOff = -(idx + 1);
        if (!TryReadCompressedUInt32(s, ref pos, out var rawDecl)) return false;
        declTd = (int)rawDecl;
        return true;
    }

    private bool TryReadAttrValue(ReadOnlySpan<byte> s, ref int pos, out DecodedAttrValue value)
    {
        value = default;
        if (!TryReadEncodedTypeEnum(s, ref pos, out var encodedType, out var typeIndex, out var underlyingType))
            return false;
        if (encodedType == Il2CppTypeEnum.SzArray)
        {
            if (!TryReadCompressedInt32(s, ref pos, out var len)) return false;
            if (len < 0)
            {
                value = new DecodedAttrValue(Il2CppTypeEnum.SzArray, -1, Il2CppTypeEnum.Object, -1, null);
                return true;
            }
            if (len > 1024 || len > s.Length - pos) return false;
            if (!TryReadEncodedTypeEnum(s, ref pos, out var elemType, out var elemTypeIdx, out var elemUnderlying))
                return false;
            if (pos >= s.Length) return false;
            var diffElements = s[pos++];
            var items = new DecodedAttrValue[len];
            for (var i = 0; i < len; i++)
            {
                var curType = elemType;
                var curIdx = elemTypeIdx;
                var curUnderlying = elemUnderlying;
                if (diffElements != 0 && !TryReadEncodedTypeEnum(s, ref pos, out curType, out curIdx, out curUnderlying))
                    return false;
                if (!TryReadConstantScalar(curType, curUnderlying, s, ref pos, out var itemVal))
                    return false;
                items[i] = new DecodedAttrValue(curType, curIdx, Il2CppTypeEnum.End, -1, itemVal);
            }
            value = new DecodedAttrValue(Il2CppTypeEnum.SzArray, -1, elemType, elemTypeIdx, items);
            return true;
        }

        if (!TryReadConstantScalar(encodedType, underlyingType, s, ref pos, out var scalar))
            return false;
        if (encodedType == Il2CppTypeEnum.Il2CppTypeIndex && scalar is int resolvedTypeIdx)
            value = new DecodedAttrValue(Il2CppTypeEnum.Il2CppTypeIndex, resolvedTypeIdx, Il2CppTypeEnum.End, -1, null);
        else
            value = new DecodedAttrValue(encodedType, typeIndex, Il2CppTypeEnum.End, -1, scalar);
        return true;
    }

    private bool TryReadEncodedTypeEnum(ReadOnlySpan<byte> s, ref int pos, out Il2CppTypeEnum rawType, out int typeIndex, out Il2CppTypeEnum underlying)
    {
        rawType = Il2CppTypeEnum.End;
        typeIndex = -1;
        underlying = Il2CppTypeEnum.End;
        if (pos >= s.Length) return false;
        var raw = (Il2CppTypeEnum)s[pos++];
        if (raw == Il2CppTypeEnum.Enum)
        {
            if (!TryReadCompressedInt32(s, ref pos, out var enumTypeIdx)) return false;
            rawType = Il2CppTypeEnum.Enum;
            typeIndex = enumTypeIdx;
            underlying = EnumUnderlyingType(enumTypeIdx);
            return true;
        }
        rawType = raw;
        underlying = raw;
        return true;
    }

    private static bool TryReadConstantScalar(Il2CppTypeEnum rawType, Il2CppTypeEnum underlying, ReadOnlySpan<byte> s, ref int pos, out object? value)
    {
        value = null;
        switch (underlying)
        {
            case Il2CppTypeEnum.Boolean:
                if (pos >= s.Length) return false;
                value = s[pos++] != 0; return true;
            case Il2CppTypeEnum.U1:
                if (pos >= s.Length) return false;
                value = s[pos++]; return true;
            case Il2CppTypeEnum.I1:
                if (pos >= s.Length) return false;
                value = unchecked((sbyte)s[pos++]); return true;
            case Il2CppTypeEnum.Char:
                if (pos + 2 > s.Length) return false;
                value = (char)BinaryPrimitives.ReadUInt16LittleEndian(s.Slice(pos, 2)); pos += 2; return true;
            case Il2CppTypeEnum.U2:
                if (pos + 2 > s.Length) return false;
                value = BinaryPrimitives.ReadUInt16LittleEndian(s.Slice(pos, 2)); pos += 2; return true;
            case Il2CppTypeEnum.I2:
                if (pos + 2 > s.Length) return false;
                value = BinaryPrimitives.ReadInt16LittleEndian(s.Slice(pos, 2)); pos += 2; return true;
            case Il2CppTypeEnum.U4:
                if (!TryReadCompressedUInt32(s, ref pos, out var u4)) return false;
                value = u4; return true;
            case Il2CppTypeEnum.I4:
                if (!TryReadCompressedInt32(s, ref pos, out var i4)) return false;
                value = i4; return true;
            case Il2CppTypeEnum.U8:
                if (pos + 8 > s.Length) return false;
                value = BinaryPrimitives.ReadUInt64LittleEndian(s.Slice(pos, 8)); pos += 8; return true;
            case Il2CppTypeEnum.I8:
                if (pos + 8 > s.Length) return false;
                value = BinaryPrimitives.ReadInt64LittleEndian(s.Slice(pos, 8)); pos += 8; return true;
            case Il2CppTypeEnum.R4:
                if (pos + 4 > s.Length) return false;
                value = BinaryPrimitives.ReadSingleLittleEndian(s.Slice(pos, 4)); pos += 4; return true;
            case Il2CppTypeEnum.R8:
                if (pos + 8 > s.Length) return false;
                value = BinaryPrimitives.ReadDoubleLittleEndian(s.Slice(pos, 8)); pos += 8; return true;
            case Il2CppTypeEnum.String:
                if (!TryReadCompressedInt32(s, ref pos, out var len)) return false;
                if (len < 0) return true;
                if (len > s.Length - pos) return false;
                value = Encoding.UTF8.GetString(s.Slice(pos, len)); pos += len; return true;
            case Il2CppTypeEnum.Il2CppTypeIndex:
                if (!TryReadCompressedInt32(s, ref pos, out var ti)) return false;
                value = ti; return true;
            case Il2CppTypeEnum.Class or Il2CppTypeEnum.Object or Il2CppTypeEnum.GenericInst:
                return true;
            default:
                _ = rawType;
                return true;
        }
    }

    private Il2CppTypeEnum EnumUnderlyingType(int typeIndex)
    {
        var td = ResolveTypeDef(typeIndex);
        if ((uint)td < (uint)_md.TypeDefinitions.Length)
        {
            var def = _md.TypeDefinitions[td];
            if (def.FieldStart >= 0)
            {
                for (var f = 0; f < def.FieldCount; f++)
                {
                    var fi = (long)def.FieldStart + f;
                    if (fi >= _md.Fields.Length) break;
                    var fd = _md.Fields[(int)fi];
                    if (_md.GetString(fd.NameIndex) == "value__" && _reg is not null && _reg.TryGetType(fd.TypeIndex, out var ut))
                        return ut.Type;
                }
            }
        }
        return Il2CppTypeEnum.I4;
    }

    private int ResolveTypeDef(int typeIndex)
    {
        if (typeIndex < 0) return -1;
        if (_reg is not null && _reg.TryGetType(typeIndex, out var t)) return _reg.TypeDefIndexOf(t);
        return _byvalToTypeDef.GetValueOrDefault(typeIndex, -1);
    }

    private static bool TryReadCompressedUInt32(ReadOnlySpan<byte> s, ref int pos, out uint value)
    {
        value = 0;
        if (pos >= s.Length) return false;
        if (!DefaultValueReader.TryReadCompressedUInt32(s[pos..], out value, out var sz)) return false;
        pos += sz;
        return true;
    }

    private static bool TryReadCompressedInt32(ReadOnlySpan<byte> s, ref int pos, out int value)
    {
        value = 0;
        if (pos >= s.Length) return false;
        if (!DefaultValueReader.TryReadCompressedInt32(s[pos..], out value, out var sz)) return false;
        pos += sz;
        return true;
    }
}
