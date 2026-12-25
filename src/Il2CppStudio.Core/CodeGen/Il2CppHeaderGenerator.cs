using System.Text;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Core.CodeGen;

public sealed record HeaderFieldSpec(
    string Name,
    string CType,
    int Offset,
    int Size,
    int Align,
    bool IsStatic,
    int ValueTypeDefIndex = -1);

public sealed record HeaderTypeSpec(
    int Index,
    string FullName,
    string DisplayName,
    bool IsValueType,
    bool IsEnum,
    bool IsInterface,
    bool IsExplicitLayout,
    int ParentTypeDefIndex,
    int InstanceSize,
    int VTableCount,
    int EnumUnderlyingSize,
    string EnumUnderlyingCType,
    IReadOnlyList<HeaderFieldSpec> Fields);

public sealed record HeaderGenerationInput(
    bool Is64Bit,
    MetadataVersion MetadataVersion,
    bool HasTypeObjectField,
    string? UnityVersion,
    IReadOnlyList<HeaderTypeSpec> Types);

public sealed record HeaderGenerationResult(
    string Content,
    int StructCount,
    int TypeCount,
    int CyclicBreaks);

/// <summary>
/// Clean-room MIT pure-C# generator producing a valid, topologically ordered, Ghidra/IDA-parseable
/// <c>il2cpp.h</c> C header with version-accurate base runtime structs (<c>v16</c>–<c>v112</c>, 32/64-bit),
/// exact field offsets/padding, explicit-layout unions, and sanitized collision-free identifiers.
/// </summary>
public static class Il2CppHeaderGenerator
{
    private static readonly HashSet<string> ReservedKeywords = new(StringComparer.Ordinal)
    {
        "auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else",
        "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long", "register",
        "restrict", "return", "short", "signed", "sizeof", "static", "struct", "switch", "typedef",
        "union", "unsigned", "void", "volatile", "while", "_Alignas", "_Alignof", "_Atomic",
        "_Bool", "_Complex", "_Generic", "_Imaginary", "_Noreturn", "_Static_assert", "_Thread_local",
        "alignas", "alignof", "and", "and_eq", "asm", "bitand", "bitor", "bool", "catch", "class",
        "compl", "const_cast", "constexpr", "decltype", "delete", "dynamic_cast", "explicit", "export",
        "false", "friend", "mutable", "namespace", "new", "noexcept", "not", "not_eq", "nullptr",
        "operator", "or", "or_eq", "private", "protected", "public", "reinterpret_cast", "static_assert",
        "static_cast", "template", "this", "thread_local", "throw", "true", "try", "typeid", "typename",
        "using", "virtual", "wchar_t", "xor", "xor_eq",
    };

    private sealed class TypeLayoutInfo
    {
        public required HeaderTypeSpec Spec { get; init; }
        public required string BaseName { get; init; }
        public int CFieldsSize { get; set; }
        public int CFieldsAlign { get; set; } = 1;
        public List<HeaderFieldSpec> AllInstanceFields { get; set; } = [];
    }

    public static HeaderGenerationResult Generate(Il2CppWorkspace ws)
    {
        ArgumentNullException.ThrowIfNull(ws);
        var input = BuildInputFromWorkspace(ws);
        return Generate(input);
    }

    public static HeaderGenerationResult Generate(HeaderGenerationInput input)
    {
        ArgumentNullException.ThrowIfNull(input);
        var ptrSize = input.Is64Bit ? 8 : 4;
        var objHeaderSize = 2 * ptrSize;

        var typesByIndex = new Dictionary<int, HeaderTypeSpec>(input.Types.Count);
        foreach (var t in input.Types)
            typesByIndex.TryAdd(t.Index, t);

        var sortedInput = input.Types.OrderBy(t => t.Index).ToList();
        var usedNames = new HashSet<string>(StringComparer.Ordinal);
        var baseNames = new Dictionary<int, string>(sortedInput.Count);
        foreach (var t in sortedInput)
            baseNames[t.Index] = AllocateUniqueTypeName(t.FullName, t.Index, usedNames);

        var (ordered, cyclicBreaks) = TopologicalSort(sortedInput, typesByIndex);
        var layouts = new Dictionary<int, TypeLayoutInfo>(ordered.Count);

        // Pre-populate layouts map so field resolution can rewrite cyclic by-value references safely.
        var emittedSet = new HashSet<int>();
        var sb = new StringBuilder(Math.Max(16_384, ordered.Count * 256));

        EmitPreamble(sb, input, ptrSize);

        // Upfront forward declarations + typedef aliases for every metadata type
        // (allows both `Foo_o*` and `struct Foo_o*` in Ghidra/IDA/C parsers).
        sb.AppendLine("/* ================= Forward Declarations ================= */");
        foreach (var t in sortedInput)
        {
            var n = baseNames[t.Index];
            sb.AppendLine($"typedef struct {n}_Fields {n}_Fields;");
            sb.AppendLine($"typedef struct {n}_o {n}_o;");
            sb.AppendLine($"typedef struct {n}_StaticFields {n}_StaticFields;");
            sb.AppendLine($"typedef struct {n}_VTable {n}_VTable;");
            sb.AppendLine($"typedef struct {n}_c {n}_c;");
            sb.AppendLine($"typedef struct {n}_array {n}_array;");
        }
        sb.AppendLine();

        // Replace placeholder C types (e.g. "__VALUETYPE_42__") with resolved sanitized struct names.
        string ResolveCType(HeaderFieldSpec field, int ownerIndex, out bool isCyclicValue)
        {
            isCyclicValue = false;
            var raw = field.CType;
            if (raw.StartsWith("__VALUETYPE_", StringComparison.Ordinal) && raw.EndsWith("__", StringComparison.Ordinal))
            {
                var idxStr = raw.AsSpan(12, raw.Length - 14);
                if (int.TryParse(idxStr, out var vtd) && baseNames.TryGetValue(vtd, out var targetName))
                {
                    if (!emittedSet.Contains(vtd) || vtd == ownerIndex)
                    {
                        isCyclicValue = true;
                        var byteLen = Math.Max(1, field.Size);
                        return $"uint8_t[{byteLen}]";
                    }
                    return $"struct {targetName}_o";
                }
                var fallbackLen = Math.Max(1, field.Size);
                return $"uint8_t[{fallbackLen}]";
            }
            if (raw.StartsWith("__REFTYPE_", StringComparison.Ordinal) && raw.EndsWith("__", StringComparison.Ordinal))
            {
                var idxStr = raw.AsSpan(10, raw.Length - 12);
                if (int.TryParse(idxStr, out var rtd) && baseNames.TryGetValue(rtd, out var targetName))
                    return $"struct {targetName}_o*";
                return "Il2CppObject*";
            }
            if (raw.StartsWith("__ARRAYTYPE_", StringComparison.Ordinal) && raw.EndsWith("__", StringComparison.Ordinal))
            {
                var idxStr = raw.AsSpan(12, raw.Length - 14);
                if (int.TryParse(idxStr, out var atd) && baseNames.TryGetValue(atd, out var targetName))
                    return $"struct {targetName}_array*";
                return "Il2CppArray*";
            }
            return raw;
        }

        sb.AppendLine("/* ================= Metadata Type Definitions ================= */");
        var structCount = 0;

        foreach (var t in ordered)
        {
            var n = baseNames[t.Index];
            var declaredInst = t.Fields.Where(f => !f.IsStatic).OrderBy(f => f.Offset).ThenBy(f => f.Name, StringComparer.Ordinal).ToList();
            var declaredStat = t.Fields.Where(f => f.IsStatic).OrderBy(f => f.Offset).ThenBy(f => f.Name, StringComparer.Ordinal).ToList();

            var parentLayout = !t.IsValueType && !t.IsInterface && t.ParentTypeDefIndex >= 0
                && layouts.TryGetValue(t.ParentTypeDefIndex, out var pl) ? pl : null;

            // Flatten inherited fields when embedding super would shift offsets due to C tail padding.
            var useSuper = false;
            List<HeaderFieldSpec> effectiveInst;
            if (parentLayout is not null && parentLayout.AllInstanceFields.Count > 0)
            {
                var minChildOff = declaredInst.Count > 0 ? declaredInst[0].Offset : int.MaxValue;
                if (parentLayout.CFieldsSize > 0 && minChildOff >= objHeaderSize + parentLayout.CFieldsSize)
                {
                    useSuper = true;
                    effectiveInst = declaredInst;
                }
                else
                {
                    effectiveInst = [.. parentLayout.AllInstanceFields, .. declaredInst];
                    effectiveInst.Sort((a, b) => a.Offset.CompareTo(b.Offset));
                }
            }
            else
            {
                effectiveInst = declaredInst;
            }

            // Compute full instance field list for descendants.
            var fullInstList = useSuper
                ? [.. parentLayout!.AllInstanceFields, .. declaredInst]
                : effectiveInst;
            fullInstList.Sort((a, b) => a.Offset.CompareTo(b.Offset));

            var baseOff = t.IsValueType ? 0 : (useSuper ? objHeaderSize + parentLayout!.CFieldsSize : objHeaderSize);

            sb.AppendLine($"/* {t.DisplayName} (typedef #{t.Index}) */");

            // *_Fields
            int fieldsSize;
            int fieldsAlign;
            if (t.IsEnum)
            {
                var uType = string.IsNullOrWhiteSpace(t.EnumUnderlyingCType) ? "int32_t" : t.EnumUnderlyingCType;
                var uSize = Math.Max(1, t.EnumUnderlyingSize);
                sb.AppendLine($"struct {n}_Fields {{");
                sb.AppendLine($"    {uType} value__;");
                sb.AppendLine("};");
                fieldsSize = uSize;
                fieldsAlign = Math.Min(uSize, ptrSize);
            }
            else
            {
                (fieldsSize, fieldsAlign) = EmitFieldStruct(
                    sb, $"{n}_Fields", effectiveInst, t.Index, baseOff,
                    t.IsExplicitLayout, useSuper ? parentLayout : null,
                    t.IsValueType ? Math.Max(0, t.InstanceSize - objHeaderSize) : Math.Max(0, t.InstanceSize - objHeaderSize),
                    ptrSize, objHeaderSize, ResolveCType);
            }
            structCount++;

            // *_o
            sb.AppendLine($"struct {n}_o {{");
            if (t.IsValueType)
            {
                if (t.IsEnum)
                {
                    var uType = string.IsNullOrWhiteSpace(t.EnumUnderlyingCType) ? "int32_t" : t.EnumUnderlyingCType;
                    sb.AppendLine($"    {uType} value__;");
                }
                else
                {
                    sb.AppendLine($"    struct {n}_Fields fields;");
                }
            }
            else
            {
                sb.AppendLine("    Il2CppObject obj;");
                if (useSuper)
                {
                    sb.AppendLine($"    struct {parentLayout!.BaseName}_Fields super;");
                    var padAfterSuper = (baseOff) - (objHeaderSize + parentLayout.CFieldsSize);
                    if (padAfterSuper > 0)
                        sb.AppendLine($"    uint8_t _pad_super[{padAfterSuper}];");
                }
                if (effectiveInst.Count > 0)
                    sb.AppendLine($"    struct {n}_Fields fields;");
            }
            sb.AppendLine("};");
            structCount++;

            // *_StaticFields
            if (declaredStat.Count > 0)
            {
                EmitFieldStruct(sb, $"{n}_StaticFields", declaredStat, t.Index, 0,
                    isExplicitLayout: false, superLayout: null, targetSize: 0,
                    ptrSize, objHeaderSize, ResolveCType);
                structCount++;
            }

            // *_VTable
            sb.AppendLine($"struct {n}_VTable {{");
            var vtCount = Math.Max(0, t.VTableCount);
            if (vtCount == 0)
            {
                sb.AppendLine("    uint8_t _dummy;");
            }
            else
            {
                for (var vi = 0; vi < vtCount; vi++)
                    sb.AppendLine($"    VirtualInvokeData _{vi};");
            }
            sb.AppendLine("};");
            structCount++;

            // *_c
            sb.AppendLine($"struct {n}_c {{");
            sb.AppendLine("    Il2CppClass_1 _1;");
            sb.AppendLine(declaredStat.Count > 0
                ? $"    struct {n}_StaticFields* static_fields;"
                : "    void* static_fields;");
            sb.AppendLine("    Il2CppClass_2 _2;");
            sb.AppendLine($"    struct {n}_VTable vtable;");
            sb.AppendLine("};");
            structCount++;

            // *_array
            sb.AppendLine($"struct {n}_array {{");
            sb.AppendLine("    Il2CppObject obj;");
            sb.AppendLine("    Il2CppArrayBounds* bounds;");
            sb.AppendLine("    il2cpp_array_size_t max_length;");
            sb.AppendLine(t.IsValueType
                ? $"    struct {n}_o m_Items[65535];"
                : $"    struct {n}_o* m_Items[65535];");
            sb.AppendLine("};");
            structCount++;
            sb.AppendLine();

            emittedSet.Add(t.Index);
            layouts[t.Index] = new TypeLayoutInfo
            {
                Spec = t,
                BaseName = n,
                CFieldsSize = fieldsSize,
                CFieldsAlign = fieldsAlign,
                AllInstanceFields = fullInstList,
            };
        }

        return new HeaderGenerationResult(sb.ToString(), structCount, ordered.Count, cyclicBreaks);
    }

    private delegate string CTypeResolver(HeaderFieldSpec field, int ownerIndex, out bool isCyclicValue);

    private static (int Size, int Align) EmitFieldStruct(
        StringBuilder sb,
        string structName,
        List<HeaderFieldSpec> fields,
        int ownerIndex,
        int baseOffset,
        bool isExplicitLayout,
        TypeLayoutInfo? superLayout,
        int targetSize,
        int ptrSize,
        int objHeaderSize,
        CTypeResolver resolveType)
    {
        sb.AppendLine($"struct {structName} {{");
        if (fields.Count == 0)
        {
            var padLen = Math.Max(1, targetSize > 0 ? targetSize : 1);
            sb.AppendLine(padLen > 1 ? $"    uint8_t _dummy[{padLen}];" : "    uint8_t _dummy;");
            sb.AppendLine("};");
            return (padLen, 1);
        }

        var usedFieldNames = new HashSet<string>(StringComparer.Ordinal);
        string UniqueField(string rawName, int off, int ordinal)
        {
            var clean = SanitizeIdentifier(rawName);
            if (usedFieldNames.Add(clean)) return clean;
            var withOff = $"{clean}_0x{Math.Max(0, off):X}";
            if (usedFieldNames.Add(withOff)) return withOff;
            var withOrd = $"{clean}_{ordinal}";
            if (usedFieldNames.Add(withOrd)) return withOrd;
            for (var n = 2; ; n++)
            {
                var cand = $"{clean}_{ordinal}_{n}";
                if (usedFieldNames.Add(cand)) return cand;
            }
        }

        // Normalize field offsets relative to this struct's start.
        var normalized = new List<(HeaderFieldSpec Field, string SafeName, string CType, int RelOff, int Size, int Align)>(fields.Count);
        for (var i = 0; i < fields.Count; i++)
        {
            var f = fields[i];
            var relOff = f.Offset >= baseOffset ? f.Offset - baseOffset : f.Offset;
            if (relOff < 0) relOff = 0;
            var ctype = resolveType(f, ownerIndex, out _);
            var size = Math.Max(1, f.Size);
            var align = Math.Clamp(f.Align, 1, ptrSize);
            normalized.Add((f, UniqueField(f.Name, f.Offset, i), ctype, relOff, size, align));
        }

        var hasOverlap = isExplicitLayout;
        if (!hasOverlap)
        {
            var maxEnd = 0;
            for (var i = 0; i < normalized.Count; i++)
            {
                if (normalized[i].RelOff < maxEnd)
                {
                    hasOverlap = true;
                    break;
                }
                maxEnd = Math.Max(maxEnd, normalized[i].RelOff + normalized[i].Size);
            }
        }

        var maxAlign = 1;
        var curEnd = 0;
        if (hasOverlap)
        {
            sb.AppendLine("    union {");
            for (var i = 0; i < normalized.Count; i++)
            {
                var item = normalized[i];
                maxAlign = Math.Max(maxAlign, item.Align);
                sb.AppendLine("        struct {");
                if (item.RelOff > 0)
                    sb.AppendLine($"            uint8_t _pad_{i}[{item.RelOff}];");
                EmitFieldDecl(sb, "            ", item.CType, item.SafeName, $"0x{item.Field.Offset:X}");
                sb.AppendLine("        };");
                curEnd = Math.Max(curEnd, item.RelOff + item.Size);
            }
            sb.AppendLine("    };");
            var finalSize = AlignUp(Math.Max(curEnd, targetSize), maxAlign);
            if (finalSize > curEnd)
                sb.AppendLine($"    uint8_t _pad_tail[{finalSize - curEnd}];");
            sb.AppendLine("};");
            return (finalSize, maxAlign);
        }

        _ = superLayout;
        _ = objHeaderSize;
        for (var i = 0; i < normalized.Count; i++)
        {
            var item = normalized[i];
            maxAlign = Math.Max(maxAlign, item.Align);
            var alignedCur = AlignUp(curEnd, item.Align);
            if (item.RelOff > curEnd && item.RelOff != alignedCur)
            {
                sb.AppendLine($"    uint8_t _pad_0x{curEnd:X}[{item.RelOff - curEnd}];");
                curEnd = item.RelOff;
            }
            else if (item.RelOff > curEnd)
            {
                // Natural C alignment already places the field at item.RelOff; update cursor cleanly.
                curEnd = item.RelOff;
            }
            EmitFieldDecl(sb, "    ", item.CType, item.SafeName, $"0x{item.Field.Offset:X}");
            curEnd = item.RelOff + item.Size;
        }

        var cSize = AlignUp(curEnd, maxAlign);
        sb.AppendLine("};");
        return (cSize, maxAlign);
    }

    private static void EmitFieldDecl(StringBuilder sb, string indent, string cType, string name, string offsetHex)
    {
        var arrIdx = cType.IndexOf('[');
        if (arrIdx > 0 && cType.EndsWith(']'))
        {
            var elem = cType[..arrIdx];
            var dims = cType[arrIdx..];
            sb.AppendLine($"{indent}{elem} {name}{dims}; /* {offsetHex} */");
        }
        else
        {
            sb.AppendLine($"{indent}{cType} {name}; /* {offsetHex} */");
        }
    }

    private static (List<HeaderTypeSpec> Ordered, int CyclicBreaks) TopologicalSort(
        List<HeaderTypeSpec> types,
        Dictionary<int, HeaderTypeSpec> byIndex)
    {
        var deps = new Dictionary<int, HashSet<int>>(types.Count);
        var rev = new Dictionary<int, List<int>>(types.Count);
        foreach (var t in types)
        {
            deps[t.Index] = [];
            rev[t.Index] = [];
        }

        foreach (var t in types)
        {
            if (!t.IsValueType && !t.IsInterface && t.ParentTypeDefIndex >= 0 && t.ParentTypeDefIndex != t.Index
                && byIndex.ContainsKey(t.ParentTypeDefIndex))
            {
                if (deps[t.Index].Add(t.ParentTypeDefIndex))
                    rev[t.ParentTypeDefIndex].Add(t.Index);
            }
            foreach (var f in t.Fields)
            {
                if (f.IsStatic || f.ValueTypeDefIndex < 0 || f.ValueTypeDefIndex == t.Index) continue;
                if (!byIndex.TryGetValue(f.ValueTypeDefIndex, out var vt) || vt.IsEnum) continue;
                if (deps[t.Index].Add(vt.Index))
                    rev[vt.Index].Add(t.Index);
            }
        }

        var inDegree = new Dictionary<int, int>(types.Count);
        var ready = new SortedSet<int>();
        foreach (var t in types)
        {
            var deg = deps[t.Index].Count;
            inDegree[t.Index] = deg;
            if (deg == 0) ready.Add(t.Index);
        }

        var ordered = new List<HeaderTypeSpec>(types.Count);
        var emitted = new HashSet<int>(types.Count);
        var remaining = new SortedSet<int>(types.Select(t => t.Index));
        var cyclicBreaks = 0;

        while (ordered.Count < types.Count)
        {
            int next;
            if (ready.Count > 0)
            {
                next = ready.Min;
                ready.Remove(next);
            }
            else
            {
                // Corrupted circular inheritance/value-type graph: break deterministically at lowest index.
                next = remaining.Min;
                cyclicBreaks++;
            }

            if (!emitted.Add(next)) continue;
            remaining.Remove(next);
            ordered.Add(byIndex[next]);

            foreach (var dependent in rev[next])
            {
                if (emitted.Contains(dependent)) continue;
                var newDeg = --inDegree[dependent];
                if (newDeg == 0) ready.Add(dependent);
            }
        }

        return (ordered, cyclicBreaks);
    }

    private static void EmitPreamble(StringBuilder sb, HeaderGenerationInput input, int ptrSize)
    {
        var v = input.MetadataVersion;
        sb.AppendLine("/* Generated by Il2CppStudio (MIT License) — clean-room il2cpp.h */");
        sb.AppendLine($"/* Unity: {input.UnityVersion ?? "unknown"}  Metadata: v{v}  PointerSize: {ptrSize * 8}-bit */");
        sb.AppendLine("#pragma once");
        sb.AppendLine();
        sb.AppendLine("#ifndef _MSC_VER");
        sb.AppendLine("#include <stdint.h>");
        sb.AppendLine("#include <stddef.h>");
        sb.AppendLine("#else");
        sb.AppendLine("typedef signed __int8 int8_t;");
        sb.AppendLine("typedef unsigned __int8 uint8_t;");
        sb.AppendLine("typedef signed __int16 int16_t;");
        sb.AppendLine("typedef unsigned __int16 uint16_t;");
        sb.AppendLine("typedef signed __int32 int32_t;");
        sb.AppendLine("typedef unsigned __int32 uint32_t;");
        sb.AppendLine("typedef signed __int64 int64_t;");
        sb.AppendLine("typedef unsigned __int64 uint64_t;");
        sb.AppendLine(input.Is64Bit ? "typedef __int64 intptr_t;\ntypedef unsigned __int64 uintptr_t;\ntypedef unsigned __int64 size_t;" : "typedef __int32 intptr_t;\ntypedef unsigned __int32 uintptr_t;\ntypedef unsigned __int32 size_t;");
        sb.AppendLine("#endif");
        sb.AppendLine();
        sb.AppendLine("typedef uint16_t Il2CppChar;");
        sb.AppendLine("typedef uintptr_t il2cpp_array_size_t;");
        sb.AppendLine("typedef int32_t il2cpp_array_lower_bound_t;");
        sb.AppendLine("typedef void (*Il2CppMethodPointer)(void);");
        sb.AppendLine("typedef void* (*InvokerMethod)(Il2CppMethodPointer, const void*, void*, void**, void*);");
        sb.AppendLine("typedef uint32_t Il2CppGCHandle;");
        sb.AppendLine();
        sb.AppendLine("typedef struct Il2CppClass Il2CppClass;");
        sb.AppendLine("typedef struct Il2CppVTable Il2CppVTable;");
        sb.AppendLine("typedef struct MonitorData MonitorData;");
        sb.AppendLine("typedef struct Il2CppImage Il2CppImage;");
        sb.AppendLine("typedef struct Il2CppInteropData Il2CppInteropData;");
        sb.AppendLine("typedef struct Il2CppGenericClass Il2CppGenericClass;");
        sb.AppendLine("typedef struct Il2CppGenericInst Il2CppGenericInst;");
        sb.AppendLine("typedef struct Il2CppGenericContext Il2CppGenericContext;");
        sb.AppendLine("typedef struct Il2CppArrayType Il2CppArrayType;");
        sb.AppendLine("typedef struct Il2CppType Il2CppType;");
        sb.AppendLine("typedef struct Il2CppObject Il2CppObject;");
        sb.AppendLine("typedef struct Il2CppString Il2CppString;");
        sb.AppendLine("typedef struct Il2CppArrayBounds Il2CppArrayBounds;");
        sb.AppendLine("typedef struct Il2CppArraySize Il2CppArraySize;");
        sb.AppendLine("typedef struct FieldInfo FieldInfo;");
        sb.AppendLine("typedef struct PropertyInfo PropertyInfo;");
        sb.AppendLine("typedef struct EventInfo EventInfo;");
        sb.AppendLine("typedef struct MethodInfo MethodInfo;");
        sb.AppendLine("typedef struct Il2CppRuntimeInterfaceOffsetPair Il2CppRuntimeInterfaceOffsetPair;");
        sb.AppendLine("typedef struct VirtualInvokeData VirtualInvokeData;");
        sb.AppendLine();
        sb.AppendLine("struct Il2CppObject {");
        sb.AppendLine("    union { Il2CppClass* klass; Il2CppVTable* vtable; };");
        sb.AppendLine("    MonitorData* monitor;");
        sb.AppendLine("};");
        sb.AppendLine();
        sb.AppendLine("struct Il2CppType {");
        sb.AppendLine("    void* data;");
        sb.AppendLine("    uint32_t bits;");
        sb.AppendLine("};");
        sb.AppendLine();
        sb.AppendLine("struct Il2CppArrayBounds {");
        sb.AppendLine("    il2cpp_array_size_t length;");
        sb.AppendLine("    il2cpp_array_lower_bound_t lower_bound;");
        sb.AppendLine("};");
        sb.AppendLine();
        sb.AppendLine("typedef struct Il2CppArray {");
        sb.AppendLine("    Il2CppObject obj;");
        sb.AppendLine("    Il2CppArrayBounds* bounds;");
        sb.AppendLine("    il2cpp_array_size_t max_length;");
        sb.AppendLine("} Il2CppArray;");
        sb.AppendLine();
        sb.AppendLine("struct Il2CppArraySize {");
        sb.AppendLine("    Il2CppObject obj;");
        sb.AppendLine("    Il2CppArrayBounds* bounds;");
        sb.AppendLine("    il2cpp_array_size_t max_length;");
        sb.AppendLine("    void* vector[32];");
        sb.AppendLine("};");
        sb.AppendLine();
        sb.AppendLine("struct Il2CppString {");
        sb.AppendLine("    Il2CppObject obj;");
        sb.AppendLine("    int32_t length;");
        sb.AppendLine("    Il2CppChar chars[32];");
        sb.AppendLine("};");
        sb.AppendLine();
        sb.AppendLine("struct VirtualInvokeData {");
        sb.AppendLine("    Il2CppMethodPointer methodPtr;");
        sb.AppendLine("    const MethodInfo* method;");
        sb.AppendLine("};");
        sb.AppendLine();
        sb.AppendLine("struct MethodInfo {");
        sb.AppendLine("    Il2CppMethodPointer methodPointer;");
        if (v.Major >= 29)
            sb.AppendLine("    Il2CppMethodPointer virtualMethodPointer;");
        sb.AppendLine("    InvokerMethod invoker_method;");
        sb.AppendLine("    const char* name;");
        sb.AppendLine("    Il2CppClass* klass;");
        sb.AppendLine("    const Il2CppType* return_type;");
        sb.AppendLine("    const Il2CppType** parameters;");
        sb.AppendLine("    void* rgctx_or_method_def;");
        sb.AppendLine("    void* generic_method_or_container;");
        sb.AppendLine("    uint32_t token;");
        sb.AppendLine("    uint16_t flags;");
        sb.AppendLine("    uint16_t iflags;");
        sb.AppendLine("    uint16_t slot;");
        sb.AppendLine("    uint8_t parameters_count;");
        sb.AppendLine("    uint8_t bitflags;");
        sb.AppendLine("};");
        sb.AppendLine();
        sb.AppendLine("struct FieldInfo {");
        sb.AppendLine("    const char* name;");
        sb.AppendLine("    const Il2CppType* type;");
        sb.AppendLine("    Il2CppClass* parent;");
        sb.AppendLine("    int32_t offset;");
        sb.AppendLine("    uint32_t token;");
        sb.AppendLine("};");
        sb.AppendLine();
        sb.AppendLine("struct PropertyInfo {");
        sb.AppendLine("    Il2CppClass* parent;");
        sb.AppendLine("    const char* name;");
        sb.AppendLine("    const MethodInfo* get;");
        sb.AppendLine("    const MethodInfo* set;");
        sb.AppendLine("    uint32_t attrs;");
        sb.AppendLine("    uint32_t token;");
        sb.AppendLine("};");
        sb.AppendLine();
        sb.AppendLine("struct EventInfo {");
        sb.AppendLine("    const char* name;");
        sb.AppendLine("    const Il2CppType* eventType;");
        sb.AppendLine("    Il2CppClass* parent;");
        sb.AppendLine("    const MethodInfo* add;");
        sb.AppendLine("    const MethodInfo* remove;");
        sb.AppendLine("    const MethodInfo* raise;");
        sb.AppendLine("    uint32_t token;");
        sb.AppendLine("};");
        sb.AppendLine();
        sb.AppendLine("struct Il2CppRuntimeInterfaceOffsetPair {");
        sb.AppendLine("    Il2CppClass* interfaceType;");
        sb.AppendLine("    int32_t offset;");
        sb.AppendLine("};");
        sb.AppendLine();
        sb.AppendLine("struct Il2CppGenericInst {");
        sb.AppendLine("    uint32_t type_argc;");
        sb.AppendLine("    const Il2CppType** type_argv;");
        sb.AppendLine("};");
        sb.AppendLine();
        sb.AppendLine("struct Il2CppGenericContext {");
        sb.AppendLine("    const Il2CppGenericInst* class_inst;");
        sb.AppendLine("    const Il2CppGenericInst* method_inst;");
        sb.AppendLine("};");
        sb.AppendLine();
        sb.AppendLine("struct Il2CppGenericClass {");
        sb.AppendLine("    const Il2CppType* type;");
        sb.AppendLine("    Il2CppGenericContext context;");
        sb.AppendLine("    Il2CppClass* cached_class;");
        sb.AppendLine("};");
        sb.AppendLine();
        sb.AppendLine("struct Il2CppArrayType {");
        sb.AppendLine("    const Il2CppType* etype;");
        sb.AppendLine("    uint8_t rank;");
        sb.AppendLine("    uint8_t numsizes;");
        sb.AppendLine("    uint8_t numlobounds;");
        sb.AppendLine("    int* sizes;");
        sb.AppendLine("    int* lobounds;");
        sb.AppendLine("};");
        sb.AppendLine();
        sb.AppendLine("typedef struct RuntimeTypeHandle { void* value; } RuntimeTypeHandle;");
        sb.AppendLine("typedef struct RuntimeMethodHandle { void* value; } RuntimeMethodHandle;");
        sb.AppendLine("typedef struct RuntimeFieldHandle { void* value; } RuntimeFieldHandle;");
        sb.AppendLine();

        // Version-accurate Il2CppClass split matching MemoryResolver/Unity il2cpp-class-internals.h.
        sb.AppendLine("typedef struct Il2CppClass_1 {");
        sb.AppendLine("    const Il2CppImage* image;");
        sb.AppendLine("    void* gc_desc;");
        sb.AppendLine("    const char* name;");
        sb.AppendLine("    const char* namespaze;");
        sb.AppendLine("    Il2CppType byval_arg;");
        sb.AppendLine("    Il2CppType this_arg;");
        sb.AppendLine("    Il2CppClass* element_class;");
        sb.AppendLine("    Il2CppClass* castClass;");
        sb.AppendLine("    Il2CppClass* declaringType;");
        sb.AppendLine("    Il2CppClass* parent;");
        sb.AppendLine("    Il2CppGenericClass* generic_class;");
        sb.AppendLine("    void* typeMetadataHandle;");
        sb.AppendLine("    const Il2CppInteropData* interopData;");
        sb.AppendLine("    Il2CppClass* klass;");
        sb.AppendLine("    FieldInfo* fields;");
        if (v.Major >= 108)
        {
            sb.AppendLine("    const MethodInfo** methods;");
            sb.AppendLine("    void* interfaces;");
        }
        else if (v.Major == 107)
        {
            sb.AppendLine("    const EventInfo* events;");
            sb.AppendLine("    const PropertyInfo* properties;");
            sb.AppendLine("    const MethodInfo** methods;");
            sb.AppendLine("    Il2CppClass** nestedTypes;");
        }
        else
        {
            sb.AppendLine("    const EventInfo* events;");
            sb.AppendLine("    const PropertyInfo* properties;");
            sb.AppendLine("    const MethodInfo** methods;");
            sb.AppendLine("    Il2CppClass** nestedTypes;");
            sb.AppendLine("    Il2CppClass** implementedInterfaces;");
            sb.AppendLine("    Il2CppRuntimeInterfaceOffsetPair* interfaceOffsets;");
        }
        sb.AppendLine("} Il2CppClass_1;");
        sb.AppendLine();
        sb.AppendLine("typedef struct Il2CppClass_2 {");
        sb.AppendLine("    const void* rgctx_data;");
        sb.AppendLine("    Il2CppClass** typeHierarchy;");
        if (v.Major >= 108)
        {
            sb.AppendLine("    const EventInfo* events;");
            sb.AppendLine("    const PropertyInfo* properties;");
            sb.AppendLine("    Il2CppClass** nestedTypes;");
        }
        sb.AppendLine("    void* unity_user_data;");
        if (v.Major >= 108 && input.HasTypeObjectField)
            sb.AppendLine("    void* typeObject;");
        sb.AppendLine("    Il2CppGCHandle initializationExceptionGCHandle;");
        sb.AppendLine("    uint32_t cctor_started;");
        sb.AppendLine("    uint32_t cctor_finished_or_no_cctor;");
        sb.AppendLine("    size_t cctor_thread;");
        sb.AppendLine("    void* genericContainerHandle;");
        sb.AppendLine("    uint32_t instance_size;");
        sb.AppendLine("    uint32_t stack_slot_size;");
        sb.AppendLine("    uint32_t actualSize;");
        sb.AppendLine("    uint32_t element_size;");
        sb.AppendLine("    int32_t native_size;");
        sb.AppendLine("    uint32_t static_fields_size;");
        sb.AppendLine("    uint32_t thread_static_fields_size;");
        sb.AppendLine("    int32_t thread_static_fields_offset;");
        sb.AppendLine("    uint32_t flags;");
        sb.AppendLine("    uint32_t token;");
        sb.AppendLine("    uint16_t method_count;");
        sb.AppendLine("    uint16_t property_count;");
        sb.AppendLine("    uint16_t field_count;");
        sb.AppendLine("    uint16_t event_count;");
        sb.AppendLine("    uint16_t nested_type_count;");
        sb.AppendLine("    uint16_t vtable_count;");
        sb.AppendLine("    uint16_t interfaces_count;");
        sb.AppendLine("    uint16_t interface_offsets_count;");
        sb.AppendLine("    uint8_t typeHierarchyDepth;");
        sb.AppendLine("    uint8_t genericRecursionDepth;");
        sb.AppendLine("    uint8_t rank;");
        sb.AppendLine("    uint8_t minimumAlignment;");
        sb.AppendLine("    uint8_t packingSize;");
        sb.AppendLine("    uint8_t bitflags1;");
        sb.AppendLine("    uint8_t bitflags2;");
        sb.AppendLine("} Il2CppClass_2;");
        sb.AppendLine();
        sb.AppendLine("struct Il2CppClass {");
        sb.AppendLine("    Il2CppClass_1 _1;");
        sb.AppendLine("    void* static_fields;");
        sb.AppendLine("    Il2CppClass_2 _2;");
        sb.AppendLine("    VirtualInvokeData vtable[32];");
        sb.AppendLine("};");
        sb.AppendLine();
    }

    private static HeaderGenerationInput BuildInputFromWorkspace(Il2CppWorkspace ws)
    {
        var md = ws.Metadata;
        var model = ws.Model;
        var reg = ws.Registration;
        var names = ws.Names;
        var is64 = ws.Binary?.Is64Bit ?? true;
        var ptrSize = is64 ? 8 : 4;
        var objHeader = 2 * ptrSize;

        var types = new List<HeaderTypeSpec>(model.Types.Count);
        foreach (var t in model.Types)
        {
            var def = t.Raw;
            var parentTd = def.ParentIndex >= 0 && reg is not null && reg.TryGetType(def.ParentIndex, out var p)
                ? names.ResolveTypeDefIndex(p) : -1;
            var instSize = reg?.GetInstanceSize(t.Index) ?? 0;
            var isExplicit = (def.Flags & 0x18u) == 0x10u;

            string enumCType = "int32_t";
            var enumSize = 4;
            if (def.IsEnum && reg is not null)
            {
                var vf = t.Fields.FirstOrDefault(f => f.Name == "value__");
                if (vf is not null && reg.TryGetType(vf.TypeIndex, out var ut))
                    (enumCType, enumSize, _) = MapType(ut, reg, names, model, ptrSize, out _);
            }

            var fields = new List<HeaderFieldSpec>(t.Fields.Count);
            for (var fi = 0; fi < t.Fields.Count; fi++)
            {
                var f = t.Fields[fi];
                if (reg is null || !reg.TryGetType(f.TypeIndex, out var ft)) continue;
                var attrs = ft.Attrs;
                if ((attrs & 0x40) != 0) continue; // literal constant
                var isStatic = (attrs & 0x10) != 0;
                var off = reg.GetFieldOffset(t.Index, fi);
                if (off < 0) continue;
                if (!isStatic && def.IsValueType && off >= objHeader) off -= objHeader;
                var (cType, size, align) = MapType(ft, reg, names, model, ptrSize, out var valueTd);
                fields.Add(new HeaderFieldSpec(f.Name, cType, off, size, align, isStatic, valueTd));
            }

            types.Add(new HeaderTypeSpec(
                t.Index, t.FullName, t.DisplayName,
                def.IsValueType, def.IsEnum, def.IsInterface, isExplicit,
                parentTd, instSize, def.VtableCount, enumSize, enumCType, fields));
        }

        return new HeaderGenerationInput(is64, md.Version, ws.Symbolizer?.HasTypeObjectField ?? NativeSymbolizer.IsUnity7000OrNewer(ws.Environment.UnityVersion), ws.Environment.UnityVersion, types);
    }

    private static (string CType, int Size, int Align) MapType(
        Il2CppTypeRecord t,
        Il2CppRegistration reg,
        TypeNameService names,
        MetadataModel model,
        int ptrSize,
        out int valueTypeDef)
    {
        valueTypeDef = -1;
        if (t.ByRef) return ("void*", ptrSize, ptrSize);
        return t.Type switch
        {
            Il2CppTypeEnum.Void => ("void*", ptrSize, ptrSize),
            Il2CppTypeEnum.Boolean => ("uint8_t", 1, 1),
            Il2CppTypeEnum.Char => ("Il2CppChar", 2, 2),
            Il2CppTypeEnum.I1 => ("int8_t", 1, 1),
            Il2CppTypeEnum.U1 => ("uint8_t", 1, 1),
            Il2CppTypeEnum.I2 => ("int16_t", 2, 2),
            Il2CppTypeEnum.U2 => ("uint16_t", 2, 2),
            Il2CppTypeEnum.I4 => ("int32_t", 4, 4),
            Il2CppTypeEnum.U4 => ("uint32_t", 4, 4),
            Il2CppTypeEnum.I8 => ("int64_t", 8, Math.Min(8, ptrSize)),
            Il2CppTypeEnum.U8 => ("uint64_t", 8, Math.Min(8, ptrSize)),
            Il2CppTypeEnum.R4 => ("float", 4, 4),
            Il2CppTypeEnum.R8 => ("double", 8, Math.Min(8, ptrSize)),
            Il2CppTypeEnum.String => ("Il2CppString*", ptrSize, ptrSize),
            Il2CppTypeEnum.Object => ("Il2CppObject*", ptrSize, ptrSize),
            Il2CppTypeEnum.I => ("intptr_t", ptrSize, ptrSize),
            Il2CppTypeEnum.U => ("uintptr_t", ptrSize, ptrSize),
            Il2CppTypeEnum.Ptr or Il2CppTypeEnum.FnPtr => ("void*", ptrSize, ptrSize),
            Il2CppTypeEnum.SzArray or Il2CppTypeEnum.Array => MapArray(t, reg, names, ptrSize),
            Il2CppTypeEnum.Class => MapClass(names.ResolveTypeDefIndex(t), ptrSize),
            Il2CppTypeEnum.ValueType => MapValueType(names.ResolveTypeDefIndex(t), reg, model, ptrSize, out valueTypeDef),
            Il2CppTypeEnum.GenericInst => MapGenericInst(t, reg, names, model, ptrSize, out valueTypeDef),
            _ => ("Il2CppObject*", ptrSize, ptrSize),
        };
    }

    public static IReadOnlyDictionary<int, string> BuildTypeNameMap(Il2CppWorkspace ws)
    {
        ArgumentNullException.ThrowIfNull(ws);
        var sorted = ws.Model.Types.OrderBy(t => t.Index).ToList();
        var usedNames = new HashSet<string>(StringComparer.Ordinal);
        var map = new Dictionary<int, string>(sorted.Count);
        foreach (var t in sorted)
            map[t.Index] = AllocateUniqueTypeName(t.FullName, t.Index, usedNames);
        return map;
    }

    public static string MapTypeToC(
        Il2CppTypeRecord t,
        Il2CppRegistration reg,
        TypeNameService names,
        MetadataModel model,
        IReadOnlyDictionary<int, string> typeNames,
        bool forReturnOrParam = true)
    {
        if (t.ByRef)
        {
            var nonByRef = t with { Bits = t.Bits & ~(1u << 29) };
            var baseC = MapNonByRefTypeToC(nonByRef, reg, names, model, typeNames, forReturnOrParam);
            return $"{baseC}*";
        }
        return MapNonByRefTypeToC(t, reg, names, model, typeNames, forReturnOrParam);
    }

    private static string MapNonByRefTypeToC(
        Il2CppTypeRecord t,
        Il2CppRegistration reg,
        TypeNameService names,
        MetadataModel model,
        IReadOnlyDictionary<int, string> typeNames,
        bool forReturnOrParam) => t.Type switch
    {
        Il2CppTypeEnum.Void => forReturnOrParam ? "void" : "void*",
        Il2CppTypeEnum.Boolean => "uint8_t",
        Il2CppTypeEnum.Char => "Il2CppChar",
        Il2CppTypeEnum.I1 => "int8_t",
        Il2CppTypeEnum.U1 => "uint8_t",
        Il2CppTypeEnum.I2 => "int16_t",
        Il2CppTypeEnum.U2 => "uint16_t",
        Il2CppTypeEnum.I4 => "int32_t",
        Il2CppTypeEnum.U4 => "uint32_t",
        Il2CppTypeEnum.I8 => "int64_t",
        Il2CppTypeEnum.U8 => "uint64_t",
        Il2CppTypeEnum.R4 => "float",
        Il2CppTypeEnum.R8 => "double",
        Il2CppTypeEnum.String => "Il2CppString*",
        Il2CppTypeEnum.Object => "Il2CppObject*",
        Il2CppTypeEnum.I => "intptr_t",
        Il2CppTypeEnum.U => "uintptr_t",
        Il2CppTypeEnum.Ptr or Il2CppTypeEnum.FnPtr => "void*",
        Il2CppTypeEnum.Class => names.ResolveTypeDefIndex(t) is var ctd && typeNames.TryGetValue(ctd, out var cn)
            ? $"{cn}_o*"
            : "Il2CppObject*",
        Il2CppTypeEnum.ValueType => MapValueTypeToC(names.ResolveTypeDefIndex(t), reg, model, typeNames),
        Il2CppTypeEnum.SzArray => reg.GetTypeAt(t.Data) is var elem && names.ResolveTypeDefIndex(elem) is var atd && typeNames.TryGetValue(atd, out var an)
            ? $"{an}_array*"
            : "Il2CppArray*",
        Il2CppTypeEnum.Array => "Il2CppArray*",
        Il2CppTypeEnum.GenericInst => MapGenericInstToC(t, reg, names, model, typeNames),
        _ => "Il2CppObject*",
    };

    private static string MapValueTypeToC(
        int td,
        Il2CppRegistration reg,
        MetadataModel model,
        IReadOnlyDictionary<int, string> typeNames)
    {
        if ((uint)td >= (uint)model.Types.Count) return "void*";
        var tm = model.Types[td];
        if (tm.Raw.IsEnum)
        {
            var vf = tm.Fields.FirstOrDefault(f => f.Name == "value__");
            if (vf is not null && reg.TryGetType(vf.TypeIndex, out var ut))
            {
                return ut.Type switch
                {
                    Il2CppTypeEnum.Boolean or Il2CppTypeEnum.I1 => "int8_t",
                    Il2CppTypeEnum.U1 => "uint8_t",
                    Il2CppTypeEnum.I2 => "int16_t",
                    Il2CppTypeEnum.U2 or Il2CppTypeEnum.Char => "uint16_t",
                    Il2CppTypeEnum.I4 => "int32_t",
                    Il2CppTypeEnum.U4 => "uint32_t",
                    Il2CppTypeEnum.I8 => "int64_t",
                    Il2CppTypeEnum.U8 => "uint64_t",
                    _ => "int32_t",
                };
            }
            return "int32_t";
        }
        return typeNames.TryGetValue(td, out var vn) ? $"{vn}_o" : "void*";
    }

    private static string MapGenericInstToC(
        Il2CppTypeRecord t,
        Il2CppRegistration reg,
        TypeNameService names,
        MetadataModel model,
        IReadOnlyDictionary<int, string> typeNames)
    {
        var gc = reg.ReadGenericClass(t.Data);
        var def = reg.GetTypeAt(gc.TypeVa);
        if (def.Type == Il2CppTypeEnum.ValueType)
            return MapValueTypeToC(names.ResolveTypeDefIndex(def), reg, model, typeNames);
        return "Il2CppObject*";
    }

    public static string FormatMethodCSignature(
        TypeModel declaringType,
        MethodModel method,
        string symbolName,
        Il2CppRegistration? reg,
        TypeNameService names,
        MetadataModel model,
        IReadOnlyDictionary<int, string> typeNames)
    {
        var retC = reg is not null && reg.TryGetType(method.ReturnTypeIndex, out var rt)
            ? MapTypeToC(rt, reg, names, model, typeNames, forReturnOrParam: true)
            : "void";
        var parms = new List<string>(method.ParameterTypeIndices.Count + 2);
        var usedParamNames = new HashSet<string>(StringComparer.Ordinal) { "__this", "method" };
        if (!method.IsStatic)
        {
            if (declaringType.Raw.IsEnum)
            {
                var vf = declaringType.Fields.FirstOrDefault(f => f.Name == "value__");
                var enumC = vf is not null && reg is not null && reg.TryGetType(vf.TypeIndex, out var ut)
                    ? MapValueTypeToC(declaringType.Index, reg, model, typeNames)
                    : "int32_t";
                parms.Add($"{enumC}* __this");
            }
            else
            {
                var thisC = typeNames.TryGetValue(declaringType.Index, out var declBase)
                    ? $"{declBase}_o*"
                    : "Il2CppObject*";
                parms.Add($"{thisC} __this");
            }
        }
        for (var i = 0; i < method.ParameterTypeIndices.Count; i++)
        {
            var ptC = reg is not null && reg.TryGetType(method.ParameterTypeIndices[i], out var pt)
                ? MapTypeToC(pt, reg, names, model, typeNames, forReturnOrParam: false)
                : "void*";
            if (ptC == "void") ptC = "void*";
            var rawName = i < method.ParameterNames.Count && !string.IsNullOrWhiteSpace(method.ParameterNames[i])
                ? method.ParameterNames[i]
                : $"arg{i}";
            var safeName = SanitizeIdentifier(rawName);
            if (!usedParamNames.Add(safeName))
            {
                var cand = $"{safeName}_{i}";
                var n = 2;
                while (!usedParamNames.Add(cand))
                    cand = $"{safeName}_{i}_{n++}";
                safeName = cand;
            }
            parms.Add($"{ptC} {safeName}");
        }
        parms.Add("const MethodInfo* method");
        return $"{retC} {SanitizeIdentifier(symbolName)}({string.Join(", ", parms)});";
    }

    public static string FormatMetadataGlobalCType(
        MetadataUsageKind kind,
        int typeDefIndex,
        IReadOnlyDictionary<int, string> typeNames) => kind switch
    {
        MetadataUsageKind.StringLiteral => "Il2CppString*",
        MetadataUsageKind.TypeInfo => typeNames.TryGetValue(typeDefIndex, out var n) ? $"{n}_c*" : "Il2CppClass*",
        MetadataUsageKind.MethodDef or MetadataUsageKind.MethodRef => "MethodInfo*",
        MetadataUsageKind.FieldInfo or MetadataUsageKind.FieldRva => "FieldInfo*",
        MetadataUsageKind.Il2CppType => "Il2CppType*",
        _ => "void*",
    };

    private static (string, int, int) MapClass(int td, int ptrSize) =>
        td >= 0 ? ($"__REFTYPE_{td}__", ptrSize, ptrSize) : ("Il2CppObject*", ptrSize, ptrSize);

    private static (string, int, int) MapArray(Il2CppTypeRecord t, Il2CppRegistration reg, TypeNameService names, int ptrSize)
    {
        if (t.Type == Il2CppTypeEnum.SzArray)
        {
            var elem = reg.GetTypeAt(t.Data);
            var td = names.ResolveTypeDefIndex(elem);
            if (td >= 0) return ($"__ARRAYTYPE_{td}__", ptrSize, ptrSize);
        }
        return ("Il2CppArray*", ptrSize, ptrSize);
    }

    private static (string, int, int) MapValueType(int td, Il2CppRegistration reg, MetadataModel model, int ptrSize, out int valueTypeDef)
    {
        valueTypeDef = -1;
        if ((uint)td >= (uint)model.Types.Count) return ("uint8_t[1]", 1, 1);
        var tm = model.Types[td];
        if (tm.Raw.IsEnum)
        {
            var vf = tm.Fields.FirstOrDefault(f => f.Name == "value__");
            if (vf is not null && reg.TryGetType(vf.TypeIndex, out var ut))
            {
                var info = ut.Type switch
                {
                    Il2CppTypeEnum.Boolean or Il2CppTypeEnum.I1 => ("int8_t", 1, 1),
                    Il2CppTypeEnum.U1 => ("uint8_t", 1, 1),
                    Il2CppTypeEnum.I2 => ("int16_t", 2, 2),
                    Il2CppTypeEnum.U2 or Il2CppTypeEnum.Char => ("uint16_t", 2, 2),
                    Il2CppTypeEnum.I4 => ("int32_t", 4, 4),
                    Il2CppTypeEnum.U4 => ("uint32_t", 4, 4),
                    Il2CppTypeEnum.I8 => ("int64_t", 8, Math.Min(8, ptrSize)),
                    Il2CppTypeEnum.U8 => ("uint64_t", 8, Math.Min(8, ptrSize)),
                    _ => ("int32_t", 4, 4),
                };
                return info;
            }
            return ("int32_t", 4, 4);
        }

        valueTypeDef = td;
        var sz = Math.Max(1, reg.GetValueTypeSize(td));
        var align = sz >= 8 ? Math.Min(8, ptrSize) : sz >= 4 ? 4 : sz >= 2 ? 2 : 1;
        return ($"__VALUETYPE_{td}__", sz, align);
    }

    private static (string, int, int) MapGenericInst(
        Il2CppTypeRecord t, Il2CppRegistration reg, TypeNameService names, MetadataModel model, int ptrSize, out int valueTypeDef)
    {
        valueTypeDef = -1;
        var gc = reg.ReadGenericClass(t.Data);
        var def = reg.GetTypeAt(gc.TypeVa);
        if (def.Type == Il2CppTypeEnum.ValueType)
        {
            var td = names.ResolveTypeDefIndex(def);
            if ((uint)td < (uint)model.Types.Count)
                return MapValueType(td, reg, model, ptrSize, out valueTypeDef);
            return ($"uint8_t[{ptrSize}]", ptrSize, ptrSize);
        }
        return ("Il2CppObject*", ptrSize, ptrSize);
    }

    internal static string SanitizeIdentifier(string raw)
    {
        if (string.IsNullOrWhiteSpace(raw)) return "_unnamed";
        var sb = new StringBuilder(raw.Length + 4);
        foreach (var ch in raw)
        {
            if (char.IsAsciiLetterOrDigit(ch) || ch == '_')
                sb.Append(ch);
            else
                sb.Append('_');
        }
        if (sb.Length == 0 || char.IsAsciiDigit(sb[0]))
            sb.Insert(0, '_');
        var result = sb.ToString();
        return ReservedKeywords.Contains(result) ? result + "_" : result;
    }

    private static string AllocateUniqueTypeName(string fullName, int index, HashSet<string> used)
    {
        var baseName = SanitizeIdentifier(fullName);
        if (used.Add(baseName)) return baseName;
        var suffixed = $"{baseName}_{index}";
        if (used.Add(suffixed)) return suffixed;
        for (var n = 2; ; n++)
        {
            var cand = $"{suffixed}_{n}";
            if (used.Add(cand)) return cand;
        }
    }

    private static int AlignUp(int value, int align) =>
        align <= 1 ? value : (value + align - 1) & ~(align - 1);
}
