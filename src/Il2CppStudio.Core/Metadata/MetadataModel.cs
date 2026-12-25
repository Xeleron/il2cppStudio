using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Metadata;

public sealed record MetadataStatistics(
    string Version, string UnityRange, int FileSize, int Images, int Assemblies, int Types, int Methods,
    int Fields, int Parameters, int Properties, int Events, int GenericContainers, int GenericParameters,
    int StringLiterals, int VTableSlots, int Interfaces, int NestedTypes, int FieldRefs, int CustomAttributeEntries);

public sealed class MethodModel
{
    public required int Index { get; init; }
    public required string Name { get; init; }
    public required uint Token { get; init; }
    public required ushort Flags { get; init; }
    public required ushort ImplFlags { get; init; }
    public required ushort Slot { get; init; }
    public required IReadOnlyList<string> ParameterNames { get; init; }
    public required IReadOnlyList<string> GenericParameters { get; init; }

    /// <summary>Native Il2CppType indices (resolved to names once the binary registration is parsed, Phase 2).</summary>
    public required int ReturnTypeIndex { get; init; }
    public required IReadOnlyList<int> ParameterTypeIndices { get; init; }

    public bool IsStatic => (Flags & 0x0010) != 0;
    public bool IsVirtual => (Flags & 0x0040) != 0;
    public bool IsAbstract => (Flags & 0x0400) != 0;
    public string Access => (Flags & 0x7) switch
    {
        1 => "private", 2 => "private protected", 3 => "internal", 4 => "protected", 5 => "protected internal", 6 => "public", _ => "compilercontrolled",
    };

    public string DisplaySignature =>
        Name + (GenericParameters.Count > 0 ? $"<{string.Join(", ", GenericParameters)}>" : "") + $"({string.Join(", ", ParameterNames)})";
}

public sealed record FieldModel(int Index, string Name, uint Token, int TypeIndex);

public sealed record PropertyModel(int Index, string Name, uint Token, string? GetterName, string? SetterName);

public sealed record EventModel(int Index, string Name, uint Token, int TypeIndex);

public sealed class TypeModel
{
    public required int Index { get; init; }
    public required string Name { get; init; }
    public required string Namespace { get; init; }
    public required uint Token { get; init; }
    public required uint Flags { get; init; }
    public required Il2CppTypeDefinition Raw { get; init; }
    public required IReadOnlyList<string> GenericParameters { get; init; }
    public TypeModel? DeclaringType { get; internal set; }
    public List<TypeModel> NestedTypes { get; } = [];
    public List<MethodModel> Methods { get; } = [];
    public List<FieldModel> Fields { get; } = [];
    public List<PropertyModel> Properties { get; } = [];
    public List<EventModel> Events { get; } = [];
    public required string ImageName { get; init; }

    public string Kind => Raw.IsInterface ? "interface" : Raw.IsEnum ? "enum" : Raw.IsValueType ? "struct" : "class";

    public string DisplayName => GenericParameters.Count == 0 ? Name : $"{StripArity(Name)}<{string.Join(", ", GenericParameters)}>";

    public string FullName
    {
        get
        {
            if (DeclaringType is null)
                return string.IsNullOrEmpty(Namespace) ? Name : $"{Namespace}.{Name}";
            var parts = new List<string> { Name };
            var visited = new HashSet<TypeModel> { this };
            var cur = DeclaringType;
            while (cur is not null && visited.Add(cur))
            {
                parts.Add(cur.Name);
                if (cur.DeclaringType is null)
                {
                    parts.Reverse();
                    var nested = string.Join('+', parts);
                    return string.IsNullOrEmpty(cur.Namespace) ? nested : $"{cur.Namespace}.{nested}";
                }
                cur = cur.DeclaringType;
            }
            parts.Reverse();
            return string.Join('+', parts);
        }
    }

    private static string StripArity(string n) => n.IndexOf('`') is var i and >= 0 ? n[..i] : n;
}

public sealed record NamespaceModel(string Name, IReadOnlyList<TypeModel> Types);

public sealed record AssemblyModel(
    int Index, string Name, string Version, string Culture, string PublicKeyToken,
    string ImageName, IReadOnlyList<string> References, IReadOnlyList<NamespaceModel> Namespaces, int TypeCount);

/// <summary>
/// Names-only object model built purely from metadata: assemblies, namespaces, types (with nesting),
/// methods, parameters, fields, properties, events and generic parameter names. Member types and method
/// addresses need the binary's registration structures and are attached in Phase 2.
/// </summary>
public sealed class MetadataModel
{
    public IReadOnlyList<AssemblyModel> Assemblies { get; }
    public IReadOnlyList<TypeModel> Types { get; }
    public MetadataStatistics Statistics { get; }

    internal MetadataModel(IReadOnlyList<AssemblyModel> assemblies, IReadOnlyList<TypeModel> types, MetadataStatistics stats)
    {
        Assemblies = assemblies;
        Types = types;
        Statistics = stats;
    }

    public static MetadataModel Build(GlobalMetadata md, IDiagnosticSink sink)
    {
        var imageOfType = new int[md.TypeDefinitions.Length];
        Array.Fill(imageOfType, -1);
        var imageNameOfType = new string[md.TypeDefinitions.Length];
        for (var imgIdx = 0; imgIdx < md.Images.Length; imgIdx++)
        {
            var img = md.Images[imgIdx];
            var name = md.GetString(img.NameIndex);
            for (var t = img.TypeStart; t < img.TypeStart + img.TypeCount && t < imageNameOfType.Length; t++)
            {
                if (t >= 0)
                {
                    imageOfType[t] = imgIdx;
                    imageNameOfType[t] = name;
                }
            }
        }

        var synthesizeTokens = !md.Version.HasTokens;
        var nextTypeRid = new uint[md.Images.Length + 1];
        var nextMethodRid = new uint[md.Images.Length + 1];
        var nextFieldRid = new uint[md.Images.Length + 1];
        var nextPropRid = new uint[md.Images.Length + 1];
        var nextEventRid = new uint[md.Images.Length + 1];
        static uint NextRid(uint[] counters, int imgIdx) => ++counters[imgIdx >= 0 ? imgIdx : counters.Length - 1];

        var types = new TypeModel[md.TypeDefinitions.Length];
        for (var i = 0; i < types.Length; i++)
        {
            var def = md.TypeDefinitions[i];
            var imgIdx = imageOfType[i];
            var typeToken = def.Token != 0 ? def.Token : synthesizeTokens ? 0x02000000u | NextRid(nextTypeRid, imgIdx) : 0u;
            var type = new TypeModel
            {
                Index = i,
                Name = md.GetString(def.NameIndex),
                Namespace = md.GetString(def.NamespaceIndex),
                Token = typeToken,
                Flags = def.Flags,
                Raw = def,
                GenericParameters = GenericParameterNames(md, def.GenericContainerIndex),
                ImageName = imageNameOfType[i] ?? "<no image>",
            };

            for (var m = 0; m < def.MethodCount; m++)
            {
                var mi = (long)def.MethodStart + m;
                if (mi < 0 || mi >= md.Methods.Length) break;
                var mIdx = (int)mi;
                var mToken = md.Methods[mIdx].Token;
                var synthMToken = synthesizeTokens && mToken == 0 ? 0x06000000u | NextRid(nextMethodRid, imgIdx) : (uint?)null;
                type.Methods.Add(BuildMethod(md, mIdx, synthMToken));
            }
            for (var f = 0; f < def.FieldCount; f++)
            {
                var fi = (long)def.FieldStart + f;
                if (fi < 0 || fi >= md.Fields.Length) break;
                var fIdx = (int)fi;
                var fd = md.Fields[fIdx];
                var fToken = fd.Token != 0 ? fd.Token : synthesizeTokens ? 0x04000000u | NextRid(nextFieldRid, imgIdx) : 0u;
                type.Fields.Add(new FieldModel(fIdx, md.GetString(fd.NameIndex), fToken, fd.TypeIndex));
            }
            for (var p = 0; p < def.PropertyCount; p++)
            {
                var pi = (long)def.PropertyStart + p;
                if (pi < 0 || pi >= md.Properties.Length) break;
                var pIdx = (int)pi;
                var pd = md.Properties[pIdx];
                var pToken = pd.Token != 0 ? pd.Token : synthesizeTokens ? 0x17000000u | NextRid(nextPropRid, imgIdx) : 0u;
                // get/set are indices relative to the declaring type's methodStart; -1 = absent.
                type.Properties.Add(new PropertyModel(pIdx, md.GetString(pd.NameIndex), pToken,
                    RelativeMethodName(md, def, pd.Get), RelativeMethodName(md, def, pd.Set)));
            }
            for (var e = 0; e < def.EventCount; e++)
            {
                var ei = (long)def.EventStart + e;
                if (ei < 0 || ei >= md.Events.Length) break;
                var eIdx = (int)ei;
                var ed = md.Events[eIdx];
                var eToken = ed.Token != 0 ? ed.Token : synthesizeTokens ? 0x14000000u | NextRid(nextEventRid, imgIdx) : 0u;
                type.Events.Add(new EventModel(eIdx, md.GetString(ed.NameIndex), eToken, ed.TypeIndex));
            }
            types[i] = type;
        }

        // Nesting comes from the nestedTypes table (TypeDefinitionIndex values), which is metadata-only.
        // Guard against self-cycles, multi-node cycles, and duplicate declaring types in corrupted metadata.
        foreach (var parent in types)
        {
            var def = parent.Raw;
            for (var n = 0; n < def.NestedTypeCount; n++)
            {
                var slot = (long)def.NestedTypesStart + n;
                if (slot < 0 || slot >= md.NestedTypes.Length) break;
                var child = md.NestedTypes[(int)slot];
                if ((uint)child >= (uint)types.Length)
                {
                    sink.Warn(DiagnosticCategory.MetadataIntegrity, DiagnosticCodes.MetadataIndexOutOfRange,
                        $"Nested type index {child} of '{parent.FullName}' is out of range.", new() { Table = "nestedTypes", MetadataIndex = (int)slot });
                    continue;
                }
                var childType = types[child];
                if (childType == parent || WouldCreateNestingCycle(parent, childType))
                {
                    sink.Warn(DiagnosticCategory.MetadataIntegrity, DiagnosticCodes.MetadataIndexOutOfRange,
                        $"Nested type cycle rejected: '{childType.Name}' inside '{parent.Name}'.", new() { Table = "nestedTypes", MetadataIndex = (int)slot });
                    continue;
                }
                if (childType.DeclaringType is not null)
                {
                    sink.Warn(DiagnosticCategory.MetadataIntegrity, DiagnosticCodes.MetadataIndexOutOfRange,
                        $"Nested type '{childType.Name}' already belongs to '{childType.DeclaringType.Name}'; duplicate edge from '{parent.Name}' ignored.",
                        new() { Table = "nestedTypes", MetadataIndex = (int)slot });
                    continue;
                }
                childType.DeclaringType = parent;
                parent.NestedTypes.Add(childType);
            }
        }

        var assemblies = new List<AssemblyModel>(md.Assemblies.Length);
        for (var a = 0; a < md.Assemblies.Length; a++)
        {
            var asm = md.Assemblies[a];
            if ((uint)asm.ImageIndex >= (uint)md.Images.Length)
            {
                sink.Warn(DiagnosticCategory.MetadataIntegrity, DiagnosticCodes.MetadataIndexOutOfRange,
                    $"Assembly {a} points to missing image {asm.ImageIndex}.", new() { Table = "assemblies", MetadataIndex = a });
                continue;
            }
            var img = md.Images[asm.ImageIndex];
            var asmTypes = new List<TypeModel>();
            if (img.TypeStart >= 0 && img.TypeStart < types.Length)
            {
                var maxCount = (long)types.Length - img.TypeStart;
                var safeCount = Math.Min((long)img.TypeCount, maxCount);
                for (var t = 0L; t < safeCount; t++)
                {
                    var td = types[img.TypeStart + (int)t];
                    if (td.DeclaringType is null) asmTypes.Add(td);
                }
            }

            var namespaces = asmTypes
                .GroupBy(t => t.Namespace)
                .OrderBy(g => g.Key, StringComparer.Ordinal)
                .Select(g => new NamespaceModel(g.Key, [.. g.OrderBy(t => t.Name, StringComparer.Ordinal)]))
                .ToList();

            var maxRefs = asm.ReferencedAssemblyStart >= 0 && asm.ReferencedAssemblyStart < md.ReferencedAssemblies.Length
                ? Math.Min(Math.Max(0, asm.ReferencedAssemblyCount), md.ReferencedAssemblies.Length - asm.ReferencedAssemblyStart)
                : 0;
            var refs = new List<string>(maxRefs);
            for (var r = 0; r < maxRefs; r++)
            {
                var ri = asm.ReferencedAssemblyStart + r;
                if ((uint)md.ReferencedAssemblies[ri] < (uint)md.Assemblies.Length)
                    refs.Add(md.GetString(md.Assemblies[md.ReferencedAssemblies[ri]].NameIndex));
            }

            assemblies.Add(new AssemblyModel(a, md.GetString(asm.NameIndex), asm.VersionString,
                md.GetString(asm.CultureIndex), asm.PublicKeyTokenHex, md.GetString(img.NameIndex),
                refs, namespaces, (int)img.TypeCount));
        }

        var stats = new MetadataStatistics(
            md.Version.ToString(), md.Version.UnityRange, md.FileSize, md.Images.Length, md.Assemblies.Length,
            md.TypeDefinitions.Length, md.Methods.Length, md.Fields.Length, md.Parameters.Length, md.Properties.Length,
            md.Events.Length, md.GenericContainers.Length, md.GenericParameters.Length, md.StringLiterals.Length,
            md.VTableMethods.Length, md.Interfaces.Length, md.NestedTypes.Length, md.FieldRefs.Length,
            md.Version.HasAttributeDataBlobs ? md.AttributeDataRanges.Length : md.AttributeTypeRanges.Length);

        sink.Info(DiagnosticCategory.Metadata, DiagnosticCodes.MetadataModelBuilt,
            $"Model: {assemblies.Count} assemblies, {types.Length:N0} types, {md.Methods.Length:N0} methods, {md.Fields.Length:N0} fields, {md.StringLiterals.Length:N0} string literals.",
            new() { File = md.Path });

        return new MetadataModel(assemblies, types, stats);
    }

    private static bool WouldCreateNestingCycle(TypeModel parent, TypeModel candidateChild)
    {
        var cur = parent;
        var steps = 0;
        while (cur is not null && steps++ < 256)
        {
            if (cur == candidateChild) return true;
            cur = cur.DeclaringType;
        }
        return false;
    }

    private static MethodModel BuildMethod(GlobalMetadata md, int index, uint? synthesizedToken = null)
    {
        var def = md.Methods[index];
        var maxParams = def.ParameterStart >= 0 && def.ParameterStart < md.Parameters.Length
            ? Math.Min(def.ParameterCount, md.Parameters.Length - def.ParameterStart)
            : 0;
        var names = new List<string>(maxParams);
        var typeIdx = new List<int>(maxParams);
        for (var p = 0; p < maxParams; p++)
        {
            var pi = def.ParameterStart + p;
            var pNameIdx = md.Parameters[pi].NameIndex;
            names.Add(pNameIdx >= 0 ? md.GetString(pNameIdx) : "");
            typeIdx.Add(md.Parameters[pi].TypeIndex);
        }
        return new MethodModel
        {
            Index = index,
            Name = md.GetString(def.NameIndex),
            Token = synthesizedToken ?? def.Token,
            Flags = def.Flags,
            ImplFlags = def.IFlags,
            Slot = def.Slot,
            ParameterNames = names,
            ParameterTypeIndices = typeIdx,
            ReturnTypeIndex = def.ReturnType,
            GenericParameters = GenericParameterNames(md, def.GenericContainerIndex),
        };
    }

    private static string? RelativeMethodName(GlobalMetadata md, Il2CppTypeDefinition def, int relative)
    {
        if (relative < 0 || def.MethodStart < 0) return null;
        var abs = (long)def.MethodStart + relative;
        return abs >= 0 && abs < md.Methods.Length ? md.GetString(md.Methods[(int)abs].NameIndex) : null;
    }

    private static IReadOnlyList<string> GenericParameterNames(GlobalMetadata md, int containerIndex)
    {
        if ((uint)containerIndex >= (uint)md.GenericContainers.Length) return [];
        var c = md.GenericContainers[containerIndex];
        if (c.TypeArgc <= 0 || c.GenericParameterStart < 0 || c.GenericParameterStart >= md.GenericParameters.Length)
            return [];
        var maxCount = Math.Min(c.TypeArgc, md.GenericParameters.Length - c.GenericParameterStart);
        var list = new List<string>(maxCount);
        for (var i = 0; i < maxCount; i++)
            list.Add(md.GetString(md.GenericParameters[c.GenericParameterStart + i].NameIndex));
        return list;
    }
}
