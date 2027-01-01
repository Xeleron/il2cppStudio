using System.Buffers.Binary;
using System.Collections.Concurrent;
using System.Security.Cryptography;
using AsmResolver;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Builder;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

public sealed partial class StubAssemblyBuilder
{
    // ------------------------------------------------------------------ signatures

    public TypeSignature ToSig(ModuleDefinition ctx, int typeIndex)
    {
        if (_reg is null) return MetadataOnlySig(ctx, typeIndex);
        if (!_reg.TryGetType(typeIndex, out var t)) return ctx.CorLibTypeFactory.Object;
        return ToSig(ctx, t, 0);
    }

    private Dictionary<int, int>? _byvalToTypeDef;

    /// <summary>
    /// Metadata-only: IL2CPP drops .override MethodImpls, so private interface implementations (a state machine's
    /// <c>private bool MoveNext()</c>) would no longer implement anything (CS0737). For each private virtual method,
    /// the non-generic interface of the type declaring a method with the same name and arity is the override target.
    /// </summary>
    private void RestoreInterfaceOverrides(ModuleDefinition module, Il2CppTypeDefinition def, TypeDefinition td)
    {
        _byvalToTypeDef ??= _md.TypeDefinitions.Select((x, i) => (x.ByvalTypeIndex, i)).Where(x => x.ByvalTypeIndex >= 0)
            .GroupBy(x => x.ByvalTypeIndex).ToDictionary(g => g.Key, g => g.First().i);
        var ifaces = Enumerable.Range(0, def.InterfacesCount)
            .Select(i => TypeDefOfTypeIndex(_md.Interfaces[def.InterfacesStart + i]))
            .Where(i => i >= 0).Distinct().ToList();
        // v24 interface entries may use duplicate Il2CppType indices; explicit sibling members name the interface instead.
        _typeByFullName ??= _model.Types.GroupBy(x => x.FullName).ToDictionary(g => g.Key, g => g.First().Index, StringComparer.Ordinal);
        for (var m = 0; m < def.MethodCount; m++)
        {
            var n = _md.GetString(_md.Methods[def.MethodStart + m].NameIndex);
            var dot = n.LastIndexOf('.');
            if (dot > 0 && !n.Contains('<') && _typeByFullName.TryGetValue(n[..dot], out var named) && !ifaces.Contains(named)) ifaces.Add(named);
        }
        for (var m = 0; m < def.MethodCount; m++)
        {
            var md = _md.Methods[def.MethodStart + m];
            if ((md.Flags & 0x0047) != 0x0041 || _methodDefs[def.MethodStart + m] is not { } body) continue;   // private (1) + virtual (0x40)
            var name = _md.GetString(md.NameIndex);
            if (name.Contains('.')) continue;
            foreach (var ii in ifaces)
            {
                var it = _md.TypeDefinitions[ii];
                // Slot identity first: an obfuscated explicit implementation
                // carries a different name from the interface declaration,
                // but occupies its vtable slot. Name+arity is the fallback
                // when slots do not line up.
                string? targetName = null;
                for (var k = it.MethodStart; k < it.MethodStart + it.MethodCount && k < _md.Methods.Length; k++)
                {
                    var candidate = _md.Methods[k];
                    if (candidate.ParameterCount != md.ParameterCount) continue;
                    if (md.Slot != 0xFFFF && candidate.Slot == md.Slot)
                    {
                        targetName = _md.GetString(candidate.NameIndex);
                        break;
                    }
                    if (_md.GetString(candidate.NameIndex) == name)
                        targetName ??= name;
                }
                if (targetName is null || TypeRefFor(module, ii) is not { } ifaceRef) continue;
                td.MethodImplementations.Add(new MethodImplementation(new MemberReference(ifaceRef, targetName, body.Signature), body));
                break;
            }
        }
    }

    /// <summary>
    /// No binary (WebGL, iOS project, 32-bit image): Il2CppType records live in the binary, but every type definition
    /// stores its own byval type index, so references to non-generic classes, structs and primitives resolve from
    /// metadata alone. Generic instances, arrays, pointers and byref types still need the binary and stay object.
    /// </summary>
    private TypeSignature MetadataOnlySig(ModuleDefinition ctx, int typeIndex)
    {
        var f = ctx.CorLibTypeFactory;
        var map = Volatile.Read(ref _byvalToTypeDef);
        if (map is null)
        {
            var built = _md.TypeDefinitions.Select((td, i) => (td.ByvalTypeIndex, i)).Where(x => x.ByvalTypeIndex >= 0)
                .GroupBy(x => x.ByvalTypeIndex).ToDictionary(g => g.Key, g => g.First().i);
            map = Interlocked.CompareExchange(ref _byvalToTypeDef, built, null) ?? built;
        }
        if (!map.TryGetValue(typeIndex, out var def)) return f.Object;
        var td = _md.TypeDefinitions[def];
        if (_md.GetString(td.NamespaceIndex) == "System" && f.FromName("System", _md.GetString(td.NameIndex)) is { } corlib) return corlib;
        if (td.GenericContainerIndex >= 0) return f.Object;   // open generic definition: arguments unknown without the binary
        var r = TypeRefFor(ctx, def);
        return r is null ? f.Object : new TypeDefOrRefSignature(r, td.IsValueType);
    }

    public TypeSignature ToSig(ModuleDefinition ctx, Il2CppTypeRecord t, int depth = 0)
    {
        var core = ToSigCore(ctx, t, depth);
        return t.ByRef ? core.MakeByReferenceType() : core;
    }

    private TypeSignature ToSigCore(ModuleDefinition ctx, Il2CppTypeRecord t, int depth)
    {
        var f = ctx.CorLibTypeFactory;
        if (depth > 24 || _reg is null) return f.Object;
        switch (t.Type)
        {
            case Il2CppTypeEnum.Void: return f.Void;
            case Il2CppTypeEnum.Boolean: return f.Boolean;
            case Il2CppTypeEnum.Char: return f.Char;
            case Il2CppTypeEnum.I1: return f.SByte;
            case Il2CppTypeEnum.U1: return f.Byte;
            case Il2CppTypeEnum.I2: return f.Int16;
            case Il2CppTypeEnum.U2: return f.UInt16;
            case Il2CppTypeEnum.I4: return f.Int32;
            case Il2CppTypeEnum.U4: return f.UInt32;
            case Il2CppTypeEnum.I8: return f.Int64;
            case Il2CppTypeEnum.U8: return f.UInt64;
            case Il2CppTypeEnum.R4: return f.Single;
            case Il2CppTypeEnum.R8: return f.Double;
            case Il2CppTypeEnum.String: return f.String;
            case Il2CppTypeEnum.I: return f.IntPtr;
            case Il2CppTypeEnum.U: return f.UIntPtr;
            case Il2CppTypeEnum.Object: return f.Object;
            case Il2CppTypeEnum.TypedByRef: return f.TypedReference;
            case Il2CppTypeEnum.Class or Il2CppTypeEnum.ValueType:
            {
                var typeDefIndex = _reg.TypeDefIndexOf(t);
                if ((uint)typeDefIndex < (uint)_model.Types.Count)
                {
                    var tm = _model.Types[typeDefIndex];
                    if (tm.Namespace == "Unity.IL2CPP.Metadata" && tm.Name.StartsWith("__Il2Cpp", StringComparison.Ordinal))
                    {
                        return tm.Name switch
                        {
                            "__Il2CppInt32Enum" => f.Int32,
                            "__Il2CppUInt32Enum" => f.UInt32,
                            "__Il2CppInt64Enum" => f.Int64,
                            "__Il2CppUInt64Enum" => f.UInt64,
                            "__Il2CppInt16Enum" => f.Int16,
                            "__Il2CppUInt16Enum" => f.UInt16,
                            "__Il2CppByteEnum" => f.Byte,
                            "__Il2CppSByteEnum" => f.SByte,
                            _ => f.Object,
                        };
                    }
                }
                var r = TypeRefFor(ctx, typeDefIndex);
                return r is null ? f.Object : new TypeDefOrRefSignature(r, IsValueType(typeDefIndex));
            }
            case Il2CppTypeEnum.Var or Il2CppTypeEnum.MVar:
            {
                var gp = _reg.GenericParameterIndexOf(t);
                var num = (uint)gp < (uint)_md.GenericParameters.Length ? _md.GenericParameters[gp].Num : 0;
                return new GenericParameterSignature(t.Type == Il2CppTypeEnum.Var ? GenericParameterType.Type : GenericParameterType.Method, num);
            }
            case Il2CppTypeEnum.SzArray:
                return ToSigCore(ctx, _reg.GetTypeAt(t.Data), depth + 1).MakeSzArrayType();
            case Il2CppTypeEnum.Ptr:
                return ToSigCore(ctx, _reg.GetTypeAt(t.Data), depth + 1).MakePointerType();
            case Il2CppTypeEnum.Array:
            {
                var a = _reg.ReadArrayType(t.Data);
                return new ArrayTypeSignature(ToSigCore(ctx, _reg.GetTypeAt(a.ElementTypeVa), depth + 1), Math.Max(1, (int)a.Rank));
            }
            case Il2CppTypeEnum.GenericInst:
            {
                var gc = _reg.ReadGenericClass(t.Data);
                var defType = _reg.GetTypeAt(gc.TypeVa);
                var defIndex = _names.ResolveTypeDefIndex(defType);
                var defRef = defIndex >= 0 ? TypeRefFor(ctx, defIndex) : null;
                if (defRef is null) return f.Object;
                var inst = _reg.ReadGenericInst(gc.ClassInstVa);
                var args = inst.TypeArgVas.Select(v => ToSig(ctx, _reg.GetTypeAt(v), depth + 1)).ToList();
                return new GenericInstanceTypeSignature(defRef, IsValueType(defIndex), args);
            }
            default:
                return f.Object;
        }
    }

    public bool IsValueType(int typeDefIndex) =>
        (uint)typeDefIndex < (uint)_md.TypeDefinitions.Length && _md.TypeDefinitions[typeDefIndex].IsValueType;

    public ITypeDefOrRef? ToTypeDefOrRef(ModuleDefinition ctx, int typeIndex)
    {
        if (_reg is null || !_reg.TryGetType(typeIndex, out var t)) return null;
        if (t.Type is Il2CppTypeEnum.Class or Il2CppTypeEnum.ValueType) return TypeRefFor(ctx, _reg.TypeDefIndexOf(t));
        var sig = ToSig(ctx, t);
        return sig is CorLibTypeSignature c ? c.Type : new TypeSpecification(sig);
    }

    internal int IndexOfTypeReference(ITypeDefOrRef type)
    {
        lock (_gate) return _typeIndexByReference.GetValueOrDefault(type, -1);
    }

    /// <summary>A TypeDefinition when the type lives in <paramref name="ctx"/>, otherwise a cached TypeReference.</summary>
    public ITypeDefOrRef? TypeRefFor(ModuleDefinition ctx, int typeDefIndex)
    {
        if ((uint)typeDefIndex >= (uint)_typeDefs.Length) return null;
        lock (_gate)
        {
            if (_typeDefs[typeDefIndex] is { } td && td.DeclaringModule == ctx) return td;
            if (_typeRefCache.TryGetValue((ctx, typeDefIndex), out var cached)) return cached;

            var tm = _model.Types[typeDefIndex];
            IResolutionScope? scope;
            if (tm.DeclaringType is { } parent)
            {
                if (TypeRefFor(ctx, parent.Index) is not TypeReference parentRef)
                    return _typeDefs[typeDefIndex] is { } local && local.DeclaringModule == ctx ? local : null;
                scope = parentRef;
            }
            else
            {
                var image = ImageOfType(typeDefIndex);
                if (image < 0) return null;
                scope = AssemblyRefFor(ctx, image);
                if (scope is null) return null;
            }
            var tr = new TypeReference(ctx, scope, tm.DeclaringType is null && !string.IsNullOrEmpty(tm.Namespace) ? tm.Namespace : null, tm.Name);
            _typeRefCache[(ctx, typeDefIndex)] = tr;
            _typeIndexByReference.Add(tr, typeDefIndex);
            return tr;
        }
    }

    private IResolutionScope? AssemblyRefFor(ModuleDefinition ctx, int imageIndex)
    {
        if (_asmRefCache.TryGetValue((ctx, imageIndex), out var cachedScope)) return cachedScope;
        // A stripped assembly (types survive in metadata, assembly record does not)
        // cannot scope a reference: FirstOrDefault would yield the default record
        // with an empty name, poisoning the module with a nameless reference that
        // fails PE writing ("custom attribute argument type ... could not be resolved").
        Il2CppAssemblyDefinition? asm = null;
        foreach (var a in _md.Assemblies)
            if (a.ImageIndex == imageIndex) { asm = a; break; }
        if (asm is null) return null;
        var name = _md.GetString(asm.Value.NameIndex);
        if (name.Length == 0) return null;
        // A module never references itself: types in the corlib stub scope to the
        // module (see CorLibSelfScope), not to a self assembly reference.
        if (ctx.Assembly?.Name?.Value is { } ctxName
            && ctxName.Equals(name, StringComparison.OrdinalIgnoreCase))
        {
            _asmRefCache[(ctx, imageIndex)] = ctx;
            return ctx;
        }
        IResolutionScope r = name == _corlibName && ctx.CorLibTypeFactory.CorLibScope is AssemblyReference corlib
            ? corlib
            : ctx.AssemblyReferences.FirstOrDefault(a => a.Name == name) ?? MakeAssemblyRef(asm.Value, name);
        if (r is AssemblyReference asmRef && !ctx.AssemblyReferences.Contains(asmRef))
            ctx.AssemblyReferences.Add(asmRef);
        _asmRefCache[(ctx, imageIndex)] = r;
        return r;
    }

    internal byte[]? GetVerifiedAssemblyPublicKey(int imageIndex)
    {
        var assembly = _md.Assemblies.FirstOrDefault(a => a.ImageIndex == imageIndex);
        if (assembly.PublicKeyToken == 0) return null;
        if (assembly.PublicKeyToken == EcmaPublicKeyToken) return EcmaPublicKey;

        const int headerSize = 12;
        var key = _md.GetAssemblyPublicKey(assembly.PublicKeyIndex);
        if (key.Length <= headerSize || key[headerSize] != 0x06
            || BinaryPrimitives.ReadUInt32LittleEndian(key[8..]) != key.Length - headerSize)
            return null;

        Span<byte> digest = stackalloc byte[SHA1.HashSizeInBytes];
        SHA1.HashData(key, digest);
        return BinaryPrimitives.ReadUInt64BigEndian(digest[^8..]) == assembly.PublicKeyToken ? key.ToArray() : null;
    }

    private static AssemblyReference MakeAssemblyRef(Il2CppAssemblyDefinition asm, string name)
    {
        var version = new Version(Math.Max(0, asm.Major), Math.Max(0, asm.Minor), Math.Max(0, asm.Build), Math.Max(0, asm.Revision));
        return asm.PublicKeyToken == 0
            ? new AssemblyReference(name, version)
            : new AssemblyReference(name, version, false, BitConverter.GetBytes(asm.PublicKeyToken));
    }

}
