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

/// <summary>Per-image .NET module synthesized from metadata, plus helper intrinsics used by lifted bodies.</summary>
public sealed class StubModule
{
    public required int ImageIndex { get; init; }
    public required string AssemblyName { get; init; }
    public required ModuleDefinition Module { get; init; }
    public required NativeIntrinsics Intrinsics { get; init; }
    public ConcurrentDictionary<int, byte> LiftedMethods { get; } = new();
    public void MarkLifted(int methodIndex) => LiftedMethods.TryAdd(methodIndex, 0);
}

/// <summary>Static helper methods emitted into each stub module; lifted code calls them for native-only operations.</summary>
public sealed class NativeIntrinsics
{
    public required TypeDefinition Type { get; init; }
    /// <summary>long Asm(string) — value produced by an instruction that has no CIL equivalent.</summary>
    public required MethodDefinition Asm { get; init; }
    /// <summary>void Stmt(string) — side-effecting native instruction (store to unknown memory, ...).</summary>
    public required MethodDefinition Stmt { get; init; }
    /// <summary>long CallNative(string, long, long, long, long) — call to a non-metadata function (runtime helper / thunk).</summary>
    public required MethodDefinition CallNative { get; init; }
    /// <summary>T Reinterpret&lt;T&gt;(object) — reinterpretation of a native value as a managed type.</summary>
    public required MethodDefinition Reinterpret { get; init; }
    /// <summary>ref T AsRef&lt;T&gt;(object) — the same reinterpretation handed over as a managed reference.</summary>
    public required MethodDefinition AsRef { get; init; }
}

/// <summary>
/// Synthesizes one AsmResolver <see cref="ModuleDefinition"/> per IL2CPP image (like Il2CppDumper's DummyDll),
/// with exact type/member signatures resolved from Il2CppType records. Cross-assembly references are emitted
/// as TypeReferences into AssemblyReferences carrying the original names, versions and public key tokens, so
/// they bind to either another stub or a pristine BCL reference assembly at decompilation time.
/// </summary>
public sealed partial class StubAssemblyBuilder
{
    private const ulong EcmaPublicKeyToken = 0x89E03419655C7AB7;
    private static readonly byte[] EcmaPublicKey =
        [0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0];

    private readonly GlobalMetadata _md;
    private readonly MetadataModel _model;
    private readonly Il2CppRegistration? _reg;
    private readonly TypeNameService _names;
    private readonly IDiagnosticSink _sink;

    private readonly string _corlibName;
    private readonly Il2CppAssemblyDefinition _corlibAsm;
    private readonly int[] _imageOfType;
    private readonly TypeDefinition?[] _typeDefs;
    private readonly MethodDefinition?[] _methodDefs;
    private readonly FieldDefinition?[] _fieldDefs;
    private readonly StubModule?[] _modules;
    private readonly Dictionary<(ModuleDefinition, int), ITypeDefOrRef> _typeRefCache = [];
    private readonly Dictionary<ITypeDefOrRef, int> _typeIndexByReference = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<(ModuleDefinition, int), IResolutionScope> _asmRefCache = [];
    private readonly Lock _gate = new();
    private Dictionary<string, int>? _typeByFullName;

    public StubAssemblyBuilder(GlobalMetadata md, MetadataModel model, Il2CppRegistration? reg, TypeNameService names, IDiagnosticSink sink)
    {
        _md = md; _model = model; _reg = reg; _names = names; _sink = sink;
        (_corlibAsm, _corlibName) = ResolveCorlib(md);
        _imageOfType = new int[md.TypeDefinitions.Length];
        Array.Fill(_imageOfType, -1);
        for (var i = 0; i < md.Images.Length; i++)
            for (var t = md.Images[i].TypeStart; t < md.Images[i].TypeStart + md.Images[i].TypeCount && t < _imageOfType.Length; t++)
                _imageOfType[t] = i;
        _typeDefs = new TypeDefinition?[md.TypeDefinitions.Length];
        _methodDefs = new MethodDefinition?[md.Methods.Length];
        _fieldDefs = new FieldDefinition?[md.Fields.Length];
        _modules = new StubModule?[md.Images.Length];
        RegisterEnums();
        RegisterInterfaces();
    }

    private DefaultValueReader? _defaults;
    private CustomAttributeReader? _attrReader;
    private readonly Dictionary<(ModuleDefinition, int), TypeSignature> _sysTypeCache = [];
    private RuntimeContext? _runtimeContext;

    private RuntimeContext GetOrCreateRuntimeContext(AssemblyReference corlib) =>
        _runtimeContext ??= new RuntimeContext(
            _corlibName == "System.Private.CoreLib"
                ? DotNetRuntimeInfo.NetCoreApp(Math.Max(1, _corlibAsm.Major), Math.Max(0, _corlibAsm.Minor))
                : DotNetRuntimeInfo.NetFramework(4, 0),
            new StubAssemblyResolver(this), corlib, null);

    private static (Il2CppAssemblyDefinition Asm, string Name) ResolveCorlib(GlobalMetadata md)
    {
        foreach (var a in md.Assemblies)
            if (md.GetString(a.NameIndex) == "mscorlib"
                && (uint)a.ImageIndex < (uint)md.Images.Length
                && md.Images[a.ImageIndex].TypeCount > 0)
                return (a, "mscorlib");
        foreach (var a in md.Assemblies)
            if (md.GetString(a.NameIndex) == "System.Private.CoreLib")
                return (a, "System.Private.CoreLib");
        return (md.Assemblies.FirstOrDefault(a => md.GetString(a.NameIndex) == "mscorlib"), "mscorlib");
    }

    private sealed class StubAssemblyResolver(StubAssemblyBuilder owner) : IAssemblyResolver
    {
        public ResolutionStatus Resolve(AssemblyDescriptor assembly, ModuleDefinition? originModule, out AssemblyDefinition? result)
        {
            if (assembly.Name?.Value is { } name)
            {
                var img = owner.FindImage(name);
                if (img >= 0)
                {
                    lock (owner._gate)
                    {
                        var existing = owner._modules[img];
                        if (existing is not null)
                        {
                            var asm = existing.Module.Assembly;
                            if (asm is { RuntimeContext: null })
                            {
                                result = asm;
                                return ResolutionStatus.Success;
                            }
                            result = null;
                            return ResolutionStatus.AssemblyNotFound;
                        }
                        var mod = owner._modules[img] = owner.BuildModule(img, addToRuntimeContext: false);
                        result = mod.Module.Assembly;
                        return result is not null ? ResolutionStatus.Success : ResolutionStatus.AssemblyNotFound;
                    }
                }
            }
            result = null;
            return ResolutionStatus.AssemblyNotFound;
        }
    }

    private static Constant? ConstantFromObject(object? v) => v switch
    {
        bool b => AsmResolver.DotNet.Constant.FromValue(b), char c => AsmResolver.DotNet.Constant.FromValue(c),
        byte x => AsmResolver.DotNet.Constant.FromValue(x), sbyte x => AsmResolver.DotNet.Constant.FromValue(x),
        ushort x => AsmResolver.DotNet.Constant.FromValue(x), short x => AsmResolver.DotNet.Constant.FromValue(x),
        uint x => AsmResolver.DotNet.Constant.FromValue(x), int x => AsmResolver.DotNet.Constant.FromValue(x),
        ulong x => AsmResolver.DotNet.Constant.FromValue(x), long x => AsmResolver.DotNet.Constant.FromValue(x),
        float x => AsmResolver.DotNet.Constant.FromValue(x), double x => AsmResolver.DotNet.Constant.FromValue(x),
        string s => AsmResolver.DotNet.Constant.FromValue(s),
        _ => null,
    };

    /// <summary>Metadata constant of a literal field (enum member / const), as an AsmResolver Constant.</summary>
    private Constant? Constant(int fieldIndex)
    {
        if (_reg is null) return null;
        _defaults ??= new DefaultValueReader(_md, _reg);
        return _defaults.TryGetFieldDefault(fieldIndex, out var v) ? ConstantFromObject(v) : null;
    }

    /// <summary>Registers every enum (signature full name → underlying stack kind) so lifted code treats them as integers.</summary>
    private void RegisterEnums()
    {
        foreach (var t in _model.Types.Where(t => t.Raw.IsEnum))
        {
            var valueField = t.Fields.FirstOrDefault(f => f.Name == "value__");
            var wide = valueField is not null && _reg is not null && _reg.TryGetType(valueField.TypeIndex, out var vt)
                       && vt.Type is Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8;
            EnumRegistry.Register(t.FullName.Replace('+', '/'), wide ? ValueKind.I8 : ValueKind.I4);
        }
    }

    /// <summary>
    /// Carries every value type's and interface's metadata interface list into
    /// <see cref="InterfaceRegistry"/>, so a struct value from another image
    /// keeps its implemented-interface proof at conversion consumers that only
    /// see a bare type reference. Templates are built against a scratch module
    /// and compared by full name only; unresolvable entries (object) are
    /// dropped rather than registered as evidence.
    /// </summary>
    private void RegisterInterfaces()
    {
        InterfaceRegistry.Reset();
        var scratch = new ModuleDefinition("InterfaceRegistry", MakeAssemblyRef(_corlibAsm, _corlibName));
        foreach (var t in _model.Types)
        {
            var def = t.Raw;
            if (def.InterfacesCount == 0 || !def.IsValueType && !def.IsInterface) continue;
            var templates = new List<TypeSignature>();
            for (var i = 0; i < def.InterfacesCount; i++)
            {
                var sig = ToSig(scratch, _md.Interfaces[def.InterfacesStart + i]);
                if (sig.ElementType != ElementType.Object) templates.Add(sig);
            }
            if (templates.Count < def.InterfacesCount)
                Diagnostics.ShapeCounters.Hit(
                    $"interface-registry-dropped:{def.InterfacesCount - templates.Count}of{def.InterfacesCount}");
            if (t.FullName.StartsWith("System.", StringComparison.Ordinal)
                && t.FullName.Contains('+') && t.FullName.Contains('`'))
                Diagnostics.ShapeCounters.Hit(
                    $"interface-registry-shape:nested-system-generic:templates{Math.Min(templates.Count, 8)}"
                    + $":generictemplates{Math.Min(templates.Count(x => x is GenericInstanceTypeSignature), 8)}"
                    + $":declared{Math.Min((int)def.InterfacesCount, 8)}");
            InterfaceRegistry.Register(t.FullName, templates);
        }
    }

    public int ImageOfType(int typeDefIndex) => (uint)typeDefIndex < (uint)_imageOfType.Length ? _imageOfType[typeDefIndex] : -1;

    public (int Start, int Count) ImageTypeRange(int imageIndex)
    {
        if ((uint)imageIndex >= (uint)_md.Images.Length) return (0, 0);
        var img = _md.Images[imageIndex];
        var start = Math.Max(0, img.TypeStart);
        var count = Math.Clamp((int)img.TypeCount, 0, Math.Max(0, _model.Types.Count - start));
        return (start, count);
    }

    public string ImageName(int imageIndex) => _md.GetString(_md.Images[imageIndex].NameIndex);

    public int FindImage(string assemblyName)
    {
        var n = assemblyName.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) ? assemblyName : assemblyName + ".dll";
        for (var i = 0; i < _md.Images.Length; i++)
            if (ImageName(i).Equals(n, StringComparison.OrdinalIgnoreCase)) return i;
        return -1;
    }

    public MethodDefinition? GetMethodDef(int methodIndex)
    {
        if ((uint)methodIndex >= (uint)_methodDefs.Length) return null;
        lock (_gate)
        {
            if (_methodDefs[methodIndex] is null && ImageOfType(_md.Methods[methodIndex].DeclaringType) is >= 0 and var img) GetModule(img);
            return _methodDefs[methodIndex];
        }
    }

    public TypeDefinition? GetTypeDef(int typeIndex)
    {
        if ((uint)typeIndex >= (uint)_typeDefs.Length) return null;
        lock (_gate)
        {
            if (_typeDefs[typeIndex] is null && ImageOfType(typeIndex) is >= 0 and var img) GetModule(img);
            return _typeDefs[typeIndex];
        }
    }

    public FieldDefinition? GetFieldDef(int fieldIndex) => (uint)fieldIndex < (uint)_fieldDefs.Length ? _fieldDefs[fieldIndex] : null;

    /// <summary>Gets (building on first use) the stub module of an image.</summary>
    public StubModule GetModule(int imageIndex)
    {
        lock (_gate)
        {
            return _modules[imageIndex] ??= BuildModule(imageIndex);
        }
    }

}
