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
public sealed class StubAssemblyBuilder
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

    // ------------------------------------------------------------------ building

    private StubModule BuildModule(int imageIndex, bool addToRuntimeContext = true)
    {
        var img = _md.Images[imageIndex];
        var asmDef = _md.Assemblies.FirstOrDefault(a => a.ImageIndex == imageIndex);
        var asmName = _md.GetString(asmDef.NameIndex);
        var corlib = MakeAssemblyRef(_corlibAsm, _corlibName);
        var module = new ModuleDefinition(ImageName(imageIndex), corlib);
        var assembly = new AssemblyDefinition(asmName, new Version(Math.Max(0, asmDef.Major), Math.Max(0, asmDef.Minor), Math.Max(0, asmDef.Build), Math.Max(0, asmDef.Revision)));
        assembly.Modules.Add(module);
        // Unity's own assemblies carry this assembly-level attribute (byte-identical blob).
        var rsrType = new TypeReference(module, module.CorLibTypeFactory.CorLibScope,
            "System.Runtime.CompilerServices", "RefSafetyRulesAttribute");
        var rsrCtor = new MemberReference(rsrType, ".ctor",
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Int32]));
        assembly.CustomAttributes.Add(new CustomAttribute(rsrCtor,
            new CustomAttributeSignature(new CustomAttributeArgument(module.CorLibTypeFactory.Int32, 11))));
        // Keep the synthetic identity used by the lifter's resolution context. The exported project
        // reference can take the original key after the stub's signatures have been resolved and written.
        if (asmDef.PublicKeyToken != 0)
        {
            assembly.PublicKey = EcmaPublicKey;
            assembly.HasPublicKey = true;
        }
        for (var r = 0; r < asmDef.ReferencedAssemblyCount; r++)
        {
            var ri = asmDef.ReferencedAssemblyStart + r;
            if ((uint)ri < (uint)_md.ReferencedAssemblies.Length
                && (uint)_md.ReferencedAssemblies[ri] is var refAsmIdx && refAsmIdx < (uint)_md.Assemblies.Length
                && _md.Assemblies[(int)refAsmIdx].ImageIndex is >= 0 and var refImg && refImg != imageIndex)
                _ = AssemblyRefFor(module, refImg);
        }

        var start = img.TypeStart;
        var end = img.TypeStart + (int)img.TypeCount;

        // Pass 1: type shells (so every intra-module reference resolves to a TypeDefinition).
        var attrTargets = new List<(uint Token, IHasCustomAttribute Target)>();
        for (var t = start; t < end; t++)
        {
            var def = _md.TypeDefinitions[t];
            var tm = _model.Types[t];
            var td = new TypeDefinition(tm.DeclaringType is null && !string.IsNullOrEmpty(tm.Namespace) ? tm.Namespace : null, tm.Name, (TypeAttributes)def.Flags);
            _typeDefs[t] = td;
            _typeIndexByReference.Add(td, t);
            AddGenericParameters(module, td.GenericParameters, def.GenericContainerIndex);
            if (def.Token != 0) attrTargets.Add((def.Token, td));
        }
        for (var t = start; t < end; t++)
        {
            var tm = _model.Types[t];
            if (tm.DeclaringType is { } parent && _typeDefs[parent.Index] is { } ptd) ptd.NestedTypes.Add(_typeDefs[t]!);
            else module.TopLevelTypes.Add(_typeDefs[t]!);
        }

        // The corlib stub is its own corlib: once the type shells exist, scope its
        // type factory to the module itself instead of a self assembly reference,
        // or csc rejects it as a corlib (CS0518) and its types duplicate any
        // other corlib identity (CS0433). See CorLibSelfScope.
        if (asmName == _corlibName) CorLibSelfScope.Apply(module);

        // Pass 2: base types, interfaces, members.
        for (var t = start; t < end; t++) PopulateType(module, t, attrTargets);
        if (asmName == _corlibName) EnsureCompilerBclMembers(module);
        // Accessibility is a declaration property of the stub itself: a public/protected member whose
        // signature names a private nested type would be CS0050/CS0052 after ILSpy prints it. Widen
        // here so the decompilation tree never has to recover it from printed C# type names.
        WidenExposedSignatureTypes(module);
        // Pass 2b: a struct that hosts another byref-like struct may be populated before its inner type is marked.
        for (var changed = true; changed; )
        {
            changed = false;
            for (var t = start; t < end; t++)
            {
                if (!_md.TypeDefinitions[t].IsValueType) continue;
                var before = IsByRefLike(_typeDefs[t]!);
                MarkByRefLike(module, _typeDefs[t]!);
                if (!before && IsByRefLike(_typeDefs[t]!)) changed = true;
            }
        }

        var intrinsics = CreateIntrinsics(module);
        var stub = new StubModule { ImageIndex = imageIndex, AssemblyName = asmName, Module = module, Intrinsics = intrinsics };
        _modules[imageIndex] = stub;
        var rtCtx = GetOrCreateRuntimeContext(corlib);
        if (addToRuntimeContext && assembly.RuntimeContext is null)
        {
            try { rtCtx.AddAssembly(assembly); }
            catch (ArgumentException) { /* assembly already registered in this runtime context */ }
        }

        // Pass 3: custom attributes (after stub registration so intra-image attribute ctors do not recurse).
        AttachCustomAttributes(module, imageIndex, attrTargets);
        NormalizeOptionalParameters(module);
        return stub;
    }

    /// <summary>
    /// IL2CPP metadata strips compiler-only BCL members that reconstructed code
    /// still names: <c>MethodImplAttribute</c>/<c>MethodImplOptions</c> (printed
    /// from custom-attribute blobs) and
    /// <c>RuntimeHelpers.GetUninitializedObject</c> (emitted for allocations
    /// whose constructor was inlined). Without them the exported reference set
    /// cannot bind the exported sources (CS0246/CS0117), and a missing
    /// well-known attribute type additionally suppresses unrelated binding
    /// diagnostics in csc, hiding the true count. The exact BCL shapes are
    /// restored on the corlib stub only when the model lacks them; a pristine
    /// BCL reference that already defines them is untouched.
    /// </summary>
    internal static void EnsureCompilerBclMembers(ModuleDefinition module)
    {
        const string ns = "System.Runtime.CompilerServices";
        TypeDefinition? Find(string name) => module.TopLevelTypes.FirstOrDefault(
            t => t.Namespace == ns && t.Name == name);

        var options = Find("MethodImplOptions");
        if (options is null)
        {
            options = new TypeDefinition(ns, "MethodImplOptions",
                TypeAttributes.Public | TypeAttributes.Sealed)
            {
                BaseType = module.CorLibTypeFactory.CorLibScope
                    .CreateTypeReference("System", "Enum"),
            };
            options.Fields.Add(new FieldDefinition("value__",
                FieldAttributes.Public | FieldAttributes.SpecialName,
                new FieldSignature(module.CorLibTypeFactory.Int32)));
            (string Name, int Value)[] values =
            [
                ("Unmanaged", 4), ("NoInlining", 8), ("ForwardRef", 16),
                ("Synchronized", 32), ("NoOptimization", 64), ("PreserveSig", 128),
                ("AggressiveInlining", 256), ("AggressiveOptimization", 512),
                ("InternalCall", 4096),
            ];
            foreach (var (name, value) in values)
            {
                options.Fields.Add(new FieldDefinition(name,
                    FieldAttributes.Public | FieldAttributes.Static
                    | FieldAttributes.Literal | FieldAttributes.HasDefault,
                    new FieldSignature(options.ToTypeSignature()))
                { Constant = AsmResolver.DotNet.Constant.FromValue(value) });
            }
            module.TopLevelTypes.Add(options);
        }

        if (Find("MethodImplAttribute") is null)
        {
            var attribute = new TypeDefinition(ns, "MethodImplAttribute",
                TypeAttributes.Public | TypeAttributes.Sealed)
            {
                BaseType = module.CorLibTypeFactory.CorLibScope
                    .CreateTypeReference("System", "Attribute"),
            };
            var ctor = new MethodDefinition(".ctor",
                MethodAttributes.Public | MethodAttributes.HideBySig
                | MethodAttributes.SpecialName,
                MethodSignature.CreateInstance(
                    module.CorLibTypeFactory.Void, [options.ToTypeSignature()]));
            SetPlaceholderBody(ctor);
            attribute.Methods.Add(ctor);
            var value = new MethodDefinition("get_Value",
                MethodAttributes.Public | MethodAttributes.HideBySig
                | MethodAttributes.SpecialName,
                MethodSignature.CreateInstance(options.ToTypeSignature()));
            SetPlaceholderBody(value);
            attribute.Methods.Add(value);
            var property = new PropertyDefinition("Value",
                PropertyAttributes.None,
                PropertySignature.CreateInstance(options.ToTypeSignature(), []));
            property.Semantics.Add(new MethodSemantics(value, MethodSemanticsAttributes.Getter));
            attribute.Properties.Add(property);
            module.TopLevelTypes.Add(attribute);
        }

        var helpers = Find("RuntimeHelpers");
        if (helpers is null)
        {
            helpers = new TypeDefinition(ns, "RuntimeHelpers",
                TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed)
            {
                BaseType = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Object"),
            };
            module.TopLevelTypes.Add(helpers);
        }
        // Stripped BCL constants named by reconstructed sources (Math.PI).
        var math = module.TopLevelTypes.FirstOrDefault(
            t => t.Namespace == "System" && t.Name == "Math");
        if (math is not null)
        {
            foreach (var (name, value) in new[] { ("PI", Math.PI), ("E", Math.E) })
            {
                if (math.Fields.Any(f => f.Name == name)) continue;
                math.Fields.Add(new FieldDefinition(name,
                    FieldAttributes.Public | FieldAttributes.Static
                    | FieldAttributes.Literal | FieldAttributes.HasDefault,
                    new FieldSignature(module.CorLibTypeFactory.Double))
                { Constant = AsmResolver.DotNet.Constant.FromValue(value) });
            }
        }

        if (!helpers.Methods.Any(m => m.Name == "GetUninitializedObject"))
        {
            var typeRef = module.CorLibTypeFactory.CorLibScope
                .CreateTypeReference("System", "Type");
            var method = new MethodDefinition("GetUninitializedObject",
                MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig,
                MethodSignature.CreateStatic(
                    module.CorLibTypeFactory.Object, [typeRef.ToTypeSignature(false)]));
            SetPlaceholderBody(method);
            helpers.Methods.Add(method);
        }
    }

    /// <summary>
    /// Widens nested types that are named by an exposed member signature, base type or interface.
    /// Matches the C# accessibility rule (CS0050/CS0052/CS0060) before ILSpy builds the tree.
    /// </summary>
    internal static void WidenExposedSignatureTypes(ModuleDefinition module)
    {
        var pending = new Queue<TypeDefinition>();
        var exposed = new HashSet<TypeDefinition>(ReferenceEqualityComparer.Instance);
        void Enqueue(TypeDefinition td)
        {
            if (!exposed.Add(td)) return;
            pending.Enqueue(td);
            foreach (var child in td.NestedTypes)
                if (ExposedType(child.Attributes)) Enqueue(child);
        }

        void EnsureVisible(TypeDefinition definition)
        {
            if (definition.DeclaringModule != module) return;
            if (definition.DeclaringType is { } parent && !exposed.Contains(parent)) EnsureVisible(parent);
            definition.Attributes = (definition.Attributes & ~TypeAttributes.VisibilityMask)
                | (definition.DeclaringType is null ? TypeAttributes.Public : TypeAttributes.NestedPublic);
            Enqueue(definition);
        }

        void AddRef(ITypeDefOrRef? type)
        {
            switch (type)
            {
                case null:
                    return;
                case TypeDefinition def:
                    EnsureVisible(def);
                    return;
                case TypeReference reference when IsModuleScoped(reference)
                    && ((ITypeDescriptor)reference).Resolve(module.RuntimeContext, out var resolved) == ResolutionStatus.Success
                    && resolved is not null:
                    EnsureVisible(resolved);
                    return;
                case TypeSpecification spec:
                    AddSig(spec.Signature);
                    return;
            }
        }

        bool IsModuleScoped(TypeReference reference)
        {
            while (reference.Scope is TypeReference parent) reference = parent;
            return ReferenceEquals(reference.Scope, module);
        }

        void AddSig(TypeSignature? sig)
        {
            switch (sig)
            {
                case null:
                    return;
                case TypeDefOrRefSignature t:
                    AddRef(t.Type);
                    return;
                case GenericInstanceTypeSignature g:
                    AddRef(g.GenericType);
                    foreach (var arg in g.TypeArguments) AddSig(arg);
                    return;
                case SzArrayTypeSignature a:
                    AddSig(a.BaseType);
                    return;
                case ArrayTypeSignature a:
                    AddSig(a.BaseType);
                    return;
                case ByReferenceTypeSignature b:
                    AddSig(b.BaseType);
                    return;
                case PointerTypeSignature p:
                    AddSig(p.BaseType);
                    return;
                case PinnedTypeSignature p:
                    AddSig(p.BaseType);
                    return;
            }
        }

        static bool ExposedMethod(MethodAttributes attrs) => (attrs & MethodAttributes.MemberAccessMask)
            is MethodAttributes.Public or MethodAttributes.Family or MethodAttributes.FamilyOrAssembly;
        static bool ExposedField(FieldAttributes attrs) => (attrs & FieldAttributes.FieldAccessMask)
            is FieldAttributes.Public or FieldAttributes.Family or FieldAttributes.FamilyOrAssembly;
        static bool ExposedType(TypeAttributes attrs)
        {
            var vis = attrs & TypeAttributes.VisibilityMask;
            if (vis == TypeAttributes.Public) return true;
            if (vis == TypeAttributes.NestedPublic) return true;
            if (vis == TypeAttributes.NestedFamily) return true;
            if (vis == TypeAttributes.NestedFamilyOrAssembly) return true;
            return false;
        }

        foreach (var td in module.TopLevelTypes)
            if (ExposedType(td.Attributes)) Enqueue(td);
        while (pending.TryDequeue(out var td))
        {
            if (td.BaseType is not null) AddRef(td.BaseType);
            foreach (var iface in td.Interfaces) AddRef(iface.Interface);
            foreach (var field in td.Fields)
                if (ExposedField(field.Attributes)) AddSig(field.Signature?.FieldType);
            foreach (var method in td.Methods)
            {
                if (!ExposedMethod(method.Attributes)) continue;
                AddSig(method.Signature?.ReturnType);
                if (method.Signature is not null)
                    foreach (var pt in method.Signature.ParameterTypes) AddSig(pt);
            }
            foreach (var ev in td.Events)
                if (ev.Semantics.Any(s => s.Method is { } em && ExposedMethod(em.Attributes))) AddRef(ev.EventType);
        }

    }

    private int _systemEnumTypeDef = -2;

    private ITypeDefOrRef GetSystemEnumRef(ModuleDefinition module)
    {
        if (_systemEnumTypeDef == -2)
        {
            _systemEnumTypeDef = -1;
            for (var i = 0; i < _model.Types.Count; i++)
            {
                var tm = _model.Types[i];
                if (tm.DeclaringType is null && tm.Namespace == "System" && tm.Name == "Enum")
                {
                    _systemEnumTypeDef = i;
                    break;
                }
            }
        }
        if (_systemEnumTypeDef >= 0 && TypeRefFor(module, _systemEnumTypeDef) is { } r)
            return r;
        return new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "Enum");
    }

    private void PopulateType(ModuleDefinition module, int t, List<(uint Token, IHasCustomAttribute Target)> attrTargets)
    {
        var def = _md.TypeDefinitions[t];
        var td = _typeDefs[t]!;
        try
        {
            if (def.IsEnum)
                td.BaseType = GetSystemEnumRef(module);
            else if (def.ParentIndex >= 0)
                td.BaseType = ToTypeDefOrRef(module, def.ParentIndex);
            for (var i = 0; i < def.InterfacesCount; i++)
            {
                var ti = _md.Interfaces[def.InterfacesStart + i];
                if (ToTypeDefOrRef(module, ti) is { } iface) td.Interfaces.Add(new InterfaceImplementation(iface));
            }
            if (_reg is null)
            {
                _typeByFullName ??= _model.Types.GroupBy(x => x.FullName).ToDictionary(g => g.Key, g => g.First().Index, StringComparer.Ordinal);
                foreach (var gi in ExplicitInterfaceRecovery.Recover(_md, def, module, n => _typeByFullName.GetValueOrDefault(n, -1), TypeRefFor))
                    if (!td.Interfaces.Any(x => x.Interface?.FullName == gi.FullName)) td.Interfaces.Add(new InterfaceImplementation(gi));
            }
        }
        catch (Exception ex)
        {
            _sink.Warn(DiagnosticCategory.SignatureParsing, DiagnosticCodes.SignatureMismatch, $"Base/interface of {_model.Types[t].FullName}: {ex.Message}", new() { TypeName = _model.Types[t].FullName });
        }

        var missingExplicitOffset = false;
        if (def.IsValueType && _reg is not null && def.FieldCount == 0
            && _reg.GetValueTypeSize(t) is > 0 and var vtSize)
            td.ClassLayout = new ClassLayout(1, (uint)vtSize);
        // Compiler-generated event backing fields share their event's name. A C# reference assembly that declares
        // both is ambiguous at every use site (CS0229: 'Application.lowMemory' vs 'Application.lowMemory'), so the
        // field is renamed while the event keeps its name and accessors.
        HashSet<string>? eventNames = null;
        for (var e = 0; e < def.EventCount; e++)
        {
            var eventDef = _md.Events[def.EventStart + e];
            if (eventDef.NameIndex < 0) continue;
            (eventNames ??= new HashSet<string>(StringComparer.Ordinal)).Add(_md.GetString(eventDef.NameIndex));
        }
        for (var f = 0; f < def.FieldCount; f++)
        {
            var fi = def.FieldStart + f;
            var fd = _md.Fields[fi];
            var attrs = _reg is not null && _reg.TryGetType(fd.TypeIndex, out var ft) ? (FieldAttributes)ft.Attrs : FieldAttributes.Public;
            byte[]? rvaBytes = null;
            if ((attrs & FieldAttributes.HasFieldRva) != 0 && _reg is not null)
            {
                var rvaTd = TypeDefOfTypeIndex(fd.TypeIndex);
                var rvaSize = rvaTd >= 0 ? _reg.GetValueTypeSize(rvaTd) : 0;
                if (rvaSize > 0)
                {
                    _defaults ??= new DefaultValueReader(_md, _reg);
                    if (_defaults.TryGetFieldRvaBytes(fi, rvaSize, out var bytes))
                        rvaBytes = bytes;
                }
            }
            var cleanAttrs = rvaBytes is not null ? attrs : (attrs & ~FieldAttributes.HasFieldRva);
            if ((cleanAttrs & FieldAttributes.Literal) == 0) cleanAttrs &= ~FieldAttributes.InitOnly;
            var fieldName = _md.GetString(fd.NameIndex);
            if (eventNames is not null && eventNames.Contains(fieldName)
                && (attrs & FieldAttributes.FieldAccessMask) == FieldAttributes.Private)
                fieldName += "_BackingField";
            var fieldSig = ToSig(module, fd.TypeIndex);
            if (def.IsEnum && fieldName == "value__" && fieldSig.ElementType == ElementType.Object)
                fieldSig = module.CorLibTypeFactory.Int32;
            var field = new FieldDefinition(fieldName, cleanAttrs, fieldSig);
            if (rvaBytes is not null) field.FieldRva = new DataSegment(rvaBytes);
            if ((attrs & FieldAttributes.HasDefault) != 0 && Constant(fi) is { } constant) field.Constant = constant;
            else field.Attributes &= ~FieldAttributes.HasDefault;
            if (fd.Token != 0) attrTargets.Add((fd.Token, field));
            if (td.IsExplicitLayout && (field.Attributes & FieldAttributes.Static) == 0)
            {
                if (_reg is not null && _reg.GetFieldOffset(t, f) is >= 0 and var rawOff)
                    field.FieldOffset = Math.Max(0, rawOff - (def.IsValueType ? _reg.Ptr * 2 : 0));
                else
                    missingExplicitOffset = true;
            }
            _fieldDefs[fi] = field;
            td.Fields.Add(field);
        }
        if (missingExplicitOffset) td.Attributes &= ~TypeAttributes.ExplicitLayout;
        if (def.IsValueType) MarkByRefLike(module, td);

        for (var m = 0; m < def.MethodCount; m++)
        {
            var mi = def.MethodStart + m;
            var method = BuildMethod(module, mi, attrTargets);
            _methodDefs[mi] = method;
            td.Methods.Add(method);
            if (IsDelegateRuntimeMethod(method))
            {
                // Runtime-implemented delegate member: the declaration is the whole
                // source form, so no placeholder body may stand in for it.
                method.CilMethodBody = null;
                method.ImplAttributes |= MethodImplAttributes.Runtime;
            }
        }
        // C# requires equality operators in pairs (CS0216). IL2CPP metadata may carry only one of the pair
        // (the other stripped as unused in the native build); synthesize the missing partner over the existing one.
        var eqMethod = td.Methods.FirstOrDefault(m => m.Name?.Value == "op_Equality");
        var neMethod = td.Methods.FirstOrDefault(m => m.Name?.Value == "op_Inequality");
        if ((eqMethod is null) != (neMethod is null))
        {
            var src = eqMethod ?? neMethod!;
            if (src.IsStatic && src.GenericParameters.Count == 0
                && src.Signature is { ParameterTypes.Count: 2, ReturnType.ElementType: ElementType.Boolean }
                && src.Signature.ParameterTypes[0].FullName == src.Signature.ParameterTypes[1].FullName)
            {
                var partner = new MethodDefinition(eqMethod is null ? "op_Equality" : "op_Inequality",
                    src.Attributes, MethodSignature.CreateStatic(src.Signature.ReturnType, src.Signature.ParameterTypes.ToArray()));
                foreach (var pd in src.ParameterDefinitions)
                    partner.ParameterDefinitions.Add(new ParameterDefinition(pd.Sequence, pd.Name, pd.Attributes));
                var body = new CilMethodBody();
                body.Instructions.Add(CilOpCodes.Ldarg_0);
                body.Instructions.Add(CilOpCodes.Ldarg_1);
                body.Instructions.Add(CilOpCodes.Call, src);
                body.Instructions.Add(CilOpCodes.Ldc_I4_0);
                body.Instructions.Add(CilOpCodes.Ceq);
                body.Instructions.Add(CilOpCodes.Ret);
                partner.CilMethodBody = body;
                td.Methods.Add(partner);
            }
        }
        if (_reg is null) RestoreInterfaceOverrides(module, def, td);

        var addedDefaultMember = false;
        for (var p = 0; p < def.PropertyCount; p++)
        {
            var pd = _md.Properties[def.PropertyStart + p];
            var getter = pd.Get >= 0 ? _methodDefs[def.MethodStart + pd.Get] : null;
            var setter = pd.Set >= 0 ? _methodDefs[def.MethodStart + pd.Set] : null;
            var accessor = getter ?? setter;
            if (accessor is null) continue;
            var propType = getter?.Signature!.ReturnType ?? setter!.Signature!.ParameterTypes[^1];
            var indexParams = getter is not null ? getter.Signature!.ParameterTypes.ToList() : setter!.Signature!.ParameterTypes.Take(setter.Signature.ParameterTypes.Count - 1).ToList();
            var sig = accessor.IsStatic ? PropertySignature.CreateStatic(propType, indexParams) : PropertySignature.CreateInstance(propType, indexParams);
            var prop = new PropertyDefinition(_md.GetString(pd.NameIndex), (PropertyAttributes)pd.Attrs, sig);
            if (getter is not null) prop.Semantics.Add(new MethodSemantics(getter, MethodSemanticsAttributes.Getter));
            if (setter is not null) prop.Semantics.Add(new MethodSemantics(setter, MethodSemanticsAttributes.Setter));
            // Attribute named arguments must be read-write properties; stripped auto-property getters otherwise
            // make `[Attr(name = ...)]` fail with CS0617. The backing field still exists, so restore the getter.
            if (getter is null && setter is not null && !setter.IsStatic
                && td.BaseType is { Name.Value: "Attribute" }
                && td.Fields.FirstOrDefault(f => f.Name == "<" + prop.Name!.Value + ">k__BackingField") is { } backing)
            {
                var synthesized = new MethodDefinition("get_" + prop.Name!.Value,
                    MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName,
                    MethodSignature.CreateInstance(prop.Signature!.ReturnType));
                var body = new CilMethodBody();
                body.Instructions.Add(CilOpCodes.Ldarg_0);
                body.Instructions.Add(CilOpCodes.Ldfld, backing);
                body.Instructions.Add(CilOpCodes.Ret);
                synthesized.CilMethodBody = body;
                td.Methods.Add(synthesized);
                prop.Semantics.Insert(0, new MethodSemantics(synthesized, MethodSemanticsAttributes.Getter));
            }
            td.Properties.Add(prop);
            if (pd.Token != 0) attrTargets.Add((pd.Token, prop));
            if (indexParams.Count > 0 && !addedDefaultMember && !prop.Name!.Value.Contains('.'))
            {
                AddDefaultMemberAttribute(module, td, prop.Name.Value);
                addedDefaultMember = true;
            }
        }

        var boundAccessors = td.Properties.SelectMany(p => p.Semantics).Select(s => s.Method).ToHashSet();
        var itemGetters = td.Methods.Where(m => !m.IsStatic && m.Name?.Value == "get_Item"
            && m.Signature is { ParameterTypes.Count: >= 1 } && !boundAccessors.Contains(m)).ToList();
        var itemSetters = td.Methods.Where(m => !m.IsStatic && m.Name?.Value == "set_Item"
            && m.Signature is { ParameterTypes.Count: >= 2 } && !boundAccessors.Contains(m)).ToList();
        var synthesizedIndexer = false;
        foreach (var getter in itemGetters)
        {
            var gSig = getter.Signature!;
            var setter = itemSetters.FirstOrDefault(s =>
                s.Signature!.ParameterTypes.Count == gSig.ParameterTypes.Count + 1
                && Enumerable.Range(0, gSig.ParameterTypes.Count).All(i => SignatureComparer.Default.Equals(s.Signature.ParameterTypes[i], gSig.ParameterTypes[i]))
                && SignatureComparer.Default.Equals(s.Signature.ParameterTypes[^1], gSig.ReturnType));
            if (setter is not null) itemSetters.Remove(setter);
            var prop = new PropertyDefinition("Item", PropertyAttributes.None,
                PropertySignature.CreateInstance(gSig.ReturnType, gSig.ParameterTypes.ToList()));
            prop.Semantics.Add(new MethodSemantics(getter, MethodSemanticsAttributes.Getter));
            if (setter is not null) prop.Semantics.Add(new MethodSemantics(setter, MethodSemanticsAttributes.Setter));
            td.Properties.Add(prop);
            synthesizedIndexer = true;
        }
        foreach (var setter in itemSetters)
        {
            var sSig = setter.Signature!;
            var prop = new PropertyDefinition("Item", PropertyAttributes.None,
                PropertySignature.CreateInstance(sSig.ParameterTypes[^1], sSig.ParameterTypes.Take(sSig.ParameterTypes.Count - 1).ToList()));
            prop.Semantics.Add(new MethodSemantics(setter, MethodSemanticsAttributes.Setter));
            td.Properties.Add(prop);
            synthesizedIndexer = true;
        }
        if (synthesizedIndexer && !addedDefaultMember)
            AddDefaultMemberAttribute(module, td, "Item");


        for (var e = 0; e < def.EventCount; e++)
        {
            var ed = _md.Events[def.EventStart + e];
            if (ToTypeDefOrRef(module, ed.TypeIndex) is not { } evType) continue;
            var evName = _md.GetString(ed.NameIndex);
            var ev = new EventDefinition(evName, 0, evType);
            if (ed.Add >= 0 && _methodDefs[def.MethodStart + ed.Add] is { } add) ev.Semantics.Add(new MethodSemantics(add, MethodSemanticsAttributes.AddOn));
            if (ed.Remove >= 0 && _methodDefs[def.MethodStart + ed.Remove] is { } rem) ev.Semantics.Add(new MethodSemantics(rem, MethodSemanticsAttributes.RemoveOn));
            if (ev.Semantics.Count > 0)
            {
                // Field-like events keep their compiler-generated backing field in metadata. Dropping the Event
                // row in that case turned add_/remove_ into plain methods, so classes redeclaring the interface
                // no longer implemented it (CS0535/CS0470). The decompiler recognizes the backing field itself.
                td.Events.Add(ev);
                if (ed.Token != 0) attrTargets.Add((ed.Token, ev));
            }
        }
    }

    private int TypeDefOfTypeIndex(int typeIndex)
    {
        if (typeIndex < 0) return -1;
        if (_reg is not null && _reg.TryGetType(typeIndex, out var t))
        {
            if (t.Type == Il2CppTypeEnum.GenericInst)
            {
                var gc = _reg.ReadGenericClass(t.Data);
                t = _reg.GetTypeAt(gc.TypeVa);
            }
            return _names.ResolveTypeDefIndex(t);
        }
        _byvalToTypeDef ??= _md.TypeDefinitions.Select((x, i) => (x.ByvalTypeIndex, i)).Where(x => x.ByvalTypeIndex >= 0)
            .GroupBy(x => x.ByvalTypeIndex).ToDictionary(g => g.Key, g => g.First().i);
        return _byvalToTypeDef.GetValueOrDefault(typeIndex, -1);
    }

    private bool ImplementsInterfaceEvent(Il2CppTypeDefinition def, string evName)
    {
        var visited = new HashSet<int>();
        var queue = new Queue<int>();
        var cur = def;
        for (var hop = 0; hop < 16; hop++)
        {
            for (var i = 0; i < cur.InterfacesCount; i++)
            {
                var idx = TypeDefOfTypeIndex(_md.Interfaces[cur.InterfacesStart + i]);
                if (idx >= 0 && visited.Add(idx)) queue.Enqueue(idx);
            }
            var parentTd = TypeDefOfTypeIndex(cur.ParentIndex);
            if ((uint)parentTd >= (uint)_md.TypeDefinitions.Length) break;
            cur = _md.TypeDefinitions[parentTd];
        }
        while (queue.Count > 0)
        {
            var ii = queue.Dequeue();
            if ((uint)ii >= (uint)_md.TypeDefinitions.Length) continue;
            var iface = _md.TypeDefinitions[ii];
            for (var e = 0; e < iface.EventCount; e++)
            {
                var ifaceEvName = _md.GetString(_md.Events[iface.EventStart + e].NameIndex);
                if (evName == ifaceEvName || evName.EndsWith("." + ifaceEvName, StringComparison.Ordinal))
                    return true;
            }
            for (var i = 0; i < iface.InterfacesCount; i++)
            {
                var sub = TypeDefOfTypeIndex(_md.Interfaces[iface.InterfacesStart + i]);
                if (sub >= 0 && visited.Add(sub)) queue.Enqueue(sub);
            }
        }
        return false;
    }

    private MethodAttributes? BaseSlotMethodAccess(Il2CppMethodDefinition md, ModuleDefinition module)
    {
        if ((uint)md.DeclaringType >= (uint)_md.TypeDefinitions.Length) return null;
        var parent = TypeDefOfTypeIndex(_md.TypeDefinitions[md.DeclaringType].ParentIndex);
        var seen = new HashSet<int>();
        while (parent >= 0 && (uint)parent < (uint)_md.TypeDefinitions.Length && seen.Add(parent))
        {
            var pdef = _md.TypeDefinitions[parent];
            for (var i = pdef.MethodStart; i < pdef.MethodStart + pdef.MethodCount; i++)
            {
                var candidate = _md.Methods[i];
                if (candidate.Slot == md.Slot)
                    return (MethodAttributes)candidate.Flags & MethodAttributes.MemberAccessMask;
                // Slot indices do not always line up across the chain in this metadata, and
                // per-usage type records can duplicate the same type at different indices;
                // the overridden method is still uniquely identified by name and by resolved
                // signature type names.
                if (candidate.ParameterCount == md.ParameterCount
                    && _md.GetString(candidate.NameIndex) == _md.GetString(md.NameIndex)
                    && TypeFullName(module, candidate.ReturnType) is { } candRet
                    && candRet == TypeFullName(module, md.ReturnType)
                    && ParamsMatch(candidate, md, module))
                    return (MethodAttributes)candidate.Flags & MethodAttributes.MemberAccessMask;
            }
            parent = TypeDefOfTypeIndex(pdef.ParentIndex);
        }
        return null;
    }

    private bool ParamsMatch(Il2CppMethodDefinition a, Il2CppMethodDefinition b, ModuleDefinition module)
    {
        for (var p = 0; p < a.ParameterCount; p++)
        {
            if (TypeFullName(module, _md.Parameters[a.ParameterStart + p].TypeIndex) is not { } ta
                || ta != TypeFullName(module, _md.Parameters[b.ParameterStart + p].TypeIndex))
                return false;
        }
        return true;
    }

    private string? TypeFullName(ModuleDefinition module, int typeIndex)
    {
        if (_reg is null || !_reg.TryGetType(typeIndex, out _)) return null;
        try { return ToSig(module, typeIndex).FullName; }
        catch (Exception) { return null; }
    }

    private static void AddDefaultMemberAttribute(ModuleDefinition module, TypeDefinition td, string memberName)
    {
        if (td.CustomAttributes.Any(a => a.Constructor?.DeclaringType?.Name == "DefaultMemberAttribute")) return;
        var f = module.CorLibTypeFactory;
        var dmType = new TypeReference(module, f.CorLibScope, "System.Reflection", "DefaultMemberAttribute");
        var dmCtor = new MemberReference(dmType, ".ctor", MethodSignature.CreateInstance(f.Void, [f.String]));
        var caSig = new CustomAttributeSignature(new CustomAttributeArgument(f.String, memberName));
        td.CustomAttributes.Add(new CustomAttribute(dmCtor, caSig));
    }

    private MethodDefinition BuildMethod(ModuleDefinition module, int mi, List<(uint Token, IHasCustomAttribute Target)> attrTargets)
    {
        var md = _md.Methods[mi];
        var attrs = (MethodAttributes)md.Flags & ~MethodAttributes.PInvokeImpl;
        // IL2CPP metadata can encode an override's access differently from its base slot
        // method (observed with older toolchains), which prints as CS0507. The base slot
        // method's access is the one the source declaration matched, so align to it.
        if ((attrs & MethodAttributes.Virtual) != 0 && md.Slot != 0xFFFF
            && BaseSlotMethodAccess(md, module) is { } baseAccess)
            attrs = (attrs & ~MethodAttributes.MemberAccessMask) | baseAccess;
        var isStatic = (attrs & MethodAttributes.Static) != 0;
        var ret = OperatorValueType(md, ToSig(module, md.ReturnType));
        var paramTypes = new List<TypeSignature>(md.ParameterCount);
        for (var p = 0; p < md.ParameterCount; p++)
            paramTypes.Add(OperatorValueType(md, ToSig(module, _md.Parameters[md.ParameterStart + p].TypeIndex)));
        var genericCount = (uint)md.GenericContainerIndex < (uint)_md.GenericContainers.Length ? _md.GenericContainers[md.GenericContainerIndex].TypeArgc : 0;
        var sig = isStatic ? MethodSignature.CreateStatic(ret, genericCount, paramTypes) : MethodSignature.CreateInstance(ret, genericCount, paramTypes);
        var method = new MethodDefinition(ExplicitImplKeywordName(_md.GetString(md.NameIndex)), attrs, sig)
        {
            ImplAttributes = (MethodImplAttributes)md.IFlags & ~MethodImplAttributes.Runtime,
        };
        // C# inherits generic constraints for overrides and explicit interface implementations; repeating them
        // on the reconstruction is CS0460, so only non-override methods keep metadata constraints.
        var overrideLike = (md.Flags & 0x0040) != 0
            && ((md.Flags & 0x0100) == 0 || _md.GetString(md.NameIndex).Contains('.'));
        AddGenericParameters(module, method.GenericParameters, md.GenericContainerIndex, skipConstraints: overrideLike);
        // Metadata may name two parameters alike (compiler-generated bodies often name both "_"), which is CS0100 in
        // a method declaration. The name is what ILSpy prints for the matching ldarg, so deduplicating it here keeps
        // the body consistent instead of renaming one side only.
        var usedParamNames = new HashSet<string>(StringComparer.Ordinal);
        for (var p = 0; p < md.ParameterCount; p++)
        {
            var pi = md.ParameterStart + p;
            var pd = _md.Parameters[pi];
            var pattrs = _reg is not null && _reg.TryGetType(pd.TypeIndex, out var pt) ? (ParameterAttributes)pt.Attrs : 0;
            if (paramTypes[p] is ByReferenceTypeSignature)
                pattrs &= ~(ParameterAttributes.HasDefault | ParameterAttributes.Optional);
            var pname = pd.NameIndex >= 0 ? _md.GetString(pd.NameIndex) : "";
            if (string.IsNullOrEmpty(pname) || !usedParamNames.Add(pname))
            {
                var unique = "arg" + p;
                for (var n = 2; !usedParamNames.Add(unique); n++) unique = "arg" + p + "_" + n;
                pname = unique;
            }
            var pdef = new ParameterDefinition((ushort)(p + 1), pname, pattrs);
            if ((pattrs & ParameterAttributes.HasDefault) != 0 && _reg is not null)
            {
                _defaults ??= new DefaultValueReader(_md, _reg);
                if (_defaults.TryGetParameterDefault(pi, out var pv, out var isNullDefault))
                {
                    if (isNullDefault)
                        pdef.Constant = new AsmResolver.DotNet.Constant(ElementType.Class, new DataBlobSignature(new byte[4]));
                    else if (ConstantFromObject(pv) is { } pc)
                        pdef.Constant = pc;
                    else
                        pdef.Attributes &= ~(ParameterAttributes.HasDefault | ParameterAttributes.Optional);
                }
                else
                    pdef.Attributes &= ~(ParameterAttributes.HasDefault | ParameterAttributes.Optional);
            }
            method.ParameterDefinitions.Add(pdef);
            if (pd.Token != 0) attrTargets.Add((pd.Token, pdef));
        }
        // Lambdas/locals lifted onto the outer type are public in metadata but take their private display class
        // by reference; C# rejects such a signature as more accessible than its parameter (CS0051). They are only
        // ever called from the same type (or its nested display class), so private is the accessible equivalent.
        if ((method.Attributes & MethodAttributes.MemberAccessMask)
                is MethodAttributes.Public or MethodAttributes.Family or MethodAttributes.Assembly or MethodAttributes.FamilyOrAssembly
            && (ReferencesPrivateGeneratedType(sig.ReturnType) || sig.ParameterTypes.Any(ReferencesPrivateGeneratedType)))
            method.Attributes = (method.Attributes & ~MethodAttributes.MemberAccessMask) | MethodAttributes.Private;
        if (md.Token != 0) attrTargets.Add((md.Token, method));
        if (!method.IsAbstract && (method.ImplAttributes & MethodImplAttributes.InternalCall) == 0) SetPlaceholderBody(method);
        return method;
    }

    /// <summary>True when the signature mentions a compiler-generated nested type that metadata keeps private.</summary>
    private static bool ReferencesPrivateGeneratedType(TypeSignature sig) => sig switch
    {
        TypeDefOrRefSignature t => IsPrivateGenerated(t.Type),
        GenericInstanceTypeSignature g when IsPrivateGenerated(g.GenericType) => true,
        GenericInstanceTypeSignature g => g.TypeArguments.Any(ReferencesPrivateGeneratedType),
        ByReferenceTypeSignature b => ReferencesPrivateGeneratedType(b.BaseType),
        PointerTypeSignature p => ReferencesPrivateGeneratedType(p.BaseType),
        SzArrayTypeSignature a => ReferencesPrivateGeneratedType(a.BaseType),
        ArrayTypeSignature a => ReferencesPrivateGeneratedType(a.BaseType),
        PinnedTypeSignature p => ReferencesPrivateGeneratedType(p.BaseType),
        _ => false,
    };

    // Display classes are private in source; the definition or the reference created for it may be what the
    // signature carries, so both forms are recognized by their generated name.
    private static bool IsPrivateGenerated(ITypeDefOrRef type) => type switch
    {
        TypeDefinition td => IsGeneratedName(td.Name?.Value),
        TypeReference tr => IsGeneratedName(tr.Name?.Value),
        _ => false,
    };

    private static bool IsGeneratedName(string? name) =>
        name is not null
        && (name.StartsWith('<') || name.Contains("DisplayClass", StringComparison.Ordinal)
            || name.StartsWith("__c", StringComparison.Ordinal) || name.StartsWith("__d__", StringComparison.Ordinal));

    /// <summary>
    /// Records that a method is a <c>[DllImport]</c> declaration rather than a managed body. IL2CPP compiled such a
    /// method to a marshalling stub, and <see cref="Runtime.PInvokeImport"/> is the declaration it was compiled from:
    /// an ImplMap row and no body is exactly what the C# compiler had emitted, so the decompiler prints the attribute
    /// and an <c>extern</c> signature.
    /// </summary>
    public static void DefinePInvoke(ModuleDefinition module, MethodDefinition method, Runtime.PInvokeImport import)
    {
        var scope = module.ModuleReferences.FirstOrDefault(r => r.Name?.Value == import.Module)
            ?? AddModuleReference(module, import.Module);
        method.ImplementationMap = new ImplementationMap(scope, import.EntryPoint, ImportAttributes(import));
        // The exact attribute set the C# compiler emits for `[DllImport] private static extern`: accessibility plus
        // Static and HideBySig. Metadata can also mark such a method virtual or final, which no extern declaration may
        // be, and the recovered import is proof that the source was a plain static declaration.
        method.Attributes = (method.Attributes & MethodAttributes.MemberAccessMask)
                            | MethodAttributes.Static
                            | MethodAttributes.HideBySig
                            | MethodAttributes.PInvokeImpl;
        method.CilMethodBody = null;
        // What the C# compiler sets for a DllImport: the full signature is preserved, the marshaler is not asked to
        // transform the return value.
        method.ImplAttributes = MethodImplAttributes.PreserveSig;
    }

    private static ModuleReference AddModuleReference(ModuleDefinition module, string name)
    {
        var reference = new ModuleReference(name);
        module.ModuleReferences.Add(reference);
        return reference;
    }

    private static ImplementationMapAttributes ImportAttributes(Runtime.PInvokeImport import) =>
        (import.CallConvention switch
        {
            1 => ImplementationMapAttributes.CallConvCdecl,
            2 => ImplementationMapAttributes.CallConvStdcall,
            3 => ImplementationMapAttributes.CallConvThiscall,
            4 => ImplementationMapAttributes.CallConvFastcall,
            _ => ImplementationMapAttributes.CallConvWinapi,
        })
        | (import.CharSet switch
        {
            0 => ImplementationMapAttributes.CharSetAnsi,
            1 => ImplementationMapAttributes.CharSetUnicode,
            _ => 0,
        })
        | (import.ExactSpelling ? ImplementationMapAttributes.NoMangle : 0);

    /// <summary>
    /// True only for the runtime-implemented members every delegate type carries by
    /// definition: the (object, IntPtr) constructor, Invoke, and the Begin/End pair
    /// with their exact asynchronous signatures, on a type whose base is exactly
    /// System.MulticastDelegate. Source has no body for these members (the delegate
    /// declaration generates them), so the native wrapper is runtime plumbing, not
    /// unreconstructed logic. Any signature deviation declines: a same-named method
    /// on a non-delegate type, a static Invoke, or a Begin/End pair without the
    /// AsyncCallback/IAsyncResult shape is ordinary code and must be lifted.
    /// </summary>
    public static bool IsDelegateRuntimeMethod(MethodDefinition? method)
    {
        if (method is null || method.IsStatic || method.Signature is not { } sig)
            return false;
        var declaring = method.DeclaringType;
        // A generic delegate's runtime members may carry the type's generic
        // parameters in metadata; any other generic arity is not the runtime shape.
        if (declaring is not null
            && method.GenericParameters.Count != 0
            && method.GenericParameters.Count != declaring.GenericParameters.Count)
            return false;
        if (declaring is null
            || declaring.FullName is "System.MulticastDelegate" or "System.Delegate"
            || declaring.BaseType?.FullName != "System.MulticastDelegate")
            return false;
        var parameters = sig.ParameterTypes;
        return method.Name?.Value switch
        {
            ".ctor" => parameters.Count == 2
                && parameters[0].FullName == "System.Object"
                && parameters[1].FullName == "System.IntPtr",
            "Invoke" => true,
            "BeginInvoke" => parameters.Count >= 2
                && parameters[^2].FullName == "System.AsyncCallback"
                && parameters[^1].FullName == "System.Object"
                && sig.ReturnType.FullName == "System.IAsyncResult",
            "EndInvoke" => parameters.Count >= 1
                && parameters[^1].FullName == "System.IAsyncResult",
            _ => false,
        };
    }

    /// <summary>Marker text carried by every typed gap body (see <see cref="SetPlaceholderBody"/>).</summary>
    public const string GapMarkerText = "gap: body not reconstructed";

    /// <summary>
    /// Typed gap body for methods that have not been lifted (or have no native code):
    /// <c>NativeIntrinsics.Stmt("gap: body not reconstructed"); return default;</c>
    /// with the default spelled for the method's exact return type. This replaces the
    /// old <c>ldnull; throw</c> placeholder: a gap is visible, counted residue with a
    /// reason, not fabricated control flow — nothing here claims the original threw,
    /// and the DLL/C# views agree on the marker. The intrinsic marker definitions
    /// themselves get a bare typed default (they are the marker, not a gap).
    /// </summary>
    public static void SetPlaceholderBody(MethodDefinition method)
    {
        var body = new CilMethodBody();
        var module = method.DeclaringType?.DeclaringModule;
        var isMarkerDefinition = method.DeclaringType?.FullName == "Il2CppStudio.Native.NativeIntrinsics";
        if (!isMarkerDefinition && module is not null
            && module.TopLevelTypes.FirstOrDefault(t =>
                t.FullName == "Il2CppStudio.Native.NativeIntrinsics") is { } intrinsics
            && intrinsics.Methods.FirstOrDefault(m => m.Name == "Stmt") is { } stmt)
        {
            body.Instructions.Add(CilOpCodes.Ldstr, GapMarkerText);
            body.Instructions.Add(CilOpCodes.Call, stmt);
        }
        AddTypedDefaultReturn(body, method, module);
        body.Instructions.Add(CilOpCodes.Ret);
        method.CilMethodBody = body;
    }

    private static void AddTypedDefaultReturn(CilMethodBody body, MethodDefinition method, ModuleDefinition? module)
    {
        var returnType = method.Signature?.ReturnType;
        if (returnType is null) return;
        switch (returnType.ElementType)
        {
            case ElementType.Void:
                return;
            case ElementType.Boolean or ElementType.Char
                or ElementType.I1 or ElementType.U1 or ElementType.I2 or ElementType.U2
                or ElementType.I4 or ElementType.U4:
                body.Instructions.Add(CilOpCodes.Ldc_I4_0);
                return;
            case ElementType.I8 or ElementType.U8:
                body.Instructions.Add(CilOpCodes.Ldc_I8, 0L);
                return;
            case ElementType.R4:
                body.Instructions.Add(CilOpCodes.Ldc_R4, 0f);
                return;
            case ElementType.R8:
                body.Instructions.Add(CilOpCodes.Ldc_R8, 0d);
                return;
            case ElementType.String or ElementType.Class or ElementType.Object
                or ElementType.SzArray or ElementType.Array:
                body.Instructions.Add(CilOpCodes.Ldnull);
                return;
            case ElementType.Ptr or ElementType.FnPtr or ElementType.I or ElementType.U:
                body.Instructions.Add(CilOpCodes.Ldc_I4_0);
                body.Instructions.Add(CilOpCodes.Conv_I);
                return;
            case ElementType.ByRef when returnType is ByReferenceTypeSignature byRef:
                // ref T default: the existing AsRef marker hands over a managed
                // reference; without the marker type, ldnull is the honest residue.
                // The AsRef definition itself must not call itself.
                if (method.DeclaringType?.FullName != "Il2CppStudio.Native.NativeIntrinsics"
                    && module?.TopLevelTypes.FirstOrDefault(t =>
                        t.FullName == "Il2CppStudio.Native.NativeIntrinsics") is { } intrinsics
                    && intrinsics.Methods.FirstOrDefault(m => m.Name == "AsRef") is { } asRef)
                {
                    body.Instructions.Add(CilOpCodes.Ldnull);
                    body.Instructions.Add(CilOpCodes.Call,
                        new MethodSpecification(asRef, new GenericInstanceMethodSignature([byRef.BaseType])));
                }
                else
                {
                    body.Instructions.Add(CilOpCodes.Ldnull);
                }
                return;
            default:
                // Value types, generic parameters/instantiations, typed references:
                // default(T) via an initobj temp of the exact return type.
                var local = new CilLocalVariable(returnType);
                body.LocalVariables.Add(local);
                body.Instructions.Add(CilOpCodes.Ldloca, local);
                body.Instructions.Add(CilOpCodes.Initobj, Expr.TypeToken(returnType));
                body.Instructions.Add(CilOpCodes.Ldloc, local);
                return;
        }
    }

    private void AddGenericParameters(ModuleDefinition module, IList<GenericParameter> target, int containerIndex, bool skipConstraints = false)
    {
        if ((uint)containerIndex >= (uint)_md.GenericContainers.Length) return;
        var c = _md.GenericContainers[containerIndex];
        for (var i = 0; i < c.TypeArgc; i++)
        {
            var gp = _md.GenericParameters[c.GenericParameterStart + i];
            var gparam = new GenericParameter(_md.GetString(gp.NameIndex), (GenericParameterAttributes)gp.Flags);
            for (var ci = 0; ci < gp.ConstraintsCount && !skipConstraints; ci++)
            {
                var idx = gp.ConstraintsStart + ci;
                if ((uint)idx < (uint)_md.GenericParameterConstraints.Length
                    && ToTypeDefOrRef(module, _md.GenericParameterConstraints[idx]) is { } constraintType)
                    gparam.Constraints.Add(new GenericParameterConstraint(constraintType));
            }
            target.Add(gparam);
        }
    }

    private static readonly HashSet<string> SkippedAttributeTypes = new(StringComparer.Ordinal)
    {
        "System.Runtime.CompilerServices.CompilerGeneratedAttribute",
        "System.Runtime.CompilerServices.IteratorStateMachineAttribute",
        "System.Runtime.CompilerServices.AsyncStateMachineAttribute",
        "System.Runtime.CompilerServices.NullableAttribute",
        "System.Runtime.CompilerServices.NullableContextAttribute",
        "System.Runtime.CompilerServices.RefSafetyRulesAttribute",
        "System.Runtime.CompilerServices.IsReadOnlyAttribute",
        "System.Runtime.CompilerServices.IsByRefLikeAttribute",
        // Compiler guard added to ref structs by newer compilers. Keeping it makes every use of the type fail
        // (CS9041/CS0619) under the reference profiles the generated project targets, where it has no meaning.
        "System.Runtime.CompilerServices.CompilerFeatureRequiredAttribute",
        "System.Runtime.CompilerServices.ExtensionAttribute",
        "System.Diagnostics.DebuggerHiddenAttribute",
        "System.Diagnostics.DebuggerBrowsableAttribute",
        "System.Diagnostics.DebuggerStepThroughAttribute",
        "System.Diagnostics.DebuggerNonUserCodeAttribute",
        "System.Reflection.DefaultMemberAttribute",
        "Microsoft.CodeAnalysis.EmbeddedAttribute",
        "System.Runtime.InteropServices.OptionalAttribute",
        "System.Runtime.InteropServices.InAttribute",
        "System.Runtime.InteropServices.OutAttribute",
    };

    private TypeSignature SystemTypeSignature(ModuleDefinition module)
    {
        var image = ImageOfType(0);
        if (_sysTypeCache.TryGetValue((module, image), out var cached)) return cached;
        var f = module.CorLibTypeFactory;
        var tr = new TypeReference(module, f.CorLibScope, "System", "Type").ToTypeSignature(false);
        _sysTypeCache[(module, image)] = tr;
        return tr;
    }

    private readonly Dictionary<int, bool> _attrAllowMultipleCache = [];

    private bool IsAttributeAllowMultiple(int attrDeclTd)
    {
        if (_attrAllowMultipleCache.TryGetValue(attrDeclTd, out var cached))
            return cached;
        var allowMultiple = false;
        var attrImg = ImageOfType(attrDeclTd);
        var token = _md.TypeDefinitions[attrDeclTd].Token;
        if (attrImg >= 0 && token != 0 && _attrReader is not null)
        {
            try
            {
                var attrs = _attrReader.ReadForToken(attrImg, token);
                foreach (var da in attrs)
                {
                    if ((uint)da.CtorMethodIndex >= (uint)_md.Methods.Length) continue;
                    var usageTd = _md.Methods[da.CtorMethodIndex].DeclaringType;
                    if ((uint)usageTd >= (uint)_model.Types.Count) continue;
                    if (_model.Types[usageTd].FullName != "System.AttributeUsageAttribute") continue;
                    foreach (var na in da.NamedArgs)
                    {
                        if ((uint)na.DeclaringTypeDef >= (uint)_md.TypeDefinitions.Length) continue;
                        var owner = _md.TypeDefinitions[na.DeclaringTypeDef];
                        string? memberName = null;
                        if (na.IsField && (uint)na.MemberOffsetInType < owner.FieldCount)
                            memberName = _md.GetString(_md.Fields[owner.FieldStart + na.MemberOffsetInType].NameIndex);
                        else if (!na.IsField && (uint)na.MemberOffsetInType < owner.PropertyCount)
                            memberName = _md.GetString(_md.Properties[owner.PropertyStart + na.MemberOffsetInType].NameIndex);
                        if (memberName == "AllowMultiple" && na.Value.Value is bool b && b)
                        {
                            allowMultiple = true;
                            break;
                        }
                    }
                    if (allowMultiple) break;
                }
            }
            catch { /* malformed attribute blob is skipped */ }
        }
        _attrAllowMultipleCache[attrDeclTd] = allowMultiple;
        return allowMultiple;
    }

    private static void NormalizeOptionalParameters(ModuleDefinition module)
    {
        foreach (var top in module.TopLevelTypes)
            NormalizeTypeOptionalParameters(top);
    }

    private static void NormalizeTypeOptionalParameters(TypeDefinition td)
    {
        foreach (var m in td.Methods)
            NormalizeMethodOptionalParameters(m);
        foreach (var nested in td.NestedTypes)
            NormalizeTypeOptionalParameters(nested);
    }

    private static void NormalizeMethodOptionalParameters(MethodDefinition method)
    {
        var ps = method.ParameterDefinitions;
        var count = ps.Count;
        if (count == 0) return;

        var paramTypes = method.Signature?.ParameterTypes;
        var idx = count - 1;
        if (idx >= 0 && ps[idx].CustomAttributes.Any(a => a.Constructor?.DeclaringType?.FullName == "System.ParamArrayAttribute"))
            idx--;

        var seenRequired = false;
        for (; idx >= 0; idx--)
        {
            var p = ps[idx];
            var isByRef = paramTypes is not null && idx < paramTypes.Count && paramTypes[idx] is ByReferenceTypeSignature;
            var hasDefault = (p.Attributes & ParameterAttributes.HasDefault) != 0 && p.Constant is not null;
            if (isByRef || !hasDefault)
            {
                p.Attributes &= ~(ParameterAttributes.HasDefault | ParameterAttributes.Optional);
                p.Constant = null;
                seenRequired = true;
            }
            else if (seenRequired)
            {
                p.Attributes &= ~(ParameterAttributes.HasDefault | ParameterAttributes.Optional);
                p.Constant = null;
            }
        }
    }

    /// <summary>
    /// A struct whose fields include a <c>ref struct</c> (a span, or another such struct) is itself byref-like, and C#
    /// rejects such a field in an ordinary struct (CS8345). IL2CPP builds strip the attribute that recorded this, so it
    /// is re-derived from the fields a struct actually has; every consumer of the stub then sees a legal type.
    /// </summary>
    private void MarkByRefLike(ModuleDefinition module, TypeDefinition td)
    {
        if (IsByRefLike(td)) return;
        if (!td.Fields.Any(f => IsByRefLikeType(f.Signature?.FieldType))) return;
        var attrType = new TypeReference(module, module.CorLibTypeFactory.CorLibScope,
            "System.Runtime.CompilerServices", "IsByRefLikeAttribute");
        var ctor = new MemberReference(attrType, ".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void));
        td.CustomAttributes.Add(new CustomAttribute(ctor));
    }

    private static bool IsByRefLike(TypeDefinition td) =>
        td.CustomAttributes.Any(a => a.Constructor?.DeclaringType?.Name == "IsByRefLikeAttribute");

    /// <summary>Whether a signature denotes a type C# requires to live in a <c>ref struct</c>.</summary>
    internal static bool IsByRefLikeType(TypeSignature? sig) => sig switch
    {
        ByReferenceTypeSignature { BaseType: { } pointee } => IsByRefLikeType(pointee),
        GenericInstanceTypeSignature gi => IsByRefLikeName(gi.GenericType),
        TypeDefOrRefSignature { Type: ITypeDefOrRef tr } => IsByRefLikeName(tr),
        _ => false,
    };

    private static bool IsByRefLikeName(ITypeDefOrRef tr)
    {
        var name = tr.Name?.ToString();
        var ns = tr.Namespace?.ToString();
        if (ns == "System" && name is "Span`1" or "ReadOnlySpan`1" or "ArgIterator" or "TypedReference" or "RuntimeArgumentHandle")
            return true;
        return tr is TypeDefinition def && IsByRefLike(def);
    }

    private void AttachCustomAttributes(ModuleDefinition module, int imageIndex, List<(uint Token, IHasCustomAttribute Target)> targets)
    {
        if (targets.Count == 0) return;
        _attrReader ??= new CustomAttributeReader(_md, _reg);
        foreach (var (token, target) in targets)
        {
            IReadOnlyList<DecodedCustomAttribute> decoded;
            try { decoded = _attrReader.ReadForToken(imageIndex, token); }
            catch { continue; }
            if (decoded.Count == 0) continue;

            HashSet<string>? singleUseTypes = null;
            foreach (var da in decoded)
            {
                try
                {
                    if ((uint)da.CtorMethodIndex >= (uint)_md.Methods.Length) continue;
                    var attrDeclTd = _md.Methods[da.CtorMethodIndex].DeclaringType;
                    if ((uint)attrDeclTd >= (uint)_model.Types.Count) continue;
                    var attrTypeName = _model.Types[attrDeclTd].FullName;
                    // On an in parameter the compiler attribute is part of the C#
                    // signature. The In metadata flag alone also occurs on writable refs.
                    var readonlyParameter = attrTypeName == "System.Runtime.CompilerServices.IsReadOnlyAttribute"
                        && target is ParameterDefinition { IsIn: true, IsOut: false, Sequence: > 0, Method.Signature: { } signature } parameter
                        && parameter.Sequence <= signature.ParameterTypes.Count
                        && signature.ParameterTypes[parameter.Sequence - 1] is ByReferenceTypeSignature;
                    if (!readonlyParameter && SkippedAttributeTypes.Contains(attrTypeName)) continue;
                    // Compiler-compat guard obsolete: newer compilers mark ref structs obsolete with this text so
                    // older compilers reject them; keeping it makes any reconstructed use of the type an error.
                    if (attrTypeName == "System.ObsoleteAttribute"
                        && da.FixedArgs is [{ Value: string obsoleteMessage }, ..]
                        && obsoleteMessage.Contains("embedded references are not supported", StringComparison.Ordinal))
                        continue;

                    var allowMultiple = IsAttributeAllowMultiple(attrDeclTd);
                    if (!allowMultiple)
                    {
                        singleUseTypes ??= new HashSet<string>(StringComparer.Ordinal);
                        if (!singleUseTypes.Add(attrTypeName)) continue;
                    }

                    if (MethodRefFor(module, da.CtorMethodIndex) is not ICustomAttributeType ctor) continue;
                    var caSig = new CustomAttributeSignature();
                    var ok = true;
                    var ctorParams = _md.Methods[da.CtorMethodIndex];
                    if (da.FixedArgs.Count != ctorParams.ParameterCount) continue;

                    for (var ai = 0; ai < da.FixedArgs.Count; ai++)
                    {
                        var argSig = ToSig(module, _md.Parameters[ctorParams.ParameterStart + ai].TypeIndex);
                        if (ToCustomAttributeArg(module, da.FixedArgs[ai], argSig) is not { } caa)
                        {
                            ok = false;
                            break;
                        }
                        caSig.FixedArguments.Add(caa);
                    }
                    if (!ok) continue;

                    foreach (var na in da.NamedArgs)
                    {
                        if ((uint)na.DeclaringTypeDef >= (uint)_md.TypeDefinitions.Length) { ok = false; break; }
                        var owner = _md.TypeDefinitions[na.DeclaringTypeDef];
                        string? memberName = null;
                        TypeSignature? memberType = null;
                        if (na.IsField && (uint)na.MemberOffsetInType < owner.FieldCount)
                        {
                            var fd = _md.Fields[owner.FieldStart + na.MemberOffsetInType];
                            memberName = _md.GetString(fd.NameIndex);
                            memberType = ToSig(module, fd.TypeIndex);
                        }
                        else if (!na.IsField && (uint)na.MemberOffsetInType < owner.PropertyCount)
                        {
                            var pd = _md.Properties[owner.PropertyStart + na.MemberOffsetInType];
                            memberName = _md.GetString(pd.NameIndex);
                            var m = pd.Get >= 0 ? pd.Get : pd.Set;
                            if (m >= 0)
                            {
                                var propMethod = _md.Methods[owner.MethodStart + m];
                                memberType = pd.Get >= 0
                                    ? ToSig(module, propMethod.ReturnType)
                                    : (propMethod.ParameterCount > 0 ? ToSig(module, _md.Parameters[propMethod.ParameterStart + propMethod.ParameterCount - 1].TypeIndex) : null);
                            }
                        }
                        if (memberName is null || memberType is null) { ok = false; break; }
                        if (ToCustomAttributeArg(module, na.Value, memberType) is not { } ncVal) { ok = false; break; }
                        caSig.NamedArguments.Add(new CustomAttributeNamedArgument(
                            na.IsField ? CustomAttributeArgumentMemberType.Field : CustomAttributeArgumentMemberType.Property,
                            memberName, memberType, ncVal));
                    }
                    if (ok) target.CustomAttributes.Add(new CustomAttribute(ctor, caSig));
                }
                catch { /* malformed custom attribute is skipped */ }
            }
        }
    }

    private CustomAttributeArgument? ToCustomAttributeArg(ModuleDefinition module, DecodedAttrValue v, TypeSignature expectedType)
    {
        var f = module.CorLibTypeFactory;
        var built = ToTypedCustomAttributeArg(module, v, expectedType, f);
        if (built is null)
            return null;

        CustomAttributeArgument result;
        if (expectedType.ElementType == ElementType.Object && built.ArgumentType.ElementType != ElementType.Object)
        {
            object? boxedVal = built.ArgumentType is SzArrayTypeSignature
                ? (built.IsNullArray ? null : built.Elements)
                : built.Element;
            result = new CustomAttributeArgument(f.Object, new BoxedArgument(built.ArgumentType, boxedVal));
        }
        else
        {
            result = built;
        }

        if (result.ArgumentType.ElementType == ElementType.Object && result.Element is not null and not BoxedArgument)
            return null;
        if (result.ArgumentType is SzArrayTypeSignature sz && sz.BaseType.ElementType == ElementType.Object)
        {
            foreach (var el in result.Elements)
            {
                if (el is not null and not BoxedArgument)
                    return null;
            }
        }
        return result;
    }

    private CustomAttributeArgument? ToTypedCustomAttributeArg(
        ModuleDefinition module,
        DecodedAttrValue v,
        TypeSignature expectedType,
        CorLibTypeFactory f)
    {
        if (v.TypeCode == Il2CppTypeEnum.SzArray)
        {
            var elemType = expectedType is SzArrayTypeSignature sz
                ? sz.BaseType
                : PrimitiveSigOrFallback(f, v.ArrayElementTypeCode, v.ArrayElementTypeIndex is >= 0 ? ToSig(module, v.ArrayElementTypeIndex) : f.Object);
            var arrType = elemType.MakeSzArrayType();
            if (v.Value is not DecodedAttrValue[] items)
                return new CustomAttributeArgument(arrType) { IsNullArray = true };
            var elems = new object?[items.Length];
            for (var i = 0; i < items.Length; i++)
            {
                if (ToCustomAttributeArg(module, items[i], elemType) is not { } elemArg) return null;
                elems[i] = elemArg.Element;
            }
            return new CustomAttributeArgument(arrType, (IEnumerable<object?>)elems);
        }
        if (v.TypeCode == Il2CppTypeEnum.Il2CppTypeIndex)
        {
            var sysType = SystemTypeSignature(module);
            if (v.TypeIndex < 0) return new CustomAttributeArgument(sysType, (object?)null);
            return new CustomAttributeArgument(sysType, ToSig(module, v.TypeIndex));
        }
        if (v.TypeCode == Il2CppTypeEnum.Enum)
        {
            var enumSig = v.TypeIndex >= 0 ? ToSig(module, v.TypeIndex) : expectedType;
            if (enumSig.ElementType == ElementType.Object && expectedType.ElementType != ElementType.Object)
                enumSig = expectedType;
            if (enumSig.ElementType == ElementType.Object)
                return null;
            var tdIdx = v.TypeIndex >= 0 ? TypeDefOfTypeIndex(v.TypeIndex) : -1;
            if ((uint)tdIdx < (uint)_md.TypeDefinitions.Length)
            {
                if (!_md.TypeDefinitions[tdIdx].IsEnum) return null;
                // The PE writer must resolve the enum definition at write time; a
                // cross-stub enum it cannot resolve fails the whole module write.
                // Drop the attribute here instead (attach-time validation).
                if (enumSig is TypeDefOrRefSignature { Type: TypeReference extRef } && extRef.Scope is AssemblyReference extScope
                    && !string.Equals(extScope.Name?.Value, module.Assembly?.Name?.Value, StringComparison.OrdinalIgnoreCase)
                    && ((ITypeDescriptor)enumSig).Resolve(module.RuntimeContext, out _) != ResolutionStatus.Success)
                    return null;
                return new CustomAttributeArgument(enumSig, v.Value);
            }

            if (expectedType is TypeDefOrRefSignature trs)
            {
                _typeByFullName ??= _model.Types.GroupBy(x => x.FullName).ToDictionary(g => g.Key, g => g.First().Index, StringComparer.Ordinal);
                if (_typeByFullName.TryGetValue(trs.FullName.Replace('/', '+'), out var expTd))
                    return _md.TypeDefinitions[expTd].IsEnum ? new CustomAttributeArgument(enumSig, v.Value) : null;
            }
            return ((ITypeDescriptor)enumSig).Resolve(module.RuntimeContext, out var enumDef) == ResolutionStatus.Success && enumDef is { IsEnum: true }
                ? new CustomAttributeArgument(enumSig, v.Value)
                : null;
        }
        if (v.Value is null)
        {
            if (expectedType.ElementType == ElementType.Object)
                return new CustomAttributeArgument(f.Object, (object?)null);
            if (expectedType.ElementType == ElementType.String || expectedType.IsTypeOf("System", "Type"))
                return new CustomAttributeArgument(expectedType, (object?)null);
            if (expectedType is SzArrayTypeSignature)
                return new CustomAttributeArgument(expectedType) { IsNullArray = true };
            return null;
        }
        var primSig = PrimitiveSigOrFallback(f, v.TypeCode, expectedType);
        return new CustomAttributeArgument(primSig, v.Value);
    }

    private static TypeSignature PrimitiveSigOrFallback(CorLibTypeFactory f, Il2CppTypeEnum code, TypeSignature fallback) => code switch
    {
        Il2CppTypeEnum.Boolean => f.Boolean,
        Il2CppTypeEnum.Char => f.Char,
        Il2CppTypeEnum.I1 => f.SByte,
        Il2CppTypeEnum.U1 => f.Byte,
        Il2CppTypeEnum.I2 => f.Int16,
        Il2CppTypeEnum.U2 => f.UInt16,
        Il2CppTypeEnum.I4 => f.Int32,
        Il2CppTypeEnum.U4 => f.UInt32,
        Il2CppTypeEnum.I8 => f.Int64,
        Il2CppTypeEnum.U8 => f.UInt64,
        Il2CppTypeEnum.R4 => f.Single,
        Il2CppTypeEnum.R8 => f.Double,
        Il2CppTypeEnum.String => f.String,
        _ => fallback,
    };

    internal static NativeIntrinsics CreateIntrinsics(ModuleDefinition module)
    {
        var f = module.CorLibTypeFactory;
        var type = new TypeDefinition("Il2CppStudio.Native", "NativeIntrinsics",
            TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.Class | TypeAttributes.BeforeFieldInit, f.Object.Type);
        module.TopLevelTypes.Add(type);
        MethodDefinition Make(string name, TypeSignature ret, params TypeSignature[] ps)
        {
            var m = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig, MethodSignature.CreateStatic(ret, ps));
            for (var i = 0; i < ps.Length; i++) m.ParameterDefinitions.Add(new ParameterDefinition((ushort)(i + 1), i == 0 ? "native" : $"arg{i}", 0));
            type.Methods.Add(m);
            // After adding: placeholder logic must see the declaring type/module
            // to recognise marker definitions and give them a bare typed default.
            SetPlaceholderBody(m);
            return m;
        }
        var asm = Make("Asm", f.Int64, f.String);
        var stmt = Make("Stmt", f.Void, f.String);
        var call = Make("CallNative", f.Int64, f.String, f.Int64, f.Int64, f.Int64, f.Int64);
        var reinterpret = new MethodDefinition("Reinterpret", MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig,
            MethodSignature.CreateStatic(new GenericParameterSignature(GenericParameterType.Method, 0), 1, [f.Object]));
        // Ref-struct type arguments (ByReference<T> carriers) require the allows-ref-struct
        // anti-constraint, or every such use is CS9244 (same precedent as Unsafe.As).
        reinterpret.GenericParameters.Add(new GenericParameter("T") { HasAllowByRefLike = true });
        reinterpret.ParameterDefinitions.Add(new ParameterDefinition(1, "value", 0));
        type.Methods.Add(reinterpret);
        SetPlaceholderBody(reinterpret);
        // ref T AsRef<T>(object): the same reinterpretation, but handed over as a managed reference. A reference type
        // argument is not expressible in C#, so a byref reinterpretation is emitted through this helper instead.
        var asRef = new MethodDefinition("AsRef", MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig,
            MethodSignature.CreateStatic(new ByReferenceTypeSignature(new GenericParameterSignature(GenericParameterType.Method, 0)), 1, [f.Object]));
        asRef.GenericParameters.Add(new GenericParameter("T") { HasAllowByRefLike = true });
        asRef.ParameterDefinitions.Add(new ParameterDefinition(1, "value", 0));
        type.Methods.Add(asRef);
        SetPlaceholderBody(asRef);
        return new NativeIntrinsics { Type = type, Asm = asm, Stmt = stmt, CallNative = call, Reinterpret = reinterpret, AsRef = asRef };
    }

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
        var ifaces = Enumerable.Range(0, def.InterfacesCount).Select(i => _byvalToTypeDef.GetValueOrDefault(_md.Interfaces[def.InterfacesStart + i], -1))
            .Where(i => i >= 0 && _md.TypeDefinitions[i].GenericContainerIndex < 0).ToList();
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
                var hit = Enumerable.Range(it.MethodStart, it.MethodCount).Any(k => k < _md.Methods.Length
                    && _md.GetString(_md.Methods[k].NameIndex) == name && _md.Methods[k].ParameterCount == md.ParameterCount);
                if (!hit || TypeRefFor(module, ii) is not { } ifaceRef) continue;
                td.MethodImplementations.Add(new MethodImplementation(new MemberReference(ifaceRef, name, body.Signature), body));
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

    // ------------------------------------------------------------------ member references

    private readonly Dictionary<(ModuleDefinition, int, int), IMethodDescriptor> _methodRefCache = [];
    private readonly Dictionary<(ModuleDefinition, int), IFieldDescriptor> _fieldRefCache = [];

    /// <summary>
    /// A method usable from <paramref name="ctx"/>: the definition itself, a MemberReference into another
    /// stub, and for generic instantiations (<paramref name="specIndex"/> ≥ 0) a TypeSpec parent and/or MethodSpec.
    /// </summary>
    public IMethodDescriptor? MethodRefFor(ModuleDefinition ctx, int methodIndex, int specIndex = -1)
    {
        lock (_gate)
        {
            if (_methodRefCache.TryGetValue((ctx, methodIndex, specIndex), out var cached)) return cached;
            var md = _md.Methods[methodIndex];
            var image = ImageOfType(md.DeclaringType);
            if (image < 0) return null;
            var defModule = _modules[image]?.Module ?? BuildModuleUnlocked(image);
            var def = _methodDefs[methodIndex];
            if (def is null) return null;

            Il2CppGenericInstRecord? classInst = null, methodInst = null;
            if (specIndex >= 0 && _reg is not null && (uint)specIndex < (uint)_reg.MethodSpecs.Count)
            {
                var spec = _reg.MethodSpecs[specIndex];
                if (spec.ClassInstIndex >= 0 && spec.ClassInstIndex < _reg.GenericInstVas.Count) classInst = _reg.ReadGenericInst(_reg.GenericInstVas[spec.ClassInstIndex]);
                if (spec.MethodInstIndex >= 0 && spec.MethodInstIndex < _reg.GenericInstVas.Count) methodInst = _reg.ReadGenericInst(_reg.GenericInstVas[spec.MethodInstIndex]);
            }

            TypeSignature[]? FallbackGenericArgs(int containerIdx)
            {
                if ((uint)containerIdx >= (uint)_md.GenericContainers.Length) return null;
                var gc = _md.GenericContainers[containerIdx];
                if (gc.TypeArgc <= 0) return null;
                var arr = new TypeSignature[gc.TypeArgc];
                for (var i = 0; i < gc.TypeArgc; i++)
                {
                    var gp = _md.GenericParameters[gc.GenericParameterStart + i];
                    arr[i] = (gp.Flags & 0x0008) != 0 ? ctx.CorLibTypeFactory.Int32 : ctx.CorLibTypeFactory.Object;
                }
                return arr;
            }

            var declDef = _md.TypeDefinitions[md.DeclaringType];
            IReadOnlyList<TypeSignature>? fallbackClassArgs = classInst is null ? FallbackGenericArgs(declDef.GenericContainerIndex) : null;

            IMethodDefOrRef baseMethod;
            if (classInst is not null && IsSelfInstantiation(md.DeclaringType, classInst)) classInst = null;
            if (defModule == ctx && classInst is null) baseMethod = def;
            else
            {
                // A call IL2CPP recorded without a generic instance still targets the member of the generic definition:
                // the signature's !N parameters are then in scope of the declaring type (ECMA-335 II.9.8), so the reference
                // must name the open type. Substituting a synthetic object instantiation instead would hand ILSpy a
                // concrete overload that the arguments do not convert to.
                IMemberRefParent parent;
                var typeRef = TypeRefFor(ctx, md.DeclaringType)!;
                if (classInst is not null)
                    parent = new TypeSpecification(new GenericInstanceTypeSignature(typeRef, IsValueType(md.DeclaringType),
                        classInst.TypeArgVas.Select(v => ToSig(ctx, _reg!.GetTypeAt(v)))));
                else parent = (IMemberRefParent)typeRef;
                baseMethod = new MemberReference(parent, def.Name, RebuildSignature(ctx, methodIndex));
            }

            IReadOnlyList<TypeSignature>? fallbackMethodArgs = methodInst is null ? FallbackGenericArgs(md.GenericContainerIndex) : null;

            IMethodDescriptor result = methodInst is not null
                ? new MethodSpecification(baseMethod, new GenericInstanceMethodSignature(methodInst.TypeArgVas.Select(v => ToSig(ctx, _reg!.GetTypeAt(v)))))
                : fallbackMethodArgs is not null
                    ? new MethodSpecification(baseMethod, new GenericInstanceMethodSignature(fallbackMethodArgs))
                    : baseMethod;
            _methodRefCache[(ctx, methodIndex, specIndex)] = result;
            return result;
        }
    }

    /// <summary>
    /// True when an instantiation only names the declaring type's own parameters, in order (<c>List&lt;!0&gt;</c> for
    /// <c>List&lt;T&gt;</c>). IL2CPP records those where it shares one body between instantiations, and the instantiation
    /// carries no information the receiver does not: written as a MemberReference parent it would be read in the
    /// caller's scope (<c>!0</c> becomes the caller's first parameter), so the member is named through the open type
    /// instead and the receiver's type does the substitution (ECMA-335 II.9.8).
    /// </summary>
    private bool IsSelfInstantiation(int declaringTypeDef, Il2CppGenericInstRecord inst)
    {
        if (_reg is null || (uint)declaringTypeDef >= (uint)_md.TypeDefinitions.Length) return false;
        var container = _md.TypeDefinitions[declaringTypeDef].GenericContainerIndex;
        if ((uint)container >= (uint)_md.GenericContainers.Length) return false;
        var gc = _md.GenericContainers[container];
        if (gc.TypeArgc <= 0 || gc.TypeArgc != inst.TypeArgVas.Count) return false;
        for (var i = 0; i < gc.TypeArgc; i++)
        {
            var arg = _reg.GetTypeAt(inst.TypeArgVas[i]);
            if (arg.Type is not (Il2CppTypeEnum.Var or Il2CppTypeEnum.MVar)) return false;
            if (arg.GenericParameterIndex != gc.GenericParameterStart + i) return false;
        }
        return true;
    }

    // Explicit-implementation names embed full type names ("...IEnumerator<System.Object>.Current");
    // printed verbatim, a nested type argument like System.Object can resolve against an enclosing
    // namespace that shadows the System segment (CS0234). Primitive names become keywords, which
    // always bind to the corlib types.
    internal static string ExplicitImplKeywordName(string name)
    {
        if (!name.Contains('<')) return name;
        foreach (var (full, keyword) in PrimitiveTypeKeywords)
            name = name.Replace("<" + full + ">", "<" + keyword + ">")
                       .Replace("," + full + ">", "," + keyword + ">")
                       .Replace("<" + full + ",", "<" + keyword + ",")
                       .Replace("," + full + ",", "," + keyword + ",");
        return name;
    }

    private static readonly (string Full, string Keyword)[] PrimitiveTypeKeywords =
    [
        ("System.Object", "object"), ("System.String", "string"), ("System.Boolean", "bool"),
        ("System.Int32", "int"), ("System.UInt32", "uint"), ("System.Int64", "long"), ("System.UInt64", "ulong"),
        ("System.Int16", "short"), ("System.UInt16", "ushort"), ("System.Byte", "byte"), ("System.SByte", "sbyte"),
        ("System.Single", "float"), ("System.Double", "double"), ("System.Char", "char"), ("System.Decimal", "decimal"),
    ];

    // Keep definitions and cross-module member references consistent when a native
    // operator's byref operand or return is exposed as a C# value.
    private TypeSignature OperatorValueType(Il2CppMethodDefinition md, TypeSignature type) =>
        type is ByReferenceTypeSignature byRef && (md.Flags & (ushort)MethodAttributes.Static) != 0
            && _md.GetString(md.NameIndex).StartsWith("op_", StringComparison.Ordinal) ? byRef.BaseType : type;

    private ModuleDefinition BuildModuleUnlocked(int image) => (_modules[image] = BuildModule(image)).Module;

    /// <summary>Method signature (with generic parameters unsubstituted) expressed in <paramref name="ctx"/>.</summary>
    public MethodSignature RebuildSignature(ModuleDefinition ctx, int methodIndex)
    {
        var md = _md.Methods[methodIndex];
        var ret = OperatorValueType(md, ToSig(ctx, md.ReturnType));
        var ps = Enumerable.Range(0, md.ParameterCount).Select(p => OperatorValueType(md, ToSig(ctx, _md.Parameters[md.ParameterStart + p].TypeIndex))).ToList();
        var gc = (uint)md.GenericContainerIndex < (uint)_md.GenericContainers.Length ? _md.GenericContainers[md.GenericContainerIndex].TypeArgc : 0;
        return (md.Flags & 0x10) != 0 ? MethodSignature.CreateStatic(ret, gc, ps) : MethodSignature.CreateInstance(ret, gc, ps);
    }

    public IFieldDescriptor? FieldRefFor(ModuleDefinition ctx, int fieldIndex, int declaringTypeDef)
    {
        lock (_gate)
        {
            if (_fieldRefCache.TryGetValue((ctx, fieldIndex), out var cached)) return cached;
            var image = ImageOfType(declaringTypeDef);
            if (image < 0) return null;
            if (_modules[image] is null) BuildModuleUnlocked(image);
            var def = _fieldDefs[fieldIndex];
            if (def is null) return null;
            IFieldDescriptor result = def.DeclaringModule == ctx
                ? def
                : new MemberReference((IMemberRefParent)TypeRefFor(ctx, declaringTypeDef)!, def.Name,
                    new FieldSignature(ToSig(ctx, _md.Fields[fieldIndex].TypeIndex)));
            _fieldRefCache[(ctx, fieldIndex)] = result;
            return result;
        }
    }

    // ------------------------------------------------------------------ writing

    private readonly ConcurrentDictionary<int, int> _lastWriteSizes = new();

    /// <summary>Serializes a stub module to a PE image in memory. Errors are reported, never thrown.</summary>
    public byte[]? Write(StubModule stub)
    {
        lock (stub)
        // Serialization resolves assembly references, which builds other stub modules under _gate. AsmResolver
        // takes its own runtime-context lock in the opposite order there, so concurrent serialize+build could
        // deadlock; holding _gate makes building and serializing mutually exclusive.
        lock (_gate)
        {
            var bag = new DiagnosticBag();
            try
            {
                var initialCap = _lastWriteSizes.GetValueOrDefault(stub.ImageIndex, 64 * 1024);
                using var ms = new MemoryStream(initialCap);
                stub.Module.Write(ms, new ManagedPEImageBuilder(new DotNetDirectoryFactory(MetadataBuilderFlags.NoMemberSignatureVerification), bag));
                foreach (var ex in bag.Exceptions.Take(20))
                    _sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.LiftFailed, $"{stub.AssemblyName}: {ex.Message}", new() { AssemblyName = stub.AssemblyName });
                var bytes = ms.ToArray();
                _lastWriteSizes[stub.ImageIndex] = bytes.Length + 16 * 1024;
                return bytes;
            }
            catch (Exception ex)
            {
                _sink.Error(DiagnosticCategory.Lifting, DiagnosticCodes.LiftFailed, $"Writing stub '{stub.AssemblyName}' failed: {ex.Message}", new() { AssemblyName = stub.AssemblyName }, ex);
                return null;
            }
        }
    }
}
