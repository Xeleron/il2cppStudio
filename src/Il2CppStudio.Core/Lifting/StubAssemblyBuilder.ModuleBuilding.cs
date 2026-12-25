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

}
