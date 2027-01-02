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
            // Renamed parameters of a nested generic type must not shadow
            // renamed parameters of a generic enclosing type.
            var genericAncestors = 0;
            for (var owner = tm.DeclaringType; owner is not null; owner = owner.DeclaringType)
                if (owner.GenericParameters.Count > 0) genericAncestors++;
            AddGenericParameters(module, td.GenericParameters, def.GenericContainerIndex,
                renamePrefix: (char)('T' + Math.Min(genericAncestors, 5)));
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
        if (asmName == _corlibName)
            EnsureCompilerBclMembers(module, HasDefaultInterfaceImplementations());
        // Accessibility is a declaration property of the stub itself: a public/protected member whose
        // signature names a private nested type would be CS0050/CS0052 after ILSpy prints it. Widen
        // here so the decompilation tree never has to recover it from printed C# type names.
        PropagateSignatureConstraints(module);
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

    private bool? _hasDefaultInterfaceImplementations;

    /// <summary>
    /// True when any interface in the model carries a non-abstract method: the
    /// binary itself then proves the runtime executes default interface
    /// implementations, so the corlib stub may declare that capability (see
    /// <see cref="EnsureCompilerBclMembers"/>). Without such proof nothing is
    /// declared and a default implementation in the output stays an honest
    /// CS8701 instead of a capability invented for the reference set.
    /// </summary>
    private bool HasDefaultInterfaceImplementations()
    {
        if (_hasDefaultInterfaceImplementations is { } cached) return cached;
        var found = false;
        for (var t = 0; t < _md.TypeDefinitions.Length && !found; t++)
        {
            var def = _md.TypeDefinitions[t];
            if (!def.IsInterface) continue;
            for (var m = def.MethodStart; m < def.MethodStart + def.MethodCount; m++)
            {
                if ((uint)m >= (uint)_md.Methods.Length) break;
                var method = _md.Methods[m];
                // MethodAttributes.Abstract; a static constructor on an
                // interface needs no default-implementation support.
                if ((method.Flags & 0x0400) != 0) continue;
                var name = _md.GetString(method.NameIndex);
                if (name is ".ctor" or ".cctor") continue;
                found = true;
                break;
            }
        }
        _hasDefaultInterfaceImplementations = found;
        return found;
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
    /// When the model proves default interface implementations exist,
    /// <c>RuntimeFeature.DefaultImplementationsOfInterfaces</c> is restored the
    /// same way: csc reads that marker off the corlib to decide whether the
    /// target runtime supports them, and without it every default
    /// implementation is a declaration-phase CS8701 that masks all body
    /// diagnostics in the exported project and in validation.
    /// The interop layout types (<c>StructLayoutAttribute</c>,
    /// <c>LayoutKind</c>, <c>CharSet</c>, <c>FieldOffsetAttribute</c>) are
    /// restored the same way: explicit-layout types print
    /// <c>[StructLayout(LayoutKind.Explicit)]</c> beside their
    /// <c>[FieldOffset]</c> members, and without the attribute types in the
    /// corlib stub every such declaration is CS0246 plus CS0636, again
    /// masking all body diagnostics. A few exact-shape BCL methods that
    /// reconstructed bodies name (<c>BitConverter</c> bit conversions,
    /// <c>Math.Truncate</c>) are restored on their existing stub types.
    /// </summary>
    internal static void EnsureCompilerBclMembers(
        ModuleDefinition module, bool declareDefaultInterfaceImplementations = false)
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

        if (declareDefaultInterfaceImplementations)
        {
            var feature = Find("RuntimeFeature");
            if (feature is null)
            {
                feature = new TypeDefinition(ns, "RuntimeFeature",
                    TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed)
                {
                    BaseType = module.CorLibTypeFactory.CorLibScope
                        .CreateTypeReference("System", "Object"),
                };
                module.TopLevelTypes.Add(feature);
            }
            else
            {
                // csc only honours the marker on the public static BCL shape;
                // a stripped stub copy may have lost either property.
                feature.Attributes = (feature.Attributes & ~TypeAttributes.VisibilityMask)
                    | TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed;
            }
            if (!feature.Fields.Any(f => f.Name == "DefaultImplementationsOfInterfaces"))
            {
                feature.Fields.Add(new FieldDefinition("DefaultImplementationsOfInterfaces",
                    FieldAttributes.Public | FieldAttributes.Static
                    | FieldAttributes.Literal | FieldAttributes.HasDefault,
                    new FieldSignature(module.CorLibTypeFactory.String))
                {
                    Constant = AsmResolver.DotNet.Constant.FromValue(
                        "DefaultImplementationsOfInterfaces"),
                });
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

        EnsureInteropLayoutTypes(module);
        EnsureAttributeUsageTypes(module);
        EnsureInternalsVisibleToAttribute(module);
        EnsureUnsafeType(module);
        EnsureStrippedBclMethods(module);
    }

    /// <summary>
    /// Restores the exact BCL shapes of the interop layout types on the
    /// corlib stub when the model lacks them. csc recognises
    /// <c>StructLayoutAttribute</c> by full name in the corlib: with the
    /// type present, <c>[StructLayout(LayoutKind.Explicit)]</c> beside
    /// <c>[FieldOffset]</c> members binds and the explicit layout the
    /// offsets describe is legal instead of CS0246/CS0636.
    /// </summary>
    private static void EnsureInteropLayoutTypes(ModuleDefinition module)
    {
        const string ns = "System.Runtime.InteropServices";
        TypeDefinition? Find(string name) => module.TopLevelTypes.FirstOrDefault(
            t => t.Namespace == ns && t.Name == name);
        var f = module.CorLibTypeFactory;

        TypeDefinition EnsureEnum(string name, (string Name, int Value)[] values)
        {
            var existing = Find(name);
            if (existing is not null) return existing;
            var definition = new TypeDefinition(ns, name,
                TypeAttributes.Public | TypeAttributes.Sealed)
            {
                BaseType = f.CorLibScope.CreateTypeReference("System", "Enum"),
            };
            definition.Fields.Add(new FieldDefinition("value__",
                FieldAttributes.Public | FieldAttributes.SpecialName,
                new FieldSignature(f.Int32)));
            foreach (var (valueName, value) in values)
            {
                definition.Fields.Add(new FieldDefinition(valueName,
                    FieldAttributes.Public | FieldAttributes.Static
                    | FieldAttributes.Literal | FieldAttributes.HasDefault,
                    new FieldSignature(definition.ToTypeSignature()))
                { Constant = AsmResolver.DotNet.Constant.FromValue(value) });
            }
            module.TopLevelTypes.Add(definition);
            return definition;
        }

        var layoutKind = EnsureEnum("LayoutKind",
            [("Sequential", 0), ("Explicit", 2), ("Auto", 3)]);
        var charSet = EnsureEnum("CharSet",
            [("None", 1), ("Ansi", 2), ("Unicode", 3), ("Auto", 4)]);

        if (Find("StructLayoutAttribute") is null)
        {
            var attribute = new TypeDefinition(ns, "StructLayoutAttribute",
                TypeAttributes.Public | TypeAttributes.Sealed)
            {
                BaseType = f.CorLibScope.CreateTypeReference("System", "Attribute"),
            };
            var ctor = new MethodDefinition(".ctor",
                MethodAttributes.Public | MethodAttributes.HideBySig
                | MethodAttributes.SpecialName,
                MethodSignature.CreateInstance(
                    f.Void, [layoutKind.ToTypeSignature()]));
            SetPlaceholderBody(ctor);
            attribute.Methods.Add(ctor);
            attribute.Fields.Add(new FieldDefinition("Value",
                FieldAttributes.Public | FieldAttributes.InitOnly,
                new FieldSignature(layoutKind.ToTypeSignature())));
            attribute.Fields.Add(new FieldDefinition("Pack",
                FieldAttributes.Public, new FieldSignature(f.Int32)));
            attribute.Fields.Add(new FieldDefinition("Size",
                FieldAttributes.Public, new FieldSignature(f.Int32)));
            attribute.Fields.Add(new FieldDefinition("CharSet",
                FieldAttributes.Public,
                new FieldSignature(charSet.ToTypeSignature())));
            module.TopLevelTypes.Add(attribute);
        }

        if (Find("FieldOffsetAttribute") is null)
        {
            var attribute = new TypeDefinition(ns, "FieldOffsetAttribute",
                TypeAttributes.Public | TypeAttributes.Sealed)
            {
                BaseType = f.CorLibScope.CreateTypeReference("System", "Attribute"),
            };
            var ctor = new MethodDefinition(".ctor",
                MethodAttributes.Public | MethodAttributes.HideBySig
                | MethodAttributes.SpecialName,
                MethodSignature.CreateInstance(f.Void, [f.Int32]));
            SetPlaceholderBody(ctor);
            attribute.Methods.Add(ctor);
            attribute.Fields.Add(new FieldDefinition("Value",
                FieldAttributes.Public | FieldAttributes.InitOnly,
                new FieldSignature(f.Int32)));
            module.TopLevelTypes.Add(attribute);
        }
    }

    /// <summary>
    /// Restores <c>AttributeUsageAttribute</c>/<c>AttributeTargets</c> on the
    /// corlib stub when the model lacks them: csc requires the type to bind
    /// any attribute application at all (CS0656), including the layout
    /// attributes restored above.
    /// </summary>
    private static void EnsureAttributeUsageTypes(ModuleDefinition module)
    {
        var f = module.CorLibTypeFactory;
        TypeDefinition? Find(string name) => module.TopLevelTypes.FirstOrDefault(
            t => t.Namespace == "System" && t.Name == name);

        var targets = Find("AttributeTargets");
        if (targets is null)
        {
            targets = new TypeDefinition("System", "AttributeTargets",
                TypeAttributes.Public | TypeAttributes.Sealed)
            {
                BaseType = f.CorLibScope.CreateTypeReference("System", "Enum"),
            };
            targets.Fields.Add(new FieldDefinition("value__",
                FieldAttributes.Public | FieldAttributes.SpecialName,
                new FieldSignature(f.Int32)));
            (string Name, int Value)[] values =
            [
                ("Assembly", 1), ("Module", 2), ("Class", 4), ("Struct", 8),
                ("Enum", 16), ("Constructor", 32), ("Method", 64),
                ("Property", 128), ("Field", 256), ("Event", 512),
                ("Interface", 1024), ("Parameter", 2048), ("Delegate", 4096),
                ("ReturnValue", 8192), ("GenericParameter", 16384),
                ("All", 32767),
            ];
            foreach (var (name, value) in values)
            {
                targets.Fields.Add(new FieldDefinition(name,
                    FieldAttributes.Public | FieldAttributes.Static
                    | FieldAttributes.Literal | FieldAttributes.HasDefault,
                    new FieldSignature(targets.ToTypeSignature()))
                { Constant = AsmResolver.DotNet.Constant.FromValue(value) });
            }
            module.TopLevelTypes.Add(targets);
        }

        if (Find("AttributeUsageAttribute") is not null) return;
        var usage = new TypeDefinition("System", "AttributeUsageAttribute",
            TypeAttributes.Public | TypeAttributes.Sealed)
        {
            BaseType = f.CorLibScope.CreateTypeReference("System", "Attribute"),
        };
        var ctor = new MethodDefinition(".ctor",
            MethodAttributes.Public | MethodAttributes.HideBySig
            | MethodAttributes.SpecialName,
            MethodSignature.CreateInstance(f.Void, [targets.ToTypeSignature()]));
        usage.Methods.Add(ctor);
        SetPlaceholderBody(ctor);
        foreach (var propertyName in new[] { "AllowMultiple", "Inherited" })
        {
            var getter = new MethodDefinition("get_" + propertyName,
                MethodAttributes.Public | MethodAttributes.HideBySig
                | MethodAttributes.SpecialName,
                MethodSignature.CreateInstance(f.Boolean));
            usage.Methods.Add(getter);
            SetPlaceholderBody(getter);
            var setter = new MethodDefinition("set_" + propertyName,
                MethodAttributes.Public | MethodAttributes.HideBySig
                | MethodAttributes.SpecialName,
                MethodSignature.CreateInstance(f.Void, [f.Boolean]));
            usage.Methods.Add(setter);
            SetPlaceholderBody(setter);
            var property = new PropertyDefinition(propertyName,
                PropertyAttributes.None,
                PropertySignature.CreateInstance(f.Boolean, []));
            property.Semantics.Add(new MethodSemantics(getter, MethodSemanticsAttributes.Getter));
            property.Semantics.Add(new MethodSemantics(setter, MethodSemanticsAttributes.Setter));
            usage.Properties.Add(property);
        }
        module.TopLevelTypes.Add(usage);
    }

    /// <summary>
    /// Restores the exact BCL shape of <c>InternalsVisibleToAttribute</c> on
    /// the corlib stub, including its
    /// <c>[AttributeUsage(AttributeTargets.Assembly, AllowMultiple = true)]</c>.
    /// Exported projects grant internals access to every referencing
    /// project, so a stub copy whose usage was stripped (the default is
    /// single-use) makes the second grant a CS0579 duplicate-attribute
    /// error in the dependency, masking every body diagnostic behind it.
    /// An existing usage recorded in metadata is left untouched.
    /// </summary>
    private static void EnsureInternalsVisibleToAttribute(ModuleDefinition module)
    {
        const string ns = "System.Runtime.CompilerServices";
        var f = module.CorLibTypeFactory;
        var attribute = module.TopLevelTypes.FirstOrDefault(
            t => t.Namespace == ns && t.Name == "InternalsVisibleToAttribute");
        if (attribute is null)
        {
            attribute = new TypeDefinition(ns, "InternalsVisibleToAttribute",
                TypeAttributes.Public | TypeAttributes.Sealed)
            {
                BaseType = f.CorLibScope.CreateTypeReference("System", "Attribute"),
            };
            var ctor = new MethodDefinition(".ctor",
                MethodAttributes.Public | MethodAttributes.HideBySig
                | MethodAttributes.SpecialName,
                MethodSignature.CreateInstance(f.Void, [f.String]));
            attribute.Methods.Add(ctor);
            SetPlaceholderBody(ctor);
            var getter = new MethodDefinition("get_FriendAssemblyName",
                MethodAttributes.Public | MethodAttributes.HideBySig
                | MethodAttributes.SpecialName,
                MethodSignature.CreateInstance(f.String));
            attribute.Methods.Add(getter);
            SetPlaceholderBody(getter);
            var property = new PropertyDefinition("FriendAssemblyName",
                PropertyAttributes.None,
                PropertySignature.CreateInstance(f.String, []));
            property.Semantics.Add(new MethodSemantics(getter, MethodSemanticsAttributes.Getter));
            attribute.Properties.Add(property);
            module.TopLevelTypes.Add(attribute);
        }
        if (attribute.CustomAttributes.Any(a =>
                a.Constructor?.DeclaringType?.FullName == "System.AttributeUsageAttribute"))
            return;
        var usage = module.TopLevelTypes.FirstOrDefault(
            t => t.Namespace == "System" && t.Name == "AttributeUsageAttribute");
        var targets = module.TopLevelTypes.FirstOrDefault(
            t => t.Namespace == "System" && t.Name == "AttributeTargets");
        var usageCtor = usage?.Methods.FirstOrDefault(m =>
            m.Name == ".ctor" && m.Parameters.Count == 1);
        if (usage is null || targets is null || usageCtor is null) return;
        var signature = new CustomAttributeSignature();
        // AttributeTargets.Assembly == 1, the only legal target.
        signature.FixedArguments.Add(
            new CustomAttributeArgument(targets.ToTypeSignature(), 1));
        signature.NamedArguments.Add(new CustomAttributeNamedArgument(
            CustomAttributeArgumentMemberType.Property, "AllowMultiple",
            f.Boolean, new CustomAttributeArgument(f.Boolean, true)));
        attribute.CustomAttributes.Add(new CustomAttribute(usageCtor, signature));
    }

    /// <summary>
    /// Reconstructed shared-generic bodies name
    /// <c>System.Runtime.CompilerServices.Unsafe.As</c> for the proven
    /// storage reinterpretation. When the corlib stub lacks the type
    /// (stripped from metadata), every such body is CS0234 and masks
    /// the diagnostics behind it. Restores the exact BCL shape of the
    /// members reconstruction emits; an existing type is left untouched
    /// except for a missing <c>As</c> member.
    /// </summary>
    private static void EnsureUnsafeType(ModuleDefinition module)
    {
        const string ns = "System.Runtime.CompilerServices";
        var unsafeType = module.TopLevelTypes.FirstOrDefault(
            t => t.Namespace == ns && t.Name == "Unsafe");
        if (unsafeType is null)
        {
            unsafeType = new TypeDefinition(ns, "Unsafe",
                TypeAttributes.Public | TypeAttributes.Abstract
                | TypeAttributes.Sealed)
            {
                BaseType = module.CorLibTypeFactory.CorLibScope
                    .CreateTypeReference("System", "Object"),
            };
            module.TopLevelTypes.Add(unsafeType);
        }
        if (unsafeType.Methods.Any(m => m.Name == "As"
                && m.GenericParameters.Count == 2 && m.Parameters.Count == 1))
            return;
        var from = new GenericParameterSignature(GenericParameterType.Method, 0);
        var to = new GenericParameterSignature(GenericParameterType.Method, 1);
        var asMethod = new MethodDefinition("As",
            MethodAttributes.Public | MethodAttributes.Static
            | MethodAttributes.HideBySig,
            new MethodSignature(CallingConventionAttributes.Generic,
                new ByReferenceTypeSignature(to),
                [new ByReferenceTypeSignature(from)])
            { GenericParameterCount = 2 });
        asMethod.GenericParameters.Add(new GenericParameter("TFrom"));
        asMethod.GenericParameters.Add(new GenericParameter("TTo"));
        asMethod.ParameterDefinitions.Add(new ParameterDefinition(1, "source", 0));
        SetPlaceholderBody(asMethod);
        unsafeType.Methods.Add(asMethod);
    }

    /// <summary>
    /// Restores exact-shape BCL methods that reconstructed bodies name but
    /// IL2CPP metadata stripped from the stub types. Only members are added
    /// to types the model already defines; nothing is invented for a type
    /// the model does not have.
    /// </summary>
    private static void EnsureStrippedBclMethods(ModuleDefinition module)
    {
        var f = module.CorLibTypeFactory;
        void EnsureMethod(string typeName, string methodName,
            TypeSignature returnType, TypeSignature[] parameters,
            string ns = "System")
        {
            var type = module.TopLevelTypes.FirstOrDefault(
                t => t.Namespace == ns && t.Name == typeName);
            // Match the full parameter shape, not just arity: an existing
            // same-arity overload (TryEnter(object, ref bool)) must not
            // suppress restoring TryEnter(object, int).
            if (type is null || type.Methods.Any(m => m.Name == methodName
                    && m.Parameters.Count == parameters.Length
                    && m.Parameters.Select(p => p.ParameterType.FullName)
                        .SequenceEqual(parameters.Select(p => p.FullName))))
                return;
            var method = new MethodDefinition(methodName,
                MethodAttributes.Public | MethodAttributes.Static
                | MethodAttributes.HideBySig,
                MethodSignature.CreateStatic(returnType, parameters));
            SetPlaceholderBody(method);
            type.Methods.Add(method);
        }

        EnsureMethod("BitConverter", "Int64BitsToDouble", f.Double, [f.Int64]);
        EnsureMethod("BitConverter", "DoubleToInt64Bits", f.Int64, [f.Double]);
        EnsureMethod("BitConverter", "UInt32BitsToSingle", f.Single, [f.UInt32]);
        EnsureMethod("BitConverter", "SingleToUInt32Bits", f.UInt32, [f.Single]);
        EnsureMethod("Math", "Truncate", f.Double, [f.Double]);
        // Reconstructed bodies name Monitor.TryEnter(object, int) when the
        // inner runtime try-enter helper is recognised; the managed wrapper
        // is stripped from metadata precisely because that helper bypasses it.
        EnsureMethod("Monitor", "TryEnter", f.Boolean, [f.Object, f.Int32],
            "System.Threading");
        EnsureMethod("Monitor", "Enter", f.Void, [f.Object], "System.Threading");
        EnsureMethod("Monitor", "Exit", f.Void, [f.Object], "System.Threading");
        // Comparison operators on DateTimeOffset are stripped when every
        // call site inlines to a tick comparison the lifter respells as
        // the operator; without the declaration the respelling does not
        // bind (CS0019).
        var dateTimeOffset = module.TopLevelTypes.FirstOrDefault(
            t => t.Namespace == "System" && t.Name == "DateTimeOffset");
        if (dateTimeOffset is not null)
        {
            var self = dateTimeOffset.ToTypeSignature();
            foreach (var op in new[]
                     {
                         "op_LessThan", "op_GreaterThan",
                         "op_LessThanOrEqual", "op_GreaterThanOrEqual",
                         "op_Equality", "op_Inequality",
                     })
            {
                if (dateTimeOffset.Methods.Any(m => m.Name == op
                        && m.Parameters.Count == 2))
                    continue;
                var method = new MethodDefinition(op,
                    MethodAttributes.Public | MethodAttributes.Static
                    | MethodAttributes.HideBySig | MethodAttributes.SpecialName,
                    MethodSignature.CreateStatic(f.Boolean, [self, self]));
                SetPlaceholderBody(method);
                dateTimeOffset.Methods.Add(method);
            }
        }
    }

    /// <summary>
    /// Widens nested types that are named by an exposed member signature, base type or interface.
    /// Matches the C# accessibility rule (CS0050/CS0052/CS0060) before ILSpy builds the tree.
    /// </summary>
    internal static void WidenExposedSignatureTypes(ModuleDefinition module)
    {
        WidenExposedSignatureTypes(module, assemblyOnly: false);
        // An internal field (or a public field on an internal owner) can
        // still expose a private nested type to the rest of the assembly.
        WidenExposedSignatureTypes(module, assemblyOnly: true);
    }

    private static void WidenExposedSignatureTypes(ModuleDefinition module, bool assemblyOnly)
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
            if (definition.DeclaringModule != module)
            {
                Diagnostics.ShapeCounters.Hit("stub:visibility:declined:external");
                return;
            }
            var before = definition.Attributes & TypeAttributes.VisibilityMask;
            var target = definition.DeclaringType is null ? TypeAttributes.Public : TypeAttributes.NestedPublic;
            if (assemblyOnly)
                target = before switch
                {
                    TypeAttributes.NestedPrivate or TypeAttributes.NestedFamilyAndAssembly => TypeAttributes.NestedAssembly,
                    TypeAttributes.NestedFamily => TypeAttributes.NestedFamilyOrAssembly,
                    _ => before,
                };
            if (definition.DeclaringType is { } parent
                && (!exposed.Contains(parent) || !assemblyOnly && !parent.IsNestedPublic && parent.DeclaringType is not null))
                EnsureVisible(parent);
            if (before != target)
            {
                definition.Attributes = (definition.Attributes & ~TypeAttributes.VisibilityMask) | target;
                Diagnostics.ShapeCounters.Hit(assemblyOnly ? "stub:visibility:internal" : "stub:visibility:public");
            }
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
                case TypeReference reference when IsModuleScoped(reference):
                    Diagnostics.ShapeCounters.Hit("stub:visibility:declined:unresolved");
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
                case CustomModifierTypeSignature modified:
                    AddSig(modified.BaseType);
                    return;
            }
        }

        bool ExposedMethod(MethodAttributes attrs)
        {
            var access = attrs & MethodAttributes.MemberAccessMask;
            return access is MethodAttributes.Public or MethodAttributes.Family or MethodAttributes.FamilyOrAssembly
                || assemblyOnly && access is MethodAttributes.Assembly or MethodAttributes.FamilyAndAssembly;
        }
        bool ExposedField(FieldAttributes attrs)
        {
            var access = attrs & FieldAttributes.FieldAccessMask;
            return access is FieldAttributes.Public or FieldAttributes.Family or FieldAttributes.FamilyOrAssembly
                || assemblyOnly && access is FieldAttributes.Assembly or FieldAttributes.FamilyAndAssembly;
        }
        bool ExposedType(TypeAttributes attrs)
        {
            var vis = attrs & TypeAttributes.VisibilityMask;
            if (assemblyOnly && vis is TypeAttributes.NotPublic or TypeAttributes.NestedAssembly or TypeAttributes.NestedFamilyAndAssembly) return true;
            if (vis == TypeAttributes.Public) return true;
            if (vis == TypeAttributes.NestedPublic) return true;
            if (vis == TypeAttributes.NestedFamily) return true;
            if (vis == TypeAttributes.NestedFamilyOrAssembly) return true;
            return false;
        }

        foreach (var td in module.TopLevelTypes)
            if (!td.IsModuleType && ExposedType(td.Attributes)) Enqueue(td);
        while (pending.TryDequeue(out var td))
        {
            foreach (var parameter in td.GenericParameters)
                foreach (var constraint in parameter.Constraints) AddRef(constraint.Constraint);
            if (td.BaseType is not null) AddRef(td.BaseType);
            foreach (var iface in td.Interfaces) AddRef(iface.Interface);
            foreach (var field in td.Fields)
                if (ExposedField(field.Attributes))
                    AddSig(field.Signature?.FieldType);
            foreach (var method in td.Methods)
            {
                // An interface member prints without an access modifier, so
                // it is public in the reconstruction whatever access the
                // metadata recorded; its signature and constraint types
                // must be at least as accessible (CS0703).
                if (!td.IsInterface && !ExposedMethod(method.Attributes)) continue;
                foreach (var parameter in method.GenericParameters)
                    foreach (var constraint in parameter.Constraints) AddRef(constraint.Constraint);
                AddSig(method.Signature?.ReturnType);
                if (method.Signature is not null)
                    foreach (var pt in method.Signature.ParameterTypes) AddSig(pt);
            }
            foreach (var property in td.Properties)
                if (property.Signature is { } signature
                    && (td.IsInterface
                        || property.Semantics.Any(s => s.Method is { } accessor && ExposedMethod(accessor.Attributes))))
                {
                    AddSig(signature.ReturnType);
                    foreach (var parameter in signature.ParameterTypes) AddSig(parameter);
                }
            foreach (var ev in td.Events)
                if (td.IsInterface
                    || ev.Semantics.Any(s => s.Method is { } em && ExposedMethod(em.Attributes))) AddRef(ev.EventType);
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
