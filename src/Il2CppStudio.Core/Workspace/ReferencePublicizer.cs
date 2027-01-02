using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Core.Workspace;

/// <summary>
/// Writes a compile-only copy of a stub assembly with every type and member public (a "publicized" reference, as used
/// by the Unity modding community). IL2CPP inlines small methods, so lifted code legitimately reads private fields of
/// other classes (<c>Button.m_OnClick</c>); against a publicized reference that code binds. Only the reference copy
/// in <c>_references</c> is changed - the decompiled declarations keep their real accessibility.
/// </summary>
public static class ReferencePublicizer
{
    public static byte[] Publicize(byte[] image, ISet<string>? skipTypeFullNames = null) =>
        Publicize(image, skipTypeFullNames, null, isIl2CppStub: false);

    internal static byte[] Publicize(byte[] image, ISet<string>? skipTypeFullNames, byte[]? publicKey,
        bool isIl2CppStub = false,
        IReadOnlyDictionary<string, IReadOnlyList<string>>? originalFieldNames = null)
    {
        var module = ModuleDefinition.FromBytes(image);
        // A publicized corlib must be a usable corlib: self-scoped factory, no
        // self assembly reference (see CorLibSelfScope). Pristine BCL corlibs
        // already have that shape and are left unchanged.
        CorLibSelfScope.Apply(module);
        // The compiler must see the same identity as the AssemblyRefs in other libraries. The
        // key carries that identity in a compile-only reference without a strong-name signature.
        if (publicKey is not null && module.Assembly is { } assembly)
        {
            assembly.PublicKey = publicKey;
            assembly.HasPublicKey = true;
        }
        // A reference assembly is only ever read for signatures, so its method bodies can go. They have to go before
        // the helper type below: a lifted body calls that type, and a body whose declaring type was removed from the
        // module cannot be serialized (AsmResolver: "Member … was not imported into the module").
        foreach (var type in module.GetAllTypes())
        {
            foreach (var m in type.Methods)
            {
                if (isIl2CppStub && (m.IsVirtual || type.BaseType?.FullName == "System.MulticastDelegate"))
                    RestoreInModifiers(module, m);
                if (m.CilMethodBody is null) continue;
                var body = new CilMethodBody();
                body.Instructions.Add(CilOpCodes.Ldnull);
                body.Instructions.Add(CilOpCodes.Throw);
                m.CilMethodBody = body;
            }
        }
        // Every stub carries the helper type for its own lifted code; in a referenced assembly it only collides
        // with the exported project's own definition (CS0436/CS0433), so reference copies drop it.
        foreach (var helper in module.TopLevelTypes
                     .Where(t => t.Namespace == "Il2CppStudio.Native" && t.Name == "NativeIntrinsics").ToList())
            module.TopLevelTypes.Remove(helper);
        // Unsafe.As<TFrom, TTo>(ref TFrom) is used with ref-struct type arguments, which C# 11+ rejects
        // (CS9244) unless the parameters carry the allows-ref-struct anti-constraint. Neither the pristine
        // BCL copy (compiled before anti-constraints existed) nor the IL2CPP stub carries it; restore it here
        // so every publicized copy — pristine or stub — exposes the shape callers were compiled against.
        foreach (var type in module.GetAllTypes())
        {
            if (type.Name?.Value != "Unsafe" || type.Namespace?.Value != "System.Runtime.CompilerServices") continue;
            foreach (var m in type.Methods)
            {
                if (m.Name?.Value != "As" || m.GenericParameters.Count != 2) continue;
                foreach (var gp in m.GenericParameters) gp.HasAllowByRefLike = true;
            }
        }
        // Unity's own assemblies carry this assembly-level attribute (byte-identical blob);
        // keep publicized copies shaped the same way. (Inert for Roslyn's CS0570 check.)
        if (module.Assembly is { } rsrAsm
            && !rsrAsm.CustomAttributes.Any(a => a.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.RefSafetyRulesAttribute"))
        {
            var f = module.CorLibTypeFactory;
            var rsrType = new TypeReference(module, f.CorLibScope, "System.Runtime.CompilerServices", "RefSafetyRulesAttribute");
            var rsrCtor = new MemberReference(rsrType, ".ctor", MethodSignature.CreateInstance(f.Void, [f.Int32]));
            rsrAsm.CustomAttributes.Add(new CustomAttribute(rsrCtor,
                new CustomAttributeSignature(new CustomAttributeArgument(f.Int32, 11))));
        }
        foreach (var type in module.GetAllTypes())
        {
            if (type.IsModuleType) continue;
            // A type whose full name is duplicated in another assembly's stub (an internal BCL type copied into a
            // third-party library, or the same type compiled into two BCL assemblies) is publicized only in its home
            // assembly's copy; publicizing both makes the simple name ambiguous (CS0433) for every consumer
            // referencing both. The caller computes the skip set from the metadata model. Non-home copies are demoted
            // to internal rather than merely skipped: the foreign original may already be public.
            if (skipTypeFullNames is not null && type.FullName is { } fullName
                && (skipTypeFullNames.Contains(fullName) || skipTypeFullNames.Contains(fullName.Replace('+', '/'))))
            {
                type.Attributes = (type.Attributes & ~TypeAttributes.VisibilityMask) |
                                  (type.DeclaringType is null ? TypeAttributes.NotPublic : TypeAttributes.NestedPrivate);
                continue;
            }
            type.Attributes = (type.Attributes & ~TypeAttributes.VisibilityMask) |
                              (type.DeclaringType is null ? TypeAttributes.Public : TypeAttributes.NestedPublic);
            // Compiler-generated types carry metadata-only names (state
            // machines, burst wrappers, <PrivateImplementationDetails>);
            // generated C# references them by their escaped spelling, so the
            // compiler reference must use the same spelling or the name does
            // not resolve (CS0426/CS0103). Top-level types included: a call to
            // _PrivateImplementationDetails_.ComputeStringHash in an assembly
            // whose own declaration was not emitted binds only if the
            // reference copy carries the escaped name.
            if (isIl2CppStub
                && type.Name?.Value is { } name && !IsCanonicalGenericMetadataName(name))
            {
                var escaped = IdentifierEscaper.Escape(name);
                var siblings = type.DeclaringType is { } owner
                    ? owner.NestedTypes.AsEnumerable()
                    : module.TopLevelTypes.Where(t => t.Namespace == type.Namespace);
                if (escaped != name && !siblings.Any(sibling => sibling != type && sibling.Name?.Value == escaped))
                    type.Name = escaped;
            }
            // A fallback BCL from another editor version can rename private fields (list -> _list)
            // while keeping type, order and signatures. Reconstructed code uses the original metadata
            // names, so restore them in the reference copy only where identity is proven: same type,
            // same field count, same position, and names equal after stripping leading underscores
            // and case. Anything else keeps the reference name and stays visibly unbound.
            IReadOnlyList<string>? originalNames = null;
            if (originalFieldNames is not null && type.FullName is { } typeFullName
                && (originalFieldNames.TryGetValue(typeFullName, out var names)
                    || originalFieldNames.TryGetValue(typeFullName.Replace('+', '/'), out names))
                && names.Count == type.Fields.Count
                && names.Distinct(StringComparer.Ordinal).Count() == names.Count)
                originalNames = names;
            for (var i = 0; i < type.Fields.Count; i++)
            {
                var f = type.Fields[i];
                f.Attributes = (f.Attributes & ~(FieldAttributes.FieldAccessMask | FieldAttributes.InitOnly)) | FieldAttributes.Public;
                if (originalNames is not null && f.Name?.Value is { } referenceName
                    && originalNames[i] != referenceName
                    && NormalizeFieldName(originalNames[i]) == NormalizeFieldName(referenceName)
                    && !type.Fields.Where((_, j) => j != i).Any(x => x.Name?.Value == originalNames[i]))
                    f.Name = originalNames[i];
                EscapeMemberName(f.Name, type.Fields.Select(x => x.Name?.Value), n => f.Name = n);
            }
            foreach (var p in type.Properties)
                EscapeMemberName(p.Name, type.Properties.Select(x => x.Name?.Value), n => p.Name = n);
            foreach (var e in type.Events)
                EscapeMemberName(e.Name, type.Events.Select(x => x.Name?.Value), n => e.Name = n);
            foreach (var m in type.Methods)
            {
                // protected / protected internal stay as they are: overrides in the compiled project must match them.
                if (StaysProtected(m)) continue;
                m.Attributes = (m.Attributes & ~MethodAttributes.MemberAccessMask) | MethodAttributes.Public;
            }
            foreach (var m in type.Methods)
                EscapeMemberName(m.Name, type.Methods.Select(x => x.Name?.Value), n => m.Name = n);
        }
        StripUnresolvableCustomAttributes(module);
        using var ms = new MemoryStream();
        module.Write(ms);
        var bytes = ms.ToArray();
        DeterministicModuleId.PatchInPlace(bytes);
        return bytes;
    }

    /// <summary>
    /// Protected virtual methods stay protected in publicized references so overrides in the compiled
    /// project keep matching them (CS1540 otherwise). The one exception is kept publicized because a
    /// generated override must match its publicized base signature.
    /// </summary>
    internal static bool StaysProtected(MethodDefinition method) =>
        StaysProtected(method.IsVirtual,
            (method.Attributes & MethodAttributes.MemberAccessMask) is MethodAttributes.Family or MethodAttributes.FamilyOrAssembly,
            method.Name?.Value);

    internal static bool StaysProtected(ICSharpCode.Decompiler.TypeSystem.IMethod method) =>
        StaysProtected(method.IsVirtual,
            method.Accessibility is ICSharpCode.Decompiler.TypeSystem.Accessibility.Protected
                or ICSharpCode.Decompiler.TypeSystem.Accessibility.ProtectedOrInternal,
            method.Name);

    /// <summary>
    /// Whether <see cref="Publicize"/> would make this member public in a reference copy, computed from the
    /// same rules instead of reading a materialized copy back. Interactive renders (inspect, GUI, MCP) have
    /// no <c>_references</c> directory, but they must show the same C# an export binds against its publicized
    /// references — otherwise every cross-assembly private/internal call collapses into a native call in
    /// exactly the view used to judge reconstruction quality. A declaring type (or ancestor) in the skip set
    /// is demoted and its members are not publicized, so it stays invisible; fields always publicize;
    /// methods publicize unless they stay protected (see <see cref="StaysProtected(ICSharpCode.Decompiler.TypeSystem.IMethod)"/>).
    /// </summary>
    internal static bool IsVisibleAfterPublicizing(
        ICSharpCode.Decompiler.TypeSystem.IMember member, ISet<string>? skipTypeFullNames)
    {
        if (member.DeclaringTypeDefinition is not { } decl) return false;
        if (skipTypeFullNames is { Count: > 0 })
        {
            for (var type = decl; type is not null; type = type.DeclaringTypeDefinition)
                if (skipTypeFullNames.Contains(type.ReflectionName.Replace('+', '/')))
                    return false;
        }
        return member switch
        {
            ICSharpCode.Decompiler.TypeSystem.IField => true,
            ICSharpCode.Decompiler.TypeSystem.IMethod method => !StaysProtected(method),
            ICSharpCode.Decompiler.TypeSystem.IProperty property =>
                (property.Getter ?? property.Setter) is { } accessor && !StaysProtected(accessor),
            ICSharpCode.Decompiler.TypeSystem.IEvent evt =>
                decl.Methods.FirstOrDefault(m => m.Name == "add_" + evt.Name || m.Name == "remove_" + evt.Name)
                    is { } accessor && !StaysProtected(accessor),
            _ => false,
        };
    }

    /// <summary>
    /// A pristine class library can carry custom attributes whose argument types live in an
    /// assembly this copy cannot resolve (permission enums in a corlib whose facade set differs);
    /// AsmResolver then fails writing the whole module. The reference copy is compile-only, so
    /// drop exactly those attributes instead of losing the publicized reference entirely.
    /// </summary>
    private static void StripUnresolvableCustomAttributes(ModuleDefinition module)
    {
        var owners = new List<IHasCustomAttribute>();
        if (module.Assembly is { } assembly) owners.Add(assembly);
        owners.Add(module);
        foreach (var type in module.GetAllTypes())
        {
            owners.Add(type);
            owners.AddRange(type.Fields);
            owners.AddRange(type.Properties);
            owners.AddRange(type.Events);
            owners.AddRange(type.GenericParameters);
            foreach (var method in type.Methods)
            {
                owners.Add(method);
                owners.AddRange(method.ParameterDefinitions);
                owners.AddRange(method.GenericParameters);
            }
        }
        foreach (var owner in owners)
        {
            for (var i = owner.CustomAttributes.Count - 1; i >= 0; i--)
                if (!IsResolvable(owner.CustomAttributes[i]))
                    owner.CustomAttributes.RemoveAt(i);
        }

        bool IsResolvable(CustomAttribute attribute)
        {
            // Only an unresolved non-primitive argument type (typically an enum in a facade
            // this copy cannot resolve) breaks the writer. Compiler-significant attributes
            // whose declaring type merely lives in an external corlib scope (DefaultMember,
            // InternalsVisibleTo, ...) serialize fine and must survive.
            try
            {
                if (attribute.Signature is not { } signature) return true;
                foreach (var argument in signature.FixedArguments.Concat(signature.NamedArguments.Select(a => a.Argument)))
                    if (argument.ArgumentType?.GetUnderlyingTypeDefOrRef() is { } type
                        && !IsPrimitiveArgumentType(type)
                        && type.Resolve(module.RuntimeContext, out _) != ResolutionStatus.Success)
                        return false;
                return true;
            }
            catch
            {
                return false;
            }
        }

        static bool IsPrimitiveArgumentType(ITypeDefOrRef type) =>
            type.Namespace?.Value == "System" && type.Name?.Value is
                "Boolean" or "Byte" or "SByte" or "Char" or "Int16" or "UInt16" or "Int32" or "UInt32"
                or "Int64" or "UInt64" or "Single" or "Double" or "String" or "Object" or "Type";
    }

    private static string NormalizeFieldName(string name) =>
        name.TrimStart('_').ToLowerInvariant();

    private static bool StaysProtected(bool isVirtual, bool isProtectedOrProtectedInternal, string? name) =>
        isVirtual && isProtectedOrProtectedInternal && name != "GetTextContainerLocalCorners";

    // Compiler-generated member names (state-machine fields like <>1__state) are
    // referenced from generated C# by their escaped spelling, in source and in
    // stub references alike; the compiler reference must use the same spelling.
    private static void EscapeMemberName(AsmResolver.Utf8String? current, IEnumerable<string?> siblingNames, Action<AsmResolver.Utf8String> rename)
    {
        if (current?.Value is not { } name) return;
        if (!name.Contains('<') && !name.Contains('>') && !name.Contains('$')) return;
        var escaped = IdentifierEscaper.Escape(name);
        if (escaped != name && !siblingNames.Any(s => s == escaped)) rename(escaped);
    }

    // Canonical .NET generic metadata names ("Storage`1") resolve from source
    // arity spellings as-is; only non-canonical names need the escaped form.
    private static bool IsCanonicalGenericMetadataName(string name)
    {
        var tick = name.IndexOf('`');
        if (tick <= 0 || name.IndexOf('`', tick + 1) >= 0) return false;
        if (!name[(tick + 1)..].All(char.IsDigit)) return false;
        return name[..tick].All(c => char.IsLetterOrDigit(c) || c == '_');
    }

    // IL2CPP drops the C# required modifier on virtual and delegate in parameters. The
    // readonly attribute proves the original signature. Restore it in compiler references
    // after lifting, where the modifier cannot affect ILSpy's method comparisons.
    private static void RestoreInModifiers(ModuleDefinition module, MethodDefinition method)
    {
        if (method.Signature is not { } signature) return;
        foreach (var parameter in method.ParameterDefinitions)
        {
            var index = parameter.Sequence - 1;
            if ((uint)index >= (uint)signature.ParameterTypes.Count
                || !parameter.IsIn || parameter.IsOut
                || signature.ParameterTypes[index] is not ByReferenceTypeSignature byRef
                || !parameter.CustomAttributes.Any(a => a.Constructor?.DeclaringType?.FullName
                    == "System.Runtime.CompilerServices.IsReadOnlyAttribute"))
                continue;
            var inAttribute = new TypeReference(module, module.CorLibTypeFactory.CorLibScope,
                "System.Runtime.InteropServices", "InAttribute");
            signature.ParameterTypes[index] = new CustomModifierTypeSignature(inAttribute, true, byRef);
        }
    }
}
