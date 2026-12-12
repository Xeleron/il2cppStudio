using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;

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
        Publicize(image, skipTypeFullNames, null);

    internal static byte[] Publicize(byte[] image, ISet<string>? skipTypeFullNames, byte[]? publicKey)
    {
        var module = ModuleDefinition.FromBytes(image);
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
        foreach (var type in module.GetAllTypes())
        {
            if (type.IsModuleType) continue;
            // A type whose full name is duplicated in another assembly's stub (an internal BCL type copied into a
            // third-party library, or the same type compiled into two BCL assemblies) is publicized only in its home
            // assembly's copy; publicizing both makes the simple name ambiguous (CS0433) for every consumer
            // referencing both. The caller computes the skip set from the metadata model. Non-home copies are demoted
            // to internal rather than merely skipped: the foreign original may already be public.
            if (skipTypeFullNames is not null && type.FullName is { } fullName && skipTypeFullNames.Contains(fullName))
            {
                type.Attributes = (type.Attributes & ~TypeAttributes.VisibilityMask) |
                                  (type.DeclaringType is null ? TypeAttributes.NotPublic : TypeAttributes.NestedPrivate);
                continue;
            }
            type.Attributes = (type.Attributes & ~TypeAttributes.VisibilityMask) |
                              (type.DeclaringType is null ? TypeAttributes.Public : TypeAttributes.NestedPublic);
            foreach (var f in type.Fields)
                f.Attributes = (f.Attributes & ~(FieldAttributes.FieldAccessMask | FieldAttributes.InitOnly)) | FieldAttributes.Public;
            foreach (var m in type.Methods)
            {
                // protected / protected internal stay as they are: overrides in the compiled project must match them.
                var access = m.Attributes & MethodAttributes.MemberAccessMask;
                if (access is MethodAttributes.Family or MethodAttributes.FamilyOrAssembly && m.IsVirtual
                    && m.Name != "GetTextContainerLocalCorners") continue;
                m.Attributes = (m.Attributes & ~MethodAttributes.MemberAccessMask) | MethodAttributes.Public;
            }
        }
        using var ms = new MemoryStream();
        module.Write(ms);
        return ms.ToArray();
    }
}
