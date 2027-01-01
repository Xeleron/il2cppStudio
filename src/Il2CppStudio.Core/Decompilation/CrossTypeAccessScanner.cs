using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;

namespace Il2CppStudio.Core.Decompilation;

/// <summary>
/// Finds private/protected members of a stub module that lifted code in <em>other</em> types accesses. IL2CPP inlines
/// small methods across classes, so <c>CameraScript</c> may read <c>InputManager.currentKeyStates</c> directly; such
/// members are widened to <c>internal</c> in the C# output (with a comment) so the exported project compiles.
/// </summary>
public static class CrossTypeAccessScanner
{
    /// <summary>
    /// Compiler-generated nested types (iterator/async state machines, closure classes) that code in <em>other</em> types
    /// names directly, keyed <c>DeclaringType/NestedType</c>. Hiding such a state machine behind a reconstructed
    /// coroutine leaves the qualified reference in the output unresolved.
    /// </summary>
    public static HashSet<string> ScanCrossTypeNestedTypes(byte[] image)
    {
        var keys = new HashSet<string>(StringComparer.Ordinal);
        var module = ModuleDefinition.FromBytes(image);

        void Add(ITypeDefOrRef? owner, TypeDefinition referencing)
        {
            if (owner is not TypeDefinition { IsNested: true } nested) return;
            if (nested.DeclaringType is not TypeDefinition declaring) return;
            if (nested.Name?.Value is not { } name || !name.StartsWith('<')) return;
            if (Encloses(declaring, referencing)) return;
            keys.Add($"{declaring.Name?.Value}/{name}");
        }

        void AddSig(TypeSignature? sig, TypeDefinition referencing)
        {
            switch (sig)
            {
                case TypeDefOrRefSignature tdor:
                    Add(tdor.Type as TypeDefinition, referencing);
                    break;
                case GenericInstanceTypeSignature gi:
                    Add(gi.GenericType as TypeDefinition, referencing);
                    foreach (var ta in gi.TypeArguments) AddSig(ta, referencing);
                    break;
                case TypeSpecificationSignature ts:
                    AddSig(ts.BaseType, referencing);
                    break;
            }
        }

        foreach (var type in module.GetAllTypes())
        {
            // Signature-only references (fields, parameters, base/interfaces, locals)
            // name the machine just as surely as an IL operand; hiding it behind a
            // reconstructed body leaves those declarations dangling.
            Add(type.BaseType as TypeDefinition, type);
            foreach (var iface in type.Interfaces) Add(iface.Interface as TypeDefinition, type);
            foreach (var field in type.Fields) AddSig(field.Signature?.FieldType, type);
            foreach (var property in type.Properties)
            {
                AddSig(property.Signature?.ReturnType, type);
                if (property.Signature is { } ps)
                    foreach (var p in ps.ParameterTypes) AddSig(p, type);
            }
            foreach (var evt in type.Events) Add(evt.EventType as TypeDefinition, type);
            foreach (var method in type.Methods)
            {
                if (method.Signature is { } msig)
                {
                    AddSig(msig.ReturnType, type);
                    foreach (var p in msig.ParameterTypes) AddSig(p, type);
                }
                if (method.CilMethodBody is not { } body) continue;
                foreach (var local in body.LocalVariables) AddSig(local.VariableType, type);
                foreach (var ins in body.Instructions)
                {
                    var owner = ins.Operand switch
                    {
                        MethodDefinition m => m.DeclaringType,
                        FieldDefinition f => f.DeclaringType,
                        TypeDefinition t => t,
                        MethodSpecification { Method: { } ms } => ms.DeclaringType,
                        MemberReference mr => mr.Parent as TypeDefinition
                            ?? (mr.Parent is TypeSpecification { Signature: GenericInstanceTypeSignature { GenericType: TypeDefinition g } } ? g : null),
                        // ldtoken/castclass of a generic state machine names it through a
                        // TypeSpecification; missing it lets the machine be hidden behind a
                        // reconstructed coroutine while this reference stays dangling (CS0426).
                        TypeSpecification { Signature: GenericInstanceTypeSignature { GenericType: TypeDefinition g } } => g,
                        TypeSpecification { Signature: TypeDefOrRefSignature { Type: TypeDefinition td } } => td,
                        _ => null,
                    };
                    Add(owner, type);
                    if (ins.Operand is TypeSpecification spec) AddSig(spec.Signature, type);
                    if (ins.Operand is MethodSpecification { Signature: { } specSig })
                        foreach (var ta in specSig.TypeArguments) AddSig(ta, type);
                    if (ins.Operand is MemberReference { Parent: TypeSpecification parentSpec })
                        AddSig(parentSpec.Signature, type);
                }
            }
        }
        return keys;
    }

    public static HashSet<uint> Scan(byte[] image)
    {
        var tokens = new HashSet<uint>();
        var module = ModuleDefinition.FromBytes(image);

        void AddNestedOwners(TypeDefinition? owner)
        {
            for (var n = owner; n is not null && n.IsNested; n = n.DeclaringType)
                tokens.Add(n.MetadataToken.ToUInt32());
        }

        void ScanTypeSig(TypeSignature? sig, TypeDefinition? callerType, bool inSignature = false)
        {
            switch (sig)
            {
                case TypeDefOrRefSignature tdor:
                    // A nested type named by a *visible signature* is part of that signature's accessibility, so it has to
                    // be at least internal even when the signature sits inside the type that declares it.
                    if (tdor.Type is TypeDefinition td && td.IsNested && (inSignature || callerType is null || !Encloses(td.DeclaringType ?? td, callerType)))
                        AddNestedOwners(td);
                    break;
                case GenericInstanceTypeSignature gi:
                    if (gi.GenericType is TypeDefinition gtd && gtd.IsNested && (inSignature || callerType is null || !Encloses(gtd.DeclaringType ?? gtd, callerType)))
                        AddNestedOwners(gtd);
                    foreach (var ta in gi.TypeArguments)
                        ScanTypeSig(ta, callerType, inSignature);
                    break;
                case TypeSpecificationSignature ts:
                    ScanTypeSig(ts.BaseType, callerType, inSignature);
                    break;
            }
        }

        void ScanMethod(MethodDefinition method, TypeDefinition? callerType)
        {
            if (method.CilMethodBody is not { } body) return;
            foreach (var ins in body.Instructions)
            {
                if (ins.Operand is MethodSpecification { Signature: { } msigSpec })
                    foreach (var ta in msigSpec.TypeArguments)
                        ScanTypeSig(ta, callerType);
                var operand = ins.Operand is MethodSpecification ms ? (object?)ms.Method : ins.Operand;
                if (operand is MemberReference mr)
                {
                    if (mr.Parent is TypeSpecification mrSpec) ScanTypeSig(mrSpec.Signature, callerType);
                    TypeDefinition? parentTd = mr.Parent switch
                    {
                        TypeDefinition td0 => td0,
                        TypeSpecification { Signature: GenericInstanceTypeSignature { GenericType: TypeDefinition gtd } } => gtd,
                        _ => null,
                    };
                    if (parentTd is null && mr.Parent is TypeReference tr)
                    {
                        // Resolution is best-effort widening evidence: a context whose resolver loads a fresh
                        // PE instance per call can throw on duplicate registration instead of returning a status.
                        try
                        {
                            if (tr.Resolve(module.RuntimeContext, out TypeDefinition? resolvedTd) == ResolutionStatus.Success)
                                parentTd = resolvedTd;
                        }
                        catch (ArgumentException) { /* best-effort: duplicate registration throws instead of returning failure */ }
                    }
                    if (parentTd is not null)
                    {
                        if (mr.Signature is FieldSignature)
                            operand = parentTd.Fields.FirstOrDefault(f => f.Name == mr.Name);
                        else if (mr.Signature is MethodSignature msig)
                            operand = parentTd.Methods.FirstOrDefault(m => m.Name == mr.Name && (m.Signature?.ParameterTypes.Count ?? 0) == msig.ParameterTypes.Count);
                    }
                    else if (mr.Parent is GenericParameter gp && ResolveMemberOnConstraints(gp, mr) is { } constrained)
                    {
                        // A lifted generic body reaches the concrete type only through its constraint: the same member is
                        // the real declaration, so its access has to be judged (and widened) like any other.
                        operand = constrained;
                    }
                }

                if (operand is TypeDefinition or TypeSpecification)
                {
                    if (operand is TypeSpecification ts)
                        ScanTypeSig(ts.Signature, callerType);
                    else if (operand is TypeDefinition td && td.IsNested && (callerType is null || !Encloses(td.DeclaringType ?? td, callerType)))
                        AddNestedOwners(td);
                    continue;
                }

                var (owner, token, isPrivate, isProtected) = operand switch
                {
                    FieldDefinition f => (f.DeclaringType, f.MetadataToken.ToUInt32(),
                        (f.Attributes & FieldAttributes.FieldAccessMask) is FieldAttributes.Private or FieldAttributes.PrivateScope,
                        (f.Attributes & FieldAttributes.FieldAccessMask) is FieldAttributes.Family or FieldAttributes.FamilyAndAssembly),
                    MethodDefinition m when m.Name != "Finalize" => (m.DeclaringType, m.MetadataToken.ToUInt32(),
                        (m.Attributes & MethodAttributes.MemberAccessMask) is MethodAttributes.Private or MethodAttributes.CompilerControlled,
                        (m.Attributes & MethodAttributes.MemberAccessMask) is MethodAttributes.Family or MethodAttributes.FamilyAndAssembly),
                    _ => (null, 0u, false, false),
                };
                // A public member of a private nested type (closure display classes, state machines) is unusable from
                // another top-level type, so the nested type itself has to be widened too.
                if (owner is { IsNested: true }
                    && (owner.Attributes & TypeAttributes.VisibilityMask) == TypeAttributes.NestedPrivate
                    && (callerType is null || !Encloses(owner.DeclaringType ?? owner, callerType)))
                    AddNestedOwners(owner);
                if (owner is null || (!isPrivate && !isProtected)) continue;
                if (callerType is not null && Encloses(owner, callerType)) continue;
                if (isProtected && callerType is not null && InheritsFrom(callerType, owner)) continue;
                tokens.Add(token);
                if (!owner.IsNested || callerType is null || !Encloses(owner.DeclaringType!, callerType))
                    AddNestedOwners(owner);
                if (owner.DeclaringType is { } outer && owner.Name?.Value is { } ownerName && ParseCoroutineMethod(ownerName) is { } factoryName
                    && (callerType is null || !Encloses(outer, callerType))
                    && outer.Methods.FirstOrDefault(m => m.Name == factoryName) is { } factoryMethod
                    && (factoryMethod.Attributes & MethodAttributes.MemberAccessMask) is not (MethodAttributes.Public or MethodAttributes.Assembly or MethodAttributes.FamilyOrAssembly))
                    tokens.Add(factoryMethod.MetadataToken.ToUInt32());
            }
        }

        void ScanSignatures()
        {
            foreach (var type in module.GetAllTypes())
            {
                var typeVisible = !type.IsNestedPrivate || tokens.Contains(type.MetadataToken.ToUInt32());
                foreach (var field in type.Fields)
                {
                    var fVisible = (typeVisible && (field.Attributes & FieldAttributes.FieldAccessMask) != FieldAttributes.Private)
                        || tokens.Contains(field.MetadataToken.ToUInt32());
                    if (fVisible) ScanTypeSig(field.Signature?.FieldType, type, inSignature: true);
                }
                foreach (var method in type.Methods)
                {
                    var mVisible = (typeVisible && (method.Attributes & MethodAttributes.MemberAccessMask) != MethodAttributes.Private)
                        || tokens.Contains(method.MetadataToken.ToUInt32());
                    if (!mVisible || method.Signature is not { } sig) continue;
                    ScanTypeSig(sig.ReturnType, type, inSignature: true);
                    foreach (var p in sig.ParameterTypes) ScanTypeSig(p, type, inSignature: true);
                }
            }
        }

        // A body inside a compiler-generated type (closure display class, iterator/async machine) is not emitted where
        // the metadata puts it: the lifter reconstructs it inside the declaring type's tree, and from there a private
        // member of a sibling type is no longer reachable. Judge those bodies as if they ran in an unrelated type.
        foreach (var type in module.GetAllTypes())
            foreach (var method in type.Methods)
                ScanMethod(method, IsCompilerGenerated(type) ? null : type);

        ScanSignatures();

        foreach (var type in module.GetAllTypes())
            foreach (var method in type.Methods)
                if (tokens.Contains(method.MetadataToken.ToUInt32())
                    && method.Name?.Value is { } mn
                    && (mn.Contains(">b__", StringComparison.Ordinal) || mn.Contains(">g__", StringComparison.Ordinal)))
                    ScanMethod(method, callerType: null);

        ScanSignatures();

        foreach (var type in module.GetAllTypes())
        {
            foreach (var method in type.Methods)
            {
                if (!method.IsVirtual || !tokens.Contains(method.MetadataToken.ToUInt32())) continue;
                var cur = type;
                for (var hop = 0; hop < 16 && cur is not null; hop++)
                {
                    var bt = cur.BaseType switch
                    {
                        TypeDefinition btd => btd,
                        TypeSpecification { Signature: GenericInstanceTypeSignature { GenericType: TypeDefinition bgtd } } => bgtd,
                        _ => null,
                    };
                    if (bt is null) break;
                    foreach (var bm in bt.Methods)
                        if (bm.IsVirtual && bm.Name == method.Name
                            && (bm.Signature?.ParameterTypes.Count ?? 0) == (method.Signature?.ParameterTypes.Count ?? 0))
                            tokens.Add(bm.MetadataToken.ToUInt32());
                    cur = bt;
                }
            }
        }

        return tokens;
    }

    /// <summary>
    /// Resolves <paramref name="member"/> against the type constraints of a generic parameter. Lifted generic bodies
    /// reference the instantiated type's members through the parameter, so the declaration is only reachable this way.
    /// </summary>
    private static IMetadataMember? ResolveMemberOnConstraints(GenericParameter parameter, MemberReference member)
    {
        foreach (var constraint in parameter.Constraints)
        {
            var type = constraint.Constraint switch
            {
                TypeDefinition td => td,
                TypeSpecification { Signature: GenericInstanceTypeSignature { GenericType: TypeDefinition gtd } } => gtd,
                _ => null,
            };
            if (type is null) continue;
            if (member.Signature is FieldSignature)
            {
                if (type.Fields.FirstOrDefault(f => f.Name == member.Name) is { } field) return field;
            }
            else if (member.Signature is MethodSignature sig)
            {
                if (type.Methods.FirstOrDefault(m => m.Name == member.Name
                        && (m.Signature?.ParameterTypes.Count ?? 0) == sig.ParameterTypes.Count) is { } method)
                    return method;
            }
        }
        return null;
    }

    /// <summary>True when the type (or an enclosing type) is a closure/iterator/async artifact rather than a declared class.</summary>
    private static bool IsCompilerGenerated(TypeDefinition type)
    {
        for (var t = type; t is not null; t = t.DeclaringType)
        {
            var name = t.Name?.Value;
            if (name is null) continue;
            if (name.StartsWith('<') || name.StartsWith("__c", StringComparison.Ordinal)) return true;
            if (name.StartsWith('_') && name.Contains("d__", StringComparison.Ordinal)) return true;
        }
        return false;
    }

    private static string? ParseCoroutineMethod(string stateMachineName)
    {
        if (stateMachineName.StartsWith('<'))
        {
            var end = stateMachineName.IndexOf(">d__", StringComparison.Ordinal);
            return end > 1 ? stateMachineName[1..end] : null;
        }
        return null;
    }

    /// <summary>True when <paramref name="caller"/> is <paramref name="owner"/> or nested inside it (private access is legal).</summary>
    private static bool Encloses(TypeDefinition owner, TypeDefinition caller)
    {
        for (var t = caller; t is not null; t = t.DeclaringType)
            if (t == owner) return true;
        return false;
    }

    /// <summary>True when <paramref name="caller"/> (or an enclosing type) derives from <paramref name="owner"/> (protected access is legal).</summary>
    private static bool InheritsFrom(TypeDefinition caller, TypeDefinition owner)
    {
        for (var t = caller; t is not null; t = t.DeclaringType)
        {
            var cur = t;
            for (var hop = 0; hop < 32 && cur is not null; hop++)
            {
                var bt = cur.BaseType switch
                {
                    TypeDefinition btd => btd,
                    TypeSpecification { Signature: GenericInstanceTypeSignature { GenericType: TypeDefinition bgtd } } => bgtd,
                    _ => null,
                };
                if (bt is null) break;
                if (bt == owner) return true;
                cur = bt;
            }
        }
        return false;
    }
}
