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
    private MethodDefinition BuildMethod(ModuleDefinition module, int mi, List<(uint Token, IHasCustomAttribute Target)> attrTargets)
    {
        var md = _md.Methods[mi];
        var attrs = (MethodAttributes)md.Flags & ~MethodAttributes.PInvokeImpl;
        // IL2CPP metadata can encode an override's access differently from its base slot
        // method (observed with older toolchains), which prints as CS0507. The base slot
        // method's access is the one the source declaration matched, so align to it.
        if ((attrs & (MethodAttributes.Virtual | MethodAttributes.NewSlot)) == MethodAttributes.Virtual && md.Slot != 0xFFFF
            && BaseSlotMethodAccess(md, module) is { } baseAccess)
            attrs = (attrs & ~MethodAttributes.MemberAccessMask) | baseAccess;
        var isStatic = (attrs & MethodAttributes.Static) != 0;
        var ret = OperatorValueType(md, ToSig(module, md.ReturnType));
        var paramTypes = new List<TypeSignature>(md.ParameterCount);
        for (var p = 0; p < md.ParameterCount; p++)
            paramTypes.Add(OperatorValueType(md, ToSig(module, _md.Parameters[md.ParameterStart + p].TypeIndex)));
        var genericCount = (uint)md.GenericContainerIndex < (uint)_md.GenericContainers.Length ? _md.GenericContainers[md.GenericContainerIndex].TypeArgc : 0;
        var sig = isStatic ? MethodSignature.CreateStatic(ret, genericCount, paramTypes) : MethodSignature.CreateInstance(ret, genericCount, paramTypes);
        var methodName = _md.GetString(md.NameIndex);
        if ((attrs & MethodAttributes.Virtual) != 0 && (attrs & MethodAttributes.NewSlot) == 0
            && md.Slot != 0xFFFF && !methodName.Contains('.')
            && BaseSlotMethodName(md) is { } baseName && !baseName.Contains('.'))
            methodName = baseName;
        var method = new MethodDefinition(ExplicitImplKeywordName(methodName), attrs, sig)
        {
            ImplAttributes = (MethodImplAttributes)md.IFlags & ~MethodImplAttributes.Runtime,
        };
        // C# inherits generic constraints for overrides and explicit interface implementations; repeating them
        // on the reconstruction is CS0460, so only non-override methods keep metadata constraints.
        var overrideLike = (md.Flags & 0x0040) != 0
            && ((md.Flags & 0x0100) == 0 || _md.GetString(md.NameIndex).Contains('.'));
        // A renamed method parameter must not shadow a renamed parameter
        // of an enclosing generic type: the printed names would collapse
        // two distinct parameters into one.
        var inGenericType = false;
        for (var owner = (uint)md.DeclaringType < (uint)_model.Types.Count ? _model.Types[md.DeclaringType] : null;
             owner is not null; owner = owner.DeclaringType)
            inGenericType |= owner.GenericParameters.Count > 0;
        AddGenericParameters(module, method.GenericParameters, md.GenericContainerIndex,
            skipConstraints: overrideLike, renamePrefix: inGenericType ? 'M' : 'T');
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
        // A virtual method can be a public interface slot even with a generated
        // signature type. Its access is part of the dispatch contract.
        if (!method.IsVirtual && (method.Attributes & MethodAttributes.MemberAccessMask)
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

    private void AddGenericParameters(ModuleDefinition module, IList<GenericParameter> target, int containerIndex,
        bool skipConstraints = false, char renamePrefix = 'T')
    {
        if ((uint)containerIndex >= (uint)_md.GenericContainers.Length) return;
        var c = _md.GenericContainers[containerIndex];
        // Metadata may name a parameter "_" (a discard pattern in C# uses),
        // repeat one name for two parameters, or use a name that is not a
        // C# identifier at all. Renaming here, where identity is the
        // parameter index, keeps the declaration, its constraint clause and
        // every use consistent; renaming printed text cannot tell two
        // same-named parameters apart.
        static bool UsableName(string name) =>
            name.Length > 0 && name != "_"
            && (char.IsLetter(name[0]) || name[0] == '_')
            && name.All(ch => char.IsLetterOrDigit(ch) || ch == '_');
        var taken = new HashSet<string>(StringComparer.Ordinal);
        for (var i = 0; i < c.TypeArgc; i++)
        {
            var name = _md.GetString(_md.GenericParameters[c.GenericParameterStart + i].NameIndex);
            if (UsableName(name)) taken.Add(name);
        }
        for (var i = 0; i < c.TypeArgc; i++)
        {
            var gp = _md.GenericParameters[c.GenericParameterStart + i];
            var name = _md.GetString(gp.NameIndex);
            if (!UsableName(name) || target.Any(p => p.Name == name))
            {
                name = $"_{renamePrefix}";
                for (var n = 2; !taken.Add(name); n++) name = $"_{renamePrefix}{n}";
                Diagnostics.ShapeCounters.Hit("stub:generic-parameter:renamed");
            }
            var gparam = new GenericParameter(name, (GenericParameterAttributes)gp.Flags);
            for (var ci = 0; ci < gp.ConstraintsCount && !skipConstraints; ci++)
            {
                var idx = gp.ConstraintsStart + ci;
                if ((uint)idx < (uint)_md.GenericParameterConstraints.Length
                    && ToTypeDefOrRef(module, _md.GenericParameterConstraints[idx]) is { } constraintType)
                    gparam.Constraints.Add(new GenericParameterConstraint(constraintType));
            }
            // C# requires a class constraint before interface constraints
            // (CS0406); metadata order is not guaranteed to spell it that way.
            var ordered = gparam.Constraints
                .OrderBy(constraint => constraint.Constraint is TypeDefinition { IsInterface: false } ? 0 : 1)
                .ToList();
            gparam.Constraints.Clear();
            foreach (var constraint in ordered) gparam.Constraints.Add(constraint);
            target.Add(gparam);
        }
    }

}
