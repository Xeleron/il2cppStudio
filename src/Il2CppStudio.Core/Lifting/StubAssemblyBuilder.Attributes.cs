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

}
