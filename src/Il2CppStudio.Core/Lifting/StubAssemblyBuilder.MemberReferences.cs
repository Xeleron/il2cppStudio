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
                DeterministicModuleId.PatchInPlace(bytes);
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
