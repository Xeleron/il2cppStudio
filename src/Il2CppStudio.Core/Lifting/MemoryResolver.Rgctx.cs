using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using ElementType = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting;

public sealed partial class MemoryResolver
{
    private Expr? ResolveRgctxLoad(MarkerExpr m, int slot)
    {
        IReadOnlyList<Il2CppRgctxEntry> entries = [];
        if (_md.RgctxEntries.Length > 0)
        {
            var (start, count) = m.Usage is { Kind: MetadataUsageKind.MethodDef } mu2 && (uint)mu2.Index < (uint)_md.Methods.Length
                ? (_md.Methods[mu2.Index].RgctxStartIndex, _md.Methods[mu2.Index].RgctxCount)
                : (uint)m.Index < (uint)_md.TypeDefinitions.Length
                    ? (_md.TypeDefinitions[m.Index].RgctxStartIndex, _md.TypeDefinitions[m.Index].RgctxCount)
                    : (-1, 0);
            if (start >= 0 && count > 0 && start + count <= _md.RgctxEntries.Length)
                entries = new ArraySegment<Il2CppRgctxEntry>(_md.RgctxEntries, start, count);
        }
        if (entries.Count == 0)
        {
            int img;
            uint token;
            if (m.Usage is { Kind: MetadataUsageKind.MethodDef } mu)
            {
                if ((uint)mu.Index >= (uint)_md.Methods.Length) return null;
                var decl = _md.Methods[mu.Index].DeclaringType;
                img = _stubs.ImageOfType(decl);
                token = _md.Methods[mu.Index].Token;
            }
            else
            {
                if ((uint)m.Index >= (uint)_md.TypeDefinitions.Length) return null;
                img = _stubs.ImageOfType(m.Index);
                token = _md.TypeDefinitions[m.Index].Token;
            }
            if (img < 0 || token == 0) return null;
            entries = _reg.GetRgctx(_stubs.ImageName(img), token);
        }
        if ((uint)slot >= (uint)entries.Count) return null;
        var e = entries[slot];
        if (e.Index < 0) return null;
        var origin = m.Origin ?? m.Base as MarkerExpr;
        if (e.Kind == Il2CppRgctxDataType.Method)
        {
            // The RGCTX method slot is the instantiation's own MethodInfo: keep it
            // structured so the call emitter can read the exact spec from it.
            if ((uint)e.Index >= (uint)_reg.MethodSpecs.Count) return null;
            var originUsage = FindMethodRefUsage(m);
            if (originUsage is { Kind: MetadataUsageKind.MethodRef } originRef
                && originRef.Index != e.Index && (uint)originRef.Index < (uint)_reg.MethodSpecs.Count
                && CloseRelatedMethodSpec(e.Index, originRef.Index) is var relatedSpec and >= 0)
            {
                return new MarkerExpr(MarkerKind.MethodInfo, relatedSpec,
                    $"rgctx_method[{slot}]", m, new MetadataUsage(0, MetadataUsageKind.MethodRef, relatedSpec))
                    { Origin = origin };
            }
            if (originUsage is { Kind: MetadataUsageKind.MethodRef } originMethodUsage
                && OriginSuppliesMethodInstantiation(e.Index, originMethodUsage.Index))
                return new MarkerExpr(MarkerKind.MethodInfo, originMethodUsage.Index,
                    $"rgctx_method[{slot}]", m, new MetadataUsage(0, MetadataUsageKind.MethodRef, originMethodUsage.Index))
                    { Origin = origin };
            return new MarkerExpr(MarkerKind.MethodInfo, e.Index,
                $"rgctx_method[{slot}]", m, new MetadataUsage(0, MetadataUsageKind.MethodRef, e.Index))
                { Origin = origin };
        }
        if (e.Kind is Il2CppRgctxDataType.Type or Il2CppRgctxDataType.Class or Il2CppRgctxDataType.Array
            && _reg.TryGetType(e.Index, out var slotType))
        {
            var template = _stubs.ToSig(_module, slotType);
            TypeSignature? closed = null;
            if (m is { Usage.Kind: MetadataUsageKind.MethodDef, Base: MarkerExpr { Usage.Kind: MetadataUsageKind.MethodRef } })
            {
                var callerType = (uint)CurrentMethodIndex < (uint)_md.Methods.Length
                    ? _md.Methods[CurrentMethodIndex].DeclaringType
                    : -1;
                // The scope must match the owner method's own generic context exactly: a
                // wrong-but-arity-compatible scope silently substitutes another call's
                // arguments into this slot's template.
                if (ReadRgctxScope(m, callerType, 0) is { } exactScope
                    && m.Usage is { Index: var ownerIndex }
                    && ScopeMatchesOwner(exactScope.Class, exactScope.Method, ownerIndex))
                {
                    // Caller type parameters are legitimate only for the verified entry
                    // method's own RGCTX; a nested origin must close fully.
                    var allowCaller = IsEntryMethodRgctx(m, CurrentMethodIndex)
                        || IsEntryClassRgctx(m, callerType);
                    closed = CallEmitter.HasOpenGenericParam(template)
                        ? CloseRgctxArguments([template], new GenericInstanceMethodSignature(exactScope.Class),
                            new GenericInstanceMethodSignature(exactScope.Method), allowCallerParameters: allowCaller)?[0]
                        : template;
                }
            }
            if (closed is null)
            {
                // Fall back to inflating the slot template with the instantiation recorded
                // anywhere in the origin chain; reject erased or still-open results so a
                // raw template never reaches the allocator.
                if (FindMethodRefUsage(m) is { Kind: MetadataUsageKind.MethodRef, Index: var specIndex }
                    && (uint)specIndex < (uint)_reg.MethodSpecs.Count)
                {
                    var spec = _reg.MethodSpecs[specIndex];
                    var classArgs = ReadInstantiation(spec.ClassInstIndex);
                    var methodArgs = ReadInstantiation(spec.MethodInstIndex);
                    var specDeclMethod = (uint)spec.MethodDefinitionIndex < (uint)_md.Methods.Length
                        ? _md.Methods[spec.MethodDefinitionIndex] : default;
                    var specClassContainer = specDeclMethod.DeclaringType >= 0
                        && (uint)specDeclMethod.DeclaringType < (uint)_md.TypeDefinitions.Length
                        ? _md.TypeDefinitions[specDeclMethod.DeclaringType].GenericContainerIndex : -1;
                    bool BoundErased(GenericInstanceMethodSignature? args, int container) =>
                        args is not null && args.TypeArguments
                            .Select((arg, i) => IsConstraintBoundErasure(arg, container, i)).Any(b => b);
                    if (classArgs?.TypeArguments.Any(IsErasedArgument) != true
                        && methodArgs?.TypeArguments.Any(IsErasedArgument) != true
                        && !BoundErased(classArgs, specClassContainer)
                        && !BoundErased(methodArgs, specDeclMethod.GenericContainerIndex))
                    {
                        var inflated = template.InstantiateGenericTypes(new GenericContext(classArgs, methodArgs));
                        if (!CallEmitter.HasOpenGenericParam(inflated) && !IsErasedArgument(inflated))
                            closed = inflated;
                    }
                }
            }
            if (closed is not null)
            {
                var isType = e.Kind == Il2CppRgctxDataType.Type;
                return new MarkerExpr(isType ? MarkerKind.Il2CppType : MarkerKind.TypeInfo, TypeDefOf(closed),
                    $"rgctx_{(isType ? "type" : "class")}[{slot}]", usage: new MetadataUsage(0,
                        isType ? MetadataUsageKind.Il2CppType : MetadataUsageKind.TypeInfo, e.Index))
                    { ResolvedType = closed, Origin = origin };
            }
        }
        return e.Kind switch
        {
            Il2CppRgctxDataType.Type => new MarkerExpr(MarkerKind.Il2CppType,
                _reg.TryGetType(e.Index, out var rt) ? _names.ResolveTypeDefIndex(rt) : -1,
                $"rgctx_type[{slot}]", usage: new MetadataUsage(0, MetadataUsageKind.Il2CppType, e.Index))
                { Origin = origin },
            Il2CppRgctxDataType.Class or Il2CppRgctxDataType.Array => new MarkerExpr(MarkerKind.TypeInfo,
                _reg.TryGetType(e.Index, out var rc) ? _names.ResolveTypeDefIndex(rc) : -1,
                $"rgctx_class[{slot}]", usage: new MetadataUsage(0, MetadataUsageKind.TypeInfo, e.Index))
                { Origin = origin },
            _ => null,
        };

        bool OriginSuppliesMethodInstantiation(int targetIndex, int originIndex)
        {
            if ((uint)targetIndex >= (uint)_reg.MethodSpecs.Count
                || (uint)originIndex >= (uint)_reg.MethodSpecs.Count) return false;
            var targetSpec = _reg.MethodSpecs[targetIndex];
            var originSpec = _reg.MethodSpecs[originIndex];
            if ((uint)targetSpec.MethodDefinitionIndex >= (uint)_md.Methods.Length) return false;
            var container = _md.Methods[targetSpec.MethodDefinitionIndex].GenericContainerIndex;
            if ((uint)container >= (uint)_md.GenericContainers.Length) return false;
            return CanUseMethodOrigin(targetSpec, originSpec, _md.GenericContainers[container], ReadInstantiation);
        }

        static MetadataUsage? FindMethodRefUsage(MarkerExpr marker)
        {
            for (Expr? cursor = marker; cursor is not null; cursor = cursor switch
            {
                MarkerExpr mm => mm.Origin ?? mm.Base,
                _ => null,
            })
            {
                if (cursor is MarkerExpr { Usage: { Kind: MetadataUsageKind.MethodRef } methodRef })
                    return methodRef;
            }
            return null;
        }

    }

    /// <summary>
    /// True when a field of <paramref name="originTypeDef"/>, after substituting the origin's class
    /// arguments, has the target declaring type instantiated with those same arguments.
    /// </summary>
    private bool DeclaringTypeWrapsInstantiation(int originTypeDef, int targetTypeDef, TypeSignature[] originClassArgs)
    {
        if ((uint)originTypeDef >= (uint)_md.TypeDefinitions.Length) return false;
        var def = _md.TypeDefinitions[originTypeDef];
        var context = new GenericContext(new GenericInstanceMethodSignature(originClassArgs), null);
        for (var i = def.FieldStart; i < def.FieldStart + def.FieldCount; i++)
        {
            var field = _md.Fields[i];
            if (!_reg.TryGetType(field.TypeIndex, out var fieldType)) continue;
            var sig = _stubs.ToSig(_module, fieldType);
            if (sig is not GenericInstanceTypeSignature generic) continue;
            var closed = generic.InstantiateGenericTypes(context);
            if (TypeDefOf(closed) == targetTypeDef && closed is GenericInstanceTypeSignature closedGi
                && closedGi.TypeArguments.Count == originClassArgs.Length
                && closedGi.TypeArguments.Select((a, idx) => SignatureComparer.Default.Equals(a, originClassArgs[idx])).All(x => x))
                return true;
        }
        return false;
    }

    private Dictionary<int, List<int>>? _methodSpecsByDef;

    /// <summary>
    /// A method RGCTX slot may name the open template of a shared generic body while the
    /// runtime MethodInfo being loaded belongs to a related wrapper method whose spec carries
    /// the concrete class arguments (same name, parameter count, namespace and declaring-type
    /// arity). Close the template with those concrete arguments and return the matching
    /// MethodSpec when one exists in the registration table.
    /// </summary>
    private int CloseRelatedMethodSpec(int templateSpecIndex, int originSpecIndex)
    {
        if (_methodSpecsByDef is null)
        {
            var map = new Dictionary<int, List<int>>();
            for (var i = 0; i < _reg.MethodSpecs.Count; i++)
            {
                var d = _reg.MethodSpecs[i].MethodDefinitionIndex;
                if (!map.TryGetValue(d, out var list)) map[d] = list = [];
                list.Add(i);
            }
            _methodSpecsByDef = map;
        }
        return CloseRelatedMethodSpec(_reg.MethodSpecs, _md.Methods, _md.TypeDefinitions, _md.GenericContainers,
            _md.GetString, ReadInstantiation, DeclaringTypeWrapsInstantiation, templateSpecIndex, originSpecIndex,
            def => _methodSpecsByDef.TryGetValue(def, out var list) ? list : null);
    }

    /// <summary>
    /// Pure form of <see cref="CloseRelatedMethodSpec(int, int)"/> over explicit metadata tables and
    /// instantiation/wrapper readers so wrapper, ambiguity, and missing-spec shapes are testable
    /// without a synthetic registration image.
    /// </summary>
    internal static int CloseRelatedMethodSpec(
        IReadOnlyList<Il2CppMethodSpecRecord> methodSpecs,
        IReadOnlyList<Il2CppMethodDefinition> methods,
        IReadOnlyList<Il2CppTypeDefinition> typeDefinitions,
        IReadOnlyList<Il2CppGenericContainer> genericContainers,
        Func<int, string> stringOf,
        Func<int, GenericInstanceMethodSignature?> readInstantiation,
        Func<int, int, TypeSignature[], bool> declaringTypeWraps,
        int templateSpecIndex,
        int originSpecIndex,
        Func<int, IReadOnlyList<int>?>? candidatesForDefinition = null)
    {
        if ((uint)templateSpecIndex >= (uint)methodSpecs.Count
            || (uint)originSpecIndex >= (uint)methodSpecs.Count)
            return -1;
        var template = methodSpecs[templateSpecIndex];
        if (readInstantiation(template.ClassInstIndex)?.TypeArguments.Any(CallEmitter.HasOpenGenericParam) != true
            && readInstantiation(template.MethodInstIndex)?.TypeArguments.Any(CallEmitter.HasOpenGenericParam) != true)
            return -1;
        var origin = methodSpecs[originSpecIndex];
        if ((uint)template.MethodDefinitionIndex >= (uint)methods.Count
            || (uint)origin.MethodDefinitionIndex >= (uint)methods.Count)
            return -1;
        var templateDef = methods[template.MethodDefinitionIndex];
        var originDef = methods[origin.MethodDefinitionIndex];
        if (templateDef.DeclaringType == originDef.DeclaringType
            || (uint)templateDef.DeclaringType >= (uint)typeDefinitions.Count
            || (uint)originDef.DeclaringType >= (uint)typeDefinitions.Count)
            return -1;
        if (stringOf(templateDef.NameIndex) != stringOf(originDef.NameIndex)
            || templateDef.ParameterCount != originDef.ParameterCount
            || Arity(typeDefinitions[templateDef.DeclaringType].GenericContainerIndex)
                != Arity(typeDefinitions[originDef.DeclaringType].GenericContainerIndex))
            return -1;
        var originClass = readInstantiation(origin.ClassInstIndex)?.TypeArguments.ToArray() ?? [];
        var originMethod = readInstantiation(origin.MethodInstIndex)?.TypeArguments.ToArray() ?? [];
        if (originClass.Any(IsErasedArgument) || originMethod.Any(IsErasedArgument)) return -1;
        if (!declaringTypeWraps(originDef.DeclaringType, templateDef.DeclaringType, originClass))
            return -1;
        var templateClass = readInstantiation(template.ClassInstIndex)?.TypeArguments.ToArray() ?? [];
        var templateMethod = readInstantiation(template.MethodInstIndex)?.TypeArguments.ToArray() ?? [];
        if (templateClass.Length != originClass.Length || templateMethod.Length != originMethod.Length) return -1;
        var context = new GenericContext(
            new GenericInstanceMethodSignature(originClass),
            new GenericInstanceMethodSignature(originMethod));
        var closedClass = templateClass.Length == 0 ? [] : templateClass.Select(a => a.InstantiateGenericTypes(context)).ToArray();
        var closedMethod = templateMethod.Length == 0 ? [] : templateMethod.Select(a => a.InstantiateGenericTypes(context)).ToArray();
        if (closedClass.Any(IsErasedArgument) || closedClass.Any(CallEmitter.HasOpenGenericParam)
            || closedMethod.Any(IsErasedArgument) || closedMethod.Any(CallEmitter.HasOpenGenericParam))
            return -1;
        var candidates = candidatesForDefinition?.Invoke(template.MethodDefinitionIndex);
        if (candidates is null)
        {
            var scanned = new List<int>();
            for (var i = 0; i < methodSpecs.Count; i++)
                if (methodSpecs[i].MethodDefinitionIndex == template.MethodDefinitionIndex) scanned.Add(i);
            candidates = scanned;
        }
        var found = -1;
        foreach (var si in candidates)
        {
            var spec = methodSpecs[si];
            var cls = readInstantiation(spec.ClassInstIndex)?.TypeArguments.ToArray() ?? [];
            var mth = readInstantiation(spec.MethodInstIndex)?.TypeArguments.ToArray() ?? [];
            if (cls.Length != closedClass.Length || mth.Length != closedMethod.Length) continue;
            var match = true;
            for (var i = 0; i < cls.Length && match; i++)
                if (!SignatureComparer.Default.Equals(cls[i], closedClass[i])) match = false;
            for (var i = 0; i < mth.Length && match; i++)
                if (!SignatureComparer.Default.Equals(mth[i], closedMethod[i])) match = false;
            if (!match) continue;
            if (found >= 0) return -1; // ambiguous: refuse to guess between matching specs
            found = si;
        }
        return found;

        int Arity(int container) =>
            (uint)container < (uint)genericContainers.Count ? genericContainers[container].TypeArgc : 0;
    }

    private GenericInstanceMethodSignature? ReadInstantiation(int index) =>
        (uint)index < (uint)_reg.GenericInstVas.Count
            ? new GenericInstanceMethodSignature(_reg.ReadGenericInst(_reg.GenericInstVas[index])
                .TypeArgVas.Select(va => _stubs.ToSig(_module, _reg.GetTypeAt(va))))
            : null;

    internal (TypeSignature[] Class, TypeSignature[] Method)? CloseRgctxCall(MarkerExpr? marker, int methodIndex, int callerType)
    {
        if (marker is not { Base: MarkerExpr { Marker: MarkerKind.RgctxData } }
            || ReadRgctxCallArguments(marker, methodIndex, callerType, 0) is not { } result
            || !result.Substituted)
            return null;
        return (result.Class, result.Method);
    }

    private (TypeSignature[] Class, TypeSignature[] Method, bool Substituted)? ReadRgctxCallArguments(
        MarkerExpr marker, int methodIndex, int callerType, int depth)
    {
        if (depth >= 8 || marker is not { Marker: MarkerKind.MethodInfo, Usage: { Kind: MetadataUsageKind.MethodRef, Index: var specIndex } }
            || (uint)specIndex >= (uint)_reg.MethodSpecs.Count || (uint)methodIndex >= (uint)_md.Methods.Length)
            return null;

        var target = _reg.MethodSpecs[specIndex];
        if (target.MethodDefinitionIndex != methodIndex) return null;
        var classTemplate = ReadInstantiation(target.ClassInstIndex)?.TypeArguments.ToArray() ?? [];
        var methodTemplate = ReadInstantiation(target.MethodInstIndex)?.TypeArguments.ToArray() ?? [];
        var declaration = _md.Methods[methodIndex];
        if (classTemplate.Length != Arity(_md.TypeDefinitions[declaration.DeclaringType].GenericContainerIndex)
            || methodTemplate.Length != Arity(declaration.GenericContainerIndex))
            return null;

        TypeSignature[] template = [.. classTemplate, .. methodTemplate];
        if (!template.Any(CallEmitter.HasOpenGenericParam))
        {
            // A no-open-param template whose argument is the declared constraint bound
            // is the canonical shared spec, not a concrete choice: the real argument
            // is carried by the RGCTX scope, so fall through to the closure below
            // instead of returning the bound as if it were the instantiation.
            var classContainer = _md.TypeDefinitions[declaration.DeclaringType].GenericContainerIndex;
            var boundErased = classTemplate.Select((arg, i) => IsConstraintBoundErasure(arg, classContainer, i)).Any(b => b)
                || methodTemplate.Select((arg, i) => IsConstraintBoundErasure(arg, declaration.GenericContainerIndex, i)).Any(b => b);
            if (template.Any(IsErasedArgument) || boundErased)
            {
                // No open param to substitute from the scope either: the scope can
                // only supply the caller's own parameters positionally when the
                // template mentions them. With a bound-only template there is
                // nothing to close, so refuse rather than lock in the bound.
                return null;
            }
            return (classTemplate, methodTemplate, false);
        }

        if (ReadRgctxScope(marker.Base, callerType, depth) is not { } scope) return null;
        var closed = CloseRgctxArguments(template, new GenericInstanceMethodSignature(scope.Class),
            new GenericInstanceMethodSignature(scope.Method), allowCallerParameters: true);
        return closed is null ? null : (closed[..classTemplate.Length], closed[classTemplate.Length..], true);
    }

    internal bool IsOpenMethodSpec(int specIndex)
    {
        var spec = _reg.MethodSpecs[specIndex];
        return ReadInstantiation(spec.ClassInstIndex)?.TypeArguments.Any(CallEmitter.HasOpenGenericParam) == true
            || ReadInstantiation(spec.MethodInstIndex)?.TypeArguments.Any(CallEmitter.HasOpenGenericParam) == true;
    }

    /// <summary>True when a recovered RGCTX scope carries exactly the owner method's class and method arities.</summary>
    internal bool ScopeMatchesOwner(TypeSignature[] scopeClass, TypeSignature[] scopeMethod, int ownerMethod)
    {
        if ((uint)ownerMethod >= (uint)_md.Methods.Length) return false;
        var owner = _md.Methods[ownerMethod];
        if ((uint)owner.DeclaringType >= (uint)_md.TypeDefinitions.Length) return false;
        return ScopeMatchesArities(scopeClass.Length, scopeMethod.Length,
            Arity(_md.TypeDefinitions[owner.DeclaringType].GenericContainerIndex),
            Arity(owner.GenericContainerIndex));
    }

    /// <summary>True when a recovered scope carries exactly the expected class and method arities.</summary>
    internal static bool ScopeMatchesArities(int scopeClass, int scopeMethod, int expectedClass, int expectedMethod) =>
        scopeClass == expectedClass && scopeMethod == expectedMethod;

    private (TypeSignature[] Class, TypeSignature[] Method)? ReadRgctxScope(Expr? context, int callerType, int depth)
    {
        if (context is MarkerExpr { Marker: MarkerKind.RgctxData, Index: var owner,
            Usage: { Kind: MetadataUsageKind.MethodDef, Index: var declaredOwner }, Base: MarkerExpr origin } && owner == declaredOwner)
        {
            if (IsEntryMethodRgctx(context, CurrentMethodIndex) && (uint)owner < (uint)_md.Methods.Length
                && _md.Methods[owner].DeclaringType == callerType)
                return (ClassParameters(), Parameters(_md.Methods[owner].GenericContainerIndex, GenericParameterType.Method));
            if (ReadRgctxCallArguments(origin, owner, callerType, depth + 1) is { } outer)
                return (outer.Class, outer.Method);
        }
        if (IsEntryClassRgctx(context, callerType) && (uint)callerType < (uint)_md.TypeDefinitions.Length)
            return (ClassParameters(), []);
        if (ArgumentLocations.Abi == NativeAbi.Win64
            && ReadRegisteredClassRgctxOrigin(context, _reg.MethodSpecs, _md.Methods) is { } registered
            && (uint)registered.Owner < (uint)_md.TypeDefinitions.Length)
        {
            var containerIndex = _md.TypeDefinitions[registered.Owner].GenericContainerIndex;
            if ((uint)containerIndex < (uint)_md.GenericContainers.Length
                && _md.GenericContainers[containerIndex] is { IsMethod: 0, TypeArgc: > 0 } container
                && container.OwnerIndex == registered.Owner
                && ReadInstantiation(registered.Spec.ClassInstIndex) is { TypeArguments: var arguments }
                && arguments.Count == container.TypeArgc
                && !arguments.Select((argument, index) => IsErasedArgument(argument)
                    || IsConstraintBoundErasure(argument, containerIndex, index)).Any(erased => erased))
                return (arguments.ToArray(), []);
        }
        return null;

        TypeSignature[] ClassParameters() => Parameters(_md.TypeDefinitions[callerType].GenericContainerIndex, GenericParameterType.Type);
        TypeSignature[] Parameters(int container, GenericParameterType kind) => Enumerable.Range(0, Arity(container))
            .Select(index => (TypeSignature)new GenericParameterSignature(kind, index)).ToArray();
    }

    private int Arity(int container) => (uint)container < (uint)_md.GenericContainers.Length ? _md.GenericContainers[container].TypeArgc : 0;

    internal static bool IsEntryMethodRgctx(Expr? context, int callerMethod) => callerMethod >= 0
        && context is MarkerExpr { Marker: MarkerKind.RgctxData, Index: var owner,
            Usage: { Kind: MetadataUsageKind.MethodDef, Index: var usage },
            Base: MarkerExpr { Marker: MarkerKind.MethodInfo, Index: var entry, IsEntryMethodInfo: true, Base: null, Usage: null } }
        && owner == callerMethod && usage == owner && entry == owner;

    internal static bool IsEntryClassRgctx(Expr? context, int callerType) => callerType >= 0
        && context is MarkerExpr { Marker: MarkerKind.RgctxData, Index: var owner, Usage: null, Base: null,
            Origin: { IsEntryMethodInfo: true } }
        && owner == callerType;

    internal static (int Owner, Il2CppMethodSpecRecord Spec)? ReadRegisteredClassRgctxOrigin(Expr? context,
        IReadOnlyList<Il2CppMethodSpecRecord> specs, IReadOnlyList<Il2CppMethodDefinition> methods)
    {
        if (context is not MarkerExpr { Marker: MarkerKind.RgctxData, Index: >= 0 and var owner, Usage: null, Base: null,
            Origin: { Marker: MarkerKind.MethodInfo, Index: var origin, Base: null, Origin: null, IsEntryMethodInfo: false,
                Usage: { Kind: MetadataUsageKind.MethodRef, Va: > 0, Index: var specIndex } } }
            || origin != specIndex || (uint)specIndex >= (uint)specs.Count)
            return null;
        var spec = specs[specIndex];
        return spec.ClassInstIndex >= 0 && (uint)spec.MethodDefinitionIndex < (uint)methods.Count
            && methods[spec.MethodDefinitionIndex].DeclaringType == owner ? (owner, spec) : null;
    }

    internal static TypeSignature[]? CloseRgctxArguments(IReadOnlyList<TypeSignature> template,
        GenericInstanceMethodSignature? classArgs, GenericInstanceMethodSignature? methodArgs, bool allowCallerParameters = false)
    {
        if (!template.Any(CallEmitter.HasOpenGenericParam)) return null;
        if (!Covers(template, GenericParameterType.Type, classArgs?.TypeArguments.Count ?? 0)
            || !Covers(template, GenericParameterType.Method, methodArgs?.TypeArguments.Count ?? 0))
            return null;
        var context = new GenericContext(classArgs, methodArgs);
        var closed = template.Select(arg => arg.InstantiateGenericTypes(context)).ToArray();
        if (closed.Any(arg => ContainsErasedArgument(arg, allowCallerParameters))) return null;
        return closed;

        static bool Covers(IReadOnlyList<TypeSignature> template, GenericParameterType parameterType, int provided)
        {
            var required = 0;
            foreach (var arg in template) Visit(arg);
            return required <= provided;

            void Visit(TypeSignature signature)
            {
                switch (signature)
                {
                    case GenericParameterSignature parameter when parameter.ParameterType == parameterType:
                        required = Math.Max(required, parameter.Index + 1);
                        break;
                    case GenericInstanceTypeSignature generic:
                        foreach (var argument in generic.TypeArguments) Visit(argument);
                        break;
                    case TypeSpecificationSignature specification:
                        Visit(specification.BaseType);
                        break;
                }
            }
        }
    }

    internal static bool CanUseMethodOrigin(Il2CppMethodSpecRecord target, Il2CppMethodSpecRecord origin,
        Il2CppGenericContainer container, Func<int, GenericInstanceMethodSignature?> readInstantiation)
    {
        if (target.MethodDefinitionIndex != origin.MethodDefinitionIndex || target.ClassInstIndex != origin.ClassInstIndex
            || container.IsMethod == 0 || container.OwnerIndex != target.MethodDefinitionIndex || container.TypeArgc <= 0
            || target.MethodInstIndex < 0 || origin.MethodInstIndex < 0
            || readInstantiation(target.MethodInstIndex) is not { } targetArgs
            || readInstantiation(origin.MethodInstIndex) is not { } originArgs
            || targetArgs.TypeArguments.Count != container.TypeArgc || originArgs.TypeArguments.Count != container.TypeArgc
            || originArgs.TypeArguments.Any(IsErasedArgument))
            return false;

        var context = new GenericContext(null, originArgs);
        return targetArgs.TypeArguments.Any(CallEmitter.HasOpenGenericParam)
            && targetArgs.TypeArguments.Select(arg => arg.InstantiateGenericTypes(context))
                .SequenceEqual(originArgs.TypeArguments, SignatureComparer.Default);
    }

    internal static bool IsErasedArgument(TypeSignature type) => ContainsErasedArgument(type, false);

    /// <summary>Erasure with caller type parameters allowed: an open `T` from the caller's own
    /// generic context is a legitimate instantiation argument, not a canonical erasure. Only
    /// `object` (the canonical spec's placeholder) counts.</summary>
    internal static bool IsErasedArgumentAllowCallerParameters(TypeSignature type) => ContainsErasedArgument(type, true);

    /// <summary>True when an instantiation argument is exactly the declared constraint bound of
    /// the generic parameter it fills. The canonical shared-body spec stores that bound in the
    /// slot (e.g. <c>UnityEngine.Object</c> for <c>T where T : UnityEngine.Object</c>, an
    /// interface bound for <c>Value where Value : IBufferMessage</c>), which is not erased by
    /// the object test but is just as placeholder: the real argument differed per call site
    /// and is carried only by the RGCTX closure. Recognizing the bound keeps the placeholder
    /// from locking in as if concrete; the closure then substitutes the caller's own
    /// parameter or the concrete instantiation the call site actually used.</summary>
    internal bool IsConstraintBoundErasure(TypeSignature type, int containerIndex, int parameterIndex)
    {
        if ((uint)containerIndex >= (uint)_md.GenericContainers.Length) return false;
        var container = _md.GenericContainers[containerIndex];
        if (parameterIndex < 0 || parameterIndex >= container.TypeArgc) return false;
        var gpIndex = container.GenericParameterStart + parameterIndex;
        if ((uint)gpIndex >= (uint)_md.GenericParameters.Length) return false;
        var gp = _md.GenericParameters[gpIndex];
        for (var ci = 0; ci < gp.ConstraintsCount; ci++)
        {
            var idx = gp.ConstraintsStart + ci;
            if ((uint)idx >= (uint)_md.GenericParameterConstraints.Length) continue;
            var constraint = _stubs.ToSig(_module, _md.GenericParameterConstraints[idx]);
            if (constraint is null) continue;
            if (SignatureComparer.Default.Equals(type, constraint)) return true;
        }
        return false;
    }

    private static bool ContainsErasedArgument(TypeSignature type, bool allowCallerParameters) => type switch
    {
        GenericParameterSignature => !allowCallerParameters,
        GenericInstanceTypeSignature generic => generic.TypeArguments.Any(arg => ContainsErasedArgument(arg, allowCallerParameters)),
        TypeSpecificationSignature specification => ContainsErasedArgument(specification.BaseType, allowCallerParameters),
        _ => type.ElementType == ElementType.Object || CallEmitter.HasOpenGenericParam(type),
    };

    private TypeSignature? StaticOwnerSignature(MarkerExpr marker) =>
        marker.ResolvedType
        ?? (marker.Usage is { Kind: MetadataUsageKind.TypeInfo } su ? _stubs.ToSig(_module, su.Index) : null);

    private ResolvedField? FindContainingStatic(int td, long disp, TypeSignature? ownerSig = null)
    {
        var list = FieldsOf(td).Where(f => f.IsStatic && f.DeclaringTypeDef == td && disp > f.Offset);
        var match = list.Select(f => (f, t: FieldType(f, ownerSig)))
            .Where(x => Expr.KindOf(x.t) == ValueKind.Struct && disp < x.f.Offset + ValueSize(x.t))
            .Select(x => (ResolvedField?)x.f).FirstOrDefault();
        if (match is not null || ownerSig is not GenericInstanceTypeSignature) return match;
        return ComputedStaticFields(td, ownerSig).Where(f => disp > f.Offset)
            .Select(f => (f, t: FieldType(f, ownerSig)))
            .Where(x => Expr.KindOf(x.t) == ValueKind.Struct && disp < x.f.Offset + ValueSize(x.t))
            .Select(x => (ResolvedField?)x.f).FirstOrDefault();
    }

}
