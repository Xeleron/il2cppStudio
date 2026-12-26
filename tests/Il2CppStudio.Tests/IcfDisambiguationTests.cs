using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Tests;

[Collection(TemplateBuildCollection.Name)]
public sealed class IcfDisambiguationTests(TemplateBuildFixture fx)
{
    [Fact]
    public void Choose_UsesCallerAffinity_ReturnUsage_And_CrossCallerConsensus_WhenReceiverAmbiguous()
    {
        var ws = fx.Workspace;
        var md = ws.Metadata;
        var reg = ws.Registration!;
        var names = ws.Names;

        // Pick two unrelated methods from different assemblies / namespaces and different return kinds:
        // (1) UnityEngine.Application::Quit (void) or a non-Assembly-CSharp method
        // (2) Assembly-CSharp GameControllerScript method (or float-returning method)
        var acsType = ws.Model.Types.First(t => t.ImageName == "Assembly-CSharp.dll" && t.Methods.Count > 0 && t.Methods.Any(m => !m.IsStatic && m.ParameterNames.Count == 0));
        var acsMethod = acsType.Methods.First(m => m.ParameterNames.Count == 0);

        var otherType = ws.Model.Types.First(t =>
            t.ImageName != "Assembly-CSharp.dll"
            && (md.TypeDefinitions[t.Index].Flags & 0x7) is 1 or 2
            && !t.Raw.IsValueType
            && t.Methods.Any(m => m.ParameterNames.Count == 0 && !m.Name.Contains('.')));
        var otherMethod = otherType.Methods.First(m => m.ParameterNames.Count == 0 && !m.Name.Contains('.'));

        var fakeVa = 0x140001000UL;
        var cOther = new NativeSymbol(fakeVa, otherMethod.Index, -1, $"{otherType.FullName}::{otherMethod.Name}", null);
        var cAcs = new NativeSymbol(fakeVa, acsMethod.Index, -1, $"{acsType.FullName}::{acsMethod.Name}", null);

        // 1. Caller assembly affinity prefers candidate from caller's assembly when receiverTypeDef == -1.
        var chosenAffinity = IcfResolver.Choose(
            [cOther, cAcs],
            receiverTypeDef: -1,
            md, reg, names,
            context: new IcfCallContext(CallerTypeDef: acsType.Index, CallerMethodIndex: acsMethod.Index));
        Assert.Equal(acsMethod.Index, chosenAffinity!.MethodIndex);

        // 2. Return value usage: void vs float returner from same assembly
        var voidMethod = FindMethodWithReturn(ws, Il2CppTypeEnum.Void);
        var floatMethod = FindMethodWithReturn(ws, Il2CppTypeEnum.R4);
        Assert.NotNull(voidMethod);
        Assert.NotNull(floatMethod);

        var cVoid = new NativeSymbol(fakeVa, voidMethod!.Value.Method.Index, -1, $"{voidMethod.Value.Type.FullName}::{voidMethod.Value.Method.Name}", null);
        var cFloat = new NativeSymbol(fakeVa, floatMethod!.Value.Method.Index, -1, $"{floatMethod.Value.Type.FullName}::{floatMethod.Value.Method.Name}", null);

        var chosenFloat = IcfResolver.Choose(
            [cVoid, cFloat],
            receiverTypeDef: -1,
            md, reg, names,
            context: new IcfCallContext(ReturnValueUsed: true, ExpectedReturnKind: ValueKind.R4));
        Assert.Equal(floatMethod.Value.Method.Index, chosenFloat!.MethodIndex);

        // 3. Cross-caller consensus profile (multiple callers reading XMM0) selects float returner even with single-site hint omitted
        var profile = new IcfCrossCallerProfile();
        var stats = profile.GetOrAdd(fakeVa);
        stats.SiteCount = 5;
        stats.ReturnFloatUsedCount = 4;

        var chosenByProfile = IcfResolver.Choose(
            [cVoid, cFloat],
            receiverTypeDef: -1,
            md, reg, names,
            context: new IcfCallContext(CrossCallerProfile: profile));
        Assert.Equal(floatMethod.Value.Method.Index, chosenByProfile!.MethodIndex);

        // 4. Direct receiver match (depth == 0) still dominates over cross-caller profile
        var chosenDirect = IcfResolver.Choose(
            [cVoid, cFloat],
            receiverTypeDef: voidMethod.Value.Type.Index,
            md, reg, names,
            context: new IcfCallContext(CrossCallerProfile: profile));
        Assert.Equal(voidMethod.Value.Method.Index, chosenDirect!.MethodIndex);
    }

    [Fact]
    public void Choose_PrefersBaseOverrideSlot_OverNearerUnrelatedVirtualOnPath()
    {
        var ws = fx.Workspace;
        var md = ws.Metadata;
        var reg = ws.Registration!;
        var names = ws.Names;

        int? derived = null;
        var callerMethod = -1;
        var baseMethod = -1;
        var nearMethod = -1;
        for (var t = 0; t < md.TypeDefinitions.Length && derived is null; t++)
        {
            var chain = Chain(t);
            if (chain.Count < 3) continue;
            var td = md.TypeDefinitions[t];
            for (var m = td.MethodStart; m < td.MethodStart + td.MethodCount; m++)
            {
                var cm = md.Methods[m];
                if ((cm.Flags & 0x00C0) != 0x0040 || cm.Slot == ushort.MaxValue || cm.ParameterCount != 0) continue;
                if (VTableResolver.Resolve(md, chain[1], cm.Slot, reg, names) is not { MethodIndex: >= 0 } resolved) continue;
                if (!chain.Skip(2).Contains(md.Methods[resolved.MethodIndex].DeclaringType)) continue;
                var parent = md.TypeDefinitions[chain[1]];
                var near = -1;
                for (var nm = parent.MethodStart; nm < parent.MethodStart + parent.MethodCount; nm++)
                {
                    var pm = md.Methods[nm];
                    if (pm.DeclaringType == chain[1] && pm.Slot != cm.Slot && pm.Slot != ushort.MaxValue
                        && (pm.Flags & 0x0040) != 0 && (pm.Flags & 0x7) == 6 && pm.ParameterCount == 0)
                    { near = nm; break; }
                }
                if (near < 0) continue;
                derived = t;
                callerMethod = m;
                baseMethod = resolved.MethodIndex;
                nearMethod = near;
                break;
            }
        }
        Assert.NotNull(derived);

        var fakeVa = 0x140001000UL;
        var cBase = new NativeSymbol(fakeVa, baseMethod, -1, "base", null);
        var cNear = new NativeSymbol(fakeVa, nearMethod, -1, "near", null);
        var chosen = IcfResolver.Choose([cNear, cBase], derived!.Value, md, reg, names,
            context: new IcfCallContext(CallerTypeDef: derived.Value, CallerMethodIndex: callerMethod));
        Assert.Equal(baseMethod, chosen!.MethodIndex);

        List<int> Chain(int typeDef)
        {
            var result = new List<int>();
            for (var cur = typeDef; (uint)cur < (uint)md.TypeDefinitions.Length && result.Count < 32 && !result.Contains(cur);)
            {
                result.Add(cur);
                var parentIndex = md.TypeDefinitions[cur].ParentIndex;
                cur = parentIndex >= 0 && reg.TryGetType(parentIndex, out var parentRec) ? names.ResolveTypeDefIndex(parentRec) : -1;
            }
            return result;
        }
    }


    [Fact]
    public void Choose_UsesAccessibilityWitness_ForPublicPrivateTwins_AndDeclinesForDeclaringCaller()
    {
        var ws = fx.Workspace;
        var md = ws.Metadata;
        var reg = ws.Registration!;
        var names = ws.Names;

        // A public static method folded with a private static twin of the same shape on
        // the same unrelated type: a caller in another type cannot name the private
        // candidate, so the public one is identified structurally.
        int declType = -1, publicMethod = -1, privateMethod = -1;
        for (var t = 0; t < md.TypeDefinitions.Length && publicMethod < 0; t++)
        {
            var td = md.TypeDefinitions[t];
            if ((td.Flags & 0x7) is not (1 or 2)) continue;
            for (var m = td.MethodStart; m < td.MethodStart + td.MethodCount && publicMethod < 0; m++)
            {
                var pub = md.Methods[m];
                if ((pub.Flags & 0x7) != 6 || (pub.Flags & 0x10) == 0) continue;
                for (var n = td.MethodStart; n < td.MethodStart + td.MethodCount; n++)
                {
                    var priv = md.Methods[n];
                    if ((priv.Flags & 0x7) != 1 || (priv.Flags & 0x10) == 0
                        || priv.ParameterCount != pub.ParameterCount
                        || priv.ReturnType != pub.ReturnType) continue;
                    declType = t; publicMethod = m; privateMethod = n;
                    break;
                }
            }
        }
        Assert.True(publicMethod >= 0, "fixture has no public/private static twin pair");

        var callerType = ws.Model.Types.First(t => t.Index != declType && t.Methods.Count > 0);
        var fakeVa = 0x140001000UL;
        var cPublic = new NativeSymbol(fakeVa, publicMethod, -1, "public", null);
        var cPrivate = new NativeSymbol(fakeVa, privateMethod, -1, "private", null);

        var chosen = IcfResolver.Choose([cPrivate, cPublic], receiverTypeDef: -1, md, reg, names,
            context: new IcfCallContext(CallerTypeDef: callerType.Index, CallerMethodIndex: callerType.Methods[0].Index));
        Assert.Equal(publicMethod, chosen!.MethodIndex);

        // The declaring type itself can name both candidates: no witness, decline.
        var declined = IcfResolver.Choose([cPrivate, cPublic], receiverTypeDef: -1, md, reg, names,
            context: new IcfCallContext(CallerTypeDef: declType, CallerMethodIndex: publicMethod));
        Assert.Null(declined);
    }

    [Fact]
    public void Choose_UsesDirectBaseConstructorWitness_InsideConstructor()
    {
        var ws = fx.Workspace;
        var md = ws.Metadata;
        var reg = ws.Registration!;
        var names = ws.Names;

        List<int> Chain(int typeDef)
        {
            var result = new List<int>();
            for (var cur = typeDef; (uint)cur < (uint)md.TypeDefinitions.Length && result.Count < 32 && !result.Contains(cur);)
            {
                result.Add(cur);
                var parentIndex = md.TypeDefinitions[cur].ParentIndex;
                cur = parentIndex >= 0 && reg.TryGetType(parentIndex, out var parentRec) ? names.ResolveTypeDefIndex(parentRec) : -1;
            }
            return result;
        }

        int CtorOf(int typeDef, int paramCount)
        {
            var td = md.TypeDefinitions[typeDef];
            for (var m = td.MethodStart; m < td.MethodStart + td.MethodCount; m++)
                if (md.GetString(md.Methods[m].NameIndex) == ".ctor" && md.Methods[m].ParameterCount == paramCount)
                    return m;
            return -1;
        }

        var callerType = -1; var callerCtor = -1; var baseCtor = -1; var grandBaseCtor = -1;
        for (var t = 0; t < md.TypeDefinitions.Length && callerType < 0; t++)
        {
            var chain = Chain(t);
            if (chain.Count < 3) continue;
            var own = CtorOf(t, 0);
            var direct = CtorOf(chain[1], 0);
            var grand = CtorOf(chain[2], 0);
            if (own < 0 || direct < 0 || grand < 0) continue;
            callerType = t; callerCtor = own; baseCtor = direct; grandBaseCtor = grand;
        }
        Assert.True(callerType >= 0, "fixture has no three-level constructor chain");

        var fakeVa = 0x140001000UL;
        var cBase = new NativeSymbol(fakeVa, baseCtor, -1, "base", null);
        var cGrand = new NativeSymbol(fakeVa, grandBaseCtor, -1, "grand", null);

        // Inside the constructor, a call on `this` binds to the direct base constructor
        // even though the grand-base constructor folded into the same body.
        var chosen = IcfResolver.Choose([cGrand, cBase], callerType, md, reg, names,
            receiverIsNewObject: true,
            context: new IcfCallContext(CallerTypeDef: callerType, CallerMethodIndex: callerCtor));
        Assert.Equal(baseCtor, chosen!.MethodIndex);

        // Outside a constructor there is no such witness: both candidates sit on the
        // receiver chain and the call declines.
        var otherMethod = -1;
        var callerDef = md.TypeDefinitions[callerType];
        for (var m = callerDef.MethodStart; m < callerDef.MethodStart + callerDef.MethodCount; m++)
            if (md.GetString(md.Methods[m].NameIndex) != ".ctor") { otherMethod = m; break; }
        if (otherMethod >= 0)
        {
            var declined = IcfResolver.Choose([cGrand, cBase], callerType, md, reg, names,
                context: new IcfCallContext(CallerTypeDef: callerType, CallerMethodIndex: otherMethod));
            Assert.Null(declined);
        }
    }

    [Fact]
    public void Choose_UsesProvenArgumentType_ToSeparateSameNameOverloads()
    {
        var ws = fx.Workspace;
        var md = ws.Metadata;
        var reg = ws.Registration!;
        var names = ws.Names;

        // Two same-name instance overloads on one type, one taking a string and one
        // taking an integral: a proven string argument identifies the string overload,
        // and with no argument evidence the pair must still decline.
        (int Type, int StringMethod, int IntegralMethod)? found = null;
        for (var t = 0; t < md.TypeDefinitions.Length && found is null; t++)
        {
            var td = md.TypeDefinitions[t];
            if (td.IsValueType) continue;
            var byName = new Dictionary<string, List<int>>();
            for (var m = td.MethodStart; m < td.MethodStart + td.MethodCount; m++)
            {
                var def = md.Methods[m];
                if ((def.Flags & 0x10) != 0 || def.ParameterCount != 1) continue;
                if (!reg.TryGetType(def.ReturnType, out var ret) || ret.Type == Il2CppTypeEnum.ValueType) continue;
                var name = md.GetString(def.NameIndex);
                if (name.Contains('.') || name.Contains('<')) continue;
                if (!byName.TryGetValue(name, out var list)) byName[name] = list = [];
                list.Add(m);
            }
            foreach (var (_, overloads) in byName)
            {
                int? stringMethod = null, integralMethod = null;
                foreach (var m in overloads)
                {
                    var pi = md.Methods[m].ParameterStart;
                    if (!reg.TryGetType(md.Parameters[pi].TypeIndex, out var param) || param.ByRef) continue;
                    if (param.Type == Il2CppTypeEnum.String) stringMethod = m;
                    else if (param.Type is Il2CppTypeEnum.I4 or Il2CppTypeEnum.I8) integralMethod = m;
                }
                if (stringMethod is not null && integralMethod is not null)
                {
                    found = (t, stringMethod.Value, integralMethod.Value);
                    break;
                }
            }
        }
        Assert.NotNull(found);
        var (typeDef, stringOverload, integralOverload) = found!.Value;
        var fakeVa = 0x140001000UL;
        var cString = new NativeSymbol(fakeVa, stringOverload, -1, "string-overload", null);
        var cIntegral = new NativeSymbol(fakeVa, integralOverload, -1, "integral-overload", null);

        var stringType = new AsmResolver.DotNet.ModuleDefinition("synthetic").CorLibTypeFactory.String;
        var chosen = IcfResolver.Choose([cIntegral, cString], typeDef, md, reg, names,
            context: new IcfCallContext(NativeArguments:
            [
                new IcfNativeArgument(Kind: ValueKind.Ref, TypeDef: typeDef),
                new IcfNativeArgument(stringType, ValueKind.Ref),
            ]));
        Assert.Equal(stringOverload, chosen!.MethodIndex);

        // No argument evidence: identical receiver evidence for both overloads declines.
        var declined = IcfResolver.Choose([cIntegral, cString], typeDef, md, reg, names);
        Assert.Null(declined);
    }

    [Fact]
    public void Choose_FreshAllocationCtor_RequiresExactDeclaringType()
    {
        var ws = fx.Workspace;
        var md = ws.Metadata;
        var reg = ws.Registration!;
        var names = ws.Names;

        // A derived type and its base both declare a parameterless constructor: on a
        // fresh allocation of the derived type only the derived constructor is proven;
        // inside a constructor body (receiver is `this`) both remain witnesses and the
        // pair declines rather than guessing the chain step.
        (int Derived, int DerivedCtor, int BaseCtor)? found = null;
        for (var t = 0; t < md.TypeDefinitions.Length && found is null; t++)
        {
            var td = md.TypeDefinitions[t];
            if (td.IsValueType || td.ParentIndex < 0) continue;
            if (!reg.TryGetType(td.ParentIndex, out var parentRec)) continue;
            var baseDef = names.ResolveTypeDefIndex(parentRec);
            if ((uint)baseDef >= (uint)md.TypeDefinitions.Length) continue;
            var derivedCtor = ParameterlessCtor(t);
            var baseCtor = ParameterlessCtor(baseDef);
            if (derivedCtor >= 0 && baseCtor >= 0) found = (t, derivedCtor, baseCtor);
        }
        Assert.NotNull(found);
        var (derived, derivedCtorIndex, baseCtorIndex) = found!.Value;
        var fakeVa = 0x140001000UL;
        var cDerived = new NativeSymbol(fakeVa, derivedCtorIndex, -1, "derived-ctor", null);
        var cBase = new NativeSymbol(fakeVa, baseCtorIndex, -1, "base-ctor", null);

        var chosen = IcfResolver.Choose([cBase, cDerived], derived, md, reg, names,
            receiverIsNewObject: true,
            context: new IcfCallContext(ReceiverIsFreshAllocation: true));
        Assert.Equal(derivedCtorIndex, chosen!.MethodIndex);

        var declined = IcfResolver.Choose([cBase, cDerived], derived, md, reg, names,
            receiverIsNewObject: true);
        Assert.Null(declined);

        int ParameterlessCtor(int typeDef)
        {
            var td = md.TypeDefinitions[typeDef];
            for (var m = td.MethodStart; m < td.MethodStart + td.MethodCount; m++)
                if (md.GetString(md.Methods[m].NameIndex) == ".ctor"
                    && md.Methods[m].ParameterCount == 0 && (md.Methods[m].Flags & 0x10) == 0)
                    return m;
            return -1;
        }
    }

    [Fact]
    public void Choose_CanonicalisesKnownAliasPair_AndDeclinesAmbiguousShapes()
    {
        var ws = fx.Workspace;
        var md = ws.Metadata;
        var reg = ws.Registration!;
        var names = ws.Names;
        var fakeVa = 0x140001000UL;

        int TypeOf(string fullName)
        {
            for (var t = 0; t < md.TypeDefinitions.Length; t++)
                if (names.TypeDefName(t, true) == fullName) return t;
            return -1;
        }

        int MethodOf(int typeDef, string name, int paramCount)
        {
            var td = md.TypeDefinitions[typeDef];
            for (var m = td.MethodStart; m < td.MethodStart + td.MethodCount; m++)
                if (md.GetString(md.Methods[m].NameIndex) == name && md.Methods[m].ParameterCount == paramCount)
                    return m;
            return -1;
        }

        NativeSymbol Cand(int methodIndex) => new(fakeVa, methodIndex, -1, "cand", null);

        // Static alias pair: the canonical spelling wins regardless of candidate order.
        var stringTd = TypeOf("System.String");
        Assert.True(stringTd >= 0, "fixture has no System.String");
        var equals = MethodOf(stringTd, "Equals", 2);
        var opEquality = MethodOf(stringTd, "op_Equality", 2);
        var opInequality = MethodOf(stringTd, "op_Inequality", 2);
        Assert.True(equals >= 0 && opEquality >= 0 && opInequality >= 0, "fixture lacks the string equality trio");
        var callerType = ws.Model.Types.First(t => t.Index != stringTd && t.DeclaringType is null
            && t.FullName is not ("UnityEngine.MonoBehaviour" or "UnityEngine.Renderer") && t.Methods.Count > 0);
        var callerCtx = new IcfCallContext(CallerTypeDef: callerType.Index, CallerMethodIndex: callerType.Methods[0].Index);

        var chosen = IcfResolver.Choose([Cand(opEquality), Cand(equals)], stringTd, md, reg, names, context: callerCtx);
        Assert.Equal(equals, chosen!.MethodIndex);
        // Canonicalisation is annotated, not silent: the note names both spellings.
        Assert.NotNull(chosen.AliasNote);
        Assert.Contains("Equals", chosen.AliasNote);
        Assert.Contains("op_Equality", chosen.AliasNote);
        Assert.Contains("not recoverable", chosen.AliasNote);

        // A third accessible same-shape candidate is ambiguity, not an alias pair.
        var declinedThird = IcfResolver.Choose(
            [Cand(opEquality), Cand(equals), Cand(opInequality)], stringTd, md, reg, names, context: callerCtx);
        Assert.Null(declinedThird);

        // Instance alias pair on the receiver's chain: canonical public spelling.
        var monoTd = TypeOf("UnityEngine.MonoBehaviour");
        Assert.True(monoTd >= 0, "fixture has no MonoBehaviour");
        var startAuto = MethodOf(monoTd, "StartCoroutine_Auto", 1);
        Assert.True(startAuto >= 0, "fixture lacks the coroutine pair");
        // StartCoroutine also has a string overload; the alias is the overload whose
        // parameter type matches the internal spelling exactly.
        var start = -1;
        var monoDef = md.TypeDefinitions[monoTd];
        for (var m = monoDef.MethodStart; m < monoDef.MethodStart + monoDef.MethodCount; m++)
        {
            var def = md.Methods[m];
            if (md.GetString(def.NameIndex) == "StartCoroutine" && def.ParameterCount == 1
                && md.Parameters[def.ParameterStart].TypeIndex
                   == md.Parameters[md.Methods[startAuto].ParameterStart].TypeIndex)
                start = m;
        }
        Assert.True(start >= 0, "fixture lacks the coroutine pair");
        var chosenInstance = IcfResolver.Choose([Cand(startAuto), Cand(start)], monoTd, md, reg, names, context: callerCtx);
        Assert.Equal(start, chosenInstance!.MethodIndex);

        // The same pair with a receiver outside the declaring type's chain declines:
        // nothing proves the receiver could carry either spelling.
        var declinedReceiver = IcfResolver.Choose([Cand(startAuto), Cand(start)], stringTd, md, reg, names, context: callerCtx);
        Assert.Null(declinedReceiver);

        // A private implementation twin is eliminated by accessibility first, leaving
        // the alias pair; the canonical setter is emitted.
        var rendererTd = TypeOf("UnityEngine.Renderer");
        Assert.True(rendererTd >= 0, "fixture has no Renderer");
        var setMaterial = MethodOf(rendererTd, "set_material", 1);
        var setShared = MethodOf(rendererTd, "set_sharedMaterial", 1);
        var setPrivate = MethodOf(rendererTd, "SetMaterial", 1);
        Assert.True(setMaterial >= 0 && setShared >= 0, "fixture lacks the material setters");
        var setterCands = setPrivate >= 0
            ? new[] { Cand(setPrivate), Cand(setShared), Cand(setMaterial) }
            : new[] { Cand(setShared), Cand(setMaterial) };
        var chosenSetter = IcfResolver.Choose(setterCands, rendererTd, md, reg, names, context: callerCtx);
        Assert.Equal(setMaterial, chosenSetter!.MethodIndex);
    }

    [Fact]
    public void Choose_ValueTypeReceiver_EliminatesUnrelatedStructTwins_BeforeAlias()
    {
        var ws = fx.Workspace;
        var md = ws.Metadata;
        var reg = ws.Registration!;
        var names = ws.Names;
        var fakeVa = 0x140001000UL;

        int TypeOf(string fullName)
        {
            for (var t = 0; t < md.TypeDefinitions.Length; t++)
                if (names.TypeDefName(t, true) == fullName) return t;
            return -1;
        }

        int MethodOf(int typeDef, string name, int paramCount)
        {
            var td = md.TypeDefinitions[typeDef];
            for (var m = td.MethodStart; m < td.MethodStart + td.MethodCount; m++)
                if (md.GetString(md.Methods[m].NameIndex) == name && md.Methods[m].ParameterCount == paramCount)
                    return m;
            return -1;
        }

        NativeSymbol Cand(int methodIndex) => new(fakeVa, methodIndex, -1, "cand", null);

        var rectTd = TypeOf("UnityEngine.Rect");
        Assert.True(rectTd >= 0, "fixture has no Rect");
        var getX = MethodOf(rectTd, "get_x", 0);
        var getXMin = MethodOf(rectTd, "get_xMin", 0);
        var getWidth = MethodOf(rectTd, "get_width", 0);
        Assert.True(getX >= 0 && getXMin >= 0 && getWidth >= 0, "fixture lacks the Rect getters");

        // An unrelated public struct with a public parameterless float getter:
        // folded into the same body, but a Rect receiver cannot carry it.
        var unrelatedGetter = -1;
        var otherStructTd = -1;
        for (var t = 0; t < md.TypeDefinitions.Length && unrelatedGetter < 0; t++)
        {
            var td = md.TypeDefinitions[t];
            if (t == rectTd || !td.IsValueType || (td.Flags & 0x7) is not (1 or 2)) continue;
            if (otherStructTd < 0) otherStructTd = t;
            for (var m = td.MethodStart; m < td.MethodStart + td.MethodCount; m++)
            {
                var def = md.Methods[m];
                if (def.ParameterCount != 0 || (def.Flags & 0x10) != 0 || (def.Flags & 0x7) != 6) continue;
                if (!reg.TryGetType(def.ReturnType, out var ret) || ret.Type != Il2CppTypeEnum.R4) continue;
                if (md.GetString(def.NameIndex).Contains('.')) continue;
                unrelatedGetter = m;
                break;
            }
        }
        Assert.True(unrelatedGetter >= 0, "fixture has no unrelated struct getter");
        var unrelatedTd = md.Methods[unrelatedGetter].DeclaringType;
        otherStructTd = -1;
        for (var t = 0; t < md.TypeDefinitions.Length; t++)
        {
            var td = md.TypeDefinitions[t];
            if (t != rectTd && t != unrelatedTd && td.IsValueType && (td.Flags & 0x7) is 1 or 2)
            { otherStructTd = t; break; }
        }
        Assert.True(otherStructTd >= 0, "fixture has no second struct");

        var callerType = ws.Model.Types.First(t => t.Index != rectTd && t.DeclaringType is null && t.Methods.Count > 0);
        var callerCtx = new IcfCallContext(CallerTypeDef: callerType.Index, CallerMethodIndex: callerType.Methods[0].Index);

        // The Rect receiver eliminates the unrelated struct twin, leaving the
        // alias pair; the canonical spelling is emitted.
        var chosen = IcfResolver.Choose(
            [Cand(unrelatedGetter), Cand(getXMin), Cand(getX)], rectTd, md, reg, names, context: callerCtx);
        Assert.Equal(getX, chosen!.MethodIndex);

        // A third getter on the receiver's own type is ambiguity, not an alias pair.
        var declinedThird = IcfResolver.Choose(
            [Cand(unrelatedGetter), Cand(getXMin), Cand(getX), Cand(getWidth)], rectTd, md, reg, names, context: callerCtx);
        Assert.Null(declinedThird);

        // A receiver of some other struct type proves none of the candidates.
        var declinedReceiver = IcfResolver.Choose(
            [Cand(unrelatedGetter), Cand(getXMin), Cand(getX)], otherStructTd, md, reg, names, context: callerCtx);
        Assert.Null(declinedReceiver);
    }

    [Fact]
    public void Choose_FreshAllocation_IdentifiesBaseConstructorAmongEmptyBodies()
    {
        var ws = fx.Workspace;
        var md = ws.Metadata;
        var reg = ws.Registration!;
        var names = ws.Names;
        var fakeVa = 0x140001000UL;

        int TypeOf(string fullName)
        {
            for (var t = 0; t < md.TypeDefinitions.Length; t++)
                if (names.TypeDefName(t, true) == fullName) return t;
            return -1;
        }

        int MethodOf(int typeDef, string name, int paramCount)
        {
            var td = md.TypeDefinitions[typeDef];
            for (var m = td.MethodStart; m < td.MethodStart + td.MethodCount; m++)
                if (md.GetString(md.Methods[m].NameIndex) == name && md.Methods[m].ParameterCount == paramCount)
                    return m;
            return -1;
        }

        NativeSymbol Cand(int methodIndex) => new(fakeVa, methodIndex, -1, "cand", null);

        var objectTd = TypeOf("System.Object");
        var gcTd = TypeOf("System.GC");
        Assert.True(objectTd >= 0 && gcTd >= 0, "fixture lacks Object/GC");
        var objectCtor = MethodOf(objectTd, ".ctor", 0);
        var finalize = MethodOf(objectTd, "Finalize", 0);
        var keepAlive = MethodOf(gcTd, "KeepAlive", 1);
        Assert.True(objectCtor >= 0 && finalize >= 0 && keepAlive >= 0, "fixture lacks empty-body candidates");

        // A reference type deriving directly from Object, with no public
        // parameterless instance method of its own in the candidate set.
        var receiverTd = -1;
        var disposeMethod = -1;
        for (var t = 0; t < md.TypeDefinitions.Length && receiverTd < 0; t++)
        {
            var td = md.TypeDefinitions[t];
            if (td.IsValueType || td.ParentIndex < 0) continue;
            if (!reg.TryGetType(td.ParentIndex, out var parentRec)
                || names.ResolveTypeDefIndex(parentRec) != objectTd) continue;
            var dispose = MethodOf(t, "Dispose", 0);
            if (dispose >= 0 && (md.Methods[dispose].Flags & 0x7) == 6
                && (md.Methods[dispose].Flags & 0x10) == 0)
            { receiverTd = t; disposeMethod = dispose; }
        }
        Assert.True(receiverTd >= 0, "fixture has no Object-derived type with a public Dispose");

        var callerType = ws.Model.Types.First(t => t.Index != receiverTd && t.DeclaringType is null && t.Methods.Count > 0);
        IcfCallContext Context(bool fresh) => new(
            CallerTypeDef: callerType.Index,
            CallerMethodIndex: callerType.Methods[0].Index,
            ReturnValueUsed: false,
            NativeArguments:
            [
                new IcfNativeArgument(Kind: ValueKind.Ref, TypeDef: receiverTd),
                new IcfNativeArgument(Kind: ValueKind.I8, IsConstant: true, ConstantValue: 0),
            ],
            ReceiverIsFreshAllocation: fresh);

        var candidates = new[] { Cand(finalize), Cand(keepAlive), Cand(objectCtor) };
        var chosen = IcfResolver.Choose(candidates, receiverTd, md, reg, names, context: Context(fresh: true));
        Assert.Equal(objectCtor, chosen!.MethodIndex);

        // Without fresh-allocation provenance the same call could be a
        // keep-alive on an existing object: decline.
        var declined = IcfResolver.Choose(candidates, receiverTd, md, reg, names, context: Context(fresh: false));
        Assert.Null(declined);

        // A public Dispose on the receiver's own type could be this call.
        var blocked = IcfResolver.Choose(
            [Cand(finalize), Cand(disposeMethod), Cand(objectCtor)], receiverTd, md, reg, names,
            context: Context(fresh: true));
        Assert.Null(blocked);
    }

    [Fact]
    public void TryCanonicalAlias_OnlyMatchesTablePairs()
    {
        Assert.True(IcfResolver.TryCanonicalAlias("System.String", "op_Equality", "Equals", out var canonical));
        Assert.Equal("Equals", canonical);
        Assert.False(IcfResolver.TryCanonicalAlias("System.String", "Equals", "op_Inequality", out _));
        Assert.False(IcfResolver.TryCanonicalAlias("System.Object", "Equals", "op_Equality", out _));
        Assert.False(IcfResolver.TryCanonicalAlias("UnityEngine.MonoBehaviour", "StartCoroutine", "StopCoroutine", out _));
    }

    [Fact]
    public void BaseOverrideWitness_RejectsNewSlotVirtualFlags()
    {
        Assert.True(IcfResolver.IsBaseOverrideCaller(0x0040));
        Assert.True(IcfResolver.IsBaseOverrideCaller(0x0046));
        Assert.False(IcfResolver.IsBaseOverrideCaller(0x0140));
        Assert.False(IcfResolver.IsBaseOverrideCaller(0x0146));
        Assert.False(IcfResolver.IsBaseOverrideCaller(0x0006));
    }

    private static (TypeModel Type, MethodModel Method)? FindMethodWithReturn(Il2CppStudio.Core.Workspace.Il2CppWorkspace ws, Il2CppTypeEnum retEnum)
    {
        foreach (var t in ws.Model.Types)
        {
            if (t.ImageName != "Assembly-CSharp.dll" || t.Raw.IsValueType) continue;
            foreach (var m in t.Methods)
            {
                if (m.Name.Contains('.') || m.Name.Contains('<')) continue;
                if (ws.Registration!.TryGetType(m.ReturnTypeIndex, out var rt) && rt.Type == retEnum && !rt.ByRef)
                    return (t, m);
            }
        }
        return null;
    }
}
