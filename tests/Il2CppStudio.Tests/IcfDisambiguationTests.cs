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
