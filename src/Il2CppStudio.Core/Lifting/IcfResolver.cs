using System.Collections.Concurrent;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Aggregated call-site observations across all callers of an ICF-folded native address.</summary>
public sealed class IcfFoldedStats
{
    public int SiteCount;
    public int ReturnIntUsedCount;
    public int ReturnFloatUsedCount;
    public int ReturnUnusedCount;

    public readonly ConcurrentDictionary<int, int> CallerAssemblyCounts = new();
    public readonly ConcurrentDictionary<string, int> CallerNamespaceCounts = new(StringComparer.Ordinal);
    public readonly ConcurrentDictionary<int, int> CallerTypeDefCounts = new();
    public readonly ConcurrentDictionary<int, int> ObservedArgCountCounts = new();
    public readonly ConcurrentDictionary<int, int> ObservedFloatArgMaskCounts = new();
    public readonly ConcurrentDictionary<int, int> CandidateReceiverVotes = new();

    public void Inc(ref int field) => Interlocked.Increment(ref field);
}

/// <summary>Thread-safe table of cross-caller statistics per folded VA collected before lifting begins.</summary>
public sealed class IcfCrossCallerProfile
{
    private readonly ConcurrentDictionary<ulong, IcfFoldedStats> _byVa = new();

    public int FoldedAddressCount => _byVa.Count;

    public IcfFoldedStats GetOrAdd(ulong va) => _byVa.GetOrAdd(va, _ => new IcfFoldedStats());

    public IcfFoldedStats? GetStats(ulong va) => _byVa.GetValueOrDefault(va);
}

/// <summary>One proven native argument value at a call site, by native position
/// (position 0 is the receiver for an instance method, the first parameter for a
/// static one). A null entry means the register value was not recovered; it is
/// absence of evidence, never evidence against a candidate.</summary>
public readonly record struct IcfNativeArgument(
    TypeSignature? Type = null,
    ValueKind? Kind = null,
    int TypeDef = -1,
    bool IsConstant = false,
    long ConstantValue = 0);

/// <summary>Optional single-site and cross-caller context passed into <see cref="IcfResolver.Choose"/>.</summary>
public readonly record struct IcfCallContext(
    int CallerTypeDef = -1,
    int CallerMethodIndex = -1,
    IReadOnlyList<TypeSignature?>? ArgumentTypes = null,
    IReadOnlyList<ValueKind>? ArgumentKinds = null,
    int? ObservedArgCount = null,
    bool? ReturnValueUsed = null,
    ValueKind? ExpectedReturnKind = null,
    IcfCrossCallerProfile? CrossCallerProfile = null,
    IReadOnlyList<IcfNativeArgument?>? NativeArguments = null,
    bool ReceiverIsFreshAllocation = false,
    // AAPCS64 evidence is indexed by integer register (x0-x7), not by
    // parameter position: float/HFA parameters consume no integer slot.
    bool NativeArgumentsAreIntRegisters = false);

/// <summary>
/// Chooses among methods folded to one address by identical-code folding (/OPT:ICF), or declines
/// (null) when the identity is not established. A candidate is chosen only on a structural witness
/// (base-override slot, the unique constructor of a fresh object, an exact generic receiver match, or
/// the unique candidate on the receiver's inheritance chain) or on scored evidence that beats the
/// runner-up by a margin larger than every preference adjustment (public/instance/depth) with a
/// discriminating signal behind it. The one exception is a known alias pair (two spellings of one
/// public operation sharing the folded body and an identical signature), where the canonical
/// spelling is emitted: behaviour is identical, the original spelling is not claimed. Ties,
/// preference-only wins, receiver-unrelated candidates without
/// discriminating evidence, and all-invalid candidate sets decline to visible native residue instead
/// of silently picking a winner. Signals: receiver &amp; argument type compatibility, caller assembly
/// &amp; namespace affinity, and method-signature / return-value usage across callers.
/// </summary>
public static class IcfResolver
{
    private enum RetCategory { Unknown, Void, Float, IntOrRef, Struct }

    internal static bool IsBaseOverrideCaller(uint methodFlags) =>
        (methodFlags & 0x0040) != 0 && (methodFlags & 0x0100) == 0;

    public static NativeSymbol? Choose(
        IReadOnlyList<NativeSymbol> candidates,
        int receiverTypeDef,
        GlobalMetadata md,
        Il2CppRegistration reg,
        TypeNameService names,
        Action<string>? log = null,
        bool receiverIsNewObject = false,
        TypeSignature? receiverType = null,
        StubAssemblyBuilder? stubs = null,
        ModuleDefinition? module = null,
        IcfCallContext context = default)
    {
        // Duplicate entries for one identity are not ambiguity; a single distinct identity is known.
        var distinct = candidates
            .GroupBy(c => (c.MethodIndex, c.MethodSpecIndex))
            .Select(g => g.First())
            .ToList();
        if (distinct.Count == 1)
            return EffectiveMethodIndex(distinct[0], md, reg) >= 0 ? distinct[0] : null;
        candidates = distinct;

        var chain = BuildInheritanceChain(receiverTypeDef, md, reg, names);
        var callerChain = context.CallerTypeDef >= 0
            ? BuildInheritanceChain(context.CallerTypeDef, md, reg, names)
            : [];
        var callerImg = ResolveImageIndex(md, context.CallerTypeDef);
        var callerNs = (uint)context.CallerTypeDef < (uint)md.TypeDefinitions.Length
            ? md.GetString(md.TypeDefinitions[context.CallerTypeDef].NamespaceIndex)
            : "";

        var foldedStats = candidates.Count > 0 ? context.CrossCallerProfile?.GetStats(candidates[0].Va) : null;
        var dominantAsm = DominantKey(foldedStats?.CallerAssemblyCounts, foldedStats?.SiteCount ?? 0, -1);
        var dominantNs = DominantStringKey(foldedStats?.CallerNamespaceCounts, foldedStats?.SiteCount ?? 0);
        var dominantFloatMask = DominantKey(foldedStats?.ObservedFloatArgMaskCounts, foldedStats?.SiteCount ?? 0, -1);
        var dominantArgCount = DominantKey(foldedStats?.ObservedArgCountCounts, foldedStats?.SiteCount ?? 0, -1);

        // A virtual override calling its base implementation through a folded address still
        // carries its own vtable slot. Resolve that slot on the receiver's nearest base to get
        // the base override the call must bind to; a nearer unrelated virtual on the path has
        // a different slot and must not win by inheritance depth alone.
        int? expectedBaseOverride = null;
        if (context.CallerTypeDef >= 0 && context.CallerTypeDef == receiverTypeDef
            && (uint)context.CallerMethodIndex < (uint)md.Methods.Length)
        {
            var callerDef = md.Methods[context.CallerMethodIndex];
            if (IsBaseOverrideCaller(callerDef.Flags)
                && callerDef.Slot != ushort.MaxValue && callerDef.DeclaringType == context.CallerTypeDef)
            {
                foreach (var baseType in callerChain.Skip(1))
                {
                    if (VTableResolver.Resolve(md, baseType, callerDef.Slot, reg, names) is not { } resolved) continue;
                    var methodIndex = resolved.MethodIndex >= 0
                        ? resolved.MethodIndex
                        : resolved.SpecIndex >= 0 && (uint)resolved.SpecIndex < (uint)reg.MethodSpecs.Count
                            ? reg.MethodSpecs[resolved.SpecIndex].MethodDefinitionIndex : -1;
                    if (methodIndex >= 0 && (uint)methodIndex < (uint)md.Methods.Length
                        && md.Methods[methodIndex].DeclaringType != context.CallerTypeDef)
                    {
                        expectedBaseOverride = methodIndex;
                        break;
                    }
                }
            }
        }

        var scored = new List<(NativeSymbol Symbol, int Rank, int Depth, int Signal, bool Proof, int EffectiveIndex, int Decl, string Name, ushort Flags, int ParamCount, RetCategory Ret, int BaseRank, int NativeSignal)>();

        foreach (var c in candidates)
        {
            var effectiveIndex = EffectiveMethodIndex(c, md, reg);
            if (effectiveIndex < 0) continue;
            var mdef = md.Methods[effectiveIndex];
            if ((uint)mdef.DeclaringType >= (uint)md.TypeDefinitions.Length) continue;
            var decl = mdef.DeclaringType;
            var mname = md.GetString(mdef.NameIndex);
            var depth = chain.IndexOf(decl);

            var rank = depth >= 0 ? depth
                : names.TypeDefName(decl, true) == "System.Object" ? 1000
                : c.MethodSpecIndex < 0 ? 2000 : 3000;

            if (depth >= 0)
            {
                if ((mdef.Flags & 0x0007) != 0x0006) rank += 50;   // prefer public API (e.g. set_pitch over private SetPitch)
                if ((mdef.Flags & 0x0010) != 0) rank += 10;         // prefer instance accessor over static P/Invoke helper
            }

            var proof = false;
            if (depth == 0 && receiverType is GenericInstanceTypeSignature recvGen && stubs is not null && module is not null
                && c.MethodSpecIndex >= 0 && (uint)c.MethodSpecIndex < (uint)reg.MethodSpecs.Count)
            {
                var spec = reg.MethodSpecs[c.MethodSpecIndex];
                if (spec.ClassInstIndex >= 0 && spec.ClassInstIndex < reg.GenericInstVas.Count)
                {
                    var ci = reg.ReadGenericInst(reg.GenericInstVas[spec.ClassInstIndex]);
                    if (ci.TypeArgVas.Count == recvGen.TypeArguments.Count)
                    {
                        var allMatch = true;
                        for (var k = 0; k < ci.TypeArgVas.Count; k++)
                        {
                            if (!SignatureComparer.Default.Equals(stubs.ToSig(module, reg.GetTypeAt(ci.TypeArgVas[k])), recvGen.TypeArguments[k]))
                            {
                                allMatch = false;
                                break;
                            }
                        }
                        rank += allMatch ? -500 : 500;
                        proof = allMatch;
                    }
                }
            }

            if (depth < 0)
            {
                if (!mname.StartsWith('.') && mname.Contains('.')) continue;
                var declDef = md.TypeDefinitions[decl];
                var declName = md.GetString(declDef.NameIndex);
                if (declName.Contains('<') || mname.Contains('<')) rank += 20_000;
                if ((declDef.Flags & 0x7) is not (1 or 2)) rank += 500;
                // Accessibility: a private nested type (e.g. a small private nested struct whose
                // ctor ICF-folds with an accessible generic struct's ctor) is not nameable from an
                // unrelated caller type at all. Penalize candidates the caller cannot legally reference,
                // so the accessible generic instantiation wins over the concrete private lookalike.
                if (context.CallerTypeDef >= 0 && !IsAccessibleFrom(md, decl, context.CallerTypeDef))
                    rank += 4000;
                // Win32 ranks static struct helpers separately from instance methods with a managed ref-this pointer.
                if (declDef.IsValueType && (ArgumentLocations.Abi != NativeAbi.Win32 || (mdef.Flags & 0x0010) == 0)) rank += 5000;
                if (mdef.ParameterCount == 0) rank -= 200;
            }

            // Signal 1: Receiver & Argument Type Compatibility (single-site + cross-caller)
            var argAdjust = ScoreArguments(md, reg, names, mdef, context, dominantArgCount, dominantFloatMask);

            // Signal 2: Caller Assembly & Namespace Affinity (single-site + cross-caller)
            var affinityAdjust = depth < 0
                ? ScoreCallerAffinity(md, c, decl, callerImg, callerNs, callerChain, context.CallerTypeDef, foldedStats, dominantAsm, dominantNs)
                : 0;

            // Signal 3: Method Signature / Return-Value Usage (single-site + cross-caller)
            var retAdjust = ScoreReturnUsage(reg, mdef, context, foldedStats);

            // Keep direct receiver match (depth >= 0) cleanly dominant over unrelated depth < 0 candidates.
            // Proven native argument values are held back as a second pass: they may
            // separate candidates the existing evidence leaves tied, but they never
            // override a choice the existing evidence already makes.
            var nativeSignal = ScoreNativeArguments(md, reg, names, mdef, context);
            var baseRank = rank;
            var combinedSignal = argAdjust + affinityAdjust + retAdjust;
            if (depth >= 0)
                rank = Math.Clamp(rank + combinedSignal / 4, -800, 850);
            else
                rank += combinedSignal;

            if (expectedBaseOverride is { } expectedBase && depth >= 0 && effectiveIndex == expectedBase)
            {
                rank -= 1000;
                proof = true;
            }

            // The first call on a freshly allocated object is its constructor chain.
            if (receiverIsNewObject && mname == ".ctor" && depth >= 0)
            {
                rank -= 10_000;
                proof = true;
            }

            scored.Add((c, rank, depth, combinedSignal, proof, effectiveIndex, decl, mname, mdef.Flags, mdef.ParameterCount, ClassifyReturn(reg, mdef.ReturnType), baseRank, nativeSignal));
        }

        if (scored.Count == 0)
        {
            log?.Invoke($"identical-code folding: no valid candidate among {candidates.Count} methods sharing an address; call left as native residue");
            return null;
        }
        if (scored.Count == 1) return scored[0].Symbol;

        // Constructor-chain witness: inside a constructor, a call on `this` to a folded
        // constructor of the caller's own type or its direct base type is the `this(...)` /
        // `base(...)` call the source wrote, however many empty constructors above it the
        // native compiler inlined into the same body. A fresh allocation likewise binds to
        // the allocated type's own constructor, not to a folded base constructor.
        if (context.CallerTypeDef >= 0 && receiverTypeDef == context.CallerTypeDef
            && (uint)context.CallerMethodIndex < (uint)md.Methods.Length
            && md.GetString(md.Methods[context.CallerMethodIndex].NameIndex) == ".ctor")
        {
            var directBase = callerChain.Count > 1 ? callerChain[1] : -1;
            var chainCtors = scored.Where(x => x.Name == ".ctor"
                && (x.Decl == context.CallerTypeDef || x.Decl == directBase)).ToList();
            if (chainCtors.Count == 1
                && (dominantArgCount < 0 || chainCtors[0].ParamCount == dominantArgCount))
                return chainCtors[0].Symbol;
            // Inlined chain: the direct base constructor was inlined into this
            // constructor, so the remaining call targets a folded parameterless
            // constructor higher in the chain (every candidate is one, and at
            // least one sits on the chain above the direct base). The source
            // form is still the direct base call CIL requires, so identify
            // that constructor when it is unique and accessible. A candidate
            // on the caller's own type would be a this(...) chain instead and
            // declines here, as does any non-constructor candidate.
            if (directBase >= 0 && (dominantArgCount < 0 || dominantArgCount == 0)
                && scored.All(x => x.Name == ".ctor" && x.ParamCount == 0 && x.Depth != 0)
                && scored.Any(x => x.Depth > 1)
                && UniqueParameterlessCtor(md, directBase) is { } baseCtor)
            {
                Diagnostics.ShapeCounters.Hit("icf-ctor-chain-inlined-base");
                return new NativeSymbol(scored[0].Symbol.Va, baseCtor, -1,
                    $"{names.TypeDefName(directBase, true)}::.ctor", null);
            }
        }
        // Base-call witness: an override calling a folded body whose only
        // same-name, same-slot candidate sits on its own inheritance chain is
        // the base.<Method>() call the source wrote, however many unrelated
        // empty bodies folded into the same address.
        if (context.CallerTypeDef >= 0 && receiverTypeDef == context.CallerTypeDef
            && (uint)context.CallerMethodIndex < (uint)md.Methods.Length)
        {
            var callerDef = md.Methods[context.CallerMethodIndex];
            var callerName = md.GetString(callerDef.NameIndex);
            // Virtual without newslot: an override. A newslot virtual starts
            // its own slot and has no base implementation to call.
            if ((callerDef.Flags & 0x0040) != 0 && (callerDef.Flags & 0x0100) == 0
                && callerDef.Slot != ushort.MaxValue
                && !callerName.StartsWith('.'))
            {
                var baseCalls = scored.Where(x => x.Name == callerName && x.Depth >= 1
                    && x.ParamCount == callerDef.ParameterCount
                    && md.Methods[x.EffectiveIndex].Slot == callerDef.Slot
                    && md.Methods[x.EffectiveIndex].ReturnType == callerDef.ReturnType).ToList();
                if (baseCalls.Count == 1)
                {
                    Diagnostics.ShapeCounters.Hit("icf-base-call-witness");
                    return baseCalls[0].Symbol;
                }
            }
        }
        if (receiverIsNewObject && receiverTypeDef >= 0)
        {
            var ownCtors = scored.Where(x => x.Name == ".ctor" && x.Decl == receiverTypeDef).ToList();
            if (ownCtors.Count == 1
                && (dominantArgCount < 0 || ownCtors[0].ParamCount == dominantArgCount))
                return ownCtors[0].Symbol;
        }

        // Accessibility witness: a direct call in generated code binds to a method the
        // calling type could name in source. When every folded candidate but one is
        // private (or protected with no inheritance relation) to an unrelated type, the
        // remaining candidate is identified structurally, not by preference — the common
        // shape is a public API method folded with its private implementation twin.
        // Internal candidates stay accessible here (friend-assembly grants are not
        // modelled), with one bounded exception: an internal framework candidate
        // cannot be named from a user assembly (see
        // IsFrameworkInternalFromUserAssembly), so it can be eliminated.
        if (context.CallerTypeDef >= 0)
        {
            var accessible = scored.Where(x => !IsInaccessibleFrom(md, x.Flags, x.Decl, context.CallerTypeDef, callerChain)
                && !IsFrameworkInternalFromUserAssembly(md, x.Flags, x.Decl, context.CallerTypeDef)).ToList();
            if (accessible.Count == 1 && accessible.Count < scored.Count)
            {
                var winner = accessible[0];
                // Folded bodies may ignore trailing arguments, so parameter counts can
                // differ between twins (a public instance property and its private
                // static helper taking the receiver explicitly, or a constant getter
                // folded with a helper whose argument the body never reads). What must
                // agree is the return interpretation, and the winner must not need
                // more native argument slots than every eliminated candidate: a call
                // that only set up the smaller signature cannot bind to the larger.
                static int NativeArity((NativeSymbol Symbol, int Rank, int Depth, int Signal, bool Proof, int EffectiveIndex, int Decl, string Name, ushort Flags, int ParamCount, RetCategory Ret, int BaseRank, int NativeSignal) x) =>
                    x.ParamCount + ((x.Flags & 0x0010) != 0 ? 0 : 1) + (x.Ret == RetCategory.Struct ? 1 : 0);
                var sameShape = scored.All(x => x.Ret == winner.Ret)
                    && NativeArity(winner) <= scored.Where(x => x.Symbol != winner.Symbol).Max(NativeArity);
                var receiverPlausible = (winner.Flags & 0x0010) != 0 || winner.Depth >= 0 || receiverTypeDef < 0;
                var nameable = winner.Name is ".ctor" or ".cctor" || !winner.Name.Contains('.');
                if (sameShape && receiverPlausible && nameable
                    && IsAccessibleFrom(md, winner.Decl, context.CallerTypeDef))
                    return winner.Symbol;
            }
        }

        // Known-alias canonicalisation. Some public API pairs are two spellings of one
        // operation (an obsolete or internal spelling forwarding to the public one, an
        // operator and its named equivalent, two property setters assigning the same
        // slot), and identical-code folding proves the two bodies in this binary are
        // the same native code, so either spelling has identical observable behaviour.
        // The call's original spelling is not recoverable, so this is canonicalisation,
        // not identity proof: it fires only for an explicit table of such pairs, with
        // identical declaring type, signature and static-ness, after provably
        // inaccessible twins (a private implementation helper) are eliminated. A third
        // accessible candidate, a signature difference, a generic instantiation, a
        // virtual slot, or an instance receiver outside the declaring type's chain all
        // decline to residue.
        if (scored.Count == candidates.Count && scored.All(x => !x.Proof))
        {
            var remaining = context.CallerTypeDef >= 0
                ? scored.Where(x => !IsInaccessibleFrom(md, x.Flags, x.Decl, context.CallerTypeDef, callerChain)).ToList()
                : scored;
            // A value-type receiver has one exact type and no derived types, so an
            // instance candidate declared on an unrelated struct cannot be this
            // call: the declaring type must be the receiver type, one of its
            // bases, or an interface it implements. Eliminating the impossible
            // folded twins first leaves the alias pair the receiver proves.
            if ((uint)receiverTypeDef < (uint)md.TypeDefinitions.Length
                && md.TypeDefinitions[receiverTypeDef].IsValueType)
                remaining = remaining
                    .Where(x => IsAssignableTo(md, reg, names, receiverTypeDef, x.Decl))
                    .ToList();
            if (remaining.Count == 2)
            {
                var (a, b) = (remaining[0], remaining[1]);
                var aDef = md.Methods[a.EffectiveIndex];
                var bDef = md.Methods[b.EffectiveIndex];
                var sameSignature = a.Decl == b.Decl
                    && a.ParamCount == b.ParamCount
                    && aDef.ReturnType == bDef.ReturnType
                    && ((a.Flags ^ b.Flags) & 0x0010) == 0
                    && aDef.Slot == ushort.MaxValue && bDef.Slot == ushort.MaxValue
                    && a.Symbol.MethodSpecIndex < 0 && b.Symbol.MethodSpecIndex < 0
                    && Enumerable.Range(0, a.ParamCount).All(p =>
                        md.Parameters[aDef.ParameterStart + p].TypeIndex
                        == md.Parameters[bDef.ParameterStart + p].TypeIndex);
                var isStatic = (a.Flags & 0x0010) != 0;
                if (sameSignature && (isStatic || a.Depth >= 0)
                    && TryCanonicalAlias(names.TypeDefName(a.Decl, true), a.Name, b.Name, out var canonical)
                    && (context.CallerTypeDef < 0 || IsAccessibleFrom(md, a.Decl, context.CallerTypeDef)))
                {
                    var winner = a.Name == canonical ? a : b;
                    if ((winner.Flags & 0x0007) == 0x0006)
                    {
                        Diagnostics.ShapeCounters.Hit("icf-alias-choose");
                        var other = winner.Name == a.Name ? b.Name : a.Name;
                        return winner.Symbol with
                        {
                            AliasNote = $"call to {names.TypeDefName(a.Decl, true)}.{winner.Name} is a canonical spelling: " +
                                $"identical-code folding merged it with {other} (same signature and native body), " +
                                "so the original spelling is not recoverable from the binary",
                        };
                    }
                }
            }
        }

        // A unique structural witness decides identity outright.
        var proofs = scored.Where(x => x.Proof).ToList();
        if (proofs.Count == 1) return proofs[0].Symbol;

        // The unique candidate on the receiver's inheritance chain is identified by the receiver type.
        var inChain = scored.Where(x => x.Depth >= 0).ToList();
        if (inChain.Count == 1) return inChain[0].Symbol;

        // Exact-receiver witness: a direct call on a receiver of known exact
        // type. The receiver's own type declares the folded candidate(s);
        // a virtual base method is reached by dispatch (or a same-name base
        // call, handled above), not by a direct call on this receiver, and a
        // base constructor is only named from a derived constructor. When
        // the type declares several folded candidates, the native argument
        // layout separates them: proven values fill exactly the parameter
        // positions and the hidden method-info position after them is the
        // proven zero the generated call passes, with nothing proven beyond.
        // Exactly one own-type candidate may fit that layout.
        var exactReceiver = inChain.Where(x => x.Depth == 0).ToList();
        bool ArityLayoutMatches((NativeSymbol Symbol, int Rank, int Depth, int Signal, bool Proof, int EffectiveIndex, int Decl, string Name, ushort Flags, int ParamCount, RetCategory Ret, int BaseRank, int NativeSignal) x)
        {
            // The exact-layout witness assumes Win64 positional evidence;
            // integer-register evidence cannot prove it.
            if (context.NativeArgumentsAreIntRegisters) return false;
            if (context.NativeArguments is not { } nativeArgs) return false;
            var offset = (x.Flags & 0x0010) != 0 ? 0 : 1;
            var hidden = offset + x.ParamCount;
            if (hidden >= nativeArgs.Count) return false;
            if (nativeArgs[hidden] is not { IsConstant: true, ConstantValue: 0 }) return false;
            for (var pos = offset; pos < hidden; pos++)
                if (nativeArgs[pos] is null) return false;
            for (var pos = hidden + 1; pos < nativeArgs.Count; pos++)
                if (nativeArgs[pos] is not null) return false;
            return true;
        }
        var exactMatches = exactReceiver
            .Where(x => (x.Flags & 0x0040) == 0
                && (exactReceiver.Count == 1 || ArityLayoutMatches(x)))
            .ToList();
        if (exactMatches.Count == 1
            && inChain.Where(x => x.Depth > 0).All(x =>
                (x.Flags & 0x0040) != 0 || x.Name == ".ctor" || !ArityLayoutMatches(x))
            && (dominantArgCount < 0 || exactMatches[0].ParamCount == dominantArgCount)
            && (context.ReturnValueUsed is not { } used
                || used == (exactMatches[0].Ret != RetCategory.Void)))
        {
            Diagnostics.ShapeCounters.Hit("icf-exact-receiver-witness");
            return exactMatches[0].Symbol;
        }

        // Fresh-allocation base-constructor witness: the receiver is a
        // just-allocated object whose own constructor was inlined, leaving
        // the base constructor call folded into a large empty-body set. The
        // one constructor candidate on the receiver's chain is that call
        // when the native layout fits it exactly and no other candidate
        // could be named on this receiver: a non-virtual instance candidate
        // on the chain (a public Dispose, an explicit interface
        // implementation), a virtual candidate the caller could reach as a
        // base call, or a static chain candidate whose first parameter
        // accepts the receiver all block. Virtual candidates the caller
        // cannot name as a base call (a finalizer outside a destructor) and
        // candidates on unrelated types do not.
        if (context.ReceiverIsFreshAllocation && receiverTypeDef >= 0
            && (uint)receiverTypeDef < (uint)md.TypeDefinitions.Length
            && !md.TypeDefinitions[receiverTypeDef].IsValueType)
        {
            var chainCtors = inChain.Where(x => x.Name == ".ctor" && (x.Flags & 0x0010) == 0).ToList();
            if (chainCtors.Count == 1 && ArityLayoutMatches(chainCtors[0])
                && (context.ReturnValueUsed is not { } ctorUsed || !ctorUsed))
            {
                var ctor = chainCtors[0];
                var callerName = (uint)context.CallerMethodIndex < (uint)md.Methods.Length
                    ? md.GetString(md.Methods[context.CallerMethodIndex].NameIndex) : "";
                var callerSlot = (uint)context.CallerMethodIndex < (uint)md.Methods.Length
                    ? md.Methods[context.CallerMethodIndex].Slot : ushort.MaxValue;
                bool Blocks((NativeSymbol Symbol, int Rank, int Depth, int Signal, bool Proof, int EffectiveIndex, int Decl, string Name, ushort Flags, int ParamCount, RetCategory Ret, int BaseRank, int NativeSignal) x)
                {
                    if (x.Symbol == ctor.Symbol) return false;
                    var def = md.Methods[x.EffectiveIndex];
                    if (x.Name.Contains('.') && !x.Name.StartsWith('.'))
                        return x.Depth >= 0 || IsAssignableTo(md, reg, names, receiverTypeDef, x.Decl);
                    if (x.Depth < 0) return false;
                    if ((x.Flags & 0x0010) != 0)
                    {
                        // Static chain candidate: blocks only when its first
                        // parameter could take the receiver as an argument.
                        if (x.ParamCount == 0) return false;
                        var pi = def.ParameterStart;
                        if ((uint)pi >= (uint)md.Parameters.Length
                            || !reg.TryGetType(md.Parameters[pi].TypeIndex, out var paramRec))
                            return true;
                        if (paramRec.Type == Il2CppTypeEnum.Object) return true;
                        var paramDef = names.ResolveTypeDefIndex(paramRec);
                        return (uint)paramDef < (uint)md.TypeDefinitions.Length
                            && IsAssignableTo(md, reg, names, receiverTypeDef, paramDef);
                    }
                    if ((x.Flags & 0x0040) != 0)
                        return x.Name == callerName && def.Slot == callerSlot
                            && callerSlot != ushort.MaxValue;
                    return context.CallerTypeDef < 0
                        || !IsInaccessibleFrom(md, x.Flags, x.Decl, context.CallerTypeDef, callerChain);
                }
                if (!scored.Any(Blocks))
                {
                    Diagnostics.ShapeCounters.Hit("icf-fresh-base-ctor-witness");
                    return ctor.Symbol;
                }
            }
        }

        // Otherwise require scored evidence with a margin no preference adjustment can produce
        // (depth + public + instance preferences total under 100) and a discriminating signal
        // behind the winner. Deterministic ordering makes ties decline identically on every run.
        var ordered = scored
            .OrderBy(x => x.Rank)
            .ThenBy(x => x.Symbol.MethodIndex)
            .ThenBy(x => x.Symbol.MethodSpecIndex)
            .ThenBy(x => x.Symbol.DisplayName, StringComparer.Ordinal)
            .ToList();
        var best = ordered[0];
        var margin = ordered[1].Rank - best.Rank;
        if (proofs.Count == 0 && margin >= 100 && best.Signal <= -150)
        {
            if (best.Depth < 0)
                log?.Invoke($"identical-code folding: {candidates.Count} methods share 0x{best.Symbol.Va:X}; chose {best.Symbol.DisplayName} on call-site evidence (margin {margin}, receiver type unrelated to candidates)");
            return best.Symbol;
        }

        // Second pass, only where the evidence above declined. A fresh allocation's
        // exact type is known, so among several constructor witnesses the one declared
        // on that exact type is this call; a base constructor is the chain's next step.
        if (context.ReceiverIsFreshAllocation && proofs.Count > 1)
        {
            var exact = proofs.Where(x => x.Depth == 0).ToList();
            if (exact.Count == 1) return exact[0].Symbol;
        }
        if (scored.Any(x => x.NativeSignal != 0))
        {
            var rescored = scored
                .Select(x => (x.Symbol, x.Depth, x.Proof,
                    Rank: (x.Depth >= 0
                        ? Math.Clamp(x.BaseRank + (x.Signal + x.NativeSignal) / 4, -800, 850)
                        : x.BaseRank + x.Signal + x.NativeSignal)
                        - (x.Proof && receiverIsNewObject ? 10_000 : 0),
                    Signal: x.Signal + x.NativeSignal))
                .OrderBy(x => x.Rank)
                .ThenBy(x => x.Symbol.MethodIndex)
                .ThenBy(x => x.Symbol.MethodSpecIndex)
                .ThenBy(x => x.Symbol.DisplayName, StringComparer.Ordinal)
                .ToList();
            var nativeBest = rescored[0];
            var nativeMargin = rescored[1].Rank - nativeBest.Rank;
            if ((proofs.Count == 0 || nativeBest.Proof) && nativeMargin >= 100 && nativeBest.Signal <= -150)
            {
                Diagnostics.ShapeCounters.Hit("icf-native-arg-choose");
                return nativeBest.Symbol;
            }
        }

        var runner = ordered[1];
        var bestDef = md.Methods[EffectiveMethodIndex(best.Symbol, md, reg)];
        var runnerDef = md.Methods[EffectiveMethodIndex(runner.Symbol, md, reg)];
        var sameParams = bestDef.ParameterCount == runnerDef.ParameterCount
            && Enumerable.Range(0, bestDef.ParameterCount).All(p =>
                md.Parameters[bestDef.ParameterStart + p].TypeIndex
                == md.Parameters[runnerDef.ParameterStart + p].TypeIndex);
        Diagnostics.ShapeCounters.Hit(
            $"icf-decline-rel:samedecl{(bestDef.DeclaringType == runnerDef.DeclaringType ? "y" : "n")}"
            + $":samename{(md.GetString(bestDef.NameIndex) == md.GetString(runnerDef.NameIndex) ? "y" : "n")}"
            + $":sameparams{(sameParams ? "y" : "n")}"
            + $":sameret{(bestDef.ReturnType == runnerDef.ReturnType ? "y" : "n")}"
            + $":static{(((bestDef.Flags & 0x10) != 0) == ((runnerDef.Flags & 0x10) != 0) ? "same" : "diff")}"
            + $":depths{best.Depth}/{runner.Depth}");
        Diagnostics.ShapeCounters.Hit(
            $"icf-decline:cands{(candidates.Count <= 2 ? "2" : candidates.Count <= 5 ? "3-5" : "6+")}"
            + $":inchain{(inChain.Count == 0 ? "0" : "2+")}:proofs{proofs.Count}"
            + $":margin{(margin <= 0 ? "0" : margin < 100 ? "1-99" : "100+")}"
            + $":signal{(best.Signal <= -150 ? "strong" : best.Signal < 0 ? "weak" : "none")}"
            + $":bestdepth{(best.Depth < 0 ? "out" : best.Depth.ToString())}"
            + $":recv{(receiverTypeDef >= 0 ? "typed" : "untyped")}");
        log?.Invoke($"identical-code folding: {candidates.Count} methods share 0x{best.Symbol.Va:X} and none is identified "
            + $"(best {best.Symbol.DisplayName}, margin {margin}); call left as native residue. Candidates: "
            + string.Join(", ", ordered.Select(x => x.Symbol.DisplayName)));
        return null;
    }

    /// <summary>Public API pairs that are two spellings of one operation, as
    /// (declaring type, canonical spelling, alias spelling). Only pairs whose two
    /// members are documented or structural equivalents belong here: an operator and
    /// its named form, an obsolete name and its replacement, an internal spelling and
    /// the public entry point it forwards to, and property setters that assign the
    /// same slot. The caller additionally requires the two candidates to share one
    /// folded native body and an identical signature, so a pair whose implementations
    /// ever diverge simply stops folding and declines again.</summary>
    private static readonly (string DeclaringType, string Canonical, string Alias)[] KnownAliases =
    [
        ("System.String", "Equals", "op_Equality"),
        ("UnityEngine.MonoBehaviour", "StartCoroutine", "StartCoroutine_Auto"),
        ("UnityEngine.GameObject", "FindGameObjectWithTag", "FindWithTag"),
        ("UnityEngine.Renderer", "set_material", "set_sharedMaterial"),
        ("UnityEngine.Transform", "get_parent", "get_parentInternal"),
        ("UnityEngine.Rect", "get_x", "get_xMin"),
        ("UnityEngine.Rect", "get_y", "get_yMin"),
    ];

    /// <summary>Whether two method names on one declaring type form a known alias pair,
    /// returning the canonical spelling to emit.</summary>
    internal static bool TryCanonicalAlias(string declaringType, string nameA, string nameB, out string canonical)
    {
        foreach (var (decl, canon, alias) in KnownAliases)
        {
            if (declaringType != decl) continue;
            if ((nameA == canon && nameB == alias) || (nameA == alias && nameB == canon))
            {
                canonical = canon;
                return true;
            }
        }
        canonical = "";
        return false;
    }

    /// <summary>Whether a method is provably not nameable from the caller type: private to an
    /// unrelated type, or protected with no inheritance or nesting relation. Internal and
    /// protected-internal are treated as accessible (friend grants are not modelled).</summary>
    internal static bool IsInaccessibleFrom(GlobalMetadata md, ushort methodFlags, int decl, int callerTd, IReadOnlyList<int> callerChain)
    {
        if (decl < 0 || callerTd < 0 || decl == callerTd) return false;
        if (IsNestedWithin(md, callerTd, decl) || IsNestedWithin(md, decl, callerTd)) return false;
        return (methodFlags & 0x0007) switch
        {
            0 or 1 => true,
            2 or 4 => !callerChain.Contains(decl),
            _ => false,
        };
    }

    /// <summary>Whether a candidate is internal to a framework assembly while the
    /// caller sits in a user assembly. Internal access across assemblies needs a
    /// friend-assembly grant; framework assemblies grant those to other framework
    /// assemblies, never to the user assemblies a Unity build compiles from
    /// project code (Assembly-CSharp and its firstpass/editor variants), so such
    /// a candidate cannot be the method the caller's source named. Internal
    /// candidates in engine or project assemblies keep the benefit of the doubt:
    /// engine assemblies do grant friend access to user code.</summary>
    internal static bool IsFrameworkInternalFromUserAssembly(
        GlobalMetadata md, ushort methodFlags, int decl, int callerTd)
    {
        if ((methodFlags & 0x0007) != 3) return false;
        var candidateImage = ResolveImageIndex(md, decl);
        var callerImage = ResolveImageIndex(md, callerTd);
        if (candidateImage < 0 || callerImage < 0 || candidateImage == callerImage)
            return false;
        return IsFrameworkAssemblyName(md.GetString(md.Images[candidateImage].NameIndex))
            && IsUserAssemblyName(md.GetString(md.Images[callerImage].NameIndex));
    }

    /// <summary>The unique accessible parameterless instance constructor of a
    /// type, or null when there is none or several.</summary>
    private static int? UniqueParameterlessCtor(GlobalMetadata md, int typeDef)
    {
        if ((uint)typeDef >= (uint)md.TypeDefinitions.Length) return null;
        var def = md.TypeDefinitions[typeDef];
        int? match = null;
        for (var m = def.MethodStart; m < def.MethodStart + def.MethodCount; m++)
        {
            if ((uint)m >= (uint)md.Methods.Length) break;
            var method = md.Methods[m];
            if (method.DeclaringType != typeDef || method.ParameterCount != 0
                || (method.Flags & 0x0010) != 0
                || (method.Flags & 0x0007) is 0 or 1
                || md.GetString(method.NameIndex) != ".ctor")
                continue;
            if (match is not null) return null;
            match = m;
        }
        return match;
    }

    internal static bool IsFrameworkAssemblyName(string imageName)
    {
        var name = imageName.EndsWith(".dll", StringComparison.OrdinalIgnoreCase)
            ? imageName[..^4] : imageName;
        return name is "mscorlib" or "netstandard" or "System"
            || name.StartsWith("System.", StringComparison.Ordinal)
            || name.StartsWith("Microsoft.", StringComparison.Ordinal);
    }

    internal static bool IsUserAssemblyName(string imageName)
    {
        var name = imageName.EndsWith(".dll", StringComparison.OrdinalIgnoreCase)
            ? imageName[..^4] : imageName;
        return name is "Assembly-CSharp" or "Assembly-CSharp-firstpass"
            or "Assembly-CSharp-Editor" or "Assembly-CSharp-Editor-firstpass";
    }

    private static bool IsNestedWithin(GlobalMetadata md, int typeDef, int ancestor)
    {
        var guard = 0;
        for (var t = typeDef; (uint)t < (uint)md.TypeDefinitions.Length && guard++ < 32;)
        {
            var declaring = md.TypeDefinitions[t].DeclaringTypeIndex;
            if (declaring < 0 || declaring == t) return false;
            if (declaring == ancestor) return true;
            t = declaring;
        }
        return false;
    }

    /// <summary>The metadata method a candidate denotes, resolving a generic instantiation to its
    /// definition, or -1 when the candidate denotes no valid method.</summary>
    private static int EffectiveMethodIndex(NativeSymbol c, GlobalMetadata md, Il2CppRegistration reg)
    {
        if ((uint)c.MethodIndex < (uint)md.Methods.Length) return c.MethodIndex;
        if ((uint)c.MethodSpecIndex < (uint)reg.MethodSpecs.Count)
        {
            var definition = reg.MethodSpecs[c.MethodSpecIndex].MethodDefinitionIndex;
            if ((uint)definition < (uint)md.Methods.Length) return definition;
        }
        return -1;
    }

    /// <summary>Whether a type declared at <paramref name="candidateDecl"/> is nameable from a method in
    /// <paramref name="callerTd"/>: top-level public, or nested inside the caller/a base of the caller.
    /// A private nested BCL type in an unrelated type is not accessible.</summary>
    internal static bool IsAccessibleFrom(GlobalMetadata md, int candidateDecl, int callerTd)
    {
        if (candidateDecl < 0 || (uint)callerTd >= (uint)md.TypeDefinitions.Length) return true;
        // Walk the candidate's nesting chain; the outermost type's visibility governs.
        var outer = candidateDecl;
        var guard = 0;
        while ((uint)outer < (uint)md.TypeDefinitions.Length && md.TypeDefinitions[outer].DeclaringTypeIndex >= 0
               && guard++ < 32)
            outer = md.TypeDefinitions[outer].DeclaringTypeIndex;
        if ((uint)outer >= (uint)md.TypeDefinitions.Length) return true;
        // A nested candidate is accessible only if every nesting level is public (1) or
        // nested-public (2); a private nested type inside a public outer is NOT accessible.
        for (var t = candidateDecl; (uint)t < (uint)md.TypeDefinitions.Length && t >= 0;)
        {
            if ((md.TypeDefinitions[t].Flags & 0x7) is not (1 or 2))
            {
                var declaring = md.TypeDefinitions[t].DeclaringTypeIndex;
                for (var c = callerTd; (uint)c < (uint)md.TypeDefinitions.Length && c >= 0;)
                {
                    if (c == declaring) return true;
                    var nc = md.TypeDefinitions[c].DeclaringTypeIndex;
                    if (nc < 0 || nc == c) break;
                    c = nc;
                }
                return false;
            }
            var next = md.TypeDefinitions[t].DeclaringTypeIndex;
            if (next < 0 || next == t) break;
            t = next;
        }
        return true;
    }

    private static List<int> BuildInheritanceChain(int typeDef, GlobalMetadata md, Il2CppRegistration reg, TypeNameService names)
    {
        var chain = new List<int>();
        for (var t = typeDef; (uint)t < (uint)md.TypeDefinitions.Length && chain.Count < 32 && !chain.Contains(t);)
        {
            chain.Add(t);
            var parent = md.TypeDefinitions[t].ParentIndex;
            t = parent >= 0 && reg.TryGetType(parent, out var p) ? names.ResolveTypeDefIndex(p) : -1;
        }
        return chain;
    }

    private static int ScoreArguments(
        GlobalMetadata md,
        Il2CppRegistration reg,
        TypeNameService names,
        Il2CppMethodDefinition mdef,
        in IcfCallContext ctx,
        int dominantArgCount,
        int dominantFloatMask)
    {
        var score = 0;

        var targetArgCount = ctx.ObservedArgCount ?? (dominantArgCount >= 0 ? (int?)dominantArgCount : null);
        if (targetArgCount is { } obsCount)
            score += mdef.ParameterCount == obsCount ? -250 : 350;

        if (ctx.ArgumentTypes is { Count: > 0 } || ctx.ArgumentKinds is { Count: > 0 })
        {
            var observedLen = Math.Max(ctx.ArgumentTypes?.Count ?? 0, ctx.ArgumentKinds?.Count ?? 0);
            var checkCount = Math.Min(observedLen, mdef.ParameterCount);
            for (var p = 0; p < checkCount; p++)
            {
                var pi = mdef.ParameterStart + p;
                if ((uint)pi >= (uint)md.Parameters.Length) break;
                if (!reg.TryGetType(md.Parameters[pi].TypeIndex, out var paramRec)) continue;

                var argSig = ctx.ArgumentTypes is not null && p < ctx.ArgumentTypes.Count ? ctx.ArgumentTypes[p] : null;
                var argKind = ctx.ArgumentKinds is not null && p < ctx.ArgumentKinds.Count ? ctx.ArgumentKinds[p] : (argSig is not null ? Expr.KindOf(argSig) : (ValueKind?)null);

                if (argSig is not null && MatchesParameterSignature(reg, names, md, paramRec, argSig))
                {
                    score -= 350;
                    continue;
                }

                if (argKind is { } k)
                {
                    var expectedIsFloat = paramRec.Type is Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8;
                    var argIsFloat = k is ValueKind.R4 or ValueKind.R8;
                    if (expectedIsFloat && argIsFloat)
                        score -= 120;
                    else if (!expectedIsFloat && !argIsFloat && IsCompatibleNonFloat(paramRec, k))
                        score -= 100;
                    else if (expectedIsFloat != argIsFloat)
                        score += 350;
                }
            }
        }
        else if (dominantFloatMask >= 0 && mdef.ParameterCount is > 0 and <= 8)
        {
            var candFloatMask = 0;
            for (var p = 0; p < mdef.ParameterCount; p++)
            {
                var pi = mdef.ParameterStart + p;
                if ((uint)pi >= (uint)md.Parameters.Length) break;
                if (reg.TryGetType(md.Parameters[pi].TypeIndex, out var pt) && pt.Type is Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8)
                    candFloatMask |= 1 << p;
            }
            if (candFloatMask == dominantFloatMask)
                score -= 150;
            else if ((candFloatMask ^ dominantFloatMask) != 0)
                score += 200;
        }

        return score;
    }


    /// <summary>
    /// Proven register values by native position, scored against this candidate's
    /// parameter layout. The offset depends on the candidate's own layout (receiver
    /// present or not), which separates a static candidate from an instance one
    /// sharing the body, and argument types separate same-name overloads. A
    /// value-type return may hide a return-buffer pointer in position 0, shifting
    /// every parameter by one; that layout cannot be decided here, so those
    /// candidates get no argument evidence rather than misaligned evidence.
    /// </summary>
    private static int ScoreNativeArguments(
        GlobalMetadata md, Il2CppRegistration reg, TypeNameService names,
        Il2CppMethodDefinition mdef, in IcfCallContext ctx)
    {
        if (ctx.NativeArguments is not { Count: > 0 } nativeArgs) return 0;
        if (reg.TryGetType(mdef.ReturnType, out var retRec)
            && retRec.Type == Il2CppTypeEnum.ValueType && !retRec.ByRef) return 0;
        var score = 0;
        var offset = (mdef.Flags & 0x10) != 0 ? 0 : 1;
        var intPos = offset;
        for (var p = 0; p < mdef.ParameterCount; p++)
        {
            var pi = mdef.ParameterStart + p;
            if ((uint)pi >= (uint)md.Parameters.Length) break;
            if (!reg.TryGetType(md.Parameters[pi].TypeIndex, out var paramRec)) continue;
            if (ctx.NativeArgumentsAreIntRegisters
                && !paramRec.ByRef && paramRec.Type is Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8)
                continue; // float parameter: no integer register consumed
            var pos = ctx.NativeArgumentsAreIntRegisters ? intPos++ : offset + p;
            if (pos >= nativeArgs.Count) break;
            if (nativeArgs[pos] is not { } arg) continue;
            score += ScoreNativeArgument(md, reg, names, paramRec, arg);
        }
        return score;
    }

    /// <summary>
    /// Evidence from one proven argument value against one parameter type. Exact type
    /// identity and proven assignability support the candidate; a proven value that
    /// cannot be passed to the parameter without a conversion the lifter would have
    /// materialised (unrelated reference types, float into integral, reference into
    /// integral) counts against it. Unknown values score zero: absence of evidence
    /// is never treated as incompatibility.
    /// </summary>
    private static int ScoreNativeArgument(
        GlobalMetadata md, Il2CppRegistration reg, TypeNameService names,
        Il2CppTypeRecord paramRec, IcfNativeArgument arg)
    {
        if (paramRec.ByRef) return 0;
        var paramIsFloat = paramRec.Type is Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8;
        var paramIsRef = paramRec.Type is Il2CppTypeEnum.String or Il2CppTypeEnum.Object
            or Il2CppTypeEnum.Class or Il2CppTypeEnum.SzArray or Il2CppTypeEnum.Array
            or Il2CppTypeEnum.GenericInst;
        var paramIsIntegral = paramRec.Type is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char
            or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2
            or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8
            or Il2CppTypeEnum.Enum;

        if (arg.IsConstant)
        {
            if (arg.ConstantValue == 0 && paramIsRef) return -200;
            if (paramRec.Type == Il2CppTypeEnum.Boolean && arg.ConstantValue is 0 or 1) return -200;
            if (paramIsIntegral) return -100;
            return 0;
        }
        if (arg.Type is not null && MatchesParameterSignature(reg, names, md, paramRec, arg.Type))
            return -350;
        if (arg.Kind is not { } kind) return 0;
        var argIsFloat = kind is ValueKind.R4 or ValueKind.R8;
        if (paramIsFloat) return argIsFloat ? -150 : 350;
        if (argIsFloat) return 350;
        if (paramIsRef)
        {
            if (kind != ValueKind.Ref) return 350;
            if (paramRec.Type == Il2CppTypeEnum.Object) return -150;
            var paramDef = names.ResolveTypeDefIndex(paramRec);
            if (arg.TypeDef < 0 || (uint)paramDef >= (uint)md.TypeDefinitions.Length) return -100;
            if (IsAssignableTo(md, reg, names, arg.TypeDef, paramDef)) return -250;
            // A base-typed value reaching a derived parameter needs a cast the lifter
            // materialises as the derived type, so it is evidence against, not proof
            // against: an elided cast would look exactly like this.
            if (IsAssignableTo(md, reg, names, paramDef, arg.TypeDef)) return 150;
            return 400;
        }
        if (paramIsIntegral) return kind is ValueKind.I4 or ValueKind.I8 ? -100 : 350;
        return 0;
    }

    /// <summary>Whether a value of type <paramref name="valueDef"/> can be passed where
    /// <paramref name="targetDef"/> is expected: same type, a base class, or an
    /// interface implemented by the value type or any of its bases.</summary>
    private static bool IsAssignableTo(
        GlobalMetadata md, Il2CppRegistration reg, TypeNameService names, int valueDef, int targetDef)
    {
        foreach (var def in BuildInheritanceChain(valueDef, md, reg, names))
        {
            if (def == targetDef) return true;
            var td = md.TypeDefinitions[def];
            for (var i = 0; i < td.InterfacesCount; i++)
            {
                var index = td.InterfacesStart + i;
                if ((uint)index >= (uint)md.Interfaces.Length) break;
                if (reg.TryGetType(md.Interfaces[index], out var iface)
                    && names.ResolveTypeDefIndex(iface) == targetDef)
                    return true;
            }
        }
        return false;
    }

    private static bool MatchesParameterSignature(
        Il2CppRegistration reg, TypeNameService names, GlobalMetadata md, Il2CppTypeRecord paramRec, TypeSignature argSig)
    {
        if (paramRec.ByRef != (argSig is ByReferenceTypeSignature))
            return false;

        var full = argSig.FullName;
        return paramRec.Type switch
        {
            Il2CppTypeEnum.Boolean => full == "System.Boolean",
            Il2CppTypeEnum.Char => full == "System.Char",
            Il2CppTypeEnum.I1 => full == "System.SByte",
            Il2CppTypeEnum.U1 => full == "System.Byte",
            Il2CppTypeEnum.I2 => full == "System.Int16",
            Il2CppTypeEnum.U2 => full == "System.UInt16",
            Il2CppTypeEnum.I4 => full == "System.Int32",
            Il2CppTypeEnum.U4 => full == "System.UInt32",
            Il2CppTypeEnum.I8 => full == "System.Int64",
            Il2CppTypeEnum.U8 => full == "System.UInt64",
            Il2CppTypeEnum.R4 => full == "System.Single",
            Il2CppTypeEnum.R8 => full == "System.Double",
            Il2CppTypeEnum.String => full == "System.String",
            Il2CppTypeEnum.Object => full == "System.Object",
            Il2CppTypeEnum.Class or Il2CppTypeEnum.ValueType or Il2CppTypeEnum.GenericInst
                when names.ResolveTypeDefIndex(paramRec) is var ptd && (uint)ptd < (uint)md.TypeDefinitions.Length =>
                    string.Equals(names.TypeDefName(ptd, true), full.Replace('/', '+'), StringComparison.Ordinal),
            _ => false,
        };
    }

    private static bool IsCompatibleNonFloat(Il2CppTypeRecord paramRec, ValueKind kind) => paramRec.Type switch
    {
        Il2CppTypeEnum.String or Il2CppTypeEnum.Object or Il2CppTypeEnum.Class or Il2CppTypeEnum.SzArray or Il2CppTypeEnum.Array
            => kind == ValueKind.Ref,
        Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1
            or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4
            => kind is ValueKind.I4 or ValueKind.I8,
        Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 => kind is ValueKind.I8 or ValueKind.I4,
        Il2CppTypeEnum.ValueType => kind is ValueKind.Struct or ValueKind.I4 or ValueKind.I8 or ValueKind.Native,
        _ => true,
    };

    private static int ScoreCallerAffinity(
        GlobalMetadata md,
        NativeSymbol candidate,
        int candDeclTd,
        int callerImg,
        string callerNs,
        List<int> callerChain,
        int callerTd,
        IcfFoldedStats? foldedStats,
        int dominantAsm,
        string? dominantNs)
    {
        var score = 0;
        var candImg = ResolveImageIndex(md, candDeclTd);
        var candNs = (uint)candDeclTd < (uint)md.TypeDefinitions.Length
            ? md.GetString(md.TypeDefinitions[candDeclTd].NamespaceIndex)
            : "";

        if (callerTd >= 0)
        {
            if (candDeclTd == callerTd)
                score -= 600;
            else if (callerChain.Contains(candDeclTd))
                score -= 450;

            if (!string.IsNullOrEmpty(callerNs) && string.Equals(candNs, callerNs, StringComparison.Ordinal))
                score -= 300;

            if (callerImg >= 0 && candImg == callerImg)
                score -= 250;
        }

        if (foldedStats is { SiteCount: >= 1 })
        {
            if (dominantAsm >= 0 && candImg == dominantAsm)
                score -= 200;

            if (!string.IsNullOrEmpty(dominantNs) && string.Equals(candNs, dominantNs, StringComparison.Ordinal))
                score -= 200;

            if (foldedStats.CandidateReceiverVotes.TryGetValue(candidate.MethodIndex, out var votes) && votes > 0)
                score -= Math.Min(250, votes * 50);
        }

        return score;
    }

    private static int ScoreReturnUsage(
        Il2CppRegistration reg,
        Il2CppMethodDefinition mdef,
        in IcfCallContext ctx,
        IcfFoldedStats? foldedStats)
    {
        var retCat = ClassifyReturn(reg, mdef.ReturnType);
        if (retCat == RetCategory.Unknown) return 0;

        var score = 0;

        if (ctx.ReturnValueUsed is { } used)
        {
            if (used)
                score += retCat == RetCategory.Void ? 800 : -150;
            else if (retCat == RetCategory.Void)
                score -= 120;
        }

        if (ctx.ExpectedReturnKind is { } exp)
        {
            if (exp is ValueKind.R4 or ValueKind.R8)
                score += retCat == RetCategory.Float ? -350 : 350;
            else if (exp is ValueKind.I4 or ValueKind.I8 or ValueKind.Ref)
                score += retCat == RetCategory.Float ? 250 : retCat == RetCategory.Void ? 300 : -150;
        }

        if (foldedStats is { SiteCount: >= 2 })
        {
            var sites = foldedStats.SiteCount;
            if (foldedStats.ReturnFloatUsedCount * 2 >= sites && foldedStats.ReturnFloatUsedCount > foldedStats.ReturnIntUsedCount)
            {
                score += retCat == RetCategory.Float ? -250 : retCat == RetCategory.Void ? 500 : 150;
            }
            else if (foldedStats.ReturnIntUsedCount * 2 >= sites)
            {
                score += retCat == RetCategory.Void ? 450 : -150;
            }
            else if (foldedStats.ReturnUnusedCount == sites)
            {
                if (retCat == RetCategory.Void) score -= 120;
            }
        }

        return score;
    }

    private static RetCategory ClassifyReturn(Il2CppRegistration reg, int returnTypeIndex)
    {
        if (!reg.TryGetType(returnTypeIndex, out var rt)) return RetCategory.Unknown;
        if (rt.ByRef) return RetCategory.IntOrRef;
        return rt.Type switch
        {
            Il2CppTypeEnum.Void => RetCategory.Void,
            Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 => RetCategory.Float,
            Il2CppTypeEnum.ValueType => RetCategory.Struct,
            _ => RetCategory.IntOrRef,
        };
    }

    internal static int ResolveImageIndex(GlobalMetadata md, int typeDefIndex)
    {
        if ((uint)typeDefIndex >= (uint)md.TypeDefinitions.Length) return -1;
        // Images are emitted in TypeStart order; binary-search the last image starting
        // at or before the type, then verify containment (same result as the linear scan).
        var lo = 0;
        var hi = md.Images.Length - 1;
        var candidate = -1;
        while (lo <= hi)
        {
            var mid = lo + ((hi - lo) >> 1);
            if (md.Images[mid].TypeStart <= typeDefIndex) { candidate = mid; lo = mid + 1; }
            else hi = mid - 1;
        }
        if (candidate >= 0)
        {
            var img = md.Images[candidate];
            if (typeDefIndex >= img.TypeStart && typeDefIndex < img.TypeStart + img.TypeCount)
                return candidate;
        }
        return -1;
    }

    private static int DominantKey(ConcurrentDictionary<int, int>? counts, int totalSites, int fallback)
    {
        if (counts is null || totalSites <= 0 || counts.IsEmpty) return fallback;
        var bestKey = fallback;
        var bestCount = 0;
        var tied = false;
        foreach (var kv in counts)
        {
            if (kv.Value > bestCount)
            {
                bestCount = kv.Value;
                bestKey = kv.Key;
                tied = false;
            }
            else if (kv.Value == bestCount && kv.Key != bestKey)
            {
                tied = true;
            }
        }
        // A tie for the dominant key is ambiguity, not a coin flip over enumeration order.
        return !tied && bestCount * 2 >= totalSites ? bestKey : fallback;
    }

    private static string? DominantStringKey(ConcurrentDictionary<string, int>? counts, int totalSites)
    {
        if (counts is null || totalSites <= 0 || counts.IsEmpty) return null;
        string? bestKey = null;
        var bestCount = 0;
        var tied = false;
        foreach (var kv in counts)
        {
            if (string.IsNullOrEmpty(kv.Key)) continue;
            if (kv.Value > bestCount)
            {
                bestCount = kv.Value;
                bestKey = kv.Key;
                tied = false;
            }
            else if (kv.Value == bestCount && kv.Key != bestKey)
            {
                tied = true;
            }
        }
        return !tied && bestCount * 2 >= totalSites ? bestKey : null;
    }
}
