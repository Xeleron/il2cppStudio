using System.Collections.Concurrent;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Core.Analysis;

public enum CrossRefKind
{
    DirectCall,
    TailCall,
    VirtualCall,
    InterfaceCall,
    GenericCall,
    FieldRead,
    FieldWrite,
    FieldAddress,
    StringLiteral,
    TypeUsage,
}

public sealed record CallerRef(
    int CallerMethodIndex,
    int CallerTypeIndex,
    string CallerType,
    string CallerMethod,
    string CallerSignature,
    string CallerAssembly,
    ulong CallerRva,
    ulong CallSiteRva,
    CrossRefKind Kind,
    string? TargetName = null);

public sealed record FieldRef(
    int MethodIndex,
    int TypeIndex,
    string DeclaringType,
    string MethodName,
    string MethodSignature,
    string Assembly,
    ulong MethodRva,
    ulong SiteRva,
    int FieldIndex,
    string FieldOwnerType,
    string FieldName,
    bool IsStatic,
    CrossRefKind Kind);

public sealed record StringRef(
    int StringIndex,
    string Value,
    int MethodIndex,
    int TypeIndex,
    string DeclaringType,
    string MethodName,
    string MethodSignature,
    string Assembly,
    ulong MethodRva,
    ulong SiteRva);

public sealed record TypeUsageRef(
    int MethodIndex,
    int TypeIndex,
    string DeclaringType,
    string MethodName,
    string MethodSignature,
    string Assembly,
    ulong MethodRva,
    ulong SiteRva,
    CrossRefKind Kind);

/// <summary>
/// Lazy, indexed cross-reference database (callers, field accesses, string literals, and runtime type usages)
/// built on first query per <see cref="Il2CppWorkspace"/> without slowing down initial workspace loading.
/// </summary>
public sealed class CrossReferenceIndex
{
    private enum RegTagKind : byte { None, This, TypedObj, TypeInfo, StaticFields, Klass, MethodInfo }
    private readonly record struct RegTag(RegTagKind Kind, int Index);

    private sealed class TypeFieldMap
    {
        public required Dictionary<int, (int FieldIndex, int OwnerTypeDef, int FieldTypeDef)> InstanceByOffset { get; init; }
        public required Dictionary<int, (int FieldIndex, int OwnerTypeDef, int FieldTypeDef)> StaticByOffset { get; init; }
    }

    private sealed class MethodOwnerInfo
    {
        public required int MethodIndex { get; init; }
        public required int TypeIndex { get; init; }
        public required string DeclaringType { get; init; }
        public required string MethodName { get; init; }
        public required string Signature { get; init; }
        public required string Assembly { get; init; }
        public required ulong Rva { get; init; }
    }

    private sealed class LocalAccumulator
    {
        public int EmptyBodies, IndirectCalls, MissedCalls, IndirectBranches, MissedBranches;

        public void Missed(bool call)
        {
            if (call) MissedCalls++;
            else MissedBranches++;
            ShapeCounters.Hit(call ? "xref:indirect-call:missing" : "xref:indirect-branch:missing");
        }

        public readonly List<(ulong Va, CallerRef Ref)> CallersByVa = [];
        public readonly List<(int MethodIndex, CallerRef Ref)> CallersByMethod = [];
        public readonly List<(int FieldIndex, FieldRef Ref)> FieldRefs = [];
        public readonly List<(int StringIndex, StringRef Ref)> StringRefs = [];
        public readonly List<(int TypeIndex, TypeUsageRef Ref)> TypeRefs = [];
    }

    private readonly Il2CppWorkspace _ws;
    private readonly Dictionary<ulong, CallerRef[]> _callersByTargetVa;
    private readonly Dictionary<int, CallerRef[]> _callersByMethodIndex;
    private readonly Dictionary<int, FieldRef[]> _fieldRefsByFieldIndex;
    private readonly Dictionary<int, StringRef[]> _stringRefsByStringIndex;
    private readonly int[] _stringIndicesWithRefs;
    private readonly Dictionary<int, TypeUsageRef[]> _typeRefsByTypeIndex;

    public CrossReferenceCoverage Coverage { get; }
    public int IndexedMethodCount { get; }
    public int TotalCallEdges { get; }
    public int TotalFieldRefs { get; }
    public int TotalStringRefs { get; }
    public int TotalTypeRefs { get; }

    private CrossReferenceIndex(
        Il2CppWorkspace ws,
        CrossReferenceCoverage coverage,
        Dictionary<ulong, CallerRef[]> callersByTargetVa,
        Dictionary<int, CallerRef[]> callersByMethodIndex,
        Dictionary<int, FieldRef[]> fieldRefsByFieldIndex,
        Dictionary<int, StringRef[]> stringRefsByStringIndex,
        Dictionary<int, TypeUsageRef[]> typeRefsByTypeIndex)
    {
        _ws = ws;
        Coverage = coverage;
        IndexedMethodCount = coverage.DecodedBodies + coverage.EmptyBodies;
        if (ShapeCounters.Enabled) ShapeCounters.Hit("xref:build:" + coverage.Status);
        _callersByTargetVa = callersByTargetVa;
        _callersByMethodIndex = callersByMethodIndex;
        _fieldRefsByFieldIndex = fieldRefsByFieldIndex;
        _stringRefsByStringIndex = stringRefsByStringIndex;
        _stringIndicesWithRefs = [.. stringRefsByStringIndex.Keys.Order()];
        _typeRefsByTypeIndex = typeRefsByTypeIndex;

        TotalCallEdges = callersByMethodIndex.Values.Sum(a => a.Length);
        TotalFieldRefs = fieldRefsByFieldIndex.Values.Sum(a => a.Length);
        TotalStringRefs = stringRefsByStringIndex.Values.Sum(a => a.Length);
        TotalTypeRefs = typeRefsByTypeIndex.Values.Sum(a => a.Length);
    }

    public static CrossReferenceIndex Empty(Il2CppWorkspace ws) =>
        Empty(ws, CrossReferenceStatus.MissingInputs);

    private static CrossReferenceIndex Empty(Il2CppWorkspace ws, CrossReferenceStatus status) =>
        new(ws, new(status), [], [], [], [], []);

    public static CrossReferenceIndex Build(Il2CppWorkspace ws)
    {
        if (ws.Binary is { Architecture: not (CpuArchitecture.X64 or CpuArchitecture.X86) })
            return Empty(ws, CrossReferenceStatus.UnsupportedArchitecture);
        if (ws.Symbolizer is not { } sym || ws.AddressMap is not { } map || ws.Registration is not { } reg || ws.Disassembler is null)
            return Empty(ws);

        var md = ws.Metadata;
        var model = ws.Model;
        var names = ws.Names;
        var reader = reg.Reader;
        var imageBase = reader.ImageBase;
        var ptrSize = reg.Ptr;
        var is32 = ptrSize == 4;
        var objectHeaderSize = ptrSize * 2;
        var staticFieldsOff = ptrSize == 8
            ? (md.Version.Major >= 108 ? MemoryResolver.StaticFieldsOffset64V108 : MemoryResolver.StaticFieldsOffset64)
            : (md.Version.Major >= 108 ? 0x4C : 0x5C);
        var vtableOff = ptrSize == 8
            ? (md.Version.Major >= 108 && !sym.HasTypeObjectField ? MemoryResolver.VTableOffset64V108 : MemoryResolver.VTableOffset64)
            : (md.Version.Major >= 29 ? 0xC0 : 0xB8);
        var vtableEntrySize = ptrSize * 2;
        var abi = ws.Abi;

        var ownerInfos = new MethodOwnerInfo?[md.Methods.Length];
        var workByVa = new Dictionary<ulong, List<MethodOwnerInfo>>(Math.Min(md.Methods.Length, 16_384));

        for (var ti = 0; ti < model.Types.Count; ti++)
        {
            var t = model.Types[ti];
            var asmName = TrimDll(t.ImageName);
            foreach (var m in t.Methods)
            {
                var va = map.GetMethodVa(m.Index);
                if (va == 0 && map.TryGetGenericDonor(m.Index, out var donorVa, out _))
                    va = donorVa;
                if (va == 0) continue;

                var info = new MethodOwnerInfo
                {
                    MethodIndex = m.Index,
                    TypeIndex = t.Index,
                    DeclaringType = t.FullName,
                    MethodName = m.Name,
                    Signature = m.DisplaySignature,
                    Assembly = asmName,
                    Rva = va - imageBase,
                };
                ownerInfos[m.Index] = info;
                if (!workByVa.TryGetValue(va, out var list))
                    workByVa[va] = list = [];
                list.Add(info);
            }
        }

        if (workByVa.Count == 0)
            return Empty(ws, CrossReferenceStatus.NoMethodAddresses);

        var fieldMapCache = new ConcurrentDictionary<int, TypeFieldMap>();
        TypeFieldMap GetFieldMap(int td) => fieldMapCache.GetOrAdd(td, key => BuildFieldMap(md, reg, names, key, objectHeaderSize));

        var workItems = workByVa.ToArray();
        var bag = new ConcurrentBag<LocalAccumulator>();

        Parallel.ForEach(
            workItems,
            () => new LocalAccumulator(),
            (item, _, acc) =>
            {
                var va = item.Key;
                var owners = item.Value;
                var primarySym = map.SymbolAt(va);
                var primaryIdx = primarySym is not null && (uint)primarySym.MethodIndex < (uint)ownerInfos.Length && ownerInfos[primarySym.MethodIndex] is not null
                    ? primarySym.MethodIndex
                    : owners[0].MethodIndex;
                var activeOwners = owners.Count <= 4
                    ? owners
                    : new List<MethodOwnerInfo> { ownerInfos[primaryIdx] ?? owners[0] };

                var fn = ws.Disassembler.Disassemble(va, 0x10000);
                var insns = fn.Instructions;
                if (insns.Count == 0)
                {
                    acc.EmptyBodies++;
                    ShapeCounters.Hit("xref:body:no-instructions");
                    return acc;
                }

                var primaryOwner = activeOwners[0];
                var primaryDef = md.Methods[primaryOwner.MethodIndex];
                var primaryIsStatic = (primaryDef.Flags & 0x0010) != 0;
                var hasRetBuf = HasReturnBuffer(md, reg, names, primaryDef.ReturnType, abi, ptrSize);
                var entryTags = InitializeEntryTags(md, reg, names, primaryDef, primaryOwner.TypeIndex, primaryIsStatic, hasRetBuf, abi);
                var stackParamTags = is32
                    ? BuildWin32StackParamTags(md, reg, names, primaryDef, primaryOwner.TypeIndex, primaryIsStatic, hasRetBuf)
                    : null;

                var tags = new Dictionary<Register, RegTag>(entryTags);
                var seenCallers = new HashSet<(ulong Va, int MethodIdx, ulong SiteRva, CrossRefKind Kind)>();
                var seenFields = new HashSet<(int FieldIdx, ulong SiteRva, CrossRefKind Kind)>();
                var seenStrings = new HashSet<(int StringIdx, ulong SiteRva)>();
                var seenTypes = new HashSet<(int TypeIdx, ulong SiteRva)>();

                for (var i = 0; i < insns.Count; i++)
                {
                    var ins = insns[i];
                    var siteRva = ins.IP - imageBase;

                    // 1. Metadata usages from RIP-relative (x64) or immediate/direct displacement (x86)
                    if (TryResolveUsage(ins, reader, reg, out var usage))
                    {
                        switch (usage.Kind)
                        {
                            case MetadataUsageKind.StringLiteral:
                                if (seenStrings.Add((usage.Index, siteRva)))
                                {
                                    var text = md.GetStringLiteral(usage.Index);
                                    foreach (var o in activeOwners)
                                    {
                                        acc.StringRefs.Add((usage.Index, new StringRef(
                                            usage.Index, text, o.MethodIndex, o.TypeIndex, o.DeclaringType,
                                            o.MethodName, o.Signature, o.Assembly, o.Rva, siteRva)));
                                    }
                                }
                                break;

                            case MetadataUsageKind.TypeInfo:
                            case MetadataUsageKind.Il2CppType:
                            {
                                var resolvedTd = reg.TryGetType(usage.Index, out var ut) ? names.ResolveTypeDefIndex(ut) : -1;
                                if (resolvedTd >= 0 && seenTypes.Add((resolvedTd, siteRva)))
                                {
                                    foreach (var o in activeOwners)
                                    {
                                        acc.TypeRefs.Add((resolvedTd, new TypeUsageRef(
                                            o.MethodIndex, o.TypeIndex, o.DeclaringType, o.MethodName,
                                            o.Signature, o.Assembly, o.Rva, siteRva, CrossRefKind.TypeUsage)));
                                    }
                                }
                                if (usage.Kind == MetadataUsageKind.TypeInfo && resolvedTd >= 0 && ins.Op0Kind == OpKind.Register)
                                {
                                    tags[ins.Op0Register.GetFullRegister()] = new RegTag(RegTagKind.TypeInfo, resolvedTd);
                                    continue;
                                }
                                break;
                            }

                            case MetadataUsageKind.FieldInfo:
                            case MetadataUsageKind.FieldRva:
                                if ((uint)usage.Index < (uint)md.FieldRefs.Length)
                                {
                                    var fr = md.FieldRefs[usage.Index];
                                    if (reg.TryGetType(fr.TypeIndex, out var ft))
                                    {
                                        var ftd = names.ResolveTypeDefIndex(ft);
                                        if ((uint)ftd < (uint)md.TypeDefinitions.Length)
                                        {
                                            var tdef = md.TypeDefinitions[ftd];
                                            var fi = tdef.FieldStart + fr.FieldIndex;
                                            if ((uint)fi < (uint)md.Fields.Length && seenFields.Add((fi, siteRva, CrossRefKind.FieldAddress)))
                                            {
                                                var fieldName = md.GetString(md.Fields[fi].NameIndex);
                                                var ownerName = model.Types[ftd].FullName;
                                                var isStat = reg.TryGetType(md.Fields[fi].TypeIndex, out var fft) && (fft.Attrs & 0x10) != 0;
                                                foreach (var o in activeOwners)
                                                {
                                                    acc.FieldRefs.Add((fi, new FieldRef(
                                                        o.MethodIndex, o.TypeIndex, o.DeclaringType, o.MethodName,
                                                        o.Signature, o.Assembly, o.Rva, siteRva, fi, ownerName, fieldName, isStat, CrossRefKind.FieldAddress)));
                                                }
                                            }
                                        }
                                    }
                                }
                                break;

                            case MetadataUsageKind.MethodDef:
                            case MetadataUsageKind.MethodRef:
                                if (ins.Op0Kind == OpKind.Register)
                                {
                                    var tagVal = usage.Kind == MetadataUsageKind.MethodRef ? usage.Index : -1 - usage.Index;
                                    tags[ins.Op0Register.GetFullRegister()] = new RegTag(RegTagKind.MethodInfo, tagVal);
                                    continue;
                                }
                                break;
                        }
                    }

                    // 2. Direct calls and tail jumps
                    var isCall = ins.FlowControl == FlowControl.Call;
                    var isTailJmp = ins.FlowControl == FlowControl.UnconditionalBranch
                        && ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
                        && (ins.NearBranchTarget < fn.StartVa || ins.NearBranchTarget >= fn.EndVa);

                    if ((isCall || isTailJmp) && ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32)
                    {
                        var target = ins.NearBranchTarget;
                        if (map.SymbolAt(target) is { } targetSym)
                        {
                            var candidates = map.CandidatesAt(target);
                            var callKind = isTailJmp
                                ? CrossRefKind.TailCall
                                : targetSym.MethodSpecIndex >= 0 ? CrossRefKind.GenericCall : CrossRefKind.DirectCall;

                            var chosenMethodIndex = -1;
                            // Exact generic instantiation via MethodInfo* arg tag
                            if (candidates.Count > 1)
                            {
                                var maxPos = Math.Min(3, abi == NativeAbi.SysV ? 5 : 3);
                                for (var pos = 0; pos <= maxPos && chosenMethodIndex < 0; pos++)
                                {
                                    var argReg = ArgumentLocations.IntArg(pos, abi);
                                    if (argReg != Register.None && tags.TryGetValue(argReg, out var mTag)
                                        && mTag.Kind == RegTagKind.MethodInfo && mTag.Index >= 0
                                        && (uint)mTag.Index < (uint)reg.MethodSpecs.Count)
                                    {
                                        var specMethod = reg.MethodSpecs[mTag.Index].MethodDefinitionIndex;
                                        if (candidates.Any(c => c.MethodIndex == specMethod))
                                        {
                                            chosenMethodIndex = specMethod;
                                            callKind = isTailJmp ? CrossRefKind.TailCall : CrossRefKind.GenericCall;
                                        }
                                    }
                                }
                            }

                            if (chosenMethodIndex < 0)
                            {
                                if (candidates.Count == 1)
                                {
                                    chosenMethodIndex = candidates[0].MethodIndex;
                                }
                                else
                                {
                                    var recvReg = ArgumentLocations.IntArg(0, abi);
                                    var recvTd = recvReg != Register.None && tags.TryGetValue(recvReg, out var rtTag)
                                        && rtTag.Kind is RegTagKind.This or RegTagKind.TypedObj
                                        ? rtTag.Index
                                        : -1;
                                    var chosen = IcfResolver.Choose(candidates, recvTd, md, reg, names,
                                        context: new IcfCallContext(CallerTypeDef: primaryOwner.TypeIndex, CallerMethodIndex: primaryOwner.MethodIndex));
                                    chosenMethodIndex = chosen?.MethodIndex ?? -1;
                                }
                            }

                            if (seenCallers.Add((target, chosenMethodIndex, siteRva, callKind)))
                            {
                                foreach (var o in activeOwners)
                                {
                                    var cref = new CallerRef(
                                        o.MethodIndex, o.TypeIndex, o.DeclaringType, o.MethodName, o.Signature,
                                        o.Assembly, o.Rva, siteRva, callKind, targetSym.DisplayName);
                                    acc.CallersByVa.Add((target, cref));
                                    if (chosenMethodIndex >= 0)
                                        acc.CallersByMethod.Add((chosenMethodIndex, cref));
                                    if (candidates.Count is > 1 and <= 6 && recvTypeUnknown(tags, abi))
                                    {
                                        foreach (var cand in candidates)
                                            if (cand.MethodIndex != chosenMethodIndex)
                                                acc.CallersByMethod.Add((cand.MethodIndex, cref));
                                    }
                                }
                            }
                        }

                        if (isCall)
                            ClearVolatileTags(tags, abi);
                        continue;
                    }

                    // Count sites independently of owner expansion. Indirect jumps
                    // can include switch dispatch, so keep them separate from calls.
                    var indirect = ins.FlowControl is FlowControl.IndirectCall or FlowControl.IndirectBranch;
                    var indirectCall = ins.FlowControl == FlowControl.IndirectCall;
                    if (indirectCall) acc.IndirectCalls++;
                    else if (indirect) acc.IndirectBranches++;

                    // 3. Indirect vtable calls (klass + vtableOff + slot*vtableEntrySize)
                    if (indirect && ins.Op0Kind == OpKind.Memory && !ins.IsIPRelativeMemoryOperand && ins.MemoryIndex == Register.None)
                    {
                        var matched = false;
                        var disp = ReadSignedDisp(ins, is32);
                        var baseReg = ins.MemoryBase.GetFullRegister();
                        if (baseReg != Register.None && tags.TryGetValue(baseReg, out var bTag) && bTag.Kind == RegTagKind.Klass
                            && disp >= vtableOff && (disp - vtableOff) % vtableEntrySize == 0)
                        {
                            var slot = (int)((disp - vtableOff) / vtableEntrySize);
                            if (VTableResolver.Resolve(md, bTag.Index, slot, reg, names) is { } resolved && resolved.MethodIndex >= 0)
                            {
                                matched = true;
                                var targetVa = map.GetMethodVa(resolved.MethodIndex);
                                var targetName = sym.MethodName(resolved.MethodIndex);
                                if (seenCallers.Add((targetVa, resolved.MethodIndex, siteRva, CrossRefKind.VirtualCall)))
                                {
                                    foreach (var o in activeOwners)
                                    {
                                        var cref = new CallerRef(
                                            o.MethodIndex, o.TypeIndex, o.DeclaringType, o.MethodName, o.Signature,
                                            o.Assembly, o.Rva, siteRva, CrossRefKind.VirtualCall, targetName);
                                        acc.CallersByMethod.Add((resolved.MethodIndex, cref));
                                        if (targetVa != 0)
                                            acc.CallersByVa.Add((targetVa, cref));
                                    }
                                }
                            }
                        }

                        if (matched) ShapeCounters.Hit(indirectCall ? "xref:indirect-call:resolved" : "xref:indirect-branch:resolved");
                        else acc.Missed(indirectCall);
                        if (indirectCall) ClearVolatileTags(tags, abi);
                        continue;
                    }
                    if (indirect) acc.Missed(indirectCall);

                    // 4. Register-to-register mov propagation
                    if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register)
                    {
                        var dst = ins.Op0Register.GetFullRegister();
                        var src = ins.Op1Register.GetFullRegister();
                        if (tags.TryGetValue(src, out var sTag))
                            tags[dst] = sTag;
                        else
                            tags.Remove(dst);
                        continue;
                    }

                    // 5. Win32 stack parameter load: mov dst, [ebp + disp]
                    if (stackParamTags is not null && ins.Mnemonic == Mnemonic.Mov
                        && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                        && ins.MemoryBase.GetFullRegister() == Register.RBP && ins.MemoryIndex == Register.None)
                    {
                        var ebpDisp = unchecked((int)ins.MemoryDisplacement32);
                        if (stackParamTags.TryGetValue(ebpDisp, out var pTag))
                        {
                            tags[ins.Op0Register.GetFullRegister()] = pTag;
                            continue;
                        }
                    }

                    // 6. Memory operand inspection (StaticFields, Klass, Instance/Static fields)
                    if (HasTrackedMemoryOperand(ins, out var isMemWriteOp, out var regDst))
                    {
                        var memBase = ins.MemoryBase.GetFullRegister();
                        var disp = ReadSignedDisp(ins, is32);
                        if (memBase != Register.None && tags.TryGetValue(memBase, out var baseTag))
                        {
                            // Static fields pointer load: [TypeInfo + staticFieldsOff]
                            if (baseTag.Kind == RegTagKind.TypeInfo && disp == staticFieldsOff && regDst != Register.None && ins.Mnemonic == Mnemonic.Mov)
                            {
                                tags[regDst] = new RegTag(RegTagKind.StaticFields, baseTag.Index);
                                continue;
                            }

                            // Klass pointer load: [This/TypedObj + 0] for reference types (unboxed structs start field 0 at offset 0)
                            if (baseTag.Kind is RegTagKind.This or RegTagKind.TypedObj && disp == 0
                                && regDst != Register.None && ins.Mnemonic == Mnemonic.Mov
                                && (uint)baseTag.Index < (uint)md.TypeDefinitions.Length
                                && !md.TypeDefinitions[baseTag.Index].IsValueType)
                            {
                                tags[regDst] = new RegTag(RegTagKind.Klass, baseTag.Index);
                                continue;
                            }

                            // Field read / write / address
                            if (disp >= 0 && disp <= int.MaxValue && baseTag.Kind is RegTagKind.This or RegTagKind.TypedObj or RegTagKind.StaticFields)
                            {
                                var fmap = GetFieldMap(baseTag.Index);
                                var lookup = baseTag.Kind == RegTagKind.StaticFields ? fmap.StaticByOffset : fmap.InstanceByOffset;
                                if (lookup.TryGetValue((int)disp, out var fld))
                                {
                                    var refKind = ins.Mnemonic == Mnemonic.Lea
                                        ? CrossRefKind.FieldAddress
                                        : isMemWriteOp && !IsComparisonMnemonic(ins.Mnemonic)
                                            ? CrossRefKind.FieldWrite
                                            : CrossRefKind.FieldRead;

                                    if (seenFields.Add((fld.FieldIndex, siteRva, refKind)))
                                    {
                                        var fieldName = md.GetString(md.Fields[fld.FieldIndex].NameIndex);
                                        var fieldOwnerName = model.Types[fld.OwnerTypeDef].FullName;
                                        var isStaticFld = baseTag.Kind == RegTagKind.StaticFields;
                                        foreach (var o in activeOwners)
                                        {
                                            acc.FieldRefs.Add((fld.FieldIndex, new FieldRef(
                                                o.MethodIndex, o.TypeIndex, o.DeclaringType, o.MethodName,
                                                o.Signature, o.Assembly, o.Rva, siteRva, fld.FieldIndex,
                                                fieldOwnerName, fieldName, isStaticFld, refKind)));
                                        }
                                    }

                                    if (regDst != Register.None && ins.Mnemonic == Mnemonic.Mov && fld.FieldTypeDef >= 0)
                                    {
                                        tags[regDst] = new RegTag(RegTagKind.TypedObj, fld.FieldTypeDef);
                                        continue;
                                    }
                                }
                            }
                        }
                    }

                    // 7. Generic register write clobbers tag
                    if (ins.Op0Kind == OpKind.Register && ins.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test))
                    {
                        var written = ins.Op0Register.GetFullRegister();
                        tags.Remove(written);
                    }
                }

                return acc;
            },
            acc => bag.Add(acc));

        var callersByVaMap = new Dictionary<ulong, List<CallerRef>>();
        var callersByMethodMap = new Dictionary<int, List<CallerRef>>();
        var fieldRefsMap = new Dictionary<int, List<FieldRef>>();
        var stringRefsMap = new Dictionary<int, List<StringRef>>();
        var typeRefsMap = new Dictionary<int, List<TypeUsageRef>>();

        foreach (var acc in bag)
        {
            foreach (var (k, v) in acc.CallersByVa)
                AddTo(callersByVaMap, k, v);
            foreach (var (k, v) in acc.CallersByMethod)
                AddTo(callersByMethodMap, k, v);
            foreach (var (k, v) in acc.FieldRefs)
                AddTo(fieldRefsMap, k, v);
            foreach (var (k, v) in acc.StringRefs)
                AddTo(stringRefsMap, k, v);
            foreach (var (k, v) in acc.TypeRefs)
                AddTo(typeRefsMap, k, v);
        }

        var empty = bag.Sum(a => a.EmptyBodies);
        var decoded = workItems.Length - empty;
        return new CrossReferenceIndex(
            ws,
            new(decoded == 0 ? CrossReferenceStatus.NoInstructions : CrossReferenceStatus.Indexed,
                decoded, empty, bag.Sum(a => a.IndirectCalls), bag.Sum(a => a.MissedCalls),
                bag.Sum(a => a.IndirectBranches), bag.Sum(a => a.MissedBranches)),
            FinalizeCallers(callersByVaMap),
            FinalizeCallers(callersByMethodMap),
            FinalizeFieldRefs(fieldRefsMap),
            FinalizeStringRefs(stringRefsMap),
            FinalizeTypeRefs(typeRefsMap));

        static bool recvTypeUnknown(Dictionary<Register, RegTag> tags, NativeAbi abi)
        {
            var r0 = ArgumentLocations.IntArg(0, abi);
            return r0 == Register.None || !tags.TryGetValue(r0, out var t) || t.Kind is not (RegTagKind.This or RegTagKind.TypedObj);
        }
    }

    public IReadOnlyList<CallerRef> FindCallers(int methodIndex, int limit = 200)
    {
        var results = new List<CallerRef>();
        var seen = new HashSet<(int CallerMethodIndex, ulong CallSiteRva)>();

        if (_callersByMethodIndex.TryGetValue(methodIndex, out var direct))
        {
            foreach (var r in direct)
            {
                if (seen.Add((r.CallerMethodIndex, r.CallSiteRva)))
                    results.Add(r);
            }
        }

        if (_ws.AddressMap is { } map)
        {
            var va = map.GetMethodVa(methodIndex);
            if (va != 0 && _callersByTargetVa.TryGetValue(va, out var byVa) && map.CandidatesAt(va).Count == 1)
            {
                foreach (var r in byVa)
                {
                    if (seen.Add((r.CallerMethodIndex, r.CallSiteRva)))
                        results.Add(r);
                }
            }
        }

        return results
            .OrderBy(r => r.CallerAssembly, StringComparer.OrdinalIgnoreCase)
            .ThenBy(r => r.CallerType, StringComparer.Ordinal)
            .ThenBy(r => r.CallerMethod, StringComparer.Ordinal)
            .ThenBy(r => r.CallSiteRva)
            .Take(Math.Max(1, limit))
            .ToArray();
    }

    public IReadOnlyList<CallerRef> FindCallersByRva(ulong rva, int limit = 200)
    {
        if (rva == 0 || _ws.Registration is null) return [];
        var va = _ws.Registration.Reader.ImageBase + rva;
        var results = new List<CallerRef>();
        var seen = new HashSet<(int CallerMethodIndex, ulong CallSiteRva)>();

        if (_callersByTargetVa.TryGetValue(va, out var byVa))
        {
            foreach (var r in byVa)
            {
                if (seen.Add((r.CallerMethodIndex, r.CallSiteRva)))
                    results.Add(r);
            }
        }

        if (_ws.AddressMap is { } map)
        {
            foreach (var cand in map.CandidatesAt(va))
            {
                if (cand.MethodIndex >= 0 && _callersByMethodIndex.TryGetValue(cand.MethodIndex, out var byIdx))
                {
                    foreach (var r in byIdx)
                    {
                        if (seen.Add((r.CallerMethodIndex, r.CallSiteRva)))
                            results.Add(r);
                    }
                }
            }
        }

        return results
            .OrderBy(r => r.CallerAssembly, StringComparer.OrdinalIgnoreCase)
            .ThenBy(r => r.CallerType, StringComparer.Ordinal)
            .ThenBy(r => r.CallerMethod, StringComparer.Ordinal)
            .ThenBy(r => r.CallSiteRva)
            .Take(Math.Max(1, limit))
            .ToArray();
    }

    public IReadOnlyList<CallerRef> FindCallers(string? typeName, string? methodName, string? assembly = null, ulong? rva = null, int limit = 200)
    {
        if (rva is { } rvaVal and > 0)
            return FindCallersByRva(rvaVal, limit);

        if (string.IsNullOrWhiteSpace(methodName))
            return [];

        if (methodName.Contains("::", StringComparison.Ordinal) && string.IsNullOrWhiteSpace(typeName))
        {
            var sep = methodName.IndexOf("::", StringComparison.Ordinal);
            typeName = methodName[..sep];
            methodName = methodName[(sep + 2)..];
        }

        var results = new List<CallerRef>();
        var seen = new HashSet<(int CallerMethodIndex, ulong CallSiteRva)>();

        foreach (var t in ResolveTypesFiltered(typeName, assembly))
        {
            foreach (var m in t.Methods)
            {
                if (!m.Name.Equals(methodName, StringComparison.OrdinalIgnoreCase)
                    && !m.DisplaySignature.Equals(methodName, StringComparison.OrdinalIgnoreCase))
                    continue;
                foreach (var c in FindCallers(m.Index, int.MaxValue))
                {
                    if (seen.Add((c.CallerMethodIndex, c.CallSiteRva)))
                        results.Add(c);
                }
            }
        }

        return results
            .OrderBy(r => r.CallerAssembly, StringComparer.OrdinalIgnoreCase)
            .ThenBy(r => r.CallerType, StringComparer.Ordinal)
            .ThenBy(r => r.CallerMethod, StringComparer.Ordinal)
            .ThenBy(r => r.CallSiteRva)
            .Take(Math.Max(1, limit))
            .ToArray();
    }

    public IReadOnlyList<FieldRef> FindFieldRefs(int fieldIndex, int limit = 200) =>
        _fieldRefsByFieldIndex.TryGetValue(fieldIndex, out var refs)
            ? refs.Take(Math.Max(1, limit)).ToArray()
            : [];

    public IReadOnlyList<FieldRef> FindFieldRefs(string typeName, string fieldName, string? assembly = null, int limit = 200)
    {
        if (string.IsNullOrWhiteSpace(fieldName))
            return [];

        if (fieldName.Contains("::", StringComparison.Ordinal) && string.IsNullOrWhiteSpace(typeName))
        {
            var sep = fieldName.IndexOf("::", StringComparison.Ordinal);
            typeName = fieldName[..sep];
            fieldName = fieldName[(sep + 2)..];
        }

        var results = new List<FieldRef>();
        var seen = new HashSet<(int MethodIndex, int FieldIndex, ulong SiteRva, CrossRefKind Kind)>();

        foreach (var t in ResolveTypesFiltered(typeName, assembly))
        {
            foreach (var f in t.Fields)
            {
                if (!f.Name.Equals(fieldName, StringComparison.OrdinalIgnoreCase)) continue;
                if (_fieldRefsByFieldIndex.TryGetValue(f.Index, out var refs))
                {
                    foreach (var r in refs)
                    {
                        if (seen.Add((r.MethodIndex, r.FieldIndex, r.SiteRva, r.Kind)))
                            results.Add(r);
                    }
                }
            }
        }

        return results
            .OrderBy(r => r.Assembly, StringComparer.OrdinalIgnoreCase)
            .ThenBy(r => r.DeclaringType, StringComparer.Ordinal)
            .ThenBy(r => r.MethodName, StringComparer.Ordinal)
            .ThenBy(r => r.SiteRva)
            .Take(Math.Max(1, limit))
            .ToArray();
    }

    public IReadOnlyList<StringRef> FindStringRefs(int stringIndex, int limit = 200) =>
        _stringRefsByStringIndex.TryGetValue(stringIndex, out var refs)
            ? refs.Take(Math.Max(1, limit)).ToArray()
            : [];

    public IReadOnlyList<StringRef> FindStringRefs(string query, int limit = 200)
    {
        if (string.IsNullOrWhiteSpace(query)) return [];
        var max = Math.Max(1, limit);
        var results = new List<StringRef>();

        foreach (var idx in _stringIndicesWithRefs)
        {
            var val = _ws.Metadata.GetStringLiteral(idx);
            if (!val.Contains(query, StringComparison.OrdinalIgnoreCase)) continue;
            if (!_stringRefsByStringIndex.TryGetValue(idx, out var refs)) continue;
            foreach (var r in refs)
            {
                results.Add(r);
                if (results.Count >= max) return results;
            }
        }

        return results;
    }

    public IReadOnlyList<(CrossRefKind Kind, int MethodIndex, int TypeIndex, string DeclaringType, string MethodName, string MethodSignature, string Assembly, ulong MethodRva, ulong SiteRva, string Detail)>
        FindTypeUsages(int typeIndex, int limit = 200)
    {
        if ((uint)typeIndex >= (uint)_ws.Model.Types.Count) return [];
        var t = _ws.Model.Types[typeIndex];
        var list = new List<(CrossRefKind Kind, int MethodIndex, int TypeIndex, string DeclaringType, string MethodName, string MethodSignature, string Assembly, ulong MethodRva, ulong SiteRva, string Detail)>();
        var seen = new HashSet<(int MethodIndex, ulong SiteRva, CrossRefKind Kind)>();

        if (_typeRefsByTypeIndex.TryGetValue(typeIndex, out var tRefs))
        {
            foreach (var r in tRefs)
            {
                if (r.TypeIndex == typeIndex) continue;
                if (seen.Add((r.MethodIndex, r.SiteRva, r.Kind)))
                    list.Add((r.Kind, r.MethodIndex, r.TypeIndex, r.DeclaringType, r.MethodName, r.MethodSignature, r.Assembly, r.MethodRva, r.SiteRva, t.FullName));
            }
        }

        foreach (var m in t.Methods)
        {
            foreach (var c in FindCallers(m.Index, limit))
            {
                if (c.CallerTypeIndex == typeIndex) continue;
                if (seen.Add((c.CallerMethodIndex, c.CallSiteRva, c.Kind)))
                    list.Add((c.Kind, c.CallerMethodIndex, c.CallerTypeIndex, c.CallerType, c.CallerMethod, c.CallerSignature, c.CallerAssembly, c.CallerRva, c.CallSiteRva, $"Calls {m.Name}"));
            }
        }

        foreach (var f in t.Fields)
        {
            foreach (var fr in FindFieldRefs(f.Index, limit))
            {
                if (fr.TypeIndex == typeIndex) continue;
                if (seen.Add((fr.MethodIndex, fr.SiteRva, fr.Kind)))
                    list.Add((fr.Kind, fr.MethodIndex, fr.TypeIndex, fr.DeclaringType, fr.MethodName, fr.MethodSignature, fr.Assembly, fr.MethodRva, fr.SiteRva, $"Field {f.Name}"));
            }
        }

        return list
            .OrderBy(r => r.Assembly, StringComparer.OrdinalIgnoreCase)
            .ThenBy(r => r.DeclaringType, StringComparer.Ordinal)
            .ThenBy(r => r.MethodName, StringComparer.Ordinal)
            .ThenBy(r => r.SiteRva)
            .Take(Math.Max(1, limit))
            .ToArray();
    }

    private IEnumerable<TypeModel> ResolveTypesFiltered(string? typeName, string? assembly)
    {
        IEnumerable<TypeModel> types = string.IsNullOrWhiteSpace(typeName)
            ? _ws.Model.Types
            : _ws.FindTypes(typeName) is { Count: > 0 } exact
                ? exact
                : _ws.Model.Types.Where(t =>
                    t.FullName.Contains(typeName, StringComparison.OrdinalIgnoreCase)
                    || t.DisplayName.Contains(typeName, StringComparison.OrdinalIgnoreCase));

        if (!string.IsNullOrWhiteSpace(assembly))
        {
            var want = TrimDll(assembly);
            types = types.Where(t => TrimDll(t.ImageName).Equals(want, StringComparison.OrdinalIgnoreCase));
        }

        return types;
    }

    private static TypeFieldMap BuildFieldMap(GlobalMetadata md, Il2CppRegistration reg, TypeNameService names, int td, int objectHeaderSize)
    {
        var inst = new Dictionary<int, (int FieldIndex, int OwnerTypeDef, int FieldTypeDef)>();
        var stat = new Dictionary<int, (int FieldIndex, int OwnerTypeDef, int FieldTypeDef)>();

        var cur = td;
        for (var hop = 0; hop < 16 && (uint)cur < (uint)md.TypeDefinitions.Length; hop++)
        {
            var def = md.TypeDefinitions[cur];
            for (var ordinal = 0; ordinal < def.FieldCount; ordinal++)
            {
                var fi = def.FieldStart + ordinal;
                if ((uint)fi >= (uint)md.Fields.Length) break;
                var f = md.Fields[fi];
                if (!reg.TryGetType(f.TypeIndex, out var ft)) continue;
                var isStatic = (ft.Attrs & 0x10) != 0;
                if (isStatic && hop > 0) continue;

                var off = reg.GetFieldOffset(cur, ordinal);
                if (off < 0) continue;
                if (!isStatic && def.IsValueType)
                    off -= objectHeaderSize;
                if (off < 0) continue;

                var fieldTd = ResolveTypeDefOfField(reg, names, ft);
                if (isStatic)
                    stat.TryAdd(off, (fi, cur, fieldTd));
                else
                    inst.TryAdd(off, (fi, cur, fieldTd));
            }

            if (def.ParentIndex < 0 || !reg.TryGetType(def.ParentIndex, out var parent)) break;
            cur = names.ResolveTypeDefIndex(parent);
        }

        return new TypeFieldMap { InstanceByOffset = inst, StaticByOffset = stat };
    }

    private static int ResolveTypeDefOfField(Il2CppRegistration reg, TypeNameService names, Il2CppTypeRecord ft)
    {
        if (ft.ByRef) return -1;
        return ft.Type is Il2CppTypeEnum.Class or Il2CppTypeEnum.ValueType or Il2CppTypeEnum.GenericInst
            ? names.ResolveTypeDefIndex(ft)
            : -1;
    }

    private static bool HasReturnBuffer(GlobalMetadata md, Il2CppRegistration reg, TypeNameService names, int returnTypeIndex, NativeAbi abi, int ptrSize)
    {
        if (!reg.TryGetType(returnTypeIndex, out var rt) || rt.ByRef) return false;
        if (rt.Type is not (Il2CppTypeEnum.ValueType or Il2CppTypeEnum.GenericInst)) return false;
        var td = names.ResolveTypeDefIndex(rt);
        if ((uint)td >= (uint)md.TypeDefinitions.Length) return false;
        var def = md.TypeDefinitions[td];
        if (!def.IsValueType || def.IsEnum) return false;
        var valSize = reg.GetValueTypeSize(td);
        if (valSize <= 0) return false;
        return abi switch
        {
            NativeAbi.SysV => valSize > 16,
            NativeAbi.Win32 => valSize is not (1 or 2 or 4 or 8),
            _ => valSize is not (1 or 2 or 4 or 8),
        };
    }

    private static Dictionary<Register, RegTag> InitializeEntryTags(
        GlobalMetadata md, Il2CppRegistration reg, TypeNameService names,
        Il2CppMethodDefinition def, int ownerTd, bool isStatic, bool hasRetBuf, NativeAbi abi)
    {
        var tags = new Dictionary<Register, RegTag>(8);
        if (abi == NativeAbi.Win32)
            return tags;

        var maxPos = abi == NativeAbi.SysV ? 6 : 4;
        var ptrSizeOf = abi == NativeAbi.Win32 ? 4 : 8;
        var pos = hasRetBuf ? 1 : 0;
        if (!isStatic && pos < maxPos)
        {
            var r = ArgumentLocations.IntArg(pos++, abi);
            if (r != Register.None)
                tags[r] = new RegTag(RegTagKind.This, ownerTd);
        }

        for (var p = 0; p < def.ParameterCount && pos < maxPos; p++, pos++)
        {
            var pi = def.ParameterStart + p;
            if ((uint)pi >= (uint)md.Parameters.Length) break;
            if (!reg.TryGetType(md.Parameters[pi].TypeIndex, out var pt) || pt.ByRef) continue;
            if (pt.Type is Il2CppTypeEnum.ValueType or Il2CppTypeEnum.GenericInst)
            {
                var ptd = names.ResolveTypeDefIndex(pt);
                if (ptd >= 0 && reg.GetValueTypeSize(ptd) > ptrSizeOf)
                {
                    var pr = ArgumentLocations.IntArg(pos, abi);
                    if (pr != Register.None) tags[pr] = new RegTag(RegTagKind.TypedObj, ptd);
                }
            }
            else if (pt.Type is Il2CppTypeEnum.Class)
            {
                var ptd = names.ResolveTypeDefIndex(pt);
                if (ptd >= 0)
                {
                    var pr = ArgumentLocations.IntArg(pos, abi);
                    if (pr != Register.None) tags[pr] = new RegTag(RegTagKind.TypedObj, ptd);
                }
            }
        }

        return tags;
    }

    private static Dictionary<int, RegTag>? BuildWin32StackParamTags(
        GlobalMetadata md, Il2CppRegistration reg, TypeNameService names,
        Il2CppMethodDefinition def, int ownerTd, bool isStatic, bool hasRetBuf)
    {
        var map = new Dictionary<int, RegTag>();
        var disp = 8 + (hasRetBuf ? 4 : 0);
        if (!isStatic)
        {
            map[disp] = new RegTag(RegTagKind.This, ownerTd);
            disp += 4;
        }
        for (var p = 0; p < def.ParameterCount; p++)
        {
            var pi = def.ParameterStart + p;
            if ((uint)pi >= (uint)md.Parameters.Length) break;
            if (!reg.TryGetType(md.Parameters[pi].TypeIndex, out var pt))
            {
                disp += 4;
                continue;
            }
            var words = 1;
            if (!pt.ByRef)
            {
                if (pt.Type is Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or Il2CppTypeEnum.R8)
                {
                    words = 2;
                }
                else if (pt.Type is Il2CppTypeEnum.Class or Il2CppTypeEnum.GenericInst or Il2CppTypeEnum.ValueType)
                {
                    var ptd = names.ResolveTypeDefIndex(pt);
                    if (ptd >= 0 && md.TypeDefinitions[ptd].IsValueType && !md.TypeDefinitions[ptd].IsEnum)
                    {
                        var vs = reg.GetValueTypeSize(ptd);
                        words = Math.Max(1, (vs + 3) / 4);
                    }
                    else if (ptd >= 0 && !md.TypeDefinitions[ptd].IsValueType)
                    {
                        map[disp] = new RegTag(RegTagKind.TypedObj, ptd);
                    }
                }
            }
            disp += words * 4;
        }
        return map.Count > 0 ? map : null;
    }

    private static bool TryResolveUsage(in Instruction ins, Binary.VirtualReader reader, Il2CppRegistration reg, out MetadataUsage usage)
    {
        usage = default;
        if (ins.IsIPRelativeMemoryOperand)
        {
            var addr = ins.IPRelativeMemoryAddress;
            if (reg.MetadataUsages.TryGetValue(addr, out usage)) return true;
            if (ins.Mnemonic == Mnemonic.Mov && reader.IsMapped(addr))
            {
                var ptr = reader.ReadPointer(addr);
                if (ptr != 0 && reg.MetadataUsages.TryGetValue(ptr, out usage)) return true;
            }
            return false;
        }

        if (reader.PointerSize == 4)
        {
            if (ins.OpCount >= 2 && ins.Op1Kind == OpKind.Immediate32)
            {
                var imm = unchecked((uint)ins.GetImmediate(1));
                if (reg.MetadataUsages.TryGetValue(imm, out usage)) return true;
            }
            for (var op = 0; op < ins.OpCount; op++)
            {
                if (ins.GetOpKind(op) == OpKind.Memory && ins.MemoryBase == Register.None && ins.MemoryIndex == Register.None && ins.MemoryDisplacement32 != 0)
                {
                    if (reg.MetadataUsages.TryGetValue(ins.MemoryDisplacement32, out usage)) return true;
                }
            }
        }

        return false;
    }

    private static bool HasTrackedMemoryOperand(in Instruction ins, out bool isWrite, out Register regDst)
    {
        isWrite = false;
        regDst = Register.None;
        if (ins.IsIPRelativeMemoryOperand || ins.MemoryIndex != Register.None) return false;
        if (ins.Op0Kind == OpKind.Memory)
        {
            isWrite = true;
            return true;
        }
        if (ins.OpCount >= 2 && ins.Op1Kind == OpKind.Memory)
        {
            if (ins.Op0Kind == OpKind.Register)
                regDst = ins.Op0Register.GetFullRegister();
            return true;
        }
        return false;
    }

    private static long ReadSignedDisp(in Instruction ins, bool is32) =>
        is32 && ins.MemoryDisplacement64 > int.MaxValue
            ? unchecked((int)ins.MemoryDisplacement32)
            : (long)ins.MemoryDisplacement64;

    private static bool IsComparisonMnemonic(Mnemonic m) =>
        m is Mnemonic.Cmp or Mnemonic.Test or Mnemonic.Comiss or Mnemonic.Comisd or Mnemonic.Ucomiss or Mnemonic.Ucomisd;

    private static void ClearVolatileTags(Dictionary<Register, RegTag> tags, NativeAbi abi)
    {
        switch (abi)
        {
            case NativeAbi.Win32:
                tags.Remove(Register.RAX);
                tags.Remove(Register.RCX);
                tags.Remove(Register.RDX);
                break;
            case NativeAbi.SysV:
                tags.Remove(Register.RAX);
                tags.Remove(Register.RCX);
                tags.Remove(Register.RDX);
                tags.Remove(Register.RSI);
                tags.Remove(Register.RDI);
                tags.Remove(Register.R8);
                tags.Remove(Register.R9);
                tags.Remove(Register.R10);
                tags.Remove(Register.R11);
                break;
            default:
                tags.Remove(Register.RAX);
                tags.Remove(Register.RCX);
                tags.Remove(Register.RDX);
                tags.Remove(Register.R8);
                tags.Remove(Register.R9);
                tags.Remove(Register.R10);
                tags.Remove(Register.R11);
                break;
        }
    }

    private static string TrimDll(string imageName) =>
        imageName.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) ? imageName[..^4] : imageName;

    private static void AddTo<TKey, TVal>(Dictionary<TKey, List<TVal>> map, TKey key, TVal val) where TKey : notnull
    {
        if (!map.TryGetValue(key, out var list))
            map[key] = list = [];
        list.Add(val);
    }

    private static Dictionary<TKey, CallerRef[]> FinalizeCallers<TKey>(Dictionary<TKey, List<CallerRef>> map) where TKey : notnull
    {
        var result = new Dictionary<TKey, CallerRef[]>(map.Count);
        foreach (var (k, list) in map)
        {
            result[k] = list
                .GroupBy(r => (r.CallerMethodIndex, r.CallSiteRva, r.Kind))
                .Select(g => g.First())
                .OrderBy(r => r.CallerAssembly, StringComparer.OrdinalIgnoreCase)
                .ThenBy(r => r.CallerType, StringComparer.Ordinal)
                .ThenBy(r => r.CallerMethod, StringComparer.Ordinal)
                .ThenBy(r => r.CallSiteRva)
                .ToArray();
        }
        return result;
    }

    private static Dictionary<int, FieldRef[]> FinalizeFieldRefs(Dictionary<int, List<FieldRef>> map)
    {
        var result = new Dictionary<int, FieldRef[]>(map.Count);
        foreach (var (k, list) in map)
        {
            result[k] = list
                .GroupBy(r => (r.MethodIndex, r.SiteRva, r.Kind))
                .Select(g => g.First())
                .OrderBy(r => r.Assembly, StringComparer.OrdinalIgnoreCase)
                .ThenBy(r => r.DeclaringType, StringComparer.Ordinal)
                .ThenBy(r => r.MethodName, StringComparer.Ordinal)
                .ThenBy(r => r.SiteRva)
                .ToArray();
        }
        return result;
    }

    private static Dictionary<int, StringRef[]> FinalizeStringRefs(Dictionary<int, List<StringRef>> map)
    {
        var result = new Dictionary<int, StringRef[]>(map.Count);
        foreach (var (k, list) in map)
        {
            result[k] = list
                .GroupBy(r => (r.MethodIndex, r.SiteRva))
                .Select(g => g.First())
                .OrderBy(r => r.Assembly, StringComparer.OrdinalIgnoreCase)
                .ThenBy(r => r.DeclaringType, StringComparer.Ordinal)
                .ThenBy(r => r.MethodName, StringComparer.Ordinal)
                .ThenBy(r => r.SiteRva)
                .ToArray();
        }
        return result;
    }

    private static Dictionary<int, TypeUsageRef[]> FinalizeTypeRefs(Dictionary<int, List<TypeUsageRef>> map)
    {
        var result = new Dictionary<int, TypeUsageRef[]>(map.Count);
        foreach (var (k, list) in map)
        {
            result[k] = list
                .GroupBy(r => (r.MethodIndex, r.SiteRva))
                .Select(g => g.First())
                .OrderBy(r => r.Assembly, StringComparer.OrdinalIgnoreCase)
                .ThenBy(r => r.DeclaringType, StringComparer.Ordinal)
                .ThenBy(r => r.MethodName, StringComparer.Ordinal)
                .ThenBy(r => r.SiteRva)
                .ToArray();
        }
        return result;
    }
}
