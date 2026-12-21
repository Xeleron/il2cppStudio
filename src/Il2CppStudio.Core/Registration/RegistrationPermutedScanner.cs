using System.Buffers.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;

namespace Il2CppStudio.Core.Registration;

public sealed partial class Il2CppRegistration
{
    public bool UsedPermutedFallback { get; private set; }

    private enum PermutedMetadataRole
    {
        TypeDefsSizes,
        FieldOffsets,
        Types,
        GenericInsts,
        MethodSpecs,
        GenericMethodTable,
    }

    private readonly record struct MetadataSlotCandidate(
        int WordIndex,
        ulong Count,
        ulong Ptr,
        PermutedMetadataRole Role,
        int Score);

    /// <summary>
    /// Clean-room structural fallback when anti-dumping obfuscation reorders fields inside
    /// <c>Il2CppMetadataRegistration</c>: scans data sections for an anchor matching
    /// <c>(typeDefinitionsSizesCount, ptr)</c>, probes the surrounding word window, and classifies
    /// reordered pointer tables by cross-validating bounds and element shapes against <c>global-metadata.dat</c>.
    /// </summary>
    private bool TryLocatePermutedMetadataRegistration()
    {
        var typeDefCount = (ulong)_md.TypeDefinitions.Length;
        if (typeDefCount == 0) return false;

        var fieldsCount = (ulong)_md.Fields.Length;
        var bestScore = -1;
        var bestBaseVa = 0UL;
        Dictionary<PermutedMetadataRole, MetadataSlotCandidate>? bestRoles = null;

        foreach (var (start, end, _) in Reader.DataRanges())
        {
            var aligned = AlignUp(start);
            if (aligned >= end) continue;
            var wordCount = (int)((end - aligned) / (ulong)Ptr);
            if (wordCount < 6) continue;

            for (var i = 0; i < wordCount - 1; i++)
            {
                var anchorVa = aligned + (ulong)(i * Ptr);
                if (Reader.ReadPointer(anchorVa) != typeDefCount) continue;
                var anchorPtr = Reader.ReadPointer(anchorVa + (ulong)Ptr);
                if (!LooksLikeTypeDefSizesTable((int)typeDefCount, anchorPtr, out var tdsScore)) continue;

                var winStart = Math.Max(0, i - 20);
                var winEnd = Math.Min(wordCount - 2, i + 20);
                var candidates = CollectMetadataSlotCandidates(aligned, winStart, winEnd, i, anchorPtr, tdsScore, typeDefCount, fieldsCount);
                if (!TrySelectBestMetadataAssignment(i, candidates, out var baseWord, out var score, out var roles))
                    continue;

                if (score > bestScore)
                {
                    bestScore = score;
                    bestBaseVa = aligned + (ulong)(baseWord * Ptr);
                    bestRoles = roles;
                }
            }
        }

        if (bestRoles is null) return false;

        ApplyPermutedMetadataRegistration(bestBaseVa, bestRoles);
        UsedPermutedFallback = true;
        _sink.Info(DiagnosticCategory.Registration, DiagnosticCodes.RegistrationPermutedFallback,
            $"Recovered permuted MetadataRegistration at RVA 0x{bestBaseVa - Reader.ImageBase:X} via structural field-permutation probing ({bestRoles.Count} tables).",
            new() { Rva = bestBaseVa - Reader.ImageBase, VirtualAddress = bestBaseVa });
        return true;
    }

    private List<MetadataSlotCandidate> CollectMetadataSlotCandidates(
        ulong alignedStart,
        int winStart,
        int winEnd,
        int anchorWord,
        ulong anchorPtr,
        int anchorScore,
        ulong typeDefCount,
        ulong fieldsCount)
    {
        var list = new List<MetadataSlotCandidate>();
        list.Add(new MetadataSlotCandidate(anchorWord, typeDefCount, anchorPtr, PermutedMetadataRole.TypeDefsSizes, anchorScore));

        // First collect standalone GenericInsts / Types / MethodSpecs counts to aid cross-validation.
        var candidateGenericInstMax = 1_000_000;
        var candidateMethodSpecMax = 2_000_000;
        for (var j = winStart; j <= winEnd; j++)
        {
            if (j == anchorWord || Math.Abs(j - anchorWord) == 1) continue;
            var va = alignedStart + (ulong)(j * Ptr);
            var cnt = Reader.ReadPointer(va);
            var ptr = Reader.ReadPointer(va + (ulong)Ptr);
            if (cnt == 0 || cnt > 2_000_000 || !Reader.IsMapped(ptr)) continue;

            if ((cnt == typeDefCount || (_md.Version.Major <= 21 && cnt == fieldsCount))
                && ptr != anchorPtr
                && LooksLikeFieldOffsetsTable((int)cnt, ptr, out var foScore))
            {
                list.Add(new MetadataSlotCandidate(j, cnt, ptr, PermutedMetadataRole.FieldOffsets, foScore));
            }
            if (LooksLikeTypesTable(ptr, (int)cnt))
            {
                list.Add(new MetadataSlotCandidate(j, cnt, ptr, PermutedMetadataRole.Types, 90));
            }
            if (cnt <= 1_000_000 && LooksLikeGenericInstsTable(ptr, (int)cnt))
            {
                list.Add(new MetadataSlotCandidate(j, cnt, ptr, PermutedMetadataRole.GenericInsts, 80));
                if ((int)cnt < candidateGenericInstMax) candidateGenericInstMax = Math.Max(candidateGenericInstMax, (int)cnt);
            }
            if (!_md.Version.HasV108EmbeddedGenerics && LooksLikeMethodSpecsTable(ptr, (int)cnt, 1_000_000))
            {
                list.Add(new MetadataSlotCandidate(j, cnt, ptr, PermutedMetadataRole.MethodSpecs, 75));
                candidateMethodSpecMax = Math.Max((int)cnt, 1);
            }
        }

        if (!_md.Version.HasV108EmbeddedGenerics)
        {
            var gmStride = _md.Version.IsPreV27 ? 12 : 16;
            var mspecLimits = list.Where(c => c.Role == PermutedMetadataRole.MethodSpecs).Select(c => (int)c.Count).ToList();
            var limit = mspecLimits.Count > 0 ? mspecLimits.Max() : candidateMethodSpecMax;
            for (var j = winStart; j <= winEnd; j++)
            {
                if (j == anchorWord || Math.Abs(j - anchorWord) == 1) continue;
                var va = alignedStart + (ulong)(j * Ptr);
                var cnt = Reader.ReadPointer(va);
                var ptr = Reader.ReadPointer(va + (ulong)Ptr);
                if (cnt == 0 || cnt > 2_000_000 || !Reader.IsMapped(ptr)) continue;
                if (LooksLikeGenericMethodTable(ptr, (int)cnt, limit, gmStride))
                    list.Add(new MetadataSlotCandidate(j, cnt, ptr, PermutedMetadataRole.GenericMethodTable, 70));
            }
        }

        return list;
    }

    private static bool TrySelectBestMetadataAssignment(
        int anchorWord,
        List<MetadataSlotCandidate> candidates,
        out int bestBaseWord,
        out int bestScore,
        out Dictionary<PermutedMetadataRole, MetadataSlotCandidate> bestRoles)
    {
        bestBaseWord = anchorWord;
        bestScore = -1;
        bestRoles = [];

        var byRole = candidates.GroupBy(c => c.Role).ToDictionary(g => g.Key, g => g.ToList());
        if (!byRole.TryGetValue(PermutedMetadataRole.TypeDefsSizes, out var tdsList)
            || !byRole.TryGetValue(PermutedMetadataRole.FieldOffsets, out var foList)
            || !byRole.TryGetValue(PermutedMetadataRole.Types, out var typesList))
        {
            return false;
        }

        byRole.TryGetValue(PermutedMetadataRole.GenericInsts, out var giList);
        byRole.TryGetValue(PermutedMetadataRole.MethodSpecs, out var msList);
        byRole.TryGetValue(PermutedMetadataRole.GenericMethodTable, out var gmList);

        foreach (var tds in tdsList)
        foreach (var fo in foList)
        {
            if (OverlapsSlot(tds.WordIndex, fo.WordIndex)) continue;
            foreach (var ty in typesList)
            {
                if (OverlapsSlot(tds.WordIndex, ty.WordIndex) || OverlapsSlot(fo.WordIndex, ty.WordIndex)) continue;

                var chosen = new Dictionary<PermutedMetadataRole, MetadataSlotCandidate>
                {
                    [PermutedMetadataRole.TypeDefsSizes] = tds,
                    [PermutedMetadataRole.FieldOffsets] = fo,
                    [PermutedMetadataRole.Types] = ty,
                };

                PickOptional(chosen, giList, maxSpanWords: 22);
                PickOptional(chosen, msList, maxSpanWords: 22);
                PickOptional(chosen, gmList, maxSpanWords: 22);

                var minW = chosen.Values.Min(c => c.WordIndex);
                var maxW = chosen.Values.Max(c => c.WordIndex) + 1;
                var span = maxW - minW + 1;
                if (span > 24) continue;

                var score = chosen.Values.Sum(c => c.Score) + chosen.Count * 50 - span;
                if (chosen.TryGetValue(PermutedMetadataRole.MethodSpecs, out var ms)
                    && chosen.TryGetValue(PermutedMetadataRole.Types, out var tc)
                    && ms.Ptr == tc.Ptr)
                    continue;

                if (score > bestScore)
                {
                    bestScore = score;
                    bestBaseWord = minW;
                    bestRoles = chosen;
                }
            }
        }

        return bestScore > 0;
    }

    private static void PickOptional(
        Dictionary<PermutedMetadataRole, MetadataSlotCandidate> chosen,
        List<MetadataSlotCandidate>? options,
        int maxSpanWords)
    {
        if (options is null || options.Count == 0) return;
        MetadataSlotCandidate? best = null;
        var curMin = chosen.Values.Min(c => c.WordIndex);
        var curMax = chosen.Values.Max(c => c.WordIndex) + 1;
        foreach (var opt in options)
        {
            if (chosen.Values.Any(existing => OverlapsSlot(existing.WordIndex, opt.WordIndex) || existing.Ptr == opt.Ptr))
                continue;
            var newSpan = Math.Max(curMax, opt.WordIndex + 1) - Math.Min(curMin, opt.WordIndex) + 1;
            if (newSpan > maxSpanWords) continue;
            if (best is null || opt.Score > best.Value.Score)
                best = opt;
        }
        if (best is { } b)
            chosen[b.Role] = b;
    }

    private static bool OverlapsSlot(int a, int b) => Math.Abs(a - b) < 2;

    private void ApplyPermutedMetadataRegistration(ulong va, Dictionary<PermutedMetadataRole, MetadataSlotCandidate> roles)
    {
        MetadataRegistrationVa = va;

        GenericInstVas = roles.TryGetValue(PermutedMetadataRole.GenericInsts, out var gi)
            ? ReadPointerArray(gi.Ptr, (int)Math.Min(gi.Count, 1_000_000))
            : [];

        if (_md.Version.HasV108EmbeddedGenerics)
        {
            GenericMethodTable = _md.EmbeddedGenericMethodTable;
            MethodSpecs = _md.EmbeddedMethodSpecs;
        }
        else
        {
            var gmStride = _md.Version.IsPreV27 ? 12 : 16;
            GenericMethodTable = roles.TryGetValue(PermutedMetadataRole.GenericMethodTable, out var gm)
                ? ReadArray(gm.Ptr, (int)Math.Min(gm.Count, 2_000_000), gmStride,
                    s => new Il2CppGenericMethodFunction(
                        BinaryPrimitives.ReadInt32LittleEndian(s),
                        BinaryPrimitives.ReadInt32LittleEndian(s[4..]),
                        BinaryPrimitives.ReadInt32LittleEndian(s[8..]),
                        s.Length >= 16 ? BinaryPrimitives.ReadInt32LittleEndian(s[12..]) : -1))
                : [];
            MethodSpecs = roles.TryGetValue(PermutedMetadataRole.MethodSpecs, out var ms)
                ? ReadArray(ms.Ptr, (int)Math.Min(ms.Count, 2_000_000), 12,
                    s => new Il2CppMethodSpecRecord(
                        BinaryPrimitives.ReadInt32LittleEndian(s),
                        BinaryPrimitives.ReadInt32LittleEndian(s[4..]),
                        BinaryPrimitives.ReadInt32LittleEndian(s[8..])))
                : [];
        }

        var ty = roles[PermutedMetadataRole.Types];
        TypeVas = ReadPointerArray(ty.Ptr, (int)Math.Min(ty.Count, 2_000_000));
        MethodReferences = [];

        var fo = roles[PermutedMetadataRole.FieldOffsets];
        var fieldOffCount = (int)Math.Min(fo.Count, 2_000_000);
        FieldOffsetsArePointers = DetermineFieldOffsetsArePointers(fieldOffCount, fo.Ptr);
        if (FieldOffsetsArePointers)
        {
            FieldOffsetTableVas = ReadPointerArray(fo.Ptr, fieldOffCount);
            _flatFieldOffsets = [];
        }
        else
        {
            FieldOffsetTableVas = [];
            _flatFieldOffsets = ReadInt32Array(fo.Ptr, fieldOffCount);
        }

        var tds = roles[PermutedMetadataRole.TypeDefsSizes];
        var typeSizeCount = (int)Math.Min(tds.Count, 2_000_000);
        TypeSizesArePointers = DetermineTypeSizesArePointers(typeSizeCount, tds.Ptr);
        if (TypeSizesArePointers)
        {
            TypeSizeTableVas = ReadPointerArray(tds.Ptr, typeSizeCount);
            _flatTypeInstanceSizes = [];
        }
        else
        {
            TypeSizeTableVas = [];
            _flatTypeInstanceSizes = ReadArray(tds.Ptr, typeSizeCount, 16, s => BinaryPrimitives.ReadInt32LittleEndian(s));
        }

        for (var i = 0; i < TypeVas.Count; i++) _typeIndexByVa.TryAdd(TypeVas[i], i);

        _sink.Info(DiagnosticCategory.Registration, DiagnosticCodes.RegistrationFound,
            $"MetadataRegistration at RVA 0x{va - Reader.ImageBase:X}: {TypeVas.Count:N0} types, {GenericInstVas.Count:N0} generic insts, " +
            $"{MethodSpecs.Count:N0} method specs, {GenericMethodTable.Count:N0} generic method functions.",
            new() { Rva = va - Reader.ImageBase, VirtualAddress = va });
    }

    /// <summary>
    /// Clean-room structural fallback when anti-dumping obfuscation reorders fields inside
    /// <c>Il2CppCodeRegistration</c>: anchors on <c>(codeGenModulesCount, modulesPtr)</c> (or pre-v24.2
    /// <c>methodPointers</c>) and scans surrounding words for executable pointer tables matching
    /// <see cref="GenericMethodTable"/> indices.
    /// </summary>
    private bool TryLocatePermutedCodeRegistration()
    {
        if (_md.Version.HasCodegenIndices)
            return TryLocatePermutedCodeRegistrationPreV242();

        var imageCount = (ulong)_md.Images.Length;
        if (imageCount == 0) return false;
        var imageNames = _md.Images.Select(i => _md.GetString(i.NameIndex)).ToHashSet(StringComparer.Ordinal);
        var minGmpCount = GenericMethodTable.Count > 0
            ? GenericMethodTable.Where(g => g.MethodIndex >= 0).Select(g => g.MethodIndex + 1).DefaultIfEmpty(0).Max()
            : 0;

        foreach (var (start, end, _) in Reader.DataRanges())
        {
            var aligned = AlignUp(start);
            if (aligned >= end) continue;
            var wordCount = (int)((end - aligned) / (ulong)Ptr);
            if (wordCount < 2) continue;

            for (var i = 0; i < wordCount - 1; i++)
            {
                var fieldVa = aligned + (ulong)(i * Ptr);
                if (Reader.ReadPointer(fieldVa) != imageCount) continue;
                var arrayVa = Reader.ReadPointer(fieldVa + (ulong)Ptr);
                if (!LooksLikeCodeGenModulesArray(arrayVa, (int)imageCount, imageNames)) continue;

                // Search window [-22 .. +22] for genericMethodPointersCount / genericMethodPointers pair.
                var winStart = Math.Max(0, i - 22);
                var winEnd = Math.Min(wordCount - 2, i + 22);
                ulong bestGmpVa = 0;
                var bestGmpCount = 0;
                var bestGmpWord = i;
                var bestScore = -1;

                for (var j = winStart; j <= winEnd; j++)
                {
                    if (OverlapsSlot(i, j)) continue;
                    var jVa = aligned + (ulong)(j * Ptr);
                    var cnt = Reader.ReadPointer(jVa);
                    var ptr = Reader.ReadPointer(jVa + (ulong)Ptr);
                    if (cnt == 0 || cnt >= 5_000_000 || ptr == arrayVa || !Reader.IsMapped(ptr)) continue;
                    var need = cnt * (ulong)Ptr;
                    if (need > int.MaxValue || Reader.Slice(ptr, (int)need).Length != (int)need) continue;
                    if (!HasValidMethodPointerSample(ptr, cnt)) continue;

                    var score = 10;
                    if (minGmpCount > 0)
                    {
                        if ((long)cnt < minGmpCount) continue;
                        if ((long)cnt == minGmpCount) score += 100;
                        else score += 40;
                    }
                    // Prefer closely adjacent slots in the same struct.
                    score -= Math.Abs(j - i);
                    if (score > bestScore)
                    {
                        bestScore = score;
                        bestGmpVa = ptr;
                        bestGmpCount = (int)cnt;
                        bestGmpWord = j;
                    }
                }

                var structBase = aligned + (ulong)(Math.Min(i, bestGmpWord) * Ptr);
                CodeRegistrationVa = structBase;
                _codeGenModulesArrayVa = arrayVa;
                UsedPermutedFallback = true;
                ParseCodeGenModulesCore(arrayVa, (int)imageCount, bestGmpVa, bestGmpCount);
                _sink.Info(DiagnosticCategory.Registration, DiagnosticCodes.RegistrationPermutedFallback,
                    $"Recovered permuted CodeRegistration at RVA 0x{structBase - Reader.ImageBase:X} via structural field-permutation probing.",
                    new() { Rva = structBase - Reader.ImageBase, VirtualAddress = structBase });
                return true;
            }
        }
        return false;
    }

    private bool TryLocatePermutedCodeRegistrationPreV242()
    {
        var methodCount = _md.Methods.Length == 0 ? 0UL : (ulong)(_md.Methods.Max(m => m.MethodIndex) + 1);
        if (methodCount == 0) return false;
        var minGmpCount = GenericMethodTable.Count > 0
            ? GenericMethodTable.Where(g => g.MethodIndex >= 0).Select(g => g.MethodIndex + 1).DefaultIfEmpty(0).Max()
            : 0;

        foreach (var (start, end, _) in Reader.DataRanges())
        {
            var aligned = AlignUp(start);
            if (aligned >= end) continue;
            var wordCount = (int)((end - aligned) / (ulong)Ptr);
            if (wordCount < 4) continue;

            for (var i = 0; i < wordCount - 1; i++)
            {
                var fieldVa = aligned + (ulong)(i * Ptr);
                if (Reader.ReadPointer(fieldVa) != methodCount) continue;
                var ptrsVa = Reader.ReadPointer(fieldVa + (ulong)Ptr);
                if (!HasValidMethodPointerSample(ptrsVa, methodCount)) continue;

                var winStart = Math.Max(0, i - 22);
                var winEnd = Math.Min(wordCount - 2, i + 22);
                ulong bestGmpVa = 0;
                var bestGmpCount = 0;
                var bestGmpWord = i;
                var bestScore = -1;

                for (var j = winStart; j <= winEnd; j++)
                {
                    if (OverlapsSlot(i, j)) continue;
                    var jVa = aligned + (ulong)(j * Ptr);
                    var cnt = Reader.ReadPointer(jVa);
                    var ptr = Reader.ReadPointer(jVa + (ulong)Ptr);
                    if (cnt == 0 || cnt >= 5_000_000 || ptr == ptrsVa || !HasValidMethodPointerSample(ptr, cnt)) continue;

                    var score = 10;
                    if (minGmpCount > 0)
                    {
                        if ((long)cnt < minGmpCount) continue;
                        if ((long)cnt == minGmpCount) score += 100;
                        else score += 40;
                    }
                    score -= Math.Abs(j - i);
                    if (score > bestScore)
                    {
                        bestScore = score;
                        bestGmpVa = ptr;
                        bestGmpCount = (int)cnt;
                        bestGmpWord = j;
                    }
                }

                var structBase = aligned + (ulong)(Math.Min(i, bestGmpWord) * Ptr);
                CodeRegistrationVa = structBase;
                UsedPermutedFallback = true;
                var pointers = CodePointers(ReadPointerArray(ptrsVa, (int)methodCount));
                GlobalMethodPointers = pointers;
                GenericMethodPointers = bestGmpVa != 0 ? CodePointers(ReadPointerArray(bestGmpVa, bestGmpCount)) : [];
                CodeGenModules = SynthesizeModules(pointers);
                _sink.Info(DiagnosticCategory.Registration, DiagnosticCodes.RegistrationPermutedFallback,
                    $"Recovered permuted v{_md.Version} CodeRegistration at RVA 0x{structBase - Reader.ImageBase:X}: {pointers.Length:N0} method pointers, {GenericMethodPointers.Count:N0} generic method pointers.",
                    new() { Rva = structBase - Reader.ImageBase, VirtualAddress = structBase });
                return true;
            }
        }
        return false;
    }

    private bool LooksLikeCodeGenModulesArray(ulong arrayVa, int imageCount, HashSet<string> imageNames)
    {
        if (imageCount <= 0 || !Reader.IsMapped(arrayVa)) return false;
        var ptrs = ReadPointerArray(arrayVa, Math.Min(imageCount, 8));
        if (ptrs.Length == 0) return false;
        foreach (var modPtr in ptrs)
        {
            if (!Reader.IsMapped(modPtr)) return false;
            var name = Reader.ReadCString(P(modPtr));
            if (name is null || !imageNames.Contains(name)) return false;
        }
        return true;
    }

    private bool LooksLikeTypeDefSizesTable(int count, ulong va, out int score)
    {
        score = 0;
        if (count <= 0 || !Reader.IsMapped(va)) return false;
        var arePtrs = DetermineTypeSizesArePointers(count, va);
        var sampleCount = Math.Min(count, 16);
        if (arePtrs)
        {
            var ptrs = ReadPointerArray(va, sampleCount);
            if (ptrs.Length == 0) return false;
            var nonZero = 0;
            var hasNegNative = false;
            foreach (var p in ptrs)
            {
                if (p == 0) continue;
                if (!Reader.IsMapped(p)) return false;
                var instSize = Reader.ReadI32(p);
                if (instSize < 0 || instSize > 0x200000) return false;
                if (Reader.ReadI32(p + 4) == -1) hasNegNative = true;
                nonZero++;
            }
            if (nonZero == 0) return false;
            score = 100 + (nonZero == sampleCount ? 25 : 0) + (hasNegNative ? 25 : 0);
            return true;
        }
        var span = Reader.Slice(va, sampleCount * 16);
        if (span.Length < 16) return false;
        var valid = 0;
        for (var k = 0; k + 16 <= span.Length; k += 16)
        {
            var instSize = BinaryPrimitives.ReadInt32LittleEndian(span.Slice(k, 4));
            if (instSize < 0 || instSize > 0x200000) return false;
            if (instSize > 0) valid++;
        }
        if (valid == 0) return false;
        score = 100;
        return true;
    }

    private bool LooksLikeFieldOffsetsTable(int count, ulong va, out int score)
    {
        score = 0;
        if (count <= 0 || !Reader.IsMapped(va)) return false;
        var arePtrs = DetermineFieldOffsetsArePointers(count, va);
        var sampleCount = Math.Min(count, 32);
        if (arePtrs)
        {
            var ptrs = ReadPointerArray(va, sampleCount);
            if (ptrs.Length == 0) return false;
            var nullCount = 0;
            foreach (var p in ptrs)
            {
                if (p == 0) { nullCount++; continue; }
                if (!Reader.IsMapped(p)) return false;
                var firstOff = Reader.ReadI32(p);
                if (firstOff < 0 || firstOff > 0x100000) return false;
            }
            score = 95 + (nullCount > 0 ? 20 : 0);
            return true;
        }
        var span = Reader.Slice(va, sampleCount * 4);
        if (span.Length < 4) return false;
        for (var k = 0; k + 4 <= span.Length; k += 4)
        {
            var off = BinaryPrimitives.ReadInt32LittleEndian(span.Slice(k, 4));
            if (off < -1 || off > 0x100000) return false;
        }
        score = 95;
        return true;
    }

    private bool LooksLikeTypesTable(ulong va, int count)
    {
        if (count <= 0 || !Reader.IsMapped(va)) return false;
        var ptrs = ReadPointerArray(va, Math.Min(count, 16));
        if (ptrs.Length == 0) return false;
        foreach (var p in ptrs)
        {
            if (p == 0 || !Reader.IsMapped(p)) return false;
            var bits = _md.Version.Major < 29 ? NormalizeTypeBitsV24(Reader.ReadU32(p + (ulong)Ptr)) : Reader.ReadU32(p + (ulong)Ptr);
            var t = (Il2CppTypeEnum)((bits >> 16) & 0xFF);
            var numMods = (bits >> 24) & 0x1F;
            if (!IsKnownTypeEnum(t) || numMods > 8) return false;
        }
        return true;
    }

    private static bool IsKnownTypeEnum(Il2CppTypeEnum t) =>
        t is (>= Il2CppTypeEnum.Void and <= Il2CppTypeEnum.TypedByRef)
            or Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.FnPtr or Il2CppTypeEnum.Object
            or Il2CppTypeEnum.SzArray or Il2CppTypeEnum.MVar or Il2CppTypeEnum.CModReqd or Il2CppTypeEnum.CModOpt
            or Il2CppTypeEnum.Internal or Il2CppTypeEnum.Modifier or Il2CppTypeEnum.Sentinel or Il2CppTypeEnum.Pinned
            or Il2CppTypeEnum.Enum or Il2CppTypeEnum.Il2CppTypeIndex;

    private bool LooksLikeGenericInstsTable(ulong va, int count)
    {
        if (count <= 0 || !Reader.IsMapped(va)) return false;
        var ptrs = ReadPointerArray(va, Math.Min(count, 8));
        if (ptrs.Length == 0) return false;
        foreach (var p in ptrs)
        {
            if (p == 0 || !Reader.IsMapped(p)) return false;
            var argc = P(p);
            var argv = At(p, 1);
            if (argc == 0 || argc > 32 || !Reader.IsMapped(argv)) return false;
            if (!Reader.IsMapped(P(argv))) return false;
        }
        return true;
    }

    private bool LooksLikeMethodSpecsTable(ulong va, int count, int maxGenericInstCount)
    {
        if (count <= 0 || !Reader.IsMapped(va)) return false;
        var sample = Math.Min(count, 16);
        var span = Reader.Slice(va, sample * 12);
        if (span.Length < sample * 12) return false;
        for (var i = 0; i < sample; i++)
        {
            var s = span.Slice(i * 12, 12);
            var methodDefIdx = BinaryPrimitives.ReadInt32LittleEndian(s);
            var classInstIdx = BinaryPrimitives.ReadInt32LittleEndian(s[4..]);
            var methodInstIdx = BinaryPrimitives.ReadInt32LittleEndian(s[8..]);
            if ((uint)methodDefIdx >= (uint)_md.Methods.Length) return false;
            if (classInstIdx < -1 || classInstIdx >= maxGenericInstCount) return false;
            if (methodInstIdx < -1 || methodInstIdx >= maxGenericInstCount) return false;
            if (classInstIdx < 0 && methodInstIdx < 0) return false;
        }
        return true;
    }

    private bool LooksLikeGenericMethodTable(ulong va, int count, int maxMethodSpecCount, int stride)
    {
        if (count <= 0 || !Reader.IsMapped(va)) return false;
        var sample = Math.Min(count, 16);
        var span = Reader.Slice(va, sample * stride);
        if (span.Length < sample * stride) return false;
        for (var i = 0; i < sample; i++)
        {
            var s = span.Slice(i * stride, stride);
            var gmIdx = BinaryPrimitives.ReadInt32LittleEndian(s);
            var methodIdx = BinaryPrimitives.ReadInt32LittleEndian(s[4..]);
            var invIdx = BinaryPrimitives.ReadInt32LittleEndian(s[8..]);
            if ((uint)gmIdx >= (uint)maxMethodSpecCount) return false;
            if (methodIdx < -1 || methodIdx >= 2_000_000) return false;
            if (invIdx < -1 || invIdx >= 2_000_000) return false;
        }
        return true;
    }
}
