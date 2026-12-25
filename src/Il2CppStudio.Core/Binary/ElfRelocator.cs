using System.Buffers.Binary;
using System.Text;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Binary;

/// <summary>
/// Applies an ELF shared object's dynamic relocations for a load base of 0, in memory. RELATIVE writes the addend
/// (RELA) or keeps the in-place value (REL / RELR, already correct at base 0); absolute/GLOB_DAT relocations against
/// defined dynamic symbols write S + A. Android packed relocations (APS2) are reported, not decoded.
/// </summary>
internal sealed class ElfRelocator(ElfBinaryImage image, byte[] data)
{
    private const long DtNull = 0, DtPltGot = 3, DtStrTab = 5, DtSymTab = 6, DtRela = 7, DtRelaSz = 8, DtRel = 17, DtRelSz = 18, DtJmpRel = 23, DtPltRelSz = 2,
        DtPltRel = 20, DtRelrSz = 35, DtRelr = 36, DtAndroidRela = 0x60000011, DtAndroidRel = 0x6000000F, DtGnuHash = 0x6FFFFEF5, DtHash = 4,
        DtSceJmpRel = 0x61000029, DtScePltRelSz = 0x6100002D,
        DtSceRela = 0x6100002F, DtSceRelaSz = 0x61000031,
        DtSceStrTab = 0x61000035, DtSceStrSz = 0x61000037,
        DtSceSymTab = 0x61000039, DtSceSymTabSz = 0x6100003F;

    private readonly Dictionary<long, ulong> _dyn = [];
    private bool W64 => image.Is64Bit;
    private int Ptr => W64 ? 8 : 4;

    public void ReadDynamic()
    {
        if (image.Dynamic is not { } d || d.Offset < 0 || d.Offset >= data.Length) return;
        for (var p = d.Offset; p + 2 * Ptr <= d.Offset + (long)d.Size && p + 2 * Ptr <= data.Length; p += 2 * Ptr)
        {
            var tag = (long)image.Word(p);
            if (tag == DtNull) break;
            _dyn.TryAdd(tag, image.Word(p + Ptr));
        }
    }

    public int Apply(IDiagnosticSink sink)
    {
        if (image.Dynamic is null) return 0;
        ReadDynamic();
        var n = 0;
        var relaLike = W64;   // ELF64 uses RELA on x86_64/AArch64; ELF32 (ARM/x86) uses REL
        if (_dyn.TryGetValue(DtRela, out var rela) && _dyn.TryGetValue(DtRelaSz, out var relaSz)) n += Table(rela, relaSz, true);
        if (_dyn.TryGetValue(DtRel, out var rel) && _dyn.TryGetValue(DtRelSz, out var relSz)) n += Table(rel, relSz, false);
        if (_dyn.TryGetValue(DtJmpRel, out var jmp) && _dyn.TryGetValue(DtPltRelSz, out var jmpSz))
            n += Table(jmp, jmpSz, _dyn.TryGetValue(DtPltRel, out var kind) ? kind == DtRela : relaLike);
        if (_dyn.TryGetValue(DtRelr, out var relr) && _dyn.TryGetValue(DtRelrSz, out var relrSz)) n += Relr(relr, relrSz);
        if (image.DynLibData is not null)
        {
            if (_dyn.TryGetValue(DtSceRela, out var sceRela) && _dyn.TryGetValue(DtSceRelaSz, out var sceRelaSz)
                && ResolveDynOffset(sceRela, true, out var sceRelaOff))
                n += TableAtOffset(sceRelaOff, sceRelaSz, withAddend: true);
            if (_dyn.TryGetValue(DtSceJmpRel, out var sceJmp) && _dyn.TryGetValue(DtScePltRelSz, out var sceJmpSz)
                && ResolveDynOffset(sceJmp, true, out var sceJmpOff))
                n += TableAtOffset(sceJmpOff, sceJmpSz, withAddend: true);
        }
        if (_dyn.ContainsKey(DtAndroidRela) || _dyn.ContainsKey(DtAndroidRel))
            sink.Warn(DiagnosticCategory.Binary, DiagnosticCodes.BinaryFormatUnsupported,
                "Android packed relocations (APS2) are present and not decoded; some data pointers may read as 0.", new() { File = image.Path });
        return n;
    }

    private bool ResolveDynOffset(ulong val, bool isSceDynLibOffset, out long off)
    {
        if (isSceDynLibOffset && image.DynLibData is { } dld)
        {
            off = dld.Offset + (long)val;
            return off >= dld.Offset && off < dld.Offset + (long)dld.Size && off < data.Length;
        }
        return ToOffset(val, out off);
    }

    private bool ToOffset(ulong va, out long off)
    {
        var adj = image.IsMemoryMapped && va >= image.MinLoadVaddr ? va - image.MinLoadVaddr : va;
        foreach (var s in image.Segments)
            if (adj >= s.VAddr && adj < s.VAddr + s.FileSize) { off = s.Offset + (long)(adj - s.VAddr); return true; }
        off = -1;
        return false;
    }

    private int Table(ulong va, ulong size, bool withAddend) =>
        ToOffset(va, out var off) ? TableAtOffset(off, size, withAddend) : 0;

    private int TableAtOffset(long off, ulong size, bool withAddend)
    {
        var ent = withAddend ? 3 * Ptr : 2 * Ptr;
        var applied = 0;
        for (var p = off; p + ent <= off + (long)size && p + ent <= data.Length; p += ent)
        {
            var where = image.Word(p);
            var info = image.Word(p + Ptr);
            var type = W64 ? (uint)(info & 0xFFFFFFFF) : (uint)(info & 0xFF);
            var sym = W64 ? (int)(info >> 32) : (int)(info >> 8);
            if (!ToOffset(where, out var target) || target + Ptr > data.Length) continue;
            long addend = withAddend ? (long)image.Word(p + 2 * Ptr) : (long)image.Word(target);
            ulong value;
            if (IsRelative(type)) value = (ulong)addend;
            else if (IsAbsolute(type) && SymbolValue(sym) is { } s and not 0) value = s + (ulong)(withAddend ? addend : 0);
            else continue;
            if (W64) BinaryPrimitives.WriteUInt64LittleEndian(data.AsSpan((int)target), value);
            else BinaryPrimitives.WriteUInt32LittleEndian(data.AsSpan((int)target), (uint)value);
            applied++;
        }
        return applied;
    }

    // RELATIVE: x86_64 8, AArch64 1027, ARM 23, i386 8.  ABS/GLOB_DAT/JUMP_SLOT: x86_64 1/6/7, AArch64 257/1025/1026, ARM 2/21/22, i386 1/6/7.
    private bool IsRelative(uint t) => image.Architecture switch { CpuArchitecture.Arm64 => t == 1027, CpuArchitecture.Arm => t == 23, _ => t == 8 };
    private bool IsAbsolute(uint t) => image.Architecture switch
    {
        CpuArchitecture.Arm64 => t is 257 or 1025 or 1026, CpuArchitecture.Arm => t is 2 or 21 or 22, _ => t is 1 or 6 or 7,
    };

    /// <summary>RELR: implicit-addend relative relocations; at load base 0 the stored values are already final.</summary>
    private int Relr(ulong va, ulong size) => ToOffset(va, out _) ? (int)(size / (ulong)Ptr) : 0;

    private bool TryGetSymTabOffset(out long symOff, out long symEnd)
    {
        if (_dyn.TryGetValue(DtSymTab, out var symtab) && ToOffset(symtab, out symOff))
        {
            var dynsym = image.Sections.FirstOrDefault(s => s.Name == ".dynsym");
            if (dynsym is not null) { symEnd = symOff + dynsym.RawSize; return true; }
            if (_dyn.TryGetValue(DtStrTab, out var strtab) && ToOffset(strtab, out var strOff) && strOff > symOff)
            {
                symEnd = strOff;
                return true;
            }
            symEnd = data.Length;
            return true;
        }
        if (image.DynLibData is not null && _dyn.TryGetValue(DtSceSymTab, out var sceSym)
            && ResolveDynOffset(sceSym, true, out symOff))
        {
            symEnd = _dyn.TryGetValue(DtSceSymTabSz, out var sceSz) ? symOff + (long)sceSz : data.Length;
            return true;
        }
        symOff = symEnd = 0;
        return false;
    }

    private ulong? SymbolValue(int index)
    {
        if (index == 0 || !TryGetSymTabOffset(out var off, out var end)) return null;
        var entSize = W64 ? 24 : 16;
        var p = off + (long)index * entSize;
        if (p < off || p + entSize > end || p + entSize > data.Length) return null;
        return W64 ? image.Word(p + 8) : image.Word(p + 4);
    }

    /// <summary>Defined STT_FUNC dynamic symbols (exports such as il2cpp_object_new).</summary>
    public IEnumerable<(string Name, ulong Rva)> DynamicFunctionSymbols()
    {
        if (!TryGetSymTabOffset(out var symOff, out var end)) yield break;
        long strOff, strEnd;
        if (_dyn.TryGetValue(DtStrTab, out var strtab) && ToOffset(strtab, out strOff))
        {
            var dynstr = image.Sections.FirstOrDefault(s => s.Name == ".dynstr");
            strEnd = dynstr is not null ? strOff + dynstr.RawSize : data.Length;
        }
        else if (image.DynLibData is not null && _dyn.TryGetValue(DtSceStrTab, out var sceStr)
            && ResolveDynOffset(sceStr, true, out strOff))
        {
            strEnd = _dyn.TryGetValue(DtSceStrSz, out var sceStrSz) ? strOff + (long)sceStrSz : data.Length;
        }
        else
        {
            yield break;
        }
        var entSize = W64 ? 24 : 16;
        for (var p = symOff + entSize; p + entSize <= end && p + entSize <= data.Length; p += entSize)
        {
            var name = BinaryPrimitives.ReadUInt32LittleEndian(data.AsSpan((int)p));
            byte info = data[p + (W64 ? 4 : 12)];
            ulong value = W64 ? image.Word(p + 8) : image.Word(p + 4);
            if ((info & 0xF) != 2 || value == 0) continue;   // STT_FUNC, defined
            var s = strOff + name;
            if (s < 0 || s >= strEnd || s >= data.Length) continue;
            var e = Array.IndexOf(data, (byte)0, (int)s);
            var rva = (value & ~1UL);
            if (image.IsMemoryMapped && rva >= image.MinLoadVaddr) rva -= image.MinLoadVaddr;
            if (e > s) yield return (Encoding.ASCII.GetString(data, (int)s, e - (int)s), rva);   // clear ARM Thumb bit
        }
    }

    /// <summary>
    /// Maps <c>.plt</c> import stubs (e.g. <c>atan2f</c>, <c>modff</c>, <c>il2cpp_raise_exception</c>,
    /// <c>__cxa_throw</c>) to their VA by matching <c>DtJmpRel</c> JUMP_SLOT relocations to PLT sequences.
    /// </summary>
    public IEnumerable<(string Name, ulong Rva)> PltImportSymbols()
    {
        if (image.Architecture is not (CpuArchitecture.Arm64 or CpuArchitecture.Arm or CpuArchitecture.X86 or CpuArchitecture.X64)) yield break;
        if (!_dyn.TryGetValue(DtJmpRel, out var jmp) || !_dyn.TryGetValue(DtPltRelSz, out var jmpSz)) yield break;
        if (!ToOffset(jmp, out var jmpOff) || !TryGetSymTabOffset(out var symOff, out var symEnd)) yield break;
        if (!_dyn.TryGetValue(DtStrTab, out var strtab) || !ToOffset(strtab, out var strOff)) yield break;
        var dynstr = image.Sections.FirstOrDefault(s => s.Name == ".dynstr");
        var strEnd = dynstr is not null ? strOff + dynstr.RawSize : data.Length;

        var withAddend = _dyn.TryGetValue(DtPltRel, out var kind) ? kind == DtRela : W64;
        var relEnt = withAddend ? 3 * Ptr : 2 * Ptr;
        var symEnt = W64 ? 24 : 16;
        var gotToName = new Dictionary<ulong, string>();
        for (var p = jmpOff; p + relEnt <= jmpOff + (long)jmpSz && p + relEnt <= data.Length; p += relEnt)
        {
            var where = image.Word(p);
            var info = image.Word(p + Ptr);
            var sym = W64 ? (int)(info >> 32) : (int)(info >> 8);
            if (sym <= 0) continue;
            var sp = symOff + (long)sym * symEnt;
            if (sp < symOff || sp + symEnt > symEnd || sp + symEnt > data.Length) continue;
            var nameOff = BinaryPrimitives.ReadUInt32LittleEndian(data.AsSpan((int)sp));
            var s = strOff + nameOff;
            if (s < 0 || s >= strEnd || s >= data.Length) continue;
            var e = Array.IndexOf(data, (byte)0, (int)s);
            if (e > s) gotToName[where] = Encoding.ASCII.GetString(data, (int)s, e - (int)s);
        }
        if (gotToName.Count == 0) yield break;

        if (image.Architecture == CpuArchitecture.X64)
        {
            foreach (var secName in new[] { ".plt", ".plt.sec" })
            {
                var sec = image.Sections.FirstOrDefault(s => s.Name == secName);
                if (sec is null || sec.RawSize < 6) continue;
                var secStart = (int)sec.FileOffset;
                var secEnd = (int)Math.Min(data.Length - 6, sec.FileOffset + sec.RawSize - 6);
                for (var pos = secStart; pos <= secEnd; pos++)
                {
                    if (data[pos] != 0xFF || data[pos + 1] != 0x25) continue;
                    var disp = BinaryPrimitives.ReadInt32LittleEndian(data.AsSpan(pos + 2, 4));
                    var pc = sec.Rva + (ulong)(pos - secStart);
                    var gotVa = unchecked(pc + 6 + (ulong)(long)disp);
                    if (!gotToName.TryGetValue(gotVa, out var name)) continue;
                    if (pos - 4 >= secStart
                        && data[pos - 4] == 0xF3 && data[pos - 3] == 0x0F
                        && data[pos - 2] == 0x1E && data[pos - 1] == 0xFA)
                        yield return (name, pc - 4);   // endbr64 landing pad
                    yield return (name, pc);
                    pos += 5;
                }
            }
            yield break;
        }

        var plt = image.Sections.FirstOrDefault(s => s.Name == ".plt");
        if (plt is null || plt.RawSize < 6) yield break;
        var start = (int)plt.FileOffset;

        if (image.Architecture == CpuArchitecture.Arm64)
        {
            if (plt.RawSize < 8) yield break;
            var end = (int)Math.Min(data.Length - 8, plt.FileOffset + plt.RawSize - 8);
            for (var pos = start; pos <= end; pos += 4)
            {
                var w0 = BinaryPrimitives.ReadUInt32LittleEndian(data.AsSpan(pos, 4));
                var w1 = BinaryPrimitives.ReadUInt32LittleEndian(data.AsSpan(pos + 4, 4));
                if ((w0 & 0x9F00001Fu) != 0x90000010u || (w1 & 0xFFC003FFu) != 0xF9400211u) continue;
                var pc = plt.Rva + (ulong)(pos - start);
                var immlo = (long)((w0 >> 29) & 3u);
                var immhi = (long)((w0 >> 5) & 0x7FFFFu);
                var imm21 = (immhi << 2) | immlo;
                if ((imm21 & 0x100000L) != 0) imm21 |= ~0x1FFFFFL;
                var imm12 = (ulong)((w1 >> 10) & 0xFFFu);
                var gotVa = unchecked((pc & ~0xFFFUL) + (ulong)(imm21 << 12) + (imm12 << 3));
                if (!gotToName.TryGetValue(gotVa, out var name)) continue;
                if (pos - 4 >= start && BinaryPrimitives.ReadUInt32LittleEndian(data.AsSpan(pos - 4, 4)) == 0xD503245Fu)
                    yield return (name, pc - 4);   // BTI c landing pad
                yield return (name, pc);
            }
            yield break;
        }

        if (image.Architecture == CpuArchitecture.Arm)
        {
            if (plt.RawSize < 12) yield break;
            static uint Ror32(uint imm8, uint rot)
            {
                var r = (int)(rot * 2);
                return r == 0 ? imm8 : (imm8 >> r) | (imm8 << (32 - r));
            }
            var end = (int)Math.Min(data.Length - 12, plt.FileOffset + plt.RawSize - 12);
            for (var pos = start; pos <= end; pos += 4)
            {
                var w0 = BinaryPrimitives.ReadUInt32LittleEndian(data.AsSpan(pos, 4));
                var w1 = BinaryPrimitives.ReadUInt32LittleEndian(data.AsSpan(pos + 4, 4));
                var w2 = BinaryPrimitives.ReadUInt32LittleEndian(data.AsSpan(pos + 8, 4));
                if ((w0 & 0xFFFFF000u) != 0xE28FC000u || (w1 & 0xFFFFF000u) != 0xE28CC000u || (w2 & 0xFFFFF000u) != 0xE5BCF000u)
                    continue;
                var pc = plt.Rva + (ulong)(pos - start);
                var gotVa = (ulong)(uint)(unchecked((uint)pc + 8u)
                    + Ror32(w0 & 0xFFu, (w0 >> 8) & 0xFu)
                    + Ror32(w1 & 0xFFu, (w1 >> 8) & 0xFu)
                    + (w2 & 0xFFFu));
                if (gotToName.TryGetValue(gotVa, out var name))
                    yield return (name, pc);
            }
            yield break;
        }

        if (image.Architecture == CpuArchitecture.X86)
        {
            var gotPltBase = _dyn.TryGetValue(DtPltGot, out var pltGot) ? (uint)pltGot
                : (uint)(image.Sections.FirstOrDefault(s => s.Name == ".got.plt")?.Rva ?? 0);
            var end = (int)Math.Min(data.Length - 6, plt.FileOffset + plt.RawSize - 6);
            for (var pos = start; pos <= end; pos++)
            {
                if (data[pos] != 0xFF) continue;
                var modrm = data[pos + 1];
                ulong gotVa;
                if (modrm == 0xA3 && gotPltBase != 0)
                {
                    var disp = BinaryPrimitives.ReadInt32LittleEndian(data.AsSpan(pos + 2, 4));
                    gotVa = (uint)unchecked(gotPltBase + (uint)disp);
                }
                else if (modrm == 0x25)
                {
                    gotVa = BinaryPrimitives.ReadUInt32LittleEndian(data.AsSpan(pos + 2, 4));
                }
                else continue;

                if (gotToName.TryGetValue(gotVa, out var name))
                {
                    yield return (name, plt.Rva + (ulong)(pos - start));
                    pos += 5;
                }
            }
        }
    }
}
