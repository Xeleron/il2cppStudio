using System.Reflection;
using System.Runtime.CompilerServices;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Tests;

public sealed class LeafTruncationTests
{
    [Fact]
    public void LeafFunctionBeyondCap_ReportsUnreadBytesThroughDisassembler()
    {
        const ulong imageBase = 0x180000000;
        const int cap = 0x10000;
        const int extra = 0x20;
        var va = imageBase + 0x1000;
        var code = new byte[cap + extra];
        Array.Fill(code, (byte)0x90); // nop
        var image = new SyntheticImage64(imageBase, va, code);
        var registration = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
        var map = (MethodAddressMap)RuntimeHelpers.GetUninitializedObject(typeof(MethodAddressMap));
        var flags = BindingFlags.NonPublic | BindingFlags.Instance;
        typeof(MethodAddressMap).GetField("_imageBase", flags)!.SetValue(map, imageBase);
        var functionsField = typeof(MethodAddressMap).GetField("_functions", flags)!;
        functionsField.SetValue(map, Array.CreateInstance(functionsField.FieldType.GetElementType()!, 0));
        typeof(MethodAddressMap).GetField("_sortedStarts", flags)!.SetValue(map, new[] { va, va + (ulong)code.Length });

        Assert.Equal(va + cap, map.GetFunctionBounds(va, cap).End);
        Assert.Equal(va + (ulong)code.Length, map.GetFunctionBoundsUncapped(va).End);

        var symbols = new NativeSymbolizer(null!, null!, registration, null!, map);
        var fn = new X64Disassembler(symbols).Disassemble(va);

        Assert.True(fn.Truncated);
        Assert.NotNull(fn.DecodeWarning);
        Assert.Equal(extra, fn.UnreadBytes);
        Assert.Equal(cap, fn.Instructions.Count);
    }

    [Fact]
    public void CapCutPaddingAfterReturn_IsNotTruncation()
    {
        // The cap cut only padding after a terminator: complete body.
        byte[] code = [0xC3, 0xCC, 0xCC, 0xCC];
        var fn = X64Disassembler.DisassembleBytes(code, 0x1000, 0, 64,
            preTruncated: true, maxBytes: 4, capUnreadBytes: 0x20);
        Assert.False(fn.Truncated);
        Assert.Equal(0, fn.UnreadBytes);
        Assert.Null(fn.DecodeWarning);
    }

    [Fact]
    public void BranchBeyondCap_KeepsTruncationDespitePaddingTail()
    {
        // jmp +0x10 lands beyond the slice; the padding tail after ret
        // does not prove the unread region is non-code.
        byte[] code = [0xEB, 0x10, 0xC3, 0xCC, 0xCC, 0xCC];
        var fn = X64Disassembler.DisassembleBytes(code, 0x1000, 0, 64,
            preTruncated: true, maxBytes: 6, capUnreadBytes: 0x20);
        Assert.True(fn.Truncated);
        Assert.Equal(0x20, fn.UnreadBytes);
    }

    private sealed class SyntheticImage64(ulong imageBase, ulong sectionVa, byte[] bytes) : IBinaryImage
    {
        public string Path => "synthetic64.dll";
        public BinaryFormat Format => BinaryFormat.PE;
        public CpuArchitecture Architecture => CpuArchitecture.X64;
        public bool Is64Bit => true;
        public ulong ImageBase => imageBase;
        public IReadOnlyList<BinarySection> Sections { get; } =
            [new BinarySection(".text", sectionVa - imageBase, (ulong)bytes.Length, 0, bytes.Length,
                IsExecutable: true, IsWritable: false, IsReadable: true)];
        public ReadOnlyMemory<byte> Data => bytes;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset)
        {
            var start = sectionVa - imageBase;
            if (rva >= start && rva < start + (ulong)bytes.Length) { fileOffset = (long)(rva - start); return true; }
            fileOffset = -1; return false;
        }
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva)
        {
            if (fileOffset >= 0 && fileOffset < bytes.Length) { rva = (sectionVa - imageBase) + (ulong)fileOffset; return true; }
            rva = 0; return false;
        }
        public void Dispose() { }
    }
}
