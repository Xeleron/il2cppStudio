using System.Buffers.Binary;
using System.Text;
using AsmResolver.DotNet;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Tests;

public sealed class PInvokeStubReaderTests
{
    [Theory]
    [InlineData("tail", true)]
    [InlineData("call", true)]
    [InlineData("jmp rax", true)]
    [InlineData("no declaration evidence", false)]
    [InlineData("wrong cache", false)]
    [InlineData("wrong join", false)]
    [InlineData("unbalanced stack", false)]
    [InlineData("wrong saved register", false)]
    [InlineData("wrong target register", false)]
    [InlineData("foreign write", false)]
    [InlineData("foreign frame write", false)]
    [InlineData("wrong argument", false)]
    [InlineData("lost argument", false)]
    [InlineData("narrowed argument", false)]
    [InlineData("wide argument", true)]
    [InlineData("array marshal", true)]
    [InlineData("foreign marshal store", false)]
    [InlineData("wrapper call", false)]
    [InlineData("volatile cache register", true)]
    [InlineData("saved cache register", true)]
    [InlineData("missing cold cache copy", false)]
    [InlineData("partial cold cache copy", false)]
    [InlineData("overwritten cache register", false)]
    [InlineData("probe register r10 jump r10", true)]
    [InlineData("probe register rdi jump rax", true)]
    [InlineData("probe register wrong cell", false)]
    [InlineData("probe register not tested", false)]
    public void ReadsOnlyAProvenTailDeclaration(string variant, bool expected)
    {
        using var image = new TestImage(Stub(variant));
        var reader = new VirtualReader(image);
        var argumentMask = variant switch { "no declaration evidence" => -1, "narrowed argument" or "wide argument" or "array marshal" or "foreign marshal store" => 0x11, _ => 1 };
        var result = PInvokeStubReader.TryRead(reader, ImageBase, null, out var resolver, argumentMask);
        Assert.Equal(expected, result is not null);
        if (expected)
        {
            Assert.Equal(new PInvokeImport("sample", "entry", 0, 2, false), result);
            Assert.Equal(ImageBase + Resolver, resolver);
        }
        // Collect mode (FindInlined) also accepts the inlined tail-jump form: its proof is the resolver
        // sequence plus same-cell/join/clean-tail checks, with no argument mask -- so the
        // argument-forwarding negatives stay TryRead-only rejections but are still collected as inlined
        // copies (the emitter re-derives arguments from live register state at the jump site).
        var inlined = variant is "wrong cache" or "wrong join" or "wrong target register"
            or "foreign write" or "foreign marshal store" or "volatile cache register" or "saved cache register"
            or "missing cold cache copy" or "partial cold cache copy" or "overwritten cache register"
            or "probe register wrong cell" or "probe register not tested" ? 0 : 1;
        // The non-{@code rax} probe variants exercise the pure-stub tail proof only; collect mode has its own gate.
        if (!variant.StartsWith("probe register", StringComparison.Ordinal))
            Assert.Equal(inlined, PInvokeStubReader.FindInlined(reader, ImageBase).Count);
    }

    [Theory]
    [InlineData(Il2CppTypeEnum.ValueType, true, 8)]
    [InlineData(Il2CppTypeEnum.ValueType, false, 0)]
    [InlineData(Il2CppTypeEnum.R4, true, 8)]
    [InlineData(Il2CppTypeEnum.R4, false, 0)]
    [InlineData(Il2CppTypeEnum.I4, false, 4)]
    public void TailWidthUsesThePointerAbiForManagedReferences(Il2CppTypeEnum kind, bool byRef, int width)
    {
        var type = new Il2CppTypeRecord(0, 0, (uint)kind << 16 | (byRef ? 1u << 29 : 0));
        Assert.Equal(width, PInvokeStubReader.TailWidth(type));
    }

    [Theory]
    [InlineData("branch past return", true)]
    [InlineData("branch past external jump", true)]
    [InlineData("branch past return with call", true)]
    [InlineData("unreachable after return", false)]
    [InlineData("missing cold field", false)]
    [InlineData("intervening target clobber", false)]
    [InlineData("different probe register", false)]
    [InlineData("branch into instruction", false)]
    [InlineData("branch past return wrong cell", false)]
    [InlineData("branch past return wrong join", false)]
    public void ReadsAnInlinedImportOnlyOnAReachableFreshPath(string variant, bool expected)
    {
        using var image = new TestImage(Stub(variant));
        var reader = new VirtualReader(image);
        var inlined = PInvokeStubReader.FindInlined(reader, ImageBase);
        if (expected)
        {
            var site = Assert.Single(inlined);
            Assert.Equal(ImageBase + Resolver, site.ResolverVa);
            Assert.Equal(new PInvokeImport("sample", "entry", 0, 2, false), site.Import);
        }
        else Assert.Empty(inlined);
        Assert.Null(PInvokeStubReader.TryRead(reader, ImageBase, null, out _, 1));
    }

    [Theory]
    [InlineData("exact backing", true)]
    [InlineData("different signedness", true)]
    [InlineData("different width", false)]
    [InlineData("ordinary struct", false)]
    [InlineData("missing backing", false)]
    public void ForwardsATailResultToAnEnumOnlyWithTheSameBackingType(string variant, bool expected)
    {
        var module = new ModuleDefinition("Fixture", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var baseType = new TypeReference(module, corlib.Object.Type.Scope, "System", variant == "ordinary struct" ? "ValueType" : "Enum");
        var wrapper = new TypeDefinition("Fixture", "Result", TypeAttributes.Sealed, baseType);
        if (variant != "missing backing")
        {
            var backing = variant switch { "different signedness" => corlib.UInt32, "different width" => corlib.Int64, _ => corlib.Int32 };
            wrapper.Fields.Add(new FieldDefinition("value__", FieldAttributes.Public | FieldAttributes.SpecialName | FieldAttributes.RuntimeSpecialName, backing));
        }
        Assert.Equal(expected, CallDispatcher.CanForwardPInvokeResult(corlib.Int32, wrapper.ToTypeSignature(true)));
    }

    [Fact]
    public void ForwardsATailResultAcrossSameWidthIntegralSignednessOnly()
    {
        var module = new ModuleDefinition("Fixture", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        Assert.True(CallDispatcher.CanForwardPInvokeResult(corlib.UInt32, corlib.Int32));
        Assert.True(CallDispatcher.CanForwardPInvokeResult(corlib.Int32, corlib.UInt32));
        Assert.True(CallDispatcher.CanForwardPInvokeResult(corlib.UInt64, corlib.Int64));
        Assert.False(CallDispatcher.CanForwardPInvokeResult(corlib.Int32, corlib.Int64));
        Assert.False(CallDispatcher.CanForwardPInvokeResult(corlib.UInt32, corlib.Int64));
        Assert.False(CallDispatcher.CanForwardPInvokeResult(corlib.Single, corlib.Int32));
    }

    [Theory]
    [InlineData(false, true)]
    [InlineData(true, false)]
    public void FindsColdInlinedStubReusingZeroedCalleeSavedRegAcrossForwardBranch(bool disagree, bool expected)
    {
        var code = new List<byte>();
        void Emit(string bytes) => code.AddRange(Convert.FromHexString(bytes));
        void Relative(string bytes, int target)
        {
            Emit(bytes);
            Span<byte> offset = stackalloc byte[4];
            BinaryPrimitives.WriteInt32LittleEndian(offset, target - code.Count - 4);
            code.AddRange(offset);
        }

        Emit("534883EC50");      // push rbx; sub rsp, 0x50
        Emit("33DB");            // xor ebx, ebx
        Emit("85C9");            // test ecx, ecx
        var toCold = code.Count;
        Emit("7400");            // je cold
        if (disagree) Emit("BB01000000"); // mov ebx, 1 (disagrees with zero path)
        var toCold2 = code.Count;
        Emit("EB00");            // jmp cold
        code[toCold + 1] = (byte)(code.Count - toCold - 2);
        code[toCold2 + 1] = (byte)(code.Count - toCold2 - 2);

        Relative("488B05", Cache);     // mov rax, [rip+Cache]
        Emit("4885C0");                // test rax, rax
        var toCall = code.Count;
        Emit("7500");                  // jne call
        Relative("488D05", Module);    // lea rax, [rip+Module]
        Emit("48C7442428060000004889442420488D4C2420");
        Relative("488D05", Entry);     // lea rax, [rip+Entry]
        Emit("48C7442438050000004889442430");
        Emit("895C2440");              // mov [rsp+0x40], ebx
        Emit("885C244C");              // mov [rsp+0x4C], bl
        Emit("48C744244402000000");
        Relative("E8", Resolver);      // call Resolver
        Relative("488905", Cache);     // mov [rip+Cache], rax
        code[toCall + 1] = (byte)(code.Count - toCall - 2);
        Emit("4883C4505B");            // add rsp, 0x50; pop rbx
        Emit("48FFE0");                // jmp rax

        var data = new byte[0x220];
        code.CopyTo(data);
        Encoding.Unicode.GetBytes("sample\0").CopyTo(data, Module);
        Encoding.ASCII.GetBytes("entry\0").CopyTo(data, Entry);
        using var image = new TestImage(data);
        var reader = new VirtualReader(image);
        var inlined = PInvokeStubReader.FindInlined(reader, ImageBase, null);
        if (expected)
        {
            var site = Assert.Single(inlined);
            Assert.Equal(new PInvokeImport("sample", "entry", 0, 2, false), site.Import);
        }
        else
        {
            Assert.Empty(inlined);
        }
    }

    [Theory]
    [InlineData("stack array", true)]
    [InlineData("stack array unchecked", false)]
    [InlineData("stack array wrong slot", false)]
    [InlineData("stack array wrong test", false)]
    [InlineData("stack array wrong displacement", false)]
    [InlineData("stack array unknown type", false)]
    public void ReadsAStackArrayMarshalOnlyWhenItsNullAwareProjectionReturnsToItsOwnSlot(string variant, bool expected)
    {
        using var image = new TestImage(Stub(variant));
        var reader = new VirtualReader(image);
        var arrays = variant == "stack array unknown type" ? 0UL : 1UL << 4;
        Assert.Equal(expected, PInvokeStubReader.TryRead(reader, ImageBase, null, out _, 1, arrays) is not null);
    }

    [Fact]
    public void TailAdmissionRequiresAnUngenericStaticPreserveSigOnWin64()
    {
        var method = new Il2CppMethodDefinition { Flags = 0x10, IFlags = 0x80, GenericContainerIndex = -1, ParameterCount = 2 };
        Assert.Equal(2, PInvokeStubReader.TailParameterCount(method, NativeAbi.Win64));
        Assert.Equal(-1, PInvokeStubReader.TailParameterCount(method, NativeAbi.SysV));
        Assert.Equal(-1, PInvokeStubReader.TailParameterCount(method with { IFlags = 0 }, NativeAbi.Win64));
        Assert.Equal(-1, PInvokeStubReader.TailParameterCount(method with { Flags = 0 }, NativeAbi.Win64));
        Assert.Equal(-1, PInvokeStubReader.TailParameterCount(method with { GenericContainerIndex = 0 }, NativeAbi.Win64));
    }

    private const ulong ImageBase = 0x10000000;
    private const int Cache = 0x200, Module = 0x100, Entry = 0x110, Resolver = 0xF0;

    private static byte[] Stub(string variant)
    {
        var code = new List<byte>();
        void Emit(string bytes) => code.AddRange(Convert.FromHexString(bytes));
        void Relative(string bytes, int target)
        {
            Emit(bytes);
            Span<byte> offset = stackalloc byte[4];
            BinaryPrimitives.WriteInt32LittleEndian(offset, target - code.Count - 4);
            code.AddRange(offset);
        }

        if (variant == "unreachable after return") Emit("C3");
        if (variant is "branch past return" or "branch past external jump" or "branch past return with call"
            or "branch past return wrong cell" or "branch past return wrong join"
            or "missing cold field" or "intervening target clobber" or "different probe register" or "branch into instruction")
        {
            Emit("85C9");
            if (variant == "branch past external jump") { Emit("7505"); Relative("E9", Cache + 0x800); }
            else if (variant == "missing cold field") Emit("7506C64424F400C3");
            else Emit(variant == "branch into instruction" ? "7503C3" : "7501C3");
        }
        var stackArray = variant.StartsWith("stack array", StringComparison.Ordinal);
        var savedCache = variant == "saved cache register" || stackArray;
        var volatileCache = variant is "volatile cache register" or "missing cold cache copy"
            or "partial cold cache copy" or "overwritten cache register";
        var probeR10 = variant == "probe register r10 jump r10";
        var probeRdi = variant == "probe register rdi jump rax";
        var probeWrongCell = variant == "probe register wrong cell";
        var probeNotTested = variant == "probe register not tested";
        Emit(stackArray ? "535741544883EC504533E4" : probeRdi ? "57534883EC50" : savedCache ? "53574883EC50" : "534883EC50");
        if (variant == "wrapper call") Relative("E8", Resolver);
        Relative(savedCache ? "488B3D" : volatileCache || probeR10 || probeWrongCell || probeNotTested ? "4C8B15" : probeRdi ? "488B3D" : "488B05", probeWrongCell ? Cache + 8 : Cache);
        Emit(variant == "wide argument" ? "488BD9" : "8BD9");
        Emit(savedCache ? "4885FF" : volatileCache || probeR10 || probeWrongCell ? "4D85D2" : variant == "different probe register" ? "4885C9" : probeNotTested ? "4885C0" : probeRdi ? "4885FF" : "4885C0");
        var branch = code.Count;
        Emit("7500");
        Relative("488D05", Module);
        Emit("48C7442428060000004889442420488D4C2420");
        Relative("488D05", Entry);
        Emit("48C744243805000000488944243033C089442440");
        if (variant != "missing cold field") Emit("8844244C");
        Emit("48C744244402000000");
        if (variant == "foreign write") Relative("488905", Cache + 8);
        if (variant == "foreign frame write") Emit("4889442458");
        Relative("E8", Resolver);
        if (savedCache) Emit("488BF8");
        if (probeR10) Emit("4C8BD0");
        if (probeRdi) Emit("488BF8");
        if (volatileCache && variant != "missing cold cache copy") Emit(variant == "partial cold cache copy" ? "448BD0" : "4C8BD0");
        Relative("488905", variant is "wrong cache" or "branch past return wrong cell" ? Cache + 8 : Cache);
        code[branch + 1] = (byte)(code.Count - branch - 2 + (variant is "wrong join" or "branch past return wrong join" ? 2 : 0));
        if (variant != "lost argument") Emit(variant switch { "wide argument" => "488BCB", "wrong argument" => "8BD3", "array marshal" => "488BCB488D8B20000000", "foreign marshal store" => "488BCB" + "48894B08", _ => "8BCB" });
        if (variant == "foreign marshal store") Emit("488BCB");
        if (stackArray)
        {
            Emit("488B842490000000");
            Emit(variant == "stack array wrong displacement" ? "4C8D5018" : "4C8D5020");
            Emit(variant == "stack array wrong test" ? "4885C9" : "4885C0");
            if (variant != "stack array unchecked") Emit("4D0F44D4");
            Emit(variant == "stack array wrong slot" ? "4C89942498000000" : "4C89942490000000");
        }
        if (savedCache) Emit("488BC7");
        if (variant == "overwritten cache register") Emit("4533D2");
        if (variant == "intervening target clobber") Emit("31C0");
        var isCall = variant is "call" or "branch past return with call" or "intervening target clobber";
        if (isCall) Emit("FFD0");
        if (probeRdi) Emit("488BC7");
        Emit(variant == "unbalanced stack" ? "4883C458" : "4883C450");
        if (stackArray) Emit("415C");
        if (savedCache) Emit("5F");
        Emit(variant == "wrong saved register" ? "5F" : "5B");
        if (probeRdi) Emit("5F");
        Emit(isCall ? "C3" : variant == "wrong target register" ? "FFE1" : volatileCache || probeR10 ? "49FFE2" : "48FFE0");

        var data = new byte[0x220];
        code.CopyTo(data);
        Encoding.Unicode.GetBytes("sample\0").CopyTo(data, Module);
        Encoding.ASCII.GetBytes("entry\0").CopyTo(data, Entry);
        return data;
    }

    private sealed class TestImage(byte[] data) : IBinaryImage
    {
        private readonly BinarySection[] _sections =
        [
            new(".text", 0, 0x100, 0, 0x100, true, false, true),
            new(".rdata", 0x100, 0x100, 0x100, 0x100, false, false, true),
            new(".data", 0x200, 0x20, 0x200, 0x20, false, true, true),
        ];
        public string Path => "synthetic.bin";
        public BinaryFormat Format => BinaryFormat.PE;
        public CpuArchitecture Architecture => CpuArchitecture.X64;
        public bool Is64Bit => true;
        ulong IBinaryImage.ImageBase => ImageBase;
        public IReadOnlyList<BinarySection> Sections => _sections;
        public ReadOnlyMemory<byte> Data => data;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset) => SectionMath.TryRvaToOffset(_sections, rva, out fileOffset);
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva) => SectionMath.TryOffsetToRva(_sections, fileOffset, out rva);
        public void Dispose() { }
    }
}
