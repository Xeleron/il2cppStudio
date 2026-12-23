using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Tests;

public sealed class ArrayStoreCursorTests
{
    [Theory]
    [InlineData("valid", true)]
    [InlineData("saved counter", true)]
    [InlineData("elided guard", true)]
    [InlineData("live bypass", false)]
    [InlineData("native base", false)]
    [InlineData("wrong stride", false)]
    [InlineData("cursor payload", false)]
    [InlineData("saved cursor", false)]
    [InlineData("indirect spill", false)]
    [InlineData("escaping cursor", false)]
    [InlineData("joined seed", false)]
    public void ArrayStoreCursor_OnlyProjectsAProvenElementInduction(string shape, bool expected)
    {
        byte stride = shape == "wrong stride" ? (byte)8 : (byte)4;
        byte payload = shape == "cursor payload" ? (byte)0x36 : (byte)0x06;
        byte[] entry = shape == "joined seed" ? [0x85, 0xC0, 0x74, 0x02, 0x89, 0xD2] : [];
        byte[] guard = shape is "elided guard" or "live bypass" ? [0x75, 0x02] : [];
        byte[] exit = shape == "escaping cursor" ? [0x48, 0x89, 0xF0, 0xC3] : [0xC3];
        byte[] spill = shape switch
        {
            "saved counter" => [0x48, 0x89, 0x44, 0x24, 0x70],
            "saved cursor" => [0x48, 0x89, 0x74, 0x24, 0x70],
            "indirect spill" => [0x48, 0x89, 0x41, 0x70],
            _ => [],
        };
        var backEdge = unchecked((byte)(-14 - guard.Length - spill.Length));
        byte[] code = [.. entry, 0x48, 0x8D, 0x71, 0x20, .. guard, 0x89, payload, 0x48, 0x83, 0xC6, stride,
            .. spill, 0x48, 0xFF, 0xC7, 0x48, 0x39, 0xD7, 0x7C, backEdge, .. exit];
        using var image = new TestImage();
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), image.ImageBase);
        var instructions = new List<Instruction>();
        while (decoder.IP < image.ImageBase + (ulong)code.Length)
        {
            decoder.Decode(out var instruction);
            instructions.Add(instruction);
        }

        var module = new ModuleDefinition("ArrayStoreCursor", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, corlib);
        var mem = new MemoryResolver(null!, null!, null!, null!, null!, module, [], pointerSize: 8);
        var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
        var registration = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
        var graph = new BlockGraph(instructions, registration,
            preElided: shape == "elided guard" ? new HashSet<int> { 1 } : null);
        var recovery = new ArrayStoreCursorRecovery(graph, regs, mem);
        TypeSignature baseType = shape == "native base" ? corlib.Int64 : new SzArrayTypeSignature(corlib.UInt32);
        var source = regs.NewLocal(baseType);
        var seed = new BinaryExpr(CilOpCodes.Add, new LocalExpr(source), new ConstExpr(32, ValueKind.I8), ValueKind.I8);

        var seedIndex = instructions.FindIndex(instruction => instruction.Mnemonic == Mnemonic.Lea);
        var storeIndex = seedIndex + 1 + (guard.Length == 0 ? 0 : 1);
        Assert.Equal(expected, recovery.TryWrite(ctx, instructions[seedIndex], seed));
        if (!expected)
        {
            Assert.Empty(ctx.IL);
            return;
        }

        var array = Assert.IsType<CilLocalVariable>(ctx.IL[1].Operand);
        var index = Assert.IsType<CilLocalVariable>(ctx.IL[3].Operand);
        var value = regs.NewLocal(corlib.UInt32);
        Assert.Same(source, ctx.IL[0].Operand);
        Assert.Equal(CilCode.Ldc_I4_0, ctx.IL[2].OpCode.Code);
        Assert.True(recovery.TryWrite(ctx, instructions[storeIndex], new LocalExpr(value)));
        Assert.Same(array, ctx.IL[4].Operand);
        Assert.Same(index, ctx.IL[5].Operand);
        Assert.Same(value, ctx.IL[6].Operand);
        Assert.Equal(CilCode.Stelem, ctx.IL[7].OpCode.Code);
        Assert.True(recovery.TryWrite(ctx, instructions[storeIndex + 1], seed));
        Assert.Same(index, ctx.IL[8].Operand);
        Assert.Equal(CilCode.Ldc_I4_1, ctx.IL[9].OpCode.Code);
        Assert.Equal(CilCode.Add, ctx.IL[10].OpCode.Code);
        Assert.Same(index, ctx.IL[11].Operand);
    }

    private sealed class TestImage : IBinaryImage
    {
        public string Path => "empty.dll";
        public BinaryFormat Format => BinaryFormat.PE;
        public CpuArchitecture Architecture => CpuArchitecture.X64;
        public bool Is64Bit => true;
        public ulong ImageBase => 0x1000;
        public IReadOnlyList<BinarySection> Sections => [];
        public ReadOnlyMemory<byte> Data => ReadOnlyMemory<byte>.Empty;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset) { fileOffset = 0; return false; }
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva) { rva = 0; return false; }
        public void Dispose() { }
    }
}
