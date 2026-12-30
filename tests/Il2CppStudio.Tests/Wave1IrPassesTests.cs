using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Registration;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

public sealed class Wave1IrPassesTests
{
    private const ulong BaseVa = 0x140001000UL;

    private static (ModuleDefinition Module, CorLibTypeFactory F, RegisterTracker Regs,
        OperandReader Ops, OperandWriter Writer, ScalarIdioms Idioms,
        InstructionTranslators Arith, EmitContext Ctx, MethodDefinition Method) NewLifter(NativeAbi abi = NativeAbi.Win64)
    {
        var module = new ModuleDefinition("Wave1Tests", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var f = module.CorLibTypeFactory;
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, f);
        var slots = new StructSlotTable(regs);
        using var image = new EmptyImage(abi == NativeAbi.Win32);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
        var mem = new MemoryResolver(null!, null!, reg, null!, null!, module, new(), pointerSize: abi == NativeAbi.Win32 ? 4 : 8);
        var ops = new OperandReader(regs, slots, mem, null!, f);
        var writer = new OperandWriter(regs, slots, mem);
        var idioms = new ScalarIdioms(regs, ops, writer, f, reg.Reader, mem);
        var arith = new InstructionTranslators(regs, ops, writer, f, idioms);
        var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module)) { NewLocal = regs.NewLocal };
        var method = new MethodDefinition("Target", AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static,
            MethodSignature.CreateStatic(f.Int64, [f.Int64, f.Int32]));
        return (module, f, regs, ops, writer, idioms, arith, ctx, method);
    }

    private static IReadOnlyList<Instruction> Assemble(int bitness, Action<Assembler> build)
    {
        var asm = new Assembler(bitness);
        build(asm);
        using var ms = new MemoryStream();
        asm.Assemble(new StreamCodeWriter(ms), bitness == 32 ? 0x10001000UL : BaseVa);
        var bytes = ms.ToArray();
        var decoder = Iced.Intel.Decoder.Create(bitness, bytes, bitness == 32 ? 0x10001000UL : BaseVa);
        var list = new List<Instruction>();
        while (decoder.IP < (bitness == 32 ? 0x10001000UL : BaseVa) + (ulong)bytes.Length)
            list.Add(decoder.Decode());
        return list;
    }

    // ------------------------------------------------------------ DemandedBits

    [Fact]
    public void DemandedBits_StripsSetccLowByteMergeOverStaleNativeAndRefUpperBits()
    {
        var (_, f, _, _, _, _, _, _, method) = NewLifter();
        var flag = new CompareExpr(Condition.Eq, new ArgExpr(method.Parameters[1], f.Int32), new ConstExpr(0, ValueKind.I4));
        var staleNative = new NativeExpr("rax", ValueKind.I8) { Producer = "unknown-register" };
        var mergedNative = new BinaryExpr(
            CilOpCodes.Or,
            new BinaryExpr(CilOpCodes.And, staleNative, new ConstExpr(~0xFFL, ValueKind.I8), ValueKind.I8),
            new ConvExpr(flag, f.Int64),
            ValueKind.I8);

        var simplified = DemandedBits.Simplify(mergedNative, 0xFFUL);
        Assert.Same(flag, simplified);
    }

    [Fact]
    public void DemandedBits_StripsRedundantMaskAndDeadNarrowSignExtension()
    {
        var (_, f, _, _, _, _, _, _, method) = NewLifter();
        var bArg = new ArgExpr(method.Parameters[1], f.Byte);

        // (byteArg & 0xFF) under 0xFFFF -> byteArg (already proven zero above bit 7).
        var maskedByte = new BinaryExpr(CilOpCodes.And, bArg, new ConstExpr(0xFF, ValueKind.I4), ValueKind.I4);
        Assert.Same(bArg, DemandedBits.Simplify(maskedByte, 0xFFFFUL));

        // ((sbyte)x) under 0xFF -> x (sign-extension bits 8..31 are dead).
        var x = new ArgExpr(method.Parameters[1], f.Int32);
        var sExt = new ConvExpr(x, f.SByte);
        Assert.Same(x, DemandedBits.Simplify(sExt, 0xFFUL));

        // Negative control: ((sbyte)x) under 0xFFFFFFFF MUST keep sign extension!
        Assert.Same(sExt, DemandedBits.Simplify(sExt, 0xFFFFFFFFUL));
    }

    [Fact]
    public void DemandedBits_PreservesLiveUpperBitsAndImpureMemoryLoads()
    {
        var (_, f, regs, _, _, _, _, _, method) = NewLifter();
        var x = new ArgExpr(method.Parameters[1], f.Int32);
        var highShift = new BinaryExpr(CilOpCodes.And, x, new ConstExpr(0xFF00, ValueKind.I4), ValueKind.I4);

        // Demanding low byte of (x & 0xFF00) collapses pure expr to 0.
        Assert.Equal(0, Assert.IsType<ConstExpr>(DemandedBits.Simplify(highShift, 0xFFUL)).Value);
        // Demanding 16 bits keeps the mask!
        Assert.Same(highShift, DemandedBits.Simplify(highShift, 0xFFFFUL));

        // Impure expression (field load) MUST NOT be dropped even under mask 0.
        var owner = new LocalExpr(regs.NewLocal(f.Object));
        var fieldRef = new MemberReference(new TypeReference(owner.Type!.Scope!, "T", "Obj"), "F", new FieldSignature(CallingConventionAttributes.Field, f.Int32));
        var load = new FieldExpr(owner, fieldRef, f.Int32);
        var maskedLoad = new BinaryExpr(CilOpCodes.And, load, new ConstExpr(0, ValueKind.I4), ValueKind.I4);
        Assert.Same(maskedLoad, DemandedBits.Simplify(maskedLoad, 0xFFUL));
        Assert.Same(load, DemandedBits.Simplify(load, 0UL));
        // A compare wrapping the load is equally impure.
        var compareLoad = new CompareExpr(Condition.Eq, load, new ConstExpr(0, ValueKind.I4));
        Assert.Same(compareLoad, DemandedBits.Simplify(compareLoad, 0UL));
        var maskedCompare = new BinaryExpr(CilOpCodes.And, compareLoad, new ConstExpr(0, ValueKind.I4), ValueKind.I4);
        Assert.Same(maskedCompare, DemandedBits.Simplify(maskedCompare, 0xFFUL));
    }

    [Fact]
    public void DemandedBits_RegisterTrackerNarrow_SimplifiesLowByteReadOfMergedRegister()
    {
        var prev = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (_, f, regs, _, _, _, _, _, method) = NewLifter();
            var flag = new CompareExpr(Condition.Ne, new ArgExpr(method.Parameters[1], f.Int32), new ConstExpr(0, ValueKind.I4));
            var stale = new NativeExpr("rax", ValueKind.I8) { Producer = "unknown-register" };
            var merged = new BinaryExpr(
                CilOpCodes.Or,
                new BinaryExpr(CilOpCodes.And, stale, new ConstExpr(~0xFFL, ValueKind.I8), ValueKind.I8),
                new ConvExpr(flag, f.Int64),
                ValueKind.I8);
            regs.Set(Register.RAX, merged);

            var al = regs.Get(Register.AL);
            Assert.Same(flag, al);
        }
        finally { ArgumentLocations.Abi = prev; }
    }

    // ------------------------------------------------------------ ConstantDivisions

    private static (int Magic, int Shift, int AddSub) ComputeSignedMagic32(int d)
    {
        int p;
        uint ad = (uint)(d < 0 ? -d : d);
        uint t = 0x80000000u + (d < 0 ? 1u : 0u);
        uint anc = t - 1 - t % ad;
        p = 31;
        uint q1 = 0x80000000u / anc;
        uint r1 = 0x80000000u - q1 * anc;
        uint q2 = 0x80000000u / ad;
        uint r2 = 0x80000000u - q2 * ad;
        uint delta;
        do
        {
            p++;
            q1 *= 2; r1 *= 2;
            if (r1 >= anc) { q1++; r1 -= anc; }
            q2 *= 2; r2 *= 2;
            if (r2 >= ad) { q2++; r2 -= ad; }
            delta = ad - r2;
        } while (q1 < delta || (q1 == delta && r1 == 0));

        var m = unchecked((int)(q2 + 1));
        if (d < 0) m = unchecked(-m);
        var addSub = 0;
        if (d > 0 && m < 0) addSub = 1;
        else if (d < 0 && m > 0) addSub = -1;
        return (m, p - 32, addSub);
    }

    private static (uint Magic, int Shift, bool AddOverflow) ComputeUnsignedMagic32(uint d)
    {
        var addOverflow = false;
        var nc = (uint)((((ulong)1 << 32) - (((ulong)1 << 32) % d)) - 1);
        var p = 31;
        var q1 = 0x80000000u / nc;
        var r1 = 0x80000000u - q1 * nc;
        var q2 = 0x7FFFFFFFu / d;
        var r2 = 0x7FFFFFFFu - q2 * d;
        uint delta;
        do
        {
            p++;
            if (r1 >= nc - r1) { q1 = q1 * 2 + 1; r1 = r1 * 2 - nc; }
            else { q1 *= 2; r1 *= 2; }
            if (r2 + 1 >= d - r2)
            {
                if (q2 >= 0x7FFFFFFFu) addOverflow = true;
                q2 = q2 * 2 + 1; r2 = r2 * 2 + 1 - d;
            }
            else
            {
                if (q2 >= 0x80000000u) addOverflow = true;
                q2 *= 2; r2 = r2 * 2 + 1;
            }
            delta = d - 1 - r2;
        } while (p < 64 && (q1 < delta || (q1 == delta && r1 == 0)));
        return (q2 + 1, p - 32, addOverflow);
    }

    private static (long Magic, int Shift, int AddSub) ComputeSignedMagic64(long d)
    {
        var ad = (ulong)(d < 0 ? -d : d);
        var t = (1UL << 63) + (d < 0 ? 1UL : 0UL);
        var anc = t - 1 - t % ad;
        var p = 63;
        var q1 = (1UL << 63) / anc;
        var r1 = (1UL << 63) - q1 * anc;
        var q2 = (1UL << 63) / ad;
        var r2 = (1UL << 63) - q2 * ad;
        ulong delta;
        do
        {
            p++;
            if (r1 >= anc - r1) { q1 = q1 * 2 + 1; r1 = r1 * 2 - anc; }
            else { q1 *= 2; r1 *= 2; }
            if (r2 >= ad - r2) { q2 = q2 * 2 + 1; r2 = r2 * 2 - ad; }
            else { q2 *= 2; r2 *= 2; }
            delta = ad - r2;
        } while (q1 < delta || (q1 == delta && r1 == 0));

        var m = unchecked((long)(q2 + 1));
        if (d < 0) m = unchecked(-m);
        var addSub = 0;
        if (d > 0 && m < 0) addSub = 1;
        else if (d < 0 && m > 0) addSub = -1;
        return (m, p - 64, addSub);
    }

    private static (ulong Magic, int Shift, bool AddOverflow) ComputeUnsignedMagic64(ulong d)
    {
        var addOverflow = false;
        var two64 = (UInt128)1 << 64;
        var nc = (ulong)(two64 - (two64 % d) - 1);
        var p = 63;
        var q1 = (1UL << 63) / nc;
        var r1 = (1UL << 63) - q1 * nc;
        var q2 = ((1UL << 63) - 1) / d;
        var r2 = ((1UL << 63) - 1) - q2 * d;
        ulong delta;
        do
        {
            p++;
            if (r1 >= nc - r1) { q1 = q1 * 2 + 1; r1 = r1 * 2 - nc; }
            else { q1 *= 2; r1 *= 2; }
            if (r2 + 1 >= d - r2)
            {
                if (q2 >= (1UL << 63) - 1) addOverflow = true;
                q2 = q2 * 2 + 1; r2 = r2 * 2 + 1 - d;
            }
            else
            {
                if (q2 >= (1UL << 63)) addOverflow = true;
                q2 *= 2; r2 = r2 * 2 + 1;
            }
            delta = d - 1 - r2;
        } while (p < 128 && (q1 < delta || (q1 == delta && r1 == 0)));
        return (q2 + 1, p - 64, addOverflow);
    }

    [Theory]
    [InlineData(3)]
    [InlineData(5)]
    [InlineData(7)]
    [InlineData(10)]
    [InlineData(100)]
    [InlineData(1000)]
    [InlineData(-3)]
    [InlineData(-7)]
    [InlineData(-10)]
    public void ConstantDivisions_Signed32_FoldsExactAssembledImul(int d)
    {
        var prev = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (_, f, regs, _, _, _, arith, ctx, method) = NewLifter();
            var (magic, shift, addSub) = ComputeSignedMagic32(d);
            var x = new ArgExpr(method.Parameters[1], f.Int32);
            regs.Set(Register.ECX, x);

            var ins = Assemble(64, a =>
            {
                a.mov(eax, magic);
                a.imul(ecx);
                if (addSub == 1) a.add(edx, ecx);
                else if (addSub == -1) a.sub(edx, ecx);
                if (shift > 0) a.sar(edx, (byte)shift);
                a.mov(eax, edx);
                a.shr(eax, 31);
                a.add(edx, eax);
            });
            foreach (var i in ins) Assert.True(arith.Translate(ctx, i));

            var div = Assert.IsType<BinaryExpr>(regs.Get(Register.EDX));
            Assert.Equal(CilCode.Div, div.Op.Code);
            Assert.Same(x, div.Left);
            Assert.Equal(d, Assert.IsType<ConstExpr>(div.Right).Value);
        }
        finally { ArgumentLocations.Abi = prev; }
    }

    [Theory]
    [InlineData(3u)]
    [InlineData(5u)]
    [InlineData(7u)]
    [InlineData(10u)]
    [InlineData(100u)]
    [InlineData(1000u)]
    public void ConstantDivisions_Unsigned32_FoldsExactAssembledMul(uint d)
    {
        var prev = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (_, f, regs, _, _, _, arith, ctx, method) = NewLifter();
            var (magic, shift, addOv) = ComputeUnsignedMagic32(d);
            var x = new ArgExpr(method.Parameters[1], f.UInt32);
            regs.Set(Register.ECX, x);

            var ins = Assemble(64, a =>
            {
                a.mov(eax, magic);
                a.mul(ecx);
                if (addOv)
                {
                    a.sub(ecx, edx);
                    a.shr(ecx, 1);
                    a.add(edx, ecx);
                    if (shift > 1) a.shr(edx, (byte)(shift - 1));
                }
                else if (shift > 0)
                {
                    a.shr(edx, (byte)shift);
                }
            });
            foreach (var i in ins) Assert.True(arith.Translate(ctx, i));

            var div = Assert.IsType<BinaryExpr>(regs.Get(Register.EDX));
            Assert.Equal(CilCode.Div_Un, div.Op.Code);
            Assert.Same(x, div.Left);
            Assert.Equal(unchecked((int)d), Assert.IsType<ConstExpr>(div.Right).Value);
        }
        finally { ArgumentLocations.Abi = prev; }
    }

    [Theory]
    [InlineData(3L)]
    [InlineData(7L)]
    [InlineData(10L)]
    [InlineData(-7L)]
    public void ConstantDivisions_Signed64_FoldsExactMulHi(long d)
    {
        var prev = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (_, f, regs, _, _, _, arith, ctx, method) = NewLifter();
            var (magic, shift, addSub) = ComputeSignedMagic64(d);
            var x = new ArgExpr(method.Parameters[0], f.Int64);
            regs.Set(Register.RCX, x);

            var ins = Assemble(64, a =>
            {
                a.mov(rax, magic);
                a.imul(rcx);
                if (addSub == 1) a.add(rdx, rcx);
                else if (addSub == -1) a.sub(rdx, rcx);
                if (shift > 0) a.sar(rdx, (byte)shift);
                a.mov(rax, rdx);
                a.shr(rax, 63);
                a.add(rdx, rax);
            });
            foreach (var i in ins) Assert.True(arith.Translate(ctx, i));

            var div = Assert.IsType<BinaryExpr>(regs.Get(Register.RDX));
            Assert.Equal(CilCode.Div, div.Op.Code);
            Assert.Same(x, div.Left);
            Assert.Equal(d, Assert.IsType<ConstExpr>(div.Right).Value);
        }
        finally { ArgumentLocations.Abi = prev; }
    }

    [Theory]
    [InlineData(3UL)]
    [InlineData(7UL)]
    [InlineData(10UL)]
    public void ConstantDivisions_Unsigned64_FoldsExactMulHi(ulong d)
    {
        var prev = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (_, f, regs, _, _, _, arith, ctx, method) = NewLifter();
            var (magic, shift, addOv) = ComputeUnsignedMagic64(d);
            var x = new ArgExpr(method.Parameters[0], f.UInt64);
            regs.Set(Register.RCX, x);

            var ins = Assemble(64, a =>
            {
                a.mov(rax, unchecked((long)magic));
                a.mul(rcx);
                if (addOv)
                {
                    a.sub(rcx, rdx);
                    a.shr(rcx, 1);
                    a.add(rdx, rcx);
                    if (shift > 1) a.shr(rdx, (byte)(shift - 1));
                }
                else if (shift > 0)
                {
                    a.shr(rdx, (byte)shift);
                }
            });
            foreach (var i in ins) Assert.True(arith.Translate(ctx, i));

            var div = Assert.IsType<BinaryExpr>(regs.Get(Register.RDX));
            Assert.Equal(CilCode.Div_Un, div.Op.Code);
            Assert.Same(x, div.Left);
            Assert.Equal(unchecked((long)d), Assert.IsType<ConstExpr>(div.Right).Value);
        }
        finally { ArgumentLocations.Abi = prev; }
    }

    [Fact]
    public void ConstantDivisions_SignedPow2_AndPairedRemainder_IncludingLeaScaled10()
    {
        var prev = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (_, f, regs, _, _, _, arith, ctx, method) = NewLifter();
            var x = new ArgExpr(method.Parameters[1], f.Int32);

            // Signed / 8 via (x + ((x >> 31) & 7)) >> 3
            var sign = new BinaryExpr(CilOpCodes.Shr, x, new ConstExpr(31, ValueKind.I4), ValueKind.I4);
            var bias = new BinaryExpr(CilOpCodes.And, sign, new ConstExpr(7, ValueKind.I4), ValueKind.I4);
            var pow2 = new BinaryExpr(CilOpCodes.Shr, new BinaryExpr(CilOpCodes.Add, x, bias, ValueKind.I4), new ConstExpr(3, ValueKind.I4), ValueKind.I4);
            var foldedPow2 = Assert.IsType<BinaryExpr>(ConstantDivisions.TryFold(pow2, f));
            Assert.Equal(CilCode.Div, foldedPow2.Op.Code);
            Assert.Equal(8, Assert.IsType<ConstExpr>(foldedPow2.Right).Value);

            // Paired remainder: x - ((q + (q << 2)) << 1) where q = x / 10 -> x % 10
            var q10 = new BinaryExpr(CilOpCodes.Div, x, new ConstExpr(10, ValueKind.I4), ValueKind.I4);
            var times5 = new BinaryExpr(CilOpCodes.Add, q10, new BinaryExpr(CilOpCodes.Shl, q10, new ConstExpr(2, ValueKind.I4), ValueKind.I4), ValueKind.I4);
            var times10 = new BinaryExpr(CilOpCodes.Shl, times5, new ConstExpr(1, ValueKind.I4), ValueKind.I4);
            var rem10 = new BinaryExpr(CilOpCodes.Sub, x, times10, ValueKind.I4);
            var foldedRem = Assert.IsType<BinaryExpr>(ConstantDivisions.TryFold(rem10, f));
            Assert.Equal(CilCode.Rem, foldedRem.Op.Code);
            Assert.Equal(10, Assert.IsType<ConstExpr>(foldedRem.Right).Value);

            // Paired remainder with direct mul: x - (x / 100) * 100 -> x % 100
            var q100 = new BinaryExpr(CilOpCodes.Div, x, new ConstExpr(100, ValueKind.I4), ValueKind.I4);
            var rem100 = new BinaryExpr(CilOpCodes.Sub, x, new BinaryExpr(CilOpCodes.Mul, q100, new ConstExpr(100, ValueKind.I4), ValueKind.I4), ValueKind.I4);
            var foldedRem100 = Assert.IsType<BinaryExpr>(ConstantDivisions.TryFold(rem100, f));
            Assert.Equal(CilCode.Rem, foldedRem100.Op.Code);
            Assert.Equal(100, Assert.IsType<ConstExpr>(foldedRem100.Right).Value);
            _ = regs; _ = arith; _ = ctx;
        }
        finally { ArgumentLocations.Abi = prev; }
    }

    [Fact]
    public void ConstantDivisions_DeclinesOffByOneMagicAndWrongShift()
    {
        var (magic10, shift10, addSub10) = ComputeSignedMagic32(10);
        Assert.True(ConstantDivisions.VerifySigned32(10, magic10, shift10, addSub10, addSignBit: true));
        Assert.False(ConstantDivisions.VerifySigned32(10, magic10 + 1, shift10, addSub10, addSignBit: true));
        Assert.False(ConstantDivisions.VerifySigned32(10, magic10 - 1, shift10, addSub10, addSignBit: true));
        Assert.False(ConstantDivisions.VerifySigned32(10, magic10, shift10 + 1, addSub10, addSignBit: true));

        var (um7, us7, ov7) = ComputeUnsignedMagic32(7u);
        Assert.True(ConstantDivisions.VerifyUnsigned32(7u, um7, us7, ov7));
        Assert.False(ConstantDivisions.VerifyUnsigned32(7u, um7 + 1u, us7, ov7));
        Assert.False(ConstantDivisions.VerifyUnsigned32(7u, um7 - 1u, us7, ov7));
        Assert.False(ConstantDivisions.VerifyUnsigned32(7u, um7, us7 + 1, ov7));
    }

    private sealed class EmptyImage(bool is32) : IBinaryImage
    {
        public string Path => is32 ? "empty32.dll" : "empty64.dll";
        public BinaryFormat Format => BinaryFormat.PE;
        public CpuArchitecture Architecture => is32 ? CpuArchitecture.X86 : CpuArchitecture.X64;
        public bool Is64Bit => !is32;
        public ulong ImageBase => is32 ? 0x10000000UL : 0x140000000UL;
        public IReadOnlyList<BinarySection> Sections => [];
        public ReadOnlyMemory<byte> Data => ReadOnlyMemory<byte>.Empty;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset) { fileOffset = 0; return false; }
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva) { rva = 0; return false; }
        public void Dispose() { }
    }
}
