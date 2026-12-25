using System.Buffers.Binary;
using System.Text;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting.Runtime;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic wrappers with an inlined P/Invoke lazy-resolve cache probe for a generic declaration
/// (<c>NativeLib.ComputeValue</c>). The proven shapes must plan elision of the whole probe block so
/// only wrapper work and the recovered call remain; each must-not-elide variant breaks exactly one
/// proof obligation from docs/reconstruction-rules.md and must decline with its reason code.
/// </summary>
public sealed class PInvokeProbeElisionTests
{
    private const ulong ImageBase = 0x10000000;
    private const int Resolver = 0x140, Module = 0x180, Entry = 0x1C0, Entry2 = 0x1E0;
    private const int Cell = 0x200, Cell2 = 0x208, OtherGlobal = 0x210;
    private static readonly PInvokeImport ComputeValue = new("NativeLib", "ComputeValue", 0, 2, false);
    private static readonly PInvokeImport GetWidgetCount = new("NativeLib", "GetWidgetCount", 0, 2, false);

    [Theory]
    [InlineData("call")]
    [InlineData("tail jump")]
    [InlineData("compare probe")]
    [InlineData("saved probe register")]
    [InlineData("frame base register")]
    public void ProvenProbeElidesWholeBlock(string shape)
    {
        var (insns, sites, reader) = Load(Wrapper(shape));
        using var _ = reader;
        var site = Assert.Single(sites);
        Assert.Equal(ComputeValue, site.Import);
        Assert.Equal(ImageBase + Cell, site.Cell);

        var plan = Plan(insns, sites);
        Assert.Empty(plan.Declines);
        Assert.Equal(1, plan.SitesElided);
        // Nothing of the probe remains: no cache-cell access and no resolver call among the kept
        // instructions, and the native call itself is kept for the recovered declaration.
        var kept = insns.Where((_, i) => !plan.Elided.Contains(i)).ToList();
        Assert.DoesNotContain(kept, ins => ins.IsIPRelativeMemoryOperand
            && ins.IPRelativeMemoryAddress == ImageBase + Cell && ins.IP != site.CallVa);
        Assert.DoesNotContain(kept, ins => ins.FlowControl == FlowControl.Call
            && ins.Op0Kind == OpKind.NearBranch64 && ins.NearBranchTarget == ImageBase + Resolver);
        Assert.Contains(kept, ins => ins.IP == site.CallVa);
    }

    [Fact]
    public void TwoProvenProbesInOneWrapperBothElide()
    {
        var (insns, sites, reader) = Load(Wrapper("two sites"));
        using var _ = reader;
        Assert.Equal(2, sites.Count);
        var plan = Plan(insns, sites);
        Assert.Empty(plan.Declines);
        Assert.Equal(2, plan.SitesElided);
        var kept = insns.Where((_, i) => !plan.Elided.Contains(i)).ToList();
        Assert.DoesNotContain(kept, ins => ins.FlowControl == FlowControl.Call
            && ins.Op0Kind == OpKind.NearBranch64 && ins.NearBranchTarget == ImageBase + Resolver);
    }

    [Theory]
    [InlineData("cell read elsewhere", "CachedCellUsedElsewhere")]
    [InlineData("extra store in arm", "ExtraSideEffectInProbeBlock")]
    [InlineData("extra call in arm", "ExtraCallInProbeBlock")]
    [InlineData("call through other register", "CallTargetNotCachedPointer")]
    [InlineData("arm value live after join", "ArmValueLiveAfterProbe")]
    [InlineData("struct slot read after join", "FrameSlotReadAfterProbe")]
    [InlineData("pointer passed as argument", "CachedPointerUsedElsewhere")]
    public void UnprovenProbeDeclinesVisibly(string shape, string reason)
    {
        var (insns, sites, reader) = Load(Wrapper(shape));
        using var _ = reader;
        if (shape == "extra call in arm")
        {
            // The site finder itself rejects a copy with another call in the arm, so no site is
            // reported in production; construct one to pin the planner's own obligation.
            Assert.Empty(sites);
            var resolverSite = insns.First(ins => ins.FlowControl == FlowControl.Call
                && ins.Op0Kind == OpKind.NearBranch64 && ins.NearBranchTarget == ImageBase + Resolver).IP;
            var callVa = insns.First(ins => ins.Mnemonic == Mnemonic.Call
                && ins.Op0Kind == OpKind.Register).IP;
            sites = [new(ImageBase + Resolver, resolverSite, callVa, ComputeValue, ImageBase + Cell)];
        }
        var site = Assert.Single(sites);
        var plan = Plan(insns, sites);
        Assert.Equal(0, plan.SitesElided);
        Assert.Empty(plan.Elided);
        var decline = Assert.Single(plan.Declines);
        Assert.Equal(reason, decline.Reason.ToString());
        Assert.Equal(ComputeValue, decline.Import);
        Assert.Equal(ImageBase + Cell, decline.Cell);
        Assert.Equal(site.CallVa, decline.CallVa);
    }

    [Fact]
    public void OutOfLineResolveArmIsNotYetASite()
    {
        // Deferred shape (docs/reconstruction-rules.md): the cold arm ends in a jump back to the
        // join, so the site finder reports no inlined copy and the probe stays as residue.
        var (_, sites, reader) = Load(Wrapper("cold arm"));
        using var _ = reader;
        Assert.Empty(sites);
    }

    [Fact]
    public void NameThatMatchesNoDeclarationDeclines()
    {
        // The struct names ComputeValue; the only recovered declaration is GetWidgetCount, so the
        // name constant does not match any declaration the probe could serve.
        var (insns, sites, reader) = Load(Wrapper("call"));
        using var _ = reader;
        var plan = PInvokeProbeElision.Plan(insns, sites, ImageBase + Resolver,
            site => site.Import == GetWidgetCount ? (7, [Register.RCX]) : (-1, []));
        Assert.Equal(0, plan.SitesElided);
        Assert.Equal("DeclarationNotRecovered",
            Assert.Single(plan.Declines).Reason.ToString());
    }

    [Fact]
    public void AmbiguousDeclarationDeclines()
    {
        var (insns, sites, reader) = Load(Wrapper("call"));
        using var _ = reader;
        var plan = PInvokeProbeElision.Plan(insns, sites, ImageBase + Resolver,
            _ => (-2, []));
        Assert.Equal(0, plan.SitesElided);
        Assert.Equal("AmbiguousDeclaration",
            Assert.Single(plan.Declines).Reason.ToString());
    }

    [Fact]
    public void UnidentifiedResolverDeclines()
    {
        var (insns, sites, reader) = Load(Wrapper("call"));
        using var _ = reader;
        var plan = PInvokeProbeElision.Plan(insns, sites, ImageBase + Resolver + 0x40,
            _ => (7, [Register.RCX]));
        Assert.Equal(0, plan.SitesElided);
        Assert.Equal("ResolverIdentityNotProven",
            Assert.Single(plan.Declines).Reason.ToString());
    }

    private static PInvokeProbePlan Plan(List<Instruction> insns,
        List<PInvokeStubReader.InlinedSite> sites) =>
        PInvokeProbeElision.Plan(insns, sites, ImageBase + Resolver,
            site => site.Import == ComputeValue || site.Import == GetWidgetCount ? (7, [Register.RCX]) : (-1, []));

    private static (List<Instruction> Insns, List<PInvokeStubReader.InlinedSite> Sites, TestImage Image)
        Load(byte[] data)
    {
        var image = new TestImage(data);
        var reader = new VirtualReader(image);
        var codeLength = data.AsSpan().IndexOf((byte)0xCC) is var pad && pad > 0 ? pad : Resolver;
        var decoder = Iced.Intel.Decoder.Create(64, new ByteArrayCodeReader(data[..codeLength]), ImageBase);
        var insns = new List<Instruction>();
        while (decoder.IP < ImageBase + (ulong)codeLength)
        {
            decoder.Decode(out var ins);
            insns.Add(ins);
        }
        return (insns, PInvokeStubReader.FindInlined(reader, insns, null), image);
    }

    /// <summary>Builds a wrapper body. Common shape: save the argument, probe the cache cell, build
    /// the PInvokeArguments on the stack, resolve, cache, then call through the pointer.</summary>
    private static byte[] Wrapper(string shape)
    {
        var code = new List<byte>();
        var labels = new Dictionary<string, int>();
        var fixups = new List<(int At, string Label)>();
        void Emit(string bytes) => code.AddRange(Convert.FromHexString(bytes));
        void Relative(string bytes, int target)
        {
            Emit(bytes);
            Span<byte> offset = stackalloc byte[4];
            BinaryPrimitives.WriteInt32LittleEndian(offset, target - code.Count - 4);
            code.AddRange(offset);
        }
        void Branch(string bytes, string label)
        {
            Emit(bytes);
            fixups.Add((code.Count, label));
            code.Add(0);
        }
        void Label(string name) => labels[name] = code.Count;
        void BuildStruct(int entry, int entryLength)
        {
            if (shape == "frame base register")
            {
                // Struct addressed through the prologue's rsp copy: [r11-38h] is [rsp+20h] here.
                Relative("488D05", Module);                   // lea rax, [rip+Module]
                Emit("49C743D009000000");                      // mov qword [r11-30h], 9
                Emit("498943C8");                              // mov [r11-38h], rax
                Emit("498D4BC8");                              // lea rcx, [r11-38h]
                Relative("488D05", entry);                     // lea rax, [rip+Entry]
                Emit($"49C743E0{entryLength:X2}000000");       // mov qword [r11-20h], entry length
                Emit("498943D8");                              // mov [r11-28h], rax
                Emit("33C0");                                  // xor eax, eax
                Emit("89442440");                              // mov [rsp+40h], eax
                Emit("8844244C");                              // mov [rsp+4Ch], al
                Emit("48C744244402000000");                    // mov qword [rsp+44h], 2
                return;
            }
            Relative("488D05", Module);                       // lea rax, [rip+Module]
            Emit("48C744242809000000");                        // mov qword [rsp+28h], 9 (module length)
            Emit("4889442420");                                // mov [rsp+20h], rax
            Emit("488D4C2420");                                // lea rcx, [rsp+20h]
            Relative("488D05", entry);                         // lea rax, [rip+Entry]
            Emit($"48C7442438{entryLength:X2}000000");         // mov qword [rsp+38h], entry length
            Emit("4889442430");                                // mov [rsp+30h], rax
            Emit("33C0");                                      // xor eax, eax
            Emit("89442440");                                  // mov [rsp+40h], eax
            Emit("8844244C");                                  // mov [rsp+4Ch], al
            Emit("48C744244402000000");                        // mov qword [rsp+44h], 2
        }
        void ProbeAndResolve(string joinLabel, int cell, int entry, int entryLength, string variant = "")
        {
            if (shape == "compare probe")
            {
                Relative("48833D", cell - 1); Emit("00");      // cmp qword [rip+Cell], 0
            }
            else if (shape == "saved probe register")
            {
                Relative("488B3D", cell);                      // mov rdi, [rip+Cell]
                Emit("4885FF");                                // test rdi, rdi
            }
            else
            {
                Relative("488B05", cell);                      // mov rax, [rip+Cell]
                Emit("4885C0");                                // test rax, rax
            }
            Branch(shape == "cold arm" ? "74" : "75", shape == "cold arm" ? "cold" : joinLabel);
            if (shape == "cold arm")
            {
                // Hot path: reload the argument and call; the resolve arm sits after the return.
                Emit("8BCB");                                  // mov ecx, ebx
                Emit("FFD0");                                  // call rax
                Emit("4883C4505BC3");                          // add rsp, 50h; pop rbx; ret
                Label("cold");
            }
            BuildStruct(entry, entryLength);
            if (variant == "extra store") Relative("488905", OtherGlobal); // mov [rip+Other], rax
            if (variant == "arm value") Emit("BA07000000");    // mov edx, 7
            if (variant == "extra call") Relative("E8", Resolver + 0x20); // call Helper (in arm)
            Relative("E8", Resolver);                          // call Resolver
            if (shape == "saved probe register") Emit("488BF8"); // mov rdi, rax
            Relative("488905", cell);                          // mov [rip+Cell], rax
            if (shape == "cold arm") Branch("EB", "join");
            Label(joinLabel);
        }

        if (shape == "frame base register") Emit("4989E3");    // mov r11, rsp
        Emit(shape == "saved probe register" ? "53574883EC50" : "534883EC50"); // push rbx [; push rdi]; sub rsp, 50h
        Emit("8BD9");                                          // mov ebx, ecx
        if (shape == "call through other register") Emit("4C8BD3"); // mov r10, rbx
        ProbeAndResolve("join", Cell, Entry, 12, shape switch
        {
            "extra store in arm" => "extra store",
            "extra call in arm" => "extra call",
            "arm value live after join" => "arm value",
            _ => "",
        });
        if (shape == "cold arm")
        {
            // Join after the cold arm's jump back.
            Emit("8BCB");                                      // mov ecx, ebx
            Emit("FFD0");                                      // call rax
            Emit("4883C4505BC3");
        }
        else if (shape == "two sites")
        {
            Emit("8BCB");                                      // mov ecx, ebx
            Emit("FFD0");                                      // call rax
            Emit("8BD8");                                      // mov ebx, eax
            ProbeAndResolve("join2", Cell2, Entry2, 14);
            Emit("8BCB");
            Emit("FFD0");
            Emit("4883C4505BC3");
        }
        else
        {
            if (shape == "pointer passed as argument") Emit("488BC8"); // mov rcx, rax
            else Emit("8BCB");                                 // mov ecx, ebx
            if (shape == "arm value live after join") Emit("8BCA"); // mov ecx, edx
            if (shape == "struct slot read after join") Emit("488B4C2430"); // mov rcx, [rsp+30h]
            if (shape == "compare probe") Relative("FF15", Cell); // call qword [rip+Cell]
            else if (shape == "call through other register") Emit("41FFD2"); // call r10
            else if (shape == "saved probe register") Emit("488BC7FFD0"); // mov rax, rdi; call rax
            else if (shape == "tail jump")
            {
                Emit("4883C4505B");                            // add rsp, 50h; pop rbx
                Emit("48FFE0");                                // jmp rax
            }
            else Emit("FFD0");                                 // call rax
            if (shape != "tail jump")
            {
                if (shape == "cell read elsewhere") Relative("488B0D", Cell); // mov rcx, [rip+Cell]
                Emit(shape == "saved probe register" ? "4883C4505F5BC3" : "4883C4505BC3");
            }
        }
        foreach (var (at, label) in fixups)
            code[at] = unchecked((byte)(labels[label] - at - 1));

        var data = new byte[0x220];
        Array.Fill(data, (byte)0xCC);
        code.CopyTo(data);
        Encoding.Unicode.GetBytes("NativeLib\0").CopyTo(data, Module);
        Encoding.ASCII.GetBytes("ComputeValue\0").CopyTo(data, Entry);
        Encoding.ASCII.GetBytes("GetWidgetCount\0").CopyTo(data, Entry2);
        return data;
    }

    private sealed class TestImage(byte[] data) : IBinaryImage, IDisposable
    {
        private readonly BinarySection[] _sections =
        [
            new(".text", 0, 0x180, 0, 0x180, true, false, true),
            new(".rdata", 0x180, 0x80, 0x180, 0x80, false, false, true),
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
