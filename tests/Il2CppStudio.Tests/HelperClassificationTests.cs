using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;

namespace Il2CppStudio.Tests;

public class HelperClassificationTests
{
    [Theory]
    [InlineData(4, 10, 0.25, false)]   // minority feature never classifies, however loose the kind
    [InlineData(4, 10, 0.4, false)]
    [InlineData(5, 10, 0.25, true)]    // strict majority at many sites
    [InlineData(9, 10, 0.5, true)]
    [InlineData(3, 4, 0.25, false)]    // small samples need 80 %
    [InlineData(4, 5, 0.25, true)]
    [InlineData(1, 1, 0.25, false)]    // a single site is not evidence
    public void AgreesRequiresMajorityFeature(int agreeing, int sites, double loose, bool expected)
    {
        var stats = new CallSiteStats { Sites = sites };
        Assert.Equal(expected, RuntimeHelperMap.Agrees(agreeing, stats, loose));
    }
}

[Collection(TemplateBuildCollection.Name)]
public sealed class MarkerCallElisionTests(TemplateBuildFixture fx)
{
    [Fact]
    public void UnknownCallWithTypeInfoMarkerArgumentIsNotElided()
    {
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
        var ws = fx.Workspace;
        var sym = ws.Symbolizer!;
        var stubs = ws.Stubs;
        var stub = stubs.GetModule(0);
        var module = stub.Module;
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, module.CorLibTypeFactory);
        var slots = new StructSlotTable(regs);
        var mem = new MemoryResolver(ws.Metadata, sym.Model, sym.Registration, sym.Names, stubs, module,
            MemoryResolver.BuildTypeIndex(sym.Model));
        var binder = new StructBinder(regs, slots, mem);
        var emitter = new CallEmitter(ws.Metadata, sym.Registration, stubs, module, mem, regs, slots, binder);
        var dispatcher = new CallDispatcher(sym, emitter, regs, ws.Sink,
            _ => new DiagnosticLocation(), helpers: null, helperMap: ws.RuntimeHelpers);

        // First argument is a TypeInfo marker: the shape of an allocation call. The target is an
        // unknown native address, so nothing proves this is an initialization helper.
        regs.Set(Register.RCX, new MarkerExpr(MarkerKind.TypeInfo, 0, "Widget_TypeInfo"));
        var imageBase = sym.Registration.Reader.ImageBase;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader([0xE8, 0x00, 0x00, 0x00, 0x40]), imageBase);
        decoder.Decode(out var call);

        var ctx = new EmitContext(body.Instructions, module, stub.Intrinsics);
        dispatcher.Handle(ctx, call, (_, _) => null);

        Assert.Equal(0, dispatcher.Elided);
        Assert.True(dispatcher.Unresolved > 0);
        Assert.Contains(body.Instructions, i =>
            i.OpCode == CilOpCodes.Call && i.Operand?.ToString()?.Contains("CallNative") == true);
        // The marker must not flow onward as the call result.
        Assert.IsNotType<MarkerExpr>(regs.Get(Register.RAX));
        }
        finally { ArgumentLocations.Abi = prevAbi; }
    }
}
