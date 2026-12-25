using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic fixtures: call-site rebinding for definition-proven generic
/// copies with no self-spec usage, and the hidden MethodInfo marker in an outgoing
/// stack slot. Both gates decline on any unproven or disagreeing evidence instead of
/// fabricating type arguments.
/// </summary>
public class GenericRebindingTests
{
    private static GenericSpecCopyMatcher.RebindSite Site(int spec, int offset = 0) => new(spec, offset);

    [Fact]
    public void Rebind_AllSitesAgreeOnOneSpec()
    {
        Assert.Equal(7, GenericSpecCopyMatcher.ChooseReboundSpec([Site(7), Site(7), Site(7)], addressTaken: false));
        Assert.Equal(7, GenericSpecCopyMatcher.ChooseReboundSpec([Site(7, 1)], addressTaken: false));
        // Both positions carrying the same spec does not contradict either offset.
        Assert.Equal(7, GenericSpecCopyMatcher.ChooseReboundSpec([Site(7, 2), Site(7, 1)], addressTaken: false));
    }

    [Fact]
    public void Rebind_DeclinesOnDisagreementOrUnprovenSite()
    {
        Assert.Null(GenericSpecCopyMatcher.ChooseReboundSpec([Site(7), Site(8)], addressTaken: false));
        Assert.Null(GenericSpecCopyMatcher.ChooseReboundSpec([Site(7), Site(-1)], addressTaken: false));
        Assert.Null(GenericSpecCopyMatcher.ChooseReboundSpec([], addressTaken: false));
        // Return-buffer offset must agree: one site plain, one shifted is not one shape.
        Assert.Null(GenericSpecCopyMatcher.ChooseReboundSpec([Site(7, 0), Site(7, 1)], addressTaken: false));
    }

    [Fact]
    public void Rebind_DeclinesWhenAddressTaken()
    {
        // An indirect caller could pass a different instantiation.
        Assert.Null(GenericSpecCopyMatcher.ChooseReboundSpec([Site(7), Site(7)], addressTaken: true));
    }

    [Fact]
    public void LabeledMarker_FindsFreshStackSlotMarkerAndDeclinesStale()
    {
        var mod = new ModuleDefinition("Iter12Synthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var regs = new RegisterTracker(new CilMethodBody(), mod.CorLibTypeFactory);
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var marker = new MarkerExpr(MarkerKind.MethodInfo, 11, "method",
                usage: new MetadataUsage(0, MetadataUsageKind.MethodRef, 11));
            // Position 5 lives at [rsp+0x28]; SlotKey(8*5) is that slot's key.
            regs.SetSlot(regs.SlotKey(8L * 5), marker, width: sizeof(long));
            Assert.True(CallDispatcher.TryFindLabeledMarker(regs, RuntimeHelperKind.Unknown,
                out var usage, out var markerPos, out _, out _));
            Assert.Equal(11, usage.Index);
            Assert.Equal(5, markerPos);

            // After a call boundary the slot may hold a previous call's marker.
            regs.ClobberVolatiles([Register.RAX]);
            Assert.False(CallDispatcher.TryFindLabeledMarker(regs, RuntimeHelperKind.Unknown,
                out _, out _, out _, out _));

            // A narrower store is not a pointer-sized marker slot.
            regs.SetSlot(regs.SlotKey(8L * 5), marker, width: sizeof(int));
            Assert.False(CallDispatcher.TryFindLabeledMarker(regs, RuntimeHelperKind.Unknown,
                out _, out _, out _, out _));

            // The first outgoing stack position is 4; position 8 is not scanned.
            regs.SetSlot(regs.SlotKey(8L * 4), marker, width: sizeof(long));
            Assert.True(CallDispatcher.TryFindLabeledMarker(regs, RuntimeHelperKind.Unknown,
                out _, out markerPos, out _, out _));
            Assert.Equal(4, markerPos);
            regs.ClearSlot(regs.SlotKey(8L * 4));
            regs.SetSlot(regs.SlotKey(8L * 8), marker, width: sizeof(long));
            Assert.False(CallDispatcher.TryFindLabeledMarker(regs, RuntimeHelperKind.Unknown,
                out _, out _, out _, out _));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }
}
