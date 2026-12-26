using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic fixtures for the exactly-one-intrinsic near-flip mechanisms:
/// unreachable end-of-body marker suppression and the bounded framework
/// internal accessibility elimination. Ambiguous shapes must keep the
/// honest residue.
/// </summary>
public sealed class ExactlyOneNearFlipTests
{
    private static CilMethodBody Body(params CilInstruction[] instructions)
    {
        var body = new CilMethodBody();
        foreach (var instruction in instructions) body.Instructions.Add(instruction);
        return body;
    }

    [Fact]
    public void EndAfterThrowAndUnreachableLabel_IsUnreachable()
    {
        // if (x) return; throw ...; <trailing block label with no predecessor>
        var trailing = new CilInstruction(CilOpCodes.Nop);
        var body = Body(
            new CilInstruction(CilOpCodes.Ldc_I4_0),
            new CilInstruction(CilOpCodes.Brfalse, new CilInstructionLabel { Instruction = trailing }),
            new CilInstruction(CilOpCodes.Ret),
            new CilInstruction(CilOpCodes.Ldnull),
            new CilInstruction(CilOpCodes.Throw),
            trailing);
        // The branch targets the trailing label, so the end is reachable.
        Assert.True(CilEndReachability.IsEndReachable(body));

        var unreachable = Body(
            new CilInstruction(CilOpCodes.Ldnull),
            new CilInstruction(CilOpCodes.Throw),
            new CilInstruction(CilOpCodes.Nop));
        Assert.False(CilEndReachability.IsEndReachable(unreachable));
    }

    [Fact]
    public void FallthroughToEnd_IsReachable()
    {
        var body = Body(
            new CilInstruction(CilOpCodes.Ldc_I4_0),
            new CilInstruction(CilOpCodes.Pop),
            new CilInstruction(CilOpCodes.Nop));
        Assert.True(CilEndReachability.IsEndReachable(body));
    }

    [Fact]
    public void ConditionalBranchFallthroughToEnd_IsReachable()
    {
        var target = new CilInstruction(CilOpCodes.Ret);
        var body = Body(
            new CilInstruction(CilOpCodes.Ldc_I4_0),
            new CilInstruction(CilOpCodes.Brtrue, new CilInstructionLabel { Instruction = target }),
            new CilInstruction(CilOpCodes.Nop),
            target);
        // Layout end is ret; fallthrough reaches the nop then ret, not past it.
        Assert.False(CilEndReachability.IsEndReachable(body));

        var fallthroughEnd = Body(
            new CilInstruction(CilOpCodes.Ldc_I4_0),
            new CilInstruction(CilOpCodes.Brtrue, new CilInstructionLabel { Instruction = target }),
            new CilInstruction(CilOpCodes.Nop));
        Assert.True(CilEndReachability.IsEndReachable(fallthroughEnd));
    }

    [Fact]
    public void HandlerEntryMakesTrailingBlockReachable()
    {
        var handlerStart = new CilInstruction(CilOpCodes.Pop);
        var body = Body(
            new CilInstruction(CilOpCodes.Nop),
            new CilInstruction(CilOpCodes.Leave, new CilInstructionLabel
                { Instruction = new CilInstruction(CilOpCodes.Ret) }),
            handlerStart,
            new CilInstruction(CilOpCodes.Nop));
        body.ExceptionHandlers.Add(new CilExceptionHandler
        {
            HandlerType = CilExceptionHandlerType.Exception,
            TryStart = new CilInstructionLabel { Instruction = body.Instructions[0] },
            TryEnd = new CilInstructionLabel { Instruction = handlerStart },
            HandlerStart = new CilInstructionLabel { Instruction = handlerStart },
            HandlerEnd = new CilInstructionLabel { Instruction = body.Instructions[3] },
        });
        Assert.True(CilEndReachability.IsEndReachable(body));
    }

    [Fact]
    public void UnresolvedBranchTarget_DeclinesToReachable()
    {
        var body = Body(
            new CilInstruction(CilOpCodes.Br, new CilInstructionLabel()),
            new CilInstruction(CilOpCodes.Nop));
        Assert.True(CilEndReachability.IsEndReachable(body));
    }

    [Fact]
    public void FrameworkAndUserAssemblyNames_AreBounded()
    {
        Assert.True(IcfResolver.IsFrameworkAssemblyName("mscorlib.dll"));
        Assert.True(IcfResolver.IsFrameworkAssemblyName("System.dll"));
        Assert.True(IcfResolver.IsFrameworkAssemblyName("System.Core.dll"));
        Assert.True(IcfResolver.IsFrameworkAssemblyName("Microsoft.CSharp.dll"));
        Assert.False(IcfResolver.IsFrameworkAssemblyName("UnityEngine.CoreModule.dll"));
        Assert.False(IcfResolver.IsFrameworkAssemblyName("Assembly-CSharp.dll"));
        Assert.False(IcfResolver.IsFrameworkAssemblyName("Systematic.dll"));

        Assert.True(IcfResolver.IsUserAssemblyName("Assembly-CSharp.dll"));
        Assert.True(IcfResolver.IsUserAssemblyName("Assembly-CSharp-firstpass.dll"));
        Assert.False(IcfResolver.IsUserAssemblyName("UnityEngine.UI.dll"));
        Assert.False(IcfResolver.IsUserAssemblyName("System.dll"));
    }
}
