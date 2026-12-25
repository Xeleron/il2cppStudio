using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Tests;

public class InlinedConstructorTests
{
    private static (ModuleDefinition Module, CilMethodBody Body, RegisterTracker Regs, EmitContext Ctx) Setup()
    {
        var module = new ModuleDefinition("Synthetic");
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, module.CorLibTypeFactory);
        var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
        return (module, body, regs, ctx);
    }

    [Fact]
    public void InlinedConstructorWithStructParameterDoesNotInventDefaultArguments()
    {
        var (module, body, regs, ctx) = Setup();
        var corlib = module.CorLibTypeFactory;
        var gadget = new TypeDefinition("Demo", "Gadget", TypeAttributes.Public | TypeAttributes.Sealed,
            corlib.CorLibScope.CreateTypeReference("System", "ValueType"));
        var widget = new TypeDefinition("Demo", "Widget", TypeAttributes.Public | TypeAttributes.Class,
            corlib.Object.ToTypeDefOrRef());
        // The only constructor takes a struct parameter: recreating it would need an invented
        // argument, and a zero integer in its place would be invalid CIL.
        widget.Methods.Add(new MethodDefinition(".ctor",
            MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(corlib.Void, [corlib.Int32, gadget.ToTypeSignature(true)])));
        module.TopLevelTypes.Add(widget);
        module.TopLevelTypes.Add(gadget);

        var pending = new NewObjExpr(widget.ToTypeSignature(false), widget, regs);
        pending.Materialize(ctx);

        Assert.DoesNotContain(body.Instructions, i => i.OpCode == CilOpCodes.Newobj);
        Assert.DoesNotContain(body.Instructions, i => i.OpCode == CilOpCodes.Ldc_I4_0);
        Assert.Contains(body.Instructions, i =>
            i.OpCode == CilOpCodes.Call && i.Operand?.ToString()?.Contains("GetUninitializedObject") == true);
        Assert.Contains(body.Instructions, i => i.OpCode == CilOpCodes.Castclass);
    }

    [Fact]
    public void AllocationWithoutKnownConstructorMaterializesUninitialized()
    {
        var (module, body, regs, ctx) = Setup();
        var widgetRef = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("Demo", "Widget");

        var pending = new NewObjExpr(widgetRef.ToTypeSignature(false), null, regs);
        pending.Materialize(ctx);

        Assert.Contains(body.Instructions, i =>
            i.OpCode == CilOpCodes.Call && i.Operand?.ToString()?.Contains("GetUninitializedObject") == true);
        Assert.DoesNotContain(body.Instructions, i =>
            i.Operand?.ToString()?.Contains("Reinterpret") == true);
    }

    [Fact]
    public void StringAllocationStaysVisibleResidue()
    {
        var (module, body, regs, ctx) = Setup();

        var pending = new NewObjExpr(module.CorLibTypeFactory.String, null, regs);
        pending.Materialize(ctx);

        Assert.DoesNotContain(body.Instructions, i =>
            i.Operand?.ToString()?.Contains("GetUninitializedObject") == true);
        Assert.Contains(body.Instructions, i =>
            i.Operand?.ToString()?.Contains("Reinterpret") == true);
    }

    [Fact]
    public void MaterializeIntoDifferentTargetCopiesTheLocal()
    {
        var (module, body, regs, ctx) = Setup();
        var widgetRef = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("Demo", "Widget");
        var pending = new NewObjExpr(widgetRef.ToTypeSignature(false), null, regs);
        var first = pending.Materialize(ctx);
        var target = regs.NewLocal(widgetRef.ToTypeSignature(false));

        var second = pending.MaterializeInto(ctx, target);

        Assert.Same(target, second.Local);
        Assert.NotSame(first.Local, second.Local);
        Assert.Equal(CilOpCodes.Stloc, body.Instructions[^1].OpCode);
        Assert.Same(target, body.Instructions[^1].Operand);
    }
}
