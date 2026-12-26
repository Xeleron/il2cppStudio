using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Tests;

/// <summary>
/// An inlined rank-2 element load (<c>[array + 0x20 + (i * GetLength(1) + j) * 8]</c>)
/// resolves to <c>array[i, j]</c> only when the multiplier is proven to be
/// this array's second-dimension length, loaded through its bounds pointer.
/// Constant or foreign multipliers decline: they do not prove the element.
/// </summary>
public sealed class Array2DInlineLoadTests
{
    private static (MemoryResolver Mem, ModuleDefinition Module, RegisterTracker Regs, LocalExpr Array, LocalExpr I, LocalExpr J) Setup()
    {
        var module = new ModuleDefinition("Array2DInlineLoad", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var mem = new MemoryResolver(null!, null!, null!, null!, null!, module, [], pointerSize: 8);
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, corlib);
        var array = new LocalExpr(regs.NewLocal(new ArrayTypeSignature(corlib.Object, 2)));
        var i = new LocalExpr(regs.NewLocal(corlib.Int32));
        var j = new LocalExpr(regs.NewLocal(corlib.Int32));
        return (mem, module, regs, array, i, j);
    }

    private static BinaryExpr Add(Expr left, Expr right) =>
        new(CilOpCodes.Add, left, right, ValueKind.I8);

    private static BinaryExpr Mul(Expr left, Expr right) =>
        new(CilOpCodes.Mul, left, right, ValueKind.I8);

    [Fact]
    public void BoundsAndDimensionLengths_Resolve()
    {
        var (mem, _, _, array, _, _) = Setup();

        var bounds = Assert.IsType<ArrayBoundsExpr>(mem.Load(array, null, 1, 0x10, 8));
        var len0 = Assert.IsType<ArrayDimensionLengthExpr>(mem.Load(bounds, null, 1, 0, 8));
        var len1 = Assert.IsType<ArrayDimensionLengthExpr>(mem.Load(bounds, null, 1, 0x10, 8));
        Assert.Equal(0, len0.Dimension);
        Assert.Equal(1, len1.Dimension);
        // Lower-bound lane is not a length.
        Assert.Null(mem.Load(bounds, null, 1, 0x08, 8));
    }

    [Fact]
    public void FlattenedIndexWithProvenMultiplier_Resolves()
    {
        var (mem, _, _, array, i, j) = Setup();
        var bounds = mem.Load(array, null, 1, 0x10, 8)!;
        var len1 = mem.Load(bounds, null, 1, 0x10, 8)!;
        var flat = Add(Mul(i, len1), j);

        var resolved = mem.Load(array, flat, 8, 0x20, 8);

        var element = Assert.IsType<Array2DElementExpr>(resolved);
        Assert.Same(array, element.Array);
        Assert.Same(i, element.Index0);
        Assert.Same(j, element.Index1);
    }

    [Fact]
    public void ConstantMultiplier_Declines()
    {
        var (mem, _, _, array, i, j) = Setup();
        var flat = Add(Mul(i, new ConstExpr(18, ValueKind.I8)), j);

        Assert.Null(mem.Load(array, flat, 8, 0x20, 8));
    }

    [Fact]
    public void ForeignArrayMultiplier_Declines()
    {
        var (mem, module, regs, array, i, j) = Setup();
        var other = new LocalExpr(regs.NewLocal(
            new ArrayTypeSignature(module.CorLibTypeFactory.Object, 2)));
        var bounds = mem.Load(other, null, 1, 0x10, 8)!;
        var foreignLen = mem.Load(bounds, null, 1, 0x10, 8)!;
        var flat = Add(Mul(i, foreignLen), j);

        Assert.Null(mem.Load(array, flat, 8, 0x20, 8));
    }

    [Fact]
    public void WrongDisplacementOrScale_Declines()
    {
        var (mem, _, _, array, i, j) = Setup();
        var bounds = mem.Load(array, null, 1, 0x10, 8)!;
        var len1 = mem.Load(bounds, null, 1, 0x10, 8)!;
        var flat = Add(Mul(i, len1), j);

        Assert.Null(mem.Load(array, flat, 8, 0x18, 8));
        Assert.Null(mem.Load(array, flat, 4, 0x20, 8));
    }
}
