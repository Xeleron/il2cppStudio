using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Tests;

/// <summary>
/// A native receiver / by-reference pointer into an array's data
/// (<c>arr + dataOffset + i * sizeof(T)</c>) is the element address.
/// Only the exact data offset and an affine index whose coefficient is
/// exactly the element size prove it; neighbouring shapes decline.
/// </summary>
public sealed class ArrayElementAddressTests
{
    private static (MemoryResolver Mem, ModuleDefinition Module, LocalExpr Array, LocalExpr Index) Setup()
    {
        var module = new ModuleDefinition("ArrayElementAddress", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var mem = new MemoryResolver(null!, null!, null!, null!, null!, module, [], pointerSize: 8);
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, corlib);
        var array = new LocalExpr(regs.NewLocal(new SzArrayTypeSignature(corlib.Single)));
        var index = new LocalExpr(regs.NewLocal(corlib.Int32));
        return (mem, module, array, index);
    }

    private static BinaryExpr Add(Expr left, Expr right) =>
        new(CilOpCodes.Add, left, right, ValueKind.I8);

    private static BinaryExpr Mul(Expr left, long factor) =>
        new(CilOpCodes.Mul, left, new ConstExpr(factor, ValueKind.I8), ValueKind.I8);

    [Fact]
    public void ElementZeroAddress_Resolves()
    {
        var (mem, module, array, _) = Setup();
        var pointer = Add(array, new ConstExpr(0x20, ValueKind.I8));

        var resolved = mem.ResolveArrayElementAddress(pointer, module.CorLibTypeFactory.Single);

        var element = Assert.IsType<ArrayElementExpr>(Assert.IsType<AddressExpr>(resolved).Target);
        Assert.Same(array, element.Array);
        Assert.Equal(0, Assert.IsType<ConstExpr>(element.Index).Value);
    }

    [Fact]
    public void StrengthReducedIndexAddress_Resolves()
    {
        var (mem, module, array, index) = Setup();
        // arr + 0x20 + (i + i) * 2 == &arr[i] for a 4-byte element.
        var scaled = Mul(Add(index, index), 2);
        var pointer = Add(Add(array, new ConstExpr(0x20, ValueKind.I8)), scaled);

        var resolved = mem.ResolveArrayElementAddress(pointer, module.CorLibTypeFactory.Single);

        var element = Assert.IsType<ArrayElementExpr>(Assert.IsType<AddressExpr>(resolved).Target);
        Assert.Same(array, element.Array);
        Assert.Same(index, element.Index);
    }

    [Theory]
    [InlineData(0x18, 4)]   // length field, not the data
    [InlineData(0x20, 8)]   // coefficient is not the element size
    [InlineData(0x24, 4)]   // one element past the data offset
    public void NeighbouringShapes_Decline(long offset, long coefficient)
    {
        var (mem, module, array, index) = Setup();
        var pointer = Add(Add(array, new ConstExpr(offset, ValueKind.I8)), Mul(index, coefficient));

        Assert.Null(mem.ResolveArrayElementAddress(pointer, module.CorLibTypeFactory.Single));
    }

    [Fact]
    public void ElementTypeMismatch_Declines()
    {
        var (mem, module, array, _) = Setup();
        var pointer = Add(array, new ConstExpr(0x20, ValueKind.I8));

        Assert.Null(mem.ResolveArrayElementAddress(pointer, module.CorLibTypeFactory.Int32));
    }

    [Fact]
    public void TwoUnknownTerms_Decline()
    {
        var (mem, module, array, index) = Setup();
        var other = new LocalExpr(new CilLocalVariable(module.CorLibTypeFactory.Int32));
        var pointer = Add(Add(array, new ConstExpr(0x20, ValueKind.I8)), Add(Mul(index, 2), Mul(other, 2)));

        Assert.Null(mem.ResolveArrayElementAddress(pointer, module.CorLibTypeFactory.Single));
    }
}
