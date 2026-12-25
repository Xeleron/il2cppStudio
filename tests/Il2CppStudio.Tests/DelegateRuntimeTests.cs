using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Tests;

/// <summary>
/// Delegate runtime-implemented members (constructor, Invoke, Begin/End) are
/// declarations by definition; the exact signature proof must accept only the
/// runtime shapes on a MulticastDelegate subclass and decline everything else.
/// </summary>
public sealed class DelegateRuntimeTests
{
    private static (ModuleDefinition Module, TypeDefinition Delegate) Fixture(string baseName = "MulticastDelegate")
    {
        var module = new ModuleDefinition("Synthetic.dll");
        var f = module.CorLibTypeFactory;
        var baseType = new TypeReference(module, f.CorLibScope, "System", baseName);
        var type = new TypeDefinition("Synthetic", "Handler",
            TypeAttributes.Public | TypeAttributes.Sealed) { BaseType = baseType };
        module.TopLevelTypes.Add(type);
        return (module, type);
    }

    private static MethodDefinition Add(TypeDefinition type, string name, TypeSignature ret,
        params TypeSignature[] parameters)
    {
        var method = new MethodDefinition(name,
            MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.HideBySig,
            MethodSignature.CreateInstance(ret, parameters));
        type.Methods.Add(method);
        return method;
    }

    [Fact]
    public void RuntimeShapesAreDeclarations()
    {
        var (module, type) = Fixture();
        var f = module.CorLibTypeFactory;
        var asyncResult = new TypeReference(module, f.CorLibScope, "System", "IAsyncResult").ToTypeSignature(false);
        var callback = new TypeReference(module, f.CorLibScope, "System", "AsyncCallback").ToTypeSignature(false);
        Assert.True(StubAssemblyBuilder.IsDelegateRuntimeMethod(
            Add(type, ".ctor", f.Void, f.Object, f.IntPtr)));
        Assert.True(StubAssemblyBuilder.IsDelegateRuntimeMethod(
            Add(type, "Invoke", f.Int32, f.String)));
        Assert.True(StubAssemblyBuilder.IsDelegateRuntimeMethod(
            Add(type, "BeginInvoke", asyncResult, f.String, callback, f.Object)));
        Assert.True(StubAssemblyBuilder.IsDelegateRuntimeMethod(
            Add(type, "EndInvoke", f.Int32, asyncResult)));
    }

    [Fact]
    public void DeviatingShapesDecline()
    {
        var (module, type) = Fixture();
        var f = module.CorLibTypeFactory;
        // Wrong constructor signature, Begin without the callback pair, End
        // without the async result, and an unrelated member all decline.
        Assert.False(StubAssemblyBuilder.IsDelegateRuntimeMethod(
            Add(type, ".ctor", f.Void, f.Object)));
        Assert.False(StubAssemblyBuilder.IsDelegateRuntimeMethod(
            Add(type, "BeginInvoke", f.Object, f.String)));
        Assert.False(StubAssemblyBuilder.IsDelegateRuntimeMethod(
            Add(type, "EndInvoke", f.Void, f.Object)));
        Assert.False(StubAssemblyBuilder.IsDelegateRuntimeMethod(
            Add(type, "Compute", f.Int32)));
        Assert.False(StubAssemblyBuilder.IsDelegateRuntimeMethod(null));
    }

    [Fact]
    public void GenericDelegateArityMustMatchType()
    {
        var (module, type) = Fixture();
        var f = module.CorLibTypeFactory;
        type.GenericParameters.Add(new GenericParameter("T"));
        var invoke = Add(type, "Invoke", f.Void, f.Object);
        invoke.GenericParameters.Add(new GenericParameter("T"));
        Assert.True(StubAssemblyBuilder.IsDelegateRuntimeMethod(invoke));
        invoke.GenericParameters.Add(new GenericParameter("U"));
        Assert.False(StubAssemblyBuilder.IsDelegateRuntimeMethod(invoke));
    }

    [Fact]
    public void NonDelegateAndStaticDecline()
    {
        var (module, type) = Fixture("Object");
        var f = module.CorLibTypeFactory;
        Assert.False(StubAssemblyBuilder.IsDelegateRuntimeMethod(
            Add(type, "Invoke", f.Void)));

        var (module2, delegateType) = Fixture();
        var f2 = module2.CorLibTypeFactory;
        var staticInvoke = new MethodDefinition("Invoke",
            MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(f2.Void));
        delegateType.Methods.Add(staticInvoke);
        Assert.False(StubAssemblyBuilder.IsDelegateRuntimeMethod(staticInvoke));
    }
}
