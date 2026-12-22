using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Lifting;
using Xunit;

namespace Il2CppStudio.Tests;

public sealed class PointerCarrierTests
{
    [Theory]
    [InlineData("reported", true)]
    [InlineData("openLayout", true)]
    [InlineData("reversedUnion", true)]
    [InlineData("nonDefaultPacking", false)]
    [InlineData("wideWrapper", false)]
    [InlineData("nonzeroWrapperOffset", false)]
    [InlineData("sequentialPayload", false)]
    [InlineData("unknownPayloadSize", false)]
    [InlineData("unknownPointerOffset", false)]
    [InlineData("shortOverlay", false)]
    [InlineData("secondPointer", false)]
    [InlineData("wrongOwnerInstantiation", false)]
    [InlineData("byRefArgument", false)]
    [InlineData("narrowAbi", false)]
    public void ProjectsOnlyAnExactPointerSizedCarrier(string variant, bool expected)
    {
        var module = new ModuleDefinition("Fixture", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var valueType = new TypeReference(module, corlib.Object.Type.Scope, "System", "ValueType");
        var wrapper = new TypeDefinition("Fixture", "Wrapper`1", TypeAttributes.SequentialLayout, valueType);
        var payload = new TypeDefinition("Fixture", "Payload", TypeAttributes.ExplicitLayout, valueType);
        var receiver = new TypeDefinition("Fixture", "Receiver`1", TypeAttributes.SequentialLayout, valueType);
        var exactOwner = new GenericInstanceTypeSignature(receiver, true, [corlib.Int32]);
        var owner = variant == "wrongOwnerInstantiation" ? new GenericInstanceTypeSignature(receiver, true, [corlib.UInt32]) : exactOwner;
        var wrapperType = new GenericInstanceTypeSignature(wrapper, true, [exactOwner]);
        var payloadType = payload.ToTypeSignature(true);
        var pointerType = new PointerTypeSignature(corlib.Byte);
        TypeSignature overlayType = variant switch
        {
            "shortOverlay" => corlib.Int32,
            "secondPointer" => pointerType,
            _ => corlib.Int64,
        };
        var payloadField = new FieldDefinition("Storage", FieldAttributes.Public, payloadType);
        var pointerField = new FieldDefinition("Address", FieldAttributes.Public, pointerType);
        var overlayField = new FieldDefinition("Word", FieldAttributes.Public, overlayType);
        wrapper.Fields.Add(payloadField);
        payload.Fields.Add(pointerField);
        payload.Fields.Add(overlayField);
        TypeSignature parameterType = variant == "byRefArgument" ? new ByReferenceTypeSignature(wrapperType) : wrapperType;
        var caller = new MethodDefinition("Forward", MethodAttributes.Static, MethodSignature.CreateStatic(corlib.Void, [parameterType]));
        var argument = new ArgExpr(caller.Parameters[0], wrapperType);

        PointerCarrier.Field pointer = new(variant == "unknownPointerOffset" ? null : 0, pointerField, pointerType);
        PointerCarrier.Field overlay = new(0, overlayField, overlayType);
        var wrapperLayout = new PointerCarrier.Layout(TypeAttributes.SequentialLayout, variant != "nonDefaultPacking",
            variant == "wideWrapper" ? 16 : variant == "openLayout" ? 0 : 8,
            [new(variant == "openLayout" ? null : variant == "nonzeroWrapperOffset" ? 8 : 0, payloadField, payloadType)]);
        var payloadLayout = new PointerCarrier.Layout(variant == "sequentialPayload" ? TypeAttributes.SequentialLayout : TypeAttributes.ExplicitLayout,
            false, variant == "unknownPayloadSize" ? 0 : 8, variant == "reversedUnion" ? [overlay, pointer] : [pointer, overlay]);

        var projection = PointerCarrier.Project(argument, owner, variant == "narrowAbi" ? 4 : 8,
            type => ReferenceEquals(type, wrapperType) ? wrapperLayout : ReferenceEquals(type, payloadType) ? payloadLayout : null);
        if (!expected)
        {
            Assert.Null(projection);
            return;
        }

        var body = new CilMethodBody();
        Assert.IsType<FieldExpr>(projection).Emit(new EmitContext(body.Instructions, module, null!));
        Assert.Collection(body.Instructions,
            load => { Assert.Equal(CilOpCodes.Ldarg, load.OpCode); Assert.Same(argument.Parameter, load.Operand); },
            unwrap => { Assert.Equal(CilOpCodes.Ldfld, unwrap.OpCode); Assert.Same(payloadField, unwrap.Operand); },
            address => { Assert.Equal(CilOpCodes.Ldfld, address.OpCode); Assert.Same(pointerField, address.Operand); });
    }
}
