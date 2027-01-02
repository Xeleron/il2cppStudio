using System.Buffers.Binary;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.IO;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Provenance;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Tests;

public sealed class InterfaceSlotRecoveryTests
{
    private const MethodAttributes PrivateSlot = MethodAttributes.Private | MethodAttributes.Final
        | MethodAttributes.Virtual | MethodAttributes.NewSlot;
    private const MethodAttributes PublicSlot = MethodAttributes.Public | MethodAttributes.Virtual
        | MethodAttributes.Final | MethodAttributes.NewSlot;

    // Two bodies and one interface declaration. The contract's slot zero
    // dispatches through class slot two, never to its slot-zero lookalike.
    private static void WithStub(string mode, Action<StubAssemblyBuilder, TypeDefinition> verify)
    {
        var version = new MetadataVersion(31);
        var sink = NullDiagnosticSink.Instance;
        var generic = mode is "current" or "existing-property" or "wrong-return" or "enumerator" or "missing-base";
        var conversion = mode is "op_Implicit" or "op_Explicit" or "unknown" or "ordinary";
        int ownerName = 0, ifaceName = 0, memberName = 0, bodyName = 0, propertyName = 0, ns = 0;
        var bytes = SyntheticWorkspaceFixture.MetadataBytes(version, 1, (tables, str) =>
        {
            ns = str("Synthetic");
            ownerName = str("Holder");
            ifaceName = str(mode == "implicit-generated" ? "IDisplayClassStore"
                : mode == "enumerator" ? "ISequence`1" : generic ? "ISource`1" : "IReset");
            memberName = str(generic ? mode == "enumerator" ? "GetEnumerator" : "get_Current" : "Clear");
            propertyName = str("Current");
            bodyName = str(mode.StartsWith("op_", StringComparison.Ordinal) ? mode : "X");
            tables["interfaces"] = BitConverter.GetBytes(3);
            tables["interfaceOffsets"] = [.. BitConverter.GetBytes(3), .. BitConverter.GetBytes(mode == "bad-offset" ? 3 : 2)];
            tables["vtableMethods"] = [.. BitConverter.GetBytes(0x60000001u), 0, 0, 0, 0,
                .. BitConverter.GetBytes(mode == "empty-slot" ? 0u : 0x60000003u)];
            if (mode == "existing-property")
                tables["properties"] = [.. tables["properties"], .. tables["properties"]];
            tables["genericContainers"] = new byte[16];
            tables["genericParameters"] = new byte[16];
        });
        using var md = GlobalMetadata.Load(VirtualFileBuffer.FromArray("metadata.dat", bytes), sink);
        md.TypeDefinitions[0] = md.TypeDefinitions[0] with
        {
            NameIndex = ownerName, NamespaceIndex = ns, FieldCount = 0, PropertyCount = 0, EventCount = 0,
            InterfacesCount = (ushort)(conversion || mode == "missing-base" ? 0 : 1),
            InterfaceOffsetsCount = (ushort)(conversion ? 0 : 1), VtableCount = 3,
        };
        md.TypeDefinitions[1] = md.TypeDefinitions[1] with
        {
            NameIndex = ifaceName, NamespaceIndex = ns, Flags = 0xA1, ByvalTypeIndex = -1,
            GenericContainerIndex = generic ? 0 : -1,
            PropertyCount = (ushort)(generic && mode != "enumerator" ? 1 : 0),
        };
        md.TypeDefinitions[2] = md.TypeDefinitions[2] with { ByvalTypeIndex = -1 };
        md.GenericContainers[0] = new(1, 1, 0, 0);
        md.GenericParameters[0] = new(0, bodyName, -1, 0, 0, 0);
        md.Properties[0] = md.Properties[0] with { NameIndex = propertyName, Get = 0 };
        md.Methods[0] = md.Methods[0] with { ParameterCount = 0, ReturnType = 0, Slot = 0, Flags = (ushort)PrivateSlot };
        md.Methods[1] = md.Methods[1] with
        {
            NameIndex = bodyName, Slot = 2, Flags = (ushort)(mode == "public" ? PublicSlot : PrivateSlot),
            ReturnType = generic ? mode == "wrong-return" ? 0 : 1 : 0,
        };
        md.Methods[2] = md.Methods[2] with
        {
            NameIndex = memberName, ReturnType = generic ? 4 : 0, Slot = 0,
            Flags = (ushort)(MethodAttributes.Public | MethodAttributes.Abstract | MethodAttributes.Virtual | MethodAttributes.NewSlot),
        };
        if (mode == "existing-property")
        {
            md.TypeDefinitions[0] = md.TypeDefinitions[0] with { PropertyStart = 1, PropertyCount = 1 };
            md.Properties[1] = md.Properties[1] with { NameIndex = bodyName, Get = 1, Token = 0x17000002 };
        }
        if (mode == "enumerator")
        {
            // The public method alone cannot implement the differently typed contract.
            md.Methods[0] = md.Methods[0] with { NameIndex = memberName, ReturnType = 0, Flags = (ushort)PublicSlot };
        }
        if (mode == "wrong-parameter")
            md.Methods[1] = md.Methods[1] with { ParameterStart = 0, ParameterCount = 1 };
        if (mode == "implicit-generated")
            md.Methods[2] = md.Methods[2] with { ReturnType = 3 };
        if (mode is "implicit-method" or "implicit-generated" or "implicit-wrong-return")
            md.Methods[1] = md.Methods[1] with
            {
                NameIndex = memberName, Flags = (ushort)PublicSlot,
                ReturnType = mode == "implicit-wrong-return" ? 1 : md.Methods[2].ReturnType,
            };
        if (mode == "reuse-slot")
            md.Methods[1] = md.Methods[1] with { Flags = (ushort)(PrivateSlot & ~MethodAttributes.NewSlot) };
        if (mode == "unresolved")
        {
            md.Methods[1] = md.Methods[1] with { ReturnType = 90 };
            md.Methods[2] = md.Methods[2] with { ReturnType = 91 };
        }
        if (conversion)
        {
            md.Parameters[0] = md.Parameters[0] with { TypeIndex = 2 };
            for (var i = 0; i < 2; i++)
                md.Methods[i] = md.Methods[i] with
                {
                    NameIndex = bodyName, ParameterCount = 1, ParameterStart = 0, ReturnType = i == 0 ? 1 : 3,
                    Slot = ushort.MaxValue, Flags = (ushort)(MethodAttributes.Public | MethodAttributes.Static
                        | (mode == "ordinary" ? 0 : MethodAttributes.SpecialName)),
                };
        }

        var kind = SyntheticWorkspaceFixture.BinaryKind.PeX64;
        var image = SyntheticWorkspaceFixture.BinaryBytes(kind, version, 1);
        if (!conversion)
        {
            var imageBase = SyntheticWorkspaceFixture.ImageBase(kind);
            void Word(int at, ulong value) => BinaryPrimitives.WriteUInt64LittleEndian(image.AsSpan(at), value);
            void Type(int at, Il2CppTypeEnum code, ulong data)
            {
                Word(at, data);
                Word(at + 8, (ulong)code << 16);
            }
            // The five-record table starts at DataRva + 0x100.
            var table = SyntheticWorkspaceFixture.DataRva + 0x100;
            int Record(int i) => (int)(BinaryPrimitives.ReadUInt64LittleEndian(image.AsSpan(table + 8 * i)) - imageBase);
            var storage = SyntheticWorkspaceFixture.DataRva + 0x1200;
            var va = imageBase + (ulong)storage;
            if (generic)
            {
                Type(Record(3), Il2CppTypeEnum.GenericInst, va);
                Type(Record(4), Il2CppTypeEnum.Var, 0);
                Word(storage, va + 32);
                Word(storage + 8, va + 48);
                Type(storage + 32, Il2CppTypeEnum.Class, 1);
                Word(storage + 48, 1);
                Word(storage + 56, va + 64);
                Word(storage + 64, imageBase + (ulong)Record(1));
            }
            else Type(Record(3), Il2CppTypeEnum.Class, 1);
        }
        using var pe = PeBinaryImage.Load("Synthetic.dll", image, sink);
        var reg = Il2CppRegistration.Load(pe, md, sink);
        var model = MetadataModel.Build(md, sink);
        var builder = new StubAssemblyBuilder(md, model, reg, new TypeNameService(md, model, reg), sink);
        var counter = mode switch
        {
            "op_Implicit" or "op_Explicit" => "return-overload:conversion",
            "ordinary" => "conversion:declined:signature",
            "unknown" => "conversion:declined:unknown-kind",
            "unresolved" => "interface:declined:unresolved-type",
            "wrong-parameter" or "wrong-return" or "implicit-wrong-return" => "interface:declined:signature",
            "reuse-slot" => "interface:declined:dispatch",
            "bad-offset" => "interface:declined:offset",
            "empty-slot" => "interface:declined:slot",
            "missing-base" => "interface:restored-base",
            "public" => "interface:implicit",
            "implicit-method" or "implicit-generated" => "interface:kept-implicit",
            _ => "interface:explicit",
        };
        long Hits() => ShapeCounters.Snapshot().FirstOrDefault(p => p.Key == "stub:" + counter).Value;
        var before = Hits();
        var module = builder.GetModule(0).Module;
        if (ShapeCounters.Enabled) Assert.True(Hits() > before, counter);
        verify(builder, module.TopLevelTypes.Single(t => t.Name == "Holder"));
    }

    private static SyntaxTree Render(StubAssemblyBuilder builder, Action<SyntaxTree, ITypeDefinition>? beforeFlattening = null)
    {
        using var stream = new MemoryStream(Assert.IsType<byte[]>(builder.Write(builder.GetModule(0))));
        using var pe = new PEFile("Synthetic.dll", stream);
        var settings = DecompilerService.CreateSettings();
        var ts = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"), settings);
        var owner = ts.MainModule.TypeDefinitions.Single(t => t.Name == "Holder");
        var tree = new CSharpDecompiler(ts, settings).Decompile([owner.MetadataToken]);
        CompileFixups.MarkReturnOverloads(tree, builder, 0);
        ExplicitImplementationFixer.Apply(tree);
        beforeFlattening?.Invoke(tree, owner);
        ExplicitInterfaceFlattening.Apply(tree);
        CompileFixups.ApplyLateCleanups(tree, ts);
        return tree;
    }

    [Theory]
    [InlineData("implicit-method", "void")]
    [InlineData("implicit-generated", "IDisplayClassStore")]
    [InlineData("implicit-wrong-return", "int")]
    public void PublicMethodKeepsItsConcreteNameAndRequiresAnExactSignature(string mode, string returnType) => WithStub(mode, (builder, td) =>
    {
        Assert.Empty(td.MethodImplementations);
        Assert.True(td.Methods[1].IsPublic);
        Assert.Equal("Clear", td.Methods[1].Name!.Value);
        Assert.Contains($"public {returnType} Clear", Render(builder).ToString());
    });

    private static void WithCallback(bool isPublic, Action<StubAssemblyBuilder, TypeDefinition> verify, string? missing = null)
    {
        var version = new MetadataVersion(31);
        var sink = NullDiagnosticSink.Instance;
        int owner = 0, iface = 0, ns = 0, system = 0, action = 0, property = 0, getter = 0, setter = 0;
        var bytes = SyntheticWorkspaceFixture.MetadataBytes(version, 1, (tables, str) =>
        {
            ns = str("Synthetic");
            owner = str("Holder");
            iface = str("IChannel");
            system = str("System");
            action = str("Action");
            property = str("Notify");
            getter = str("get_Notify");
            setter = str("set_Notify");
            tables["interfaces"] = BitConverter.GetBytes(3);
            tables["interfaceOffsets"] = [.. BitConverter.GetBytes(3), 0, 0, 0, 0];
            tables["vtableMethods"] = [.. BitConverter.GetBytes(0x60000001u), .. BitConverter.GetBytes(0x60000003u)];
            tables["methods"] = [.. tables["methods"], .. tables["methods"][^Il2CppMethodDefinition.SizeOf(version)..]];
            tables["parameters"] = [.. tables["parameters"], .. tables["parameters"]];
            tables["properties"] = [.. tables["properties"], .. tables["properties"]];
        });
        using var md = GlobalMetadata.Load(VirtualFileBuffer.FromArray("metadata.dat", bytes), sink);
        md.TypeDefinitions[0] = md.TypeDefinitions[0] with
        {
            NameIndex = owner, NamespaceIndex = ns, FieldCount = 0, EventCount = 0,
            InterfacesCount = 1, InterfaceOffsetsCount = 1, VtableCount = 2,
            PropertyCount = (ushort)(missing == "both" ? 0 : 1),
        };
        md.TypeDefinitions[1] = md.TypeDefinitions[1] with
        {
            NameIndex = iface, NamespaceIndex = ns, ByvalTypeIndex = 3, Flags = 0xA1,
            MethodCount = 2, PropertyStart = 1, PropertyCount = 1,
        };
        md.TypeDefinitions[2] = md.TypeDefinitions[2] with { NameIndex = action, NamespaceIndex = system, ByvalTypeIndex = 4 };
        for (var i = 0; i < 2; i++)
        {
            var flags = i == 0 ? (isPublic ? PublicSlot : PrivateSlot)
                : MethodAttributes.Public | MethodAttributes.Abstract | MethodAttributes.Virtual | MethodAttributes.NewSlot;
            flags |= MethodAttributes.SpecialName | MethodAttributes.HideBySig;
            md.Methods[2 * i] = md.Methods[2 * i] with
            {
                NameIndex = getter, Slot = 0, Flags = (ushort)flags, ReturnType = 4, ParameterCount = 0,
            };
            md.Methods[2 * i + 1] = md.Methods[2 * i + 1] with
            {
                NameIndex = setter, Slot = 1, Flags = (ushort)flags, ReturnType = 0, ParameterStart = i, ParameterCount = 1,
                Token = (uint)(0x06000002 + 2 * i),
            };
            md.Parameters[i] = md.Parameters[i] with { TypeIndex = 4, Token = (uint)(0x08000001 + i) };
            md.Properties[i] = md.Properties[i] with { NameIndex = property, Get = 0, Set = 1, Token = (uint)(0x17000001 + i) };
        }
        if (missing is "setter" or "wrong-signature") md.Properties[0] = md.Properties[0] with { Set = -1 };
        if (missing == "getter") md.Properties[0] = md.Properties[0] with { Get = -1 };
        if (missing == "wrong-signature") md.Parameters[0] = md.Parameters[0] with { TypeIndex = 1 };
        const SyntheticWorkspaceFixture.BinaryKind kind = SyntheticWorkspaceFixture.BinaryKind.PeX64;
        var image = SyntheticWorkspaceFixture.BinaryBytes(kind, version, 1);
        for (var i = 3; i <= 4; i++)
        {
            var entry = SyntheticWorkspaceFixture.DataRva + 0x100 + 8 * i;
            var record = (int)(BinaryPrimitives.ReadUInt64LittleEndian(image.AsSpan(entry)) - SyntheticWorkspaceFixture.ImageBase(kind));
            BinaryPrimitives.WriteUInt64LittleEndian(image.AsSpan(record), (ulong)(i - 2));
            BinaryPrimitives.WriteUInt64LittleEndian(image.AsSpan(record + 8), (ulong)Il2CppTypeEnum.Class << 16);
        }
        using var pe = PeBinaryImage.Load("Synthetic.dll", image, sink);
        var reg = Il2CppRegistration.Load(pe, md, sink);
        var model = MetadataModel.Build(md, sink);
        var builder = new StubAssemblyBuilder(md, model, reg, new TypeNameService(md, model, reg), sink);
        var counter = missing == "wrong-signature" ? "stub:interface:declined:missing-accessor"
            : missing is not null ? "stub:interface:paired-accessors"
            : isPublic ? "stub:interface:kept-implicit" : "stub:interface:explicit";
        long Hits() => ShapeCounters.Snapshot().FirstOrDefault(p => p.Key == counter).Value;
        var before = Hits();
        var module = builder.GetModule(0).Module;
        if (ShapeCounters.Enabled) Assert.True(Hits() >= before + (missing is null ? 2 : 1), counter);
        verify(builder, module.TopLevelTypes.Single(t => t.Name == "Holder"));
    }

    [Theory]
    [InlineData("getter")]
    [InlineData("setter")]
    [InlineData("both")]
    [InlineData("wrong-signature")]
    public void PartialExplicitPropertyNeedsBothDispatchSlots(string missing) => WithCallback(false, (builder, td) =>
    {
        var property = Assert.Single(td.Properties);
        Assert.Same(td.Methods[0], property.GetMethod);
        if (missing == "wrong-signature")
        {
            Assert.Null(property.SetMethod);
            Assert.Empty(td.MethodImplementations);
            return;
        }
        Assert.Same(td.Methods[1], property.SetMethod);
        Assert.Equal([property.GetMethod, property.SetMethod], td.MethodImplementations.Select(m => m.Body));
        var tree = Render(builder);
        var declaration = Assert.Single(tree.Descendants.OfType<PropertyDeclaration>());
        Assert.NotNull(declaration.PrivateImplementationType);
        Assert.NotNull(declaration.Getter);
        Assert.NotNull(declaration.Setter);
        var result = CompileGate.Check(new Dictionary<string, string>
        {
            ["Holder.cs"] = tree.ToString(),
            ["Contract.cs"] = "namespace Synthetic { public interface IChannel { System.Action Notify { get; set; } } }",
        }, langVersion: "9.0");
        Assert.True(result.Passed, string.Join("\n", result.Diagnostics.Append(tree.ToString())));
    }, missing);

    [Theory]
    [InlineData("setter")]
    [InlineData("getter")]
    [InlineData("both")]
    [InlineData("wrong-signature")]
    public void ImplicitAccessorsNeedReciprocalVerifiedSlots(string missing) => WithCallback(true, (builder, td) =>
    {
        var property = Assert.Single(td.Properties);
        Assert.Empty(td.MethodImplementations);
        Assert.Same(td.Methods[0], property.GetMethod);
        if (missing == "wrong-signature")
        {
            Assert.Null(property.SetMethod);
            return;
        }
        Assert.Same(td.Methods[1], property.SetMethod);
        var tree = Render(builder);
        var declaration = Assert.Single(tree.Descendants.OfType<PropertyDeclaration>());
        Assert.Null(declaration.PrivateImplementationType);
        Assert.NotNull(declaration.Setter);
        var result = CompileGate.Check(new Dictionary<string, string>
        {
            ["Holder.cs"] = tree.ToString(),
            ["Contract.cs"] = "namespace Synthetic { public interface IChannel { System.Action Notify { get; set; } } }",
        }, langVersion: "9.0");
        Assert.True(result.Passed, string.Join("\n", result.Diagnostics.Append(tree.ToString())));
    }, missing);

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void CallbackPropertyPreservesDispatchAndConcreteReadsCompile(bool isPublic) => WithCallback(isPublic, (builder, td) =>
    {
        var property = Assert.Single(td.Properties);
        Assert.Equal(isPublic, property.GetMethod!.IsPublic);
        Assert.Equal(isPublic, property.SetMethod!.IsPublic);
        if (isPublic)
        {
            Assert.Empty(td.MethodImplementations);
            Assert.Equal("Notify", property.Name!.Value);
        }
        else
        {
            Assert.Equal([property.GetMethod, property.SetMethod], td.MethodImplementations.Select(m => m.Body));
        }

        long Reads() => ShapeCounters.Snapshot().FirstOrDefault(p => p.Key == "explicit-interface:qualified-read").Value;
        var before = Reads();
        var tree = Render(builder, (syntax, owner) =>
        {
            var holder = syntax.Descendants.OfType<TypeDeclaration>().Single(t => t.Name == "Holder");
            var local = new IdentifierExpression("copy");
            local.AddAnnotation(new ResolveResult(owner));
            var captured = new MemberReferenceExpression(new ThisReferenceExpression(), "Source");
            captured.AddAnnotation(new ResolveResult(owner));
            static ExpressionStatement Invoke(Expression target) =>
                new(new InvocationExpression(new MemberReferenceExpression(target, "Notify")));
            holder.Members.Add(new MethodDeclaration
            {
                Name = "Dispatch", ReturnType = new PrimitiveType("void"),
                Body = new BlockStatement
                {
                    Statements =
                    {
                        new VariableDeclarationStatement(new SimpleType("Holder"), "copy", new ThisReferenceExpression()),
                        Invoke(new ThisReferenceExpression()),
                        Invoke(local),
                    },
                },
            });
            holder.Members.Add(new TypeDeclaration
            {
                Name = "Observer", Members =
                {
                    new FieldDeclaration { ReturnType = new SimpleType("Holder"), Variables = { new VariableInitializer("Source") } },
                    new MethodDeclaration
                    {
                        Name = "Dispatch", ReturnType = new PrimitiveType("void"),
                        Body = new BlockStatement { Statements = { Invoke(captured) } },
                    },
                },
            });
        });
        if (ShapeCounters.Enabled && !isPublic) Assert.True(Reads() >= before + 3);
        var declaration = Assert.Single(tree.Descendants.OfType<PropertyDeclaration>());
        Assert.Equal(isPublic, declaration.Modifiers.HasFlag(Modifiers.Public));
        Assert.Equal(isPublic, declaration.PrivateImplementationType is null);
        Assert.Equal(isPublic ? 0 : 3, tree.Descendants.OfType<CastExpression>().Count());
        var output = tree.ToString();
        if (isPublic) Assert.Contains("this.Notify", output);
        else Assert.Contains("IChannel.Notify", output);
        var result = CompileGate.Check(new Dictionary<string, string>
        {
            ["Holder.cs"] = output,
            ["Contract.cs"] = "namespace Synthetic { public interface IChannel { System.Action Notify { get; set; } } }",
        }, langVersion: "9.0");
        Assert.True(result.Passed, string.Join("\n", result.Diagnostics.Append(output)));
    });

    [Fact]
    public void ExplicitMethodCallThroughConcreteLocalQualifiesReceiver()
    {
        // The inlined builder driving a state machine calls the explicit
        // method through a concrete-typed local; only the receiver gains the
        // interface cast, and the declaration stays explicit.
        WithStub("explicit", (builder, _) =>
        {
            long Calls() => ShapeCounters.Snapshot()
                .FirstOrDefault(p => p.Key == "explicit-interface:qualified-call").Value;
            var before = Calls();
            var tree = Render(builder, (syntax, owner) =>
            {
                var holder = syntax.Descendants.OfType<TypeDeclaration>().Single(t => t.Name == "Holder");
                var local = new IdentifierExpression("machine");
                local.AddAnnotation(new ResolveResult(owner));
                holder.Members.Add(new MethodDeclaration
                {
                    Name = "Drive", ReturnType = new PrimitiveType("void"),
                    Body = new BlockStatement
                    {
                        Statements =
                        {
                            new VariableDeclarationStatement(new SimpleType("Holder"), "machine",
                                new ThisReferenceExpression()),
                            new ExpressionStatement(new InvocationExpression(
                                new MemberReferenceExpression(local, "Clear"))),
                        },
                    },
                });
            });
            if (ShapeCounters.Enabled) Assert.True(Calls() >= before + 1);
            var output = tree.ToString();
            Assert.Contains("IReset.Clear", output);
            Assert.Contains("((global::Synthetic.IReset)machine).Clear", output);
            var result = CompileGate.Check(new Dictionary<string, string>
            {
                ["Holder.cs"] = output,
                ["Contract.cs"] = "namespace Synthetic { public interface IReset { void Clear(); } }",
            }, langVersion: "9.0");
            Assert.True(result.Passed, string.Join("\n", result.Diagnostics.Append(output)));
        });
    }

    [Fact]
    public void ExplicitMethodOnStructFlattensSoConcreteLocalBindsWithoutBoxing()
    {
        // Casting a struct local to the interface would box a copy and lose
        // mutations, so the declaration flattens to an implicit
        // implementation instead: exactly one implemented interface
        // declares this signature, so dispatch is unchanged.
        WithStub("explicit", (builder, _) =>
        {
            long Flattened() => ShapeCounters.Snapshot()
                .FirstOrDefault(p => p.Key == "explicit-interface:flattened-struct").Value;
            var before = Flattened();
            var tree = Render(builder, (syntax, owner) =>
            {
                var holder = syntax.Descendants.OfType<TypeDeclaration>().Single(t => t.Name == "Holder");
                // The fixture has no ValueType base for ILSpy to derive
                // struct-ness from; a real struct export hands the
                // transform exactly this declaration shape.
                holder.ClassType = ClassType.Struct;
                var local = new IdentifierExpression("machine");
                local.AddAnnotation(new ResolveResult(owner));
                holder.Members.Add(new MethodDeclaration
                {
                    Name = "Drive", ReturnType = new PrimitiveType("void"),
                    Body = new BlockStatement
                    {
                        Statements =
                        {
                            new VariableDeclarationStatement(new SimpleType("Holder"), "machine",
                                new ObjectCreateExpression(new SimpleType("Holder"))),
                            new ExpressionStatement(new InvocationExpression(
                                new MemberReferenceExpression(local, "Clear"))),
                        },
                    },
                });
            });
            if (ShapeCounters.Enabled) Assert.True(Flattened() >= before + 1);
            var output = tree.ToString();
            Assert.True(output.Contains("public void Clear", StringComparison.Ordinal), output);
            Assert.DoesNotContain("IReset.Clear", output);
            Assert.Contains("machine.Clear", output);
            Assert.DoesNotContain("(global::Synthetic.IReset)machine", output);
            var result = CompileGate.Check(new Dictionary<string, string>
            {
                ["Holder.cs"] = output,
                ["Contract.cs"] = "namespace Synthetic { public interface IReset { void Clear(); } }",
            }, langVersion: "9.0");
            Assert.True(result.Passed, string.Join("\n", result.Diagnostics.Append(output)));
        });
    }

    [Fact]
    public void ExplicitPropertyOnStructFlattensSoConcreteLocalBindsWithoutBoxing()
    {
        WithCallback(false, (builder, _) =>
        {
            var tree = Render(builder, (syntax, _) =>
            {
                var holder = syntax.Descendants.OfType<TypeDeclaration>().Single(t => t.Name == "Holder");
                holder.ClassType = ClassType.Struct;
            });
            var output = tree.ToString();
            Assert.True(output.Contains("public System.Action Notify", StringComparison.Ordinal)
                || output.Contains("public Action Notify", StringComparison.Ordinal), output);
            Assert.DoesNotContain("IChannel.Notify", output);
            var result = CompileGate.Check(new Dictionary<string, string>
            {
                ["Holder.cs"] = output,
                ["Contract.cs"] = "namespace Synthetic { public interface IChannel { System.Action Notify { get; set; } } }",
            }, langVersion: "9.0");
            Assert.True(result.Passed, string.Join("\n", result.Diagnostics.Append(output)));
        });
    }

    [Theory]
    [InlineData("unresolved")]
    [InlineData("different-type")]
    [InlineData("collision")]
    public void ExplicitPropertyDoesNotRedirectUnprovenReads(string mode) => WithCallback(false, (builder, _) =>
    {
        var tree = Render(builder, (syntax, owner) =>
        {
            var holder = syntax.Descendants.OfType<TypeDeclaration>().Single(t => t.Name == "Holder");
            var receiver = new IdentifierExpression("other");
            if (mode == "different-type")
                receiver.AddAnnotation(new ResolveResult(owner.DirectBaseTypes.Single(t => t.Kind == TypeKind.Interface)));
            if (mode == "collision")
            {
                receiver.AddAnnotation(new ResolveResult(owner));
                holder.Members.Add(new FieldDeclaration
                {
                    ReturnType = new SimpleType("Action"), Variables = { new VariableInitializer("Notify") },
                });
            }
            holder.Members.Add(new MethodDeclaration
            {
                Name = "Read", ReturnType = new SimpleType("Action"),
                Body = new BlockStatement { Statements = { new ReturnStatement(new MemberReferenceExpression(receiver, "Notify")) } },
            });
        });
        Assert.Contains("return other.Notify", tree.ToString());
    });

    [Fact]
    public void CompilesRecoveredDeclarationsTogether()
    {
        var sources = new Dictionary<string, string>();
        foreach (var mode in new[] { "current", "enumerator", "private", "public", "unknown", "op_Implicit", "op_Explicit" })
            WithStub(mode, (builder, _) =>
            {
                sources[mode + ".cs"] = $"namespace Test_{mode} {{ {Render(builder)} }}";
            });
        sources["Contracts.cs"] = """
            namespace Synthetic
            {
                public interface ISource<T> { T Current { get; } }
                public interface ISequence<T> { T GetEnumerator(); }
                public interface IReset { void Clear(); }
            }
            """;
        var result = CompileGate.Check(sources, langVersion: "9.0");
        Assert.True(result.Passed, string.Join("\n", result.Diagnostics.Concat(sources.Values)));
    }

    [Theory]
    [InlineData("current")]
    [InlineData("existing-property")]
    [InlineData("missing-base")]
    [InlineData("enumerator")]
    public void ClosedContractUsesOpenMemberReferenceAndExactBody(string mode) => WithStub(mode, (builder, td) =>
    {
        var mapping = Assert.Single(td.MethodImplementations);
        Assert.Same(td.Methods[1], mapping.Body);
        Assert.IsType<TypeSpecification>(Assert.Single(td.Interfaces).Interface);
        Assert.IsType<GenericParameterSignature>(mapping.Declaration!.Signature!.ReturnType);
        var tree = Render(builder);
        var output = tree.ToString();
        Assert.Contains(mode == "enumerator" ? "ISequence<int>.GetEnumerator" : "ISource<int>.Current", output);
        Assert.DoesNotContain("ISource<X>", output);
        if (mode == "enumerator") Assert.Contains("public void GetEnumerator", output);
        else Assert.Same(td.Methods[1], Assert.Single(td.Properties).GetMethod);
    });

    [Theory]
    [InlineData("private")]
    [InlineData("public")]
    public void NonzeroInterfaceOffsetSelectsTheRegisteredBody(string mode) => WithStub(mode, (builder, td) =>
    {
        Assert.DoesNotContain("Clear", td.Methods[0].Name!.Value);
        if (mode == "private") Assert.Same(td.Methods[1], Assert.Single(td.MethodImplementations).Body);
        else Assert.Empty(td.MethodImplementations);
        Assert.Contains(mode == "private" ? "IReset.Clear" : "public void Clear", Render(builder).ToString());
    });

    [Theory]
    [InlineData("wrong-return")]
    [InlineData("wrong-parameter")]
    [InlineData("reuse-slot")]
    [InlineData("unresolved")]
    [InlineData("bad-offset")]
    [InlineData("empty-slot")]
    public void DeclinesMissingOrContradictoryDispatch(string mode) => WithStub(mode, (_, td) =>
    {
        Assert.Empty(td.MethodImplementations);
        Assert.Equal("X", td.Methods[1].Name!.Value);
        Assert.Empty(td.Properties);
    });

    [Theory]
    [InlineData("op_Implicit")]
    [InlineData("op_Explicit")]
    public void PreservesProvenOperators(string mode) => WithStub(mode, (builder, td) =>
    {
        var tree = Render(builder);
        Assert.Equal(2, tree.Descendants.OfType<OperatorDeclaration>().Count());
        Assert.Contains(mode == "op_Implicit" ? "implicit operator" : "explicit operator", tree.ToString());
    });

    [Fact]
    public void RenamingSkipsReservedNamesAndKeepsParameterOverloads()
    {
        var module = new ModuleDefinition("Synthetic");
        var td = new TypeDefinition(null, "Owner", TypeAttributes.Public);
        module.TopLevelTypes.Add(td);
        var f = module.CorLibTypeFactory;
        const MethodAttributes flags = MethodAttributes.Public | MethodAttributes.Static;
        td.Methods.Add(new MethodDefinition("X", flags, MethodSignature.CreateStatic(f.Int32, [f.String])));
        td.Methods.Add(new MethodDefinition("X", flags, MethodSignature.CreateStatic(f.Boolean, [f.String])));
        td.Methods.Add(new MethodDefinition("X", flags, MethodSignature.CreateStatic(f.Boolean, [f.Int32])));
        td.Fields.Add(new FieldDefinition("__il2cpp_return_0001", FieldAttributes.Private, f.Boolean));
        var changes = new List<(string Name, string Original)>();
        StubAssemblyBuilder.DisambiguateReturnOverloads(td, (next, original) => changes.Add((next, original)));
        StubAssemblyBuilder.DisambiguateReturnOverloads(td, (next, original) => changes.Add((next, original)));
        Assert.Equal(("__il2cpp_return_0001_", "X"), Assert.Single(changes));
        Assert.Equal(["X", "__il2cpp_return_0001_", "X"], td.Methods.Select(m => m.Name!.Value));
    }

    [Theory]
    [InlineData("unknown")]
    [InlineData("ordinary")]
    public void ReturnOverloadsKeepBothBodiesAndCallTargets(string mode) => WithStub(mode, (builder, td) =>
    {
        Assert.Equal("X", td.Methods[0].Name!.Value);
        var name = td.Methods[1].Name!.Value;
        Assert.Equal("__il2cpp_return_0001", name);
        Assert.Equal(name, builder.MethodRefFor(new ModuleDefinition("Other"), 1)!.Name!.Value);
        var tree = Render(builder);
        var methods = tree.Descendants.OfType<MethodDeclaration>().ToArray();
        Assert.Equal(["X", name], methods.Select(m => m.Name));
        Assert.Equal(["int", "string"], methods.Select(m => m.ReturnType!.ToString()));
        Assert.All(methods, m => Assert.NotNull(m.Body));
        var text = tree.ToString();
        Assert.Contains("renamed return-only overload", text);
        Assert.DoesNotContain("operator ", text);
        Assert.DoesNotContain("[SpecialName", text);
    });
}
