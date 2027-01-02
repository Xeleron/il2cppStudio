using System.Buffers.Binary;
using System.CommandLine;
using Il2CppStudio.Cli.Commands;
using Il2CppStudio.Core.IO;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Provenance;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Tests;

public sealed class DeclarationDumpTests
{
    private static readonly MetadataVersion Version = new(27);

    [Theory]
    [InlineData("decls")]
    [InlineData("dump")]
    public void Cli_SyntheticMetadata_EmitsDeclarationFacts(string alias)
    {
        using var build = SyntheticWorkspaceFixture.WriteFolder(
            SyntheticWorkspaceFixture.BinaryKind.PeX64, Version, extraTypes: 5);
        File.WriteAllBytes(build.BinaryPath, PatchNativeTypes(SyntheticWorkspaceFixture.BinaryKind.PeX64,
            File.ReadAllBytes(build.BinaryPath)));
        File.WriteAllBytes(build.MetadataPath,
            SyntheticWorkspaceFixture.MetadataBytes(Version, extraTypes: 5, AddDeclarations));
        var output = Path.Combine(build.Root, "output");
        var root = new RootCommand();
        root.Options.Add(new Option<bool>("--verbose") { Recursive = true });
        root.Options.Add(new Option<bool>("--no-daemon") { Recursive = true });
        root.Subcommands.Add(ExportCommands.Decls(
            new Option<bool>("--verbose"), new Option<bool>("--json")));
        var exitCode = root.Parse([alias, build.Root, "--no-daemon", "--out", output]).Invoke();
        Assert.Equal(0, exitCode);
        var file = Assert.Single(Directory.GetFiles(output, "*.decls.cs", SearchOption.AllDirectories),
            path => File.ReadAllText(path).Contains("Fixture.DerivedType", StringComparison.Ordinal));
        var text = File.ReadAllText(file);
        var required = new[]
        {
            "public class DerivedType<X>", " : BaseType, ContractType", "public interface ContractType",
            "[Fixture.ObsoleteType]", " // arguments not decoded; fixed arguments: 0; named arguments: 0",
            "class GenericBase<Y>", "private class NestedType", "private int NonPublicField",
            "public static int StaticField", "private void PrivateMethod(", "public int Value",
            "private set;", "public event int Signal", "add access: private", "remove access: public",
            "// Partial declaration inventory:",
            "// Attribute arguments, constant values, and accessor/native bodies are not rendered;",
        };
        var missing = required.Where(expected => !text.Contains(expected, StringComparison.Ordinal)).ToArray();
        Assert.True(missing.Length == 0, $"Missing: {string.Join(", ", missing)}\n{text}");
        Assert.DoesNotContain("(arguments omitted)", text, StringComparison.Ordinal);
        var syntax = CompileGate.Check(new Dictionary<string, string> { ["Declarations.cs"] = text });
        if (!syntax.CompilerAvailable) SdkCompilerGate.Unavailable(syntax.Note);
        Assert.True(syntax.SyntaxErrors == 0, string.Join("\n", syntax.Diagnostics));
    }

    private static byte[] PatchNativeTypes(SyntheticWorkspaceFixture.BinaryKind kind, byte[] binary)
    {
        var imageBase = SyntheticWorkspaceFixture.ImageBase(kind);
        var table = SyntheticWorkspaceFixture.DataRva + 0x100;
        var registration = FindRegistration();
        var next = 0x5000;
        int Alloc(int size)
        {
            var offset = next;
            next += (size + 15) & ~15;
            Assert.True(next <= SyntheticWorkspaceFixture.DataRva + 0x4000);
            return offset;
        }
        void Pointer(int offset, ulong value) => BinaryPrimitives.WriteUInt64LittleEndian(binary.AsSpan(offset, 8), value);
        (ulong Va, Il2CppTypeEnum Type, ushort Attrs) Type(int index, Il2CppTypeEnum type = Il2CppTypeEnum.Class, ushort attrs = 0)
        {
            var offset = Alloc(16);
            Pointer(offset, (ulong)index);
            BinaryPrimitives.WriteUInt32LittleEndian(binary.AsSpan(offset + 8, 4), attrs | ((uint)type << 16));
            return (imageBase + (ulong)offset, type, attrs);
        }
        var types = new[]
        {
            Type(-1, Il2CppTypeEnum.Void),
            Type(-1, Il2CppTypeEnum.I4, 1),
            Type(0), Type(1), Type(2), Type(3), Type(4), Type(5), Type(6),
            Type(-1, Il2CppTypeEnum.I4, 0x16),
        };
        var typeTable = Alloc(types.Length * 8);
        for (var index = 0; index < types.Length; index++) Pointer(typeTable + index * 8, types[index].Va);
        Pointer(registration + 6 * 8, (ulong)types.Length);
        Pointer(registration + 7 * 8, imageBase + (ulong)typeTable);
        for (var code = SyntheticWorkspaceFixture.DataRva; code < next - 15 * 8; code += 8)
        {
            if (BinaryPrimitives.ReadUInt64LittleEndian(binary.AsSpan(code + 13 * 8, 8)) != 2) continue;
            var modulesVa = BinaryPrimitives.ReadUInt64LittleEndian(binary.AsSpan(code + 14 * 8, 8));
            var modules = checked((int)(modulesVa - imageBase));
            if (modulesVa < imageBase || modules < 0 || modules >= next - 8) continue;
            var moduleVa = BinaryPrimitives.ReadUInt64LittleEndian(binary.AsSpan(modules, 8));
            var module = checked((int)(moduleVa - imageBase));
            if (moduleVa < imageBase || module < 0 || module >= next - 24
                || BinaryPrimitives.ReadUInt64LittleEndian(binary.AsSpan(module + 8, 8)) != 7) continue;
            Pointer(module + 8, 8);
            var methodsVa = BinaryPrimitives.ReadUInt64LittleEndian(binary.AsSpan(module + 16, 8));
            Pointer(checked((int)(methodsVa - imageBase)) + 7 * 8, imageBase + (ulong)SyntheticWorkspaceFixture.RunRva);
            break;
        }
        return binary;

        int FindRegistration()
        {
            for (var offset = SyntheticWorkspaceFixture.DataRva; offset < binary.Length - 16 * 8; offset += 8)
            {
                if (BinaryPrimitives.ReadUInt64LittleEndian(binary.AsSpan(offset + 6 * 8, 8)) == 5
                    && BinaryPrimitives.ReadUInt64LittleEndian(binary.AsSpan(offset + 7 * 8, 8)) == imageBase + (ulong)table)
                    return offset;
            }
            throw new InvalidOperationException("Synthetic type registration was not found.");
        }
    }

    private static void AddDeclarations(Dictionary<string, byte[]> sections, Func<string, int> text)
    {
        var types = Read<Il2CppTypeDefinition>(sections["typeDefinitions"], Version);
        var methods = Read<Il2CppMethodDefinition>(sections["methods"], Version);
        var fields = Read<Il2CppFieldDefinition>(sections["fields"], Version);
        var images = Read<Il2CppImageDefinition>(sections["images"], Version);
        var assemblies = Read<Il2CppAssemblyDefinition>(sections["assemblies"], Version);
        Assert.Equal(7, types.Length);
        Assert.Equal(7, methods.Length);
        var shapes = new (int Declaring, int Parent, uint Flags, int Generic,
            ushort Fields, ushort Methods, ushort Events, ushort Properties,
            int NestedStart, ushort NestedCount, int InterfaceStart, ushort InterfaceCount)[]
        {
            (-1, 4, 0x100001, 0, 2, 7, 1, 1, -1, 0, 0, 1),
            (-1, -1, 0x100001, 1, 0, 0, 0, 0, -1, 0, -1, 0),
            (-1, -1, 0x100001, -1, 0, 0, 0, 0, -1, 0, -1, 0),
            (-1, -1, 0x1000A1, -1, 0, 0, 0, 0, -1, 0, -1, 0),
            (-1, -1, 0x100001, -1, 0, 0, 0, 0, 0, 1, -1, 0),
            (4, -1, 0x100003, -1, 0, 0, 0, 0, -1, 0, -1, 0),
            (-1, -1, 0x100001, -1, 0, 1, 0, 0, -1, 0, -1, 0),
        };
        var typeNames = new[] { "DerivedType`1", "GenericBase`1", "BaseType", "ContractType", "OuterType", "NestedType", "ObsoleteType" };
        sections["typeDefinitions"] = Join(shapes.Select((shape, index) => Write(Il2CppTypeDefinition.SizeOf(Version), w =>
        {
            w.Write(text(typeNames[index])); w.Write(text("Fixture"));
            w.Write(index is >= 0 and <= 6 ? index + 2 : 0); w.Write(shape.Declaring); w.Write(shape.Parent); w.Write(-1); w.Write(shape.Generic);
            w.Write(shape.Flags);
            w.Write(index == 0 ? 0 : -1); w.Write(index is 0 ? 0 : index == 6 ? 7 : -1); w.Write(index == 0 ? 0 : -1); w.Write(index == 0 ? 0 : -1);
            w.Write(shape.NestedStart); w.Write(shape.InterfaceStart); w.Write(-1); w.Write(-1);
            w.Write(shape.Methods); w.Write(shape.Properties); w.Write(shape.Fields); w.Write(shape.Events);
            w.Write(shape.NestedCount); w.Write((ushort)0); w.Write(shape.InterfaceCount); w.Write((ushort)0);
            w.Write(0u); w.Write((uint)(0x02000001 + index));
        })));
        var members = new (string Name, ushort Flags)[]
            { ("PrivateMethod", 1), ("Method1", 6), ("Method2", 6), ("get_Value", 6),
              ("set_Value", 1), ("add_Signal", 1), ("remove_Signal", 6), (".ctor", 6) };
        sections["methods"] = Join(members.Select((member, index) =>
        {
            var raw = index < methods.Length ? methods[index] : new Il2CppMethodDefinition(
                0, 6, 0, 0, -1, -1, 0x06000008u, 0, 0, ushort.MaxValue, 0);
            return Write(Il2CppMethodDefinition.SizeOf(Version), w =>
            {
                w.Write(text(member.Name)); w.Write(raw.DeclaringType); w.Write(member.Name == "get_Value" ? 1 : 0);
                w.Write(raw.ParameterStart); w.Write(raw.GenericContainerIndex);
                w.Write(raw.Token); w.Write(member.Flags); w.Write(raw.IFlags); w.Write(raw.Slot); w.Write(raw.ParameterCount);
            });
        }));
        sections["fields"] = Join(fields.Select((raw, index) => Write(Il2CppFieldDefinition.SizeOf(Version), w =>
        {
            w.Write(text(index == 0 ? "NonPublicField" : "StaticField")); w.Write(index == 0 ? 1 : 9); w.Write(raw.Token);
        })));
        sections["properties"] = Write(Il2CppPropertyDefinition.SizeOf(Version), w =>
        {
            w.Write(text("Value")); w.Write(3); w.Write(4); w.Write(0u); w.Write(0x08000001u);
        });
        sections["events"] = Write(Il2CppEventDefinition.SizeOf(Version), w =>
        {
            w.Write(text("Signal")); w.Write(1); w.Write(5); w.Write(6); w.Write(-1); w.Write(0x04000001u);
        });
        sections["nestedTypes"] = BitConverter.GetBytes(5);
        sections["interfaces"] = BitConverter.GetBytes(5);
        sections["genericContainers"] = Join(
            Generic(new Il2CppGenericContainer(0, 1, 0, 0)),
            Generic(new Il2CppGenericContainer(1, 1, 0, 1)));
        sections["genericParameters"] = Join(
            Generic(new Il2CppGenericParameter(0, text("X"), -1, 0, 0, 0)),
            Generic(new Il2CppGenericParameter(1, text("Y"), -1, 0, 0, 0)));
        sections["attributesInfo"] = Write(Il2CppCustomAttributeTypeRange.SizeOf(Version), w =>
        {
            w.Write(0x02000001u); w.Write(0); w.Write(1);
        });
        sections["attributeTypes"] = BitConverter.GetBytes(8);
        sections["images"] = Join(images.Select((raw, index) => Write(Il2CppImageDefinition.SizeOf(Version), w =>
        {
            w.Write(raw.NameIndex); w.Write(raw.AssemblyIndex); w.Write(raw.TypeStart); w.Write(raw.TypeCount);
            w.Write(0); w.Write(0u); w.Write(-1); w.Write(raw.Token);
            w.Write(index == 0 ? 0 : -1); w.Write(index == 0 ? 1u : 0u);
        })));
        sections["assemblies"] = Join(assemblies.Select(raw => Write(Il2CppAssemblyDefinition.SizeOf(Version), w =>
        {
            w.Write(raw.ImageIndex); w.Write(raw.Token); w.Write(raw.ReferencedAssemblyStart);
            w.Write(raw.ReferencedAssemblyCount); w.Write(raw.NameIndex); w.Write(raw.CultureIndex);
            w.Write(raw.PublicKeyIndex); w.Write(raw.HashAlg); w.Write(raw.HashLen); w.Write(raw.Flags);
            w.Write(raw.Major); w.Write(raw.Minor); w.Write(raw.Build); w.Write(raw.Revision); w.Write(raw.PublicKeyToken);
        })));
    }

    private static T[] Read<T>(byte[] bytes, MetadataVersion version) =>
        typeof(T) switch
        {
            _ when typeof(T) == typeof(Il2CppTypeDefinition) => ReadRows<T, Il2CppTypeDefinition>(bytes, Il2CppTypeDefinition.SizeOf(version), version),
            _ when typeof(T) == typeof(Il2CppMethodDefinition) => ReadRows<T, Il2CppMethodDefinition>(bytes, Il2CppMethodDefinition.SizeOf(version), version),
            _ when typeof(T) == typeof(Il2CppFieldDefinition) => ReadRows<T, Il2CppFieldDefinition>(bytes, Il2CppFieldDefinition.SizeOf(version), version),
            _ when typeof(T) == typeof(Il2CppImageDefinition) => ReadRows<T, Il2CppImageDefinition>(bytes, Il2CppImageDefinition.SizeOf(version), version),
            _ when typeof(T) == typeof(Il2CppAssemblyDefinition) => ReadRows<T, Il2CppAssemblyDefinition>(bytes, Il2CppAssemblyDefinition.SizeOf(version), version),
            _ => throw new InvalidOperationException("Unsupported synthetic metadata record."),
        };

    private static TOut[] ReadRows<TOut, T>(byte[] bytes, int size, MetadataVersion version)
        where T : struct, IMetadataRecord<T>
    {
        var rows = new TOut[bytes.Length / size];
        for (var index = 0; index < rows.Length; index++)
        {
            var reader = new SpanReader(bytes.AsSpan(index * size, size));
            rows[index] = (TOut)(object)T.Read(ref reader, version);
        }
        return rows;
    }

    private static byte[] Generic(Il2CppGenericContainer raw) => Write(16, w =>
    {
        w.Write(raw.OwnerIndex); w.Write(raw.TypeArgc); w.Write(raw.IsMethod); w.Write(raw.GenericParameterStart);
    });

    private static byte[] Generic(Il2CppGenericParameter raw) => Write(16, w =>
    {
        w.Write(raw.OwnerIndex); w.Write(raw.NameIndex); w.Write(raw.ConstraintsStart); w.Write(raw.ConstraintsCount); w.Write(raw.Num); w.Write(raw.Flags);
    });

    private static byte[] Join(IEnumerable<byte[]> rows) => rows.SelectMany(row => row).ToArray();

    private static byte[] Join(params byte[][] rows) => rows.SelectMany(row => row).ToArray();

    private static byte[] Write(int size, Action<BinaryWriter> write)
    {
        using var stream = new MemoryStream(size);
        using var writer = new BinaryWriter(stream);
        write(writer);
        writer.Flush();
        Assert.Equal(size, stream.Position);
        return stream.ToArray();
    }
}
