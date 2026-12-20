using System.Buffers.Binary;
using System.IO.Compression;
using System.Text;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

public sealed class PackageAndParityTests
{
    private static DiagnosticCollector Sink() => new(new Serilog.LoggerConfiguration().CreateLogger());

    private static byte[] BuildSyntheticV29Metadata()
    {
        var buf = new byte[512];
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(0, 4), MetadataHeader.ExpectedSanity);
        BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(4, 4), 29);
        return buf;
    }

    private static byte[] BuildMinimalPeHeader()
    {
        var pe = new byte[128];
        pe[0] = (byte)'M';
        pe[1] = (byte)'Z';
        BinaryPrimitives.WriteInt32LittleEndian(pe.AsSpan(0x3C, 4), 0x40);
        pe[0x40] = (byte)'P';
        pe[0x41] = (byte)'E';
        pe[0x42] = 0;
        pe[0x43] = 0;
        return pe;
    }

    private static byte[] BuildMinimalMachOHeader()
    {
        var macho = new byte[64];
        BinaryPrimitives.WriteUInt32LittleEndian(macho.AsSpan(0, 4), 0xFEEDFACF); // MH_MAGIC_64
        BinaryPrimitives.WriteUInt32LittleEndian(macho.AsSpan(4, 4), 0x0100000C); // CPU_TYPE_ARM64
        return macho;
    }

    private static byte[] BuildBinaryPlist(string key, string value)
    {
        // Minimal valid bplist00 containing root dict (obj 0) -> key ASCII (obj 1), value ASCII (obj 2).
        using var ms = new MemoryStream();
        ms.Write("bplist00"u8);

        var off0 = (byte)ms.Position;
        ms.WriteByte(0xD1); // dict count=1
        ms.WriteByte(0x01); // key ref 1
        ms.WriteByte(0x02); // val ref 2

        static void WritePlistAscii(Stream s, byte[] bytes)
        {
            if (bytes.Length < 0x0F)
            {
                s.WriteByte((byte)(0x50 | bytes.Length));
            }
            else
            {
                Assert.True(bytes.Length <= 0xFF);
                s.WriteByte(0x5F);
                s.WriteByte(0x10);
                s.WriteByte((byte)bytes.Length);
            }
            s.Write(bytes);
        }

        var off1 = (byte)ms.Position;
        WritePlistAscii(ms, Encoding.ASCII.GetBytes(key));

        var off2 = (byte)ms.Position;
        WritePlistAscii(ms, Encoding.ASCII.GetBytes(value));

        var offsetTableStart = (ulong)ms.Position;
        ms.WriteByte(off0);
        ms.WriteByte(off1);
        ms.WriteByte(off2);

        Span<byte> trailer = stackalloc byte[32];
        trailer.Clear();
        trailer[6] = 1; // offsetIntSize
        trailer[7] = 1; // objectRefSize
        BinaryPrimitives.WriteUInt64BigEndian(trailer[8..16], 3); // numObjects
        BinaryPrimitives.WriteUInt64BigEndian(trailer[16..24], 0); // topObject
        BinaryPrimitives.WriteUInt64BigEndian(trailer[24..32], offsetTableStart);
        ms.Write(trailer);
        return ms.ToArray();
    }

    private static void WriteEntry(ZipArchive zip, string path, byte[] data, CompressionLevel level = CompressionLevel.NoCompression)
    {
        var e = zip.CreateEntry(path, level);
        using var s = e.Open();
        s.Write(data);
    }

    [Theory]
    [InlineData("none", "MyLegacyApp")]
    [InlineData("xml", "LegacyBinName")]
    [InlineData("bplist", "BinaryPlistExe")]
    [InlineData("probe", "CompletelyCustomExe")]
    public void LegacyIpa_ResolvesMainAppBundleExecutable_ZeroCopyAndExtract(string plistMode, string exeFileName)
    {
        var tmp = Path.Combine(Path.GetTempPath(), $"il2cppstudio-legacy-ipa-{Guid.NewGuid():N}");
        Directory.CreateDirectory(tmp);
        try
        {
            var ipaPath = Path.Combine(tmp, "legacy.ipa");
            var meta = BuildSyntheticV29Metadata();
            var macho = BuildMinimalMachOHeader();

            using (var zip = ZipFile.Open(ipaPath, ZipArchiveMode.Create))
            {
                WriteEntry(zip, "Payload/MyLegacyApp.app/Data/Managed/Metadata/global-metadata.dat", meta);
                WriteEntry(zip, "Payload/MyLegacyApp.app/PkgInfo", "APPL????"u8.ToArray());
                WriteEntry(zip, $"Payload/MyLegacyApp.app/{exeFileName}", macho);
                if (plistMode == "xml")
                {
                    var xml = $"<?xml version=\"1.0\"?><plist version=\"1.0\"><dict><key>CFBundleExecutable</key><string>{exeFileName}</string></dict></plist>";
                    WriteEntry(zip, "Payload/MyLegacyApp.app/Info.plist", Encoding.UTF8.GetBytes(xml));
                }
                else if (plistMode == "bplist")
                {
                    WriteEntry(zip, "Payload/MyLegacyApp.app/Info.plist", BuildBinaryPlist("CFBundleExecutable", exeFileName));
                }
            }

            using var session = IpaExtractor.OpenZeroCopy(ipaPath, Sink());
            Assert.NotNull(session);
            Assert.NotNull(session!.Metadata);
            Assert.NotNull(session.Binary);
            Assert.EndsWith($"::Payload/MyLegacyApp.app/{exeFileName}", session.BinaryVirtualPath, StringComparison.OrdinalIgnoreCase);
            Assert.True(MachOBinaryImage.IsMachO(session.Binary!.Span));

            var extracted = IpaExtractor.Extract(ipaPath, Sink());
            Assert.NotNull(extracted);
            Assert.True(File.Exists(Path.Combine(extracted!, "Payload", "MyLegacyApp.app", exeFileName)));
            Assert.True(File.Exists(Path.Combine(extracted, "Payload", "MyLegacyApp.app", "Data", "Managed", "Metadata", "global-metadata.dat")));

            // Also verify unpacked disk .app fallback via GameFolderLocator
            var located = GameFolderLocator.Locate(extracted, Sink());
            Assert.NotNull(located.BinaryPath);
            Assert.EndsWith(exeFileName, located.BinaryPath, StringComparison.OrdinalIgnoreCase);
            Assert.NotNull(located.MetadataPath);
        }
        finally
        {
            try { Directory.Delete(tmp, recursive: true); } catch { }
        }
    }

    [Fact]
    public void AppxAndMsixBundle_ResolvePeAndMetadata()
    {
        var tmp = Path.Combine(Path.GetTempPath(), $"il2cppstudio-uwp-{Guid.NewGuid():N}");
        Directory.CreateDirectory(tmp);
        try
        {
            var meta = BuildSyntheticV29Metadata();
            var pe = BuildMinimalPeHeader();

            // 1. Standalone .appx
            var appxPath = Path.Combine(tmp, "Game_1.0_x64.appx");
            using (var zip = ZipFile.Open(appxPath, ZipArchiveMode.Create))
            {
                WriteEntry(zip, "GameAssembly.dll", pe);
                WriteEntry(zip, "Data/il2cpp_data/Metadata/global-metadata.dat", meta);
                WriteEntry(zip, "Data/boot.config", "wait-for-managed-debugger=0\n"u8.ToArray());
                WriteEntry(zip, "AppxManifest.xml", "<Package/>"u8.ToArray());
            }

            Assert.Equal(CompanionFileRequirement.None, GameFolderLocator.ProbeStandaloneFile(appxPath));
            var sink = Sink();
            var files = GameFolderLocator.Locate(appxPath, sink);
            try
            {
                Assert.NotNull(files.Archive);
                Assert.NotNull(files.Archive!.Metadata);
                Assert.NotNull(files.Archive.Binary);
                Assert.EndsWith("::GameAssembly.dll", files.BinaryPath, StringComparison.OrdinalIgnoreCase);
                Assert.EndsWith("::Data/il2cpp_data/Metadata/global-metadata.dat", files.MetadataPath, StringComparison.OrdinalIgnoreCase);
                Assert.True(PeBinaryImage.IsPe(files.Archive.Binary!.Span));
                Assert.True(files.Archive.TryGetDataFile("boot.config", out _));
            }
            finally
            {
                files.Archive?.Dispose();
            }

            // 2. Compressed .msixbundle wrapping the .appx plus a resource scale pack
            var bundlePath = Path.Combine(tmp, "Game_1.0.msixbundle");
            using (var bundleZip = ZipFile.Open(bundlePath, ZipArchiveMode.Create))
            {
                var resourceAppx = Path.Combine(tmp, "Game_scale-200.appx");
                using (var resZip = ZipFile.Open(resourceAppx, ZipArchiveMode.Create))
                    WriteEntry(resZip, "Assets/Logo.png", [1, 2, 3, 4]);
                WriteEntry(bundleZip, "Game_scale-200.appx", File.ReadAllBytes(resourceAppx), CompressionLevel.Optimal);
                WriteEntry(bundleZip, "Game_1.0_x64.appx", File.ReadAllBytes(appxPath), CompressionLevel.Optimal);
            }

            var bundleFiles = GameFolderLocator.Locate(bundlePath, Sink());
            try
            {
                Assert.NotNull(bundleFiles.Archive);
                Assert.NotNull(bundleFiles.Archive!.Metadata);
                Assert.NotNull(bundleFiles.Archive.Binary);
                Assert.Contains("Game_1.0_x64.appx::GameAssembly.dll", bundleFiles.BinaryPath, StringComparison.OrdinalIgnoreCase);
            }
            finally
            {
                bundleFiles.Archive?.Dispose();
            }
        }
        finally
        {
            try { Directory.Delete(tmp, recursive: true); } catch { }
        }
    }

    [Fact]
    public void UnpackedGdkFolder_And_EncryptedXvc_HandledCleanly()
    {
        var tmp = Path.Combine(Path.GetTempPath(), $"il2cppstudio-gdk-{Guid.NewGuid():N}");
        var gdkDir = Path.Combine(tmp, "MyGdkGame");
        var metaDir = Path.Combine(gdkDir, "Data", "il2cpp_data", "Metadata");
        Directory.CreateDirectory(metaDir);
        try
        {
            var dllPath = Path.Combine(gdkDir, "GameAssembly.dll");
            var metaPath = Path.Combine(metaDir, "global-metadata.dat");
            File.WriteAllBytes(dllPath, BuildMinimalPeHeader());
            File.WriteAllBytes(metaPath, BuildSyntheticV29Metadata());
            File.WriteAllText(Path.Combine(gdkDir, "MicrosoftGame.config"), "<Game/>");

            Assert.Equal(CompanionFileRequirement.None, GameFolderLocator.ProbeStandaloneFile(metaPath));
            Assert.Equal(CompanionFileRequirement.None, GameFolderLocator.ProbeStandaloneFile(dllPath));

            var located = GameFolderLocator.Locate(gdkDir, Sink());
            Assert.Equal(dllPath, located.BinaryPath);
            Assert.Equal(metaPath, located.MetadataPath);
            Assert.Equal(Path.Combine(gdkDir, "Data"), located.DataFolder);

            var xvcPath = Path.Combine(tmp, "EncryptedTitle.xvc");
            var xvcBytes = new byte[0x240];
            "msft-xvd"u8.CopyTo(xvcBytes.AsSpan(0x200));
            File.WriteAllBytes(xvcPath, xvcBytes);

            Assert.Equal(CompanionFileRequirement.None, GameFolderLocator.ProbeStandaloneFile(xvcPath));
            var sink = Sink();
            var ex = Assert.Throws<MetadataLoadException>(() => Il2CppWorkspace.Load(xvcPath, sink));
            Assert.Contains(".xvc", ex.Message, StringComparison.OrdinalIgnoreCase);
            Assert.Contains("Decrypt", ex.Message, StringComparison.OrdinalIgnoreCase);
            Assert.Contains(sink.Snapshot(), e => e.Code == DiagnosticCodes.BinaryFormatUnsupported && e.Severity == DiagnosticSeverity.Error);
        }
        finally
        {
            try { Directory.Delete(tmp, recursive: true); } catch { }
        }
    }

    [Fact]
    public void UwpAppxFixture_LoadsAndDecompilesCleanly()
    {
        var root = TemplateBuildFixture.RepositoryRoot;
        if (root is null)
            Assert.Skip("Repository root not found.");
        var appx = Path.Combine(root!, "testdata", "template", "2022362f3", "UWP", "AppPackages",
            "Baldi's Basics Classic", "Baldi's Basics Classic_1.0.4.0_x64_Test", "Baldi's Basics Classic_1.0.4.0_x64.appx");
        if (!File.Exists(appx))
            Assert.Skip($"UWP appx fixture not found at '{appx}'.");

        var sink = Sink();
        using var ws = Il2CppWorkspace.Load(appx, sink, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        Assert.NotNull(ws.Binary);
        Assert.Equal(BinaryFormat.PE, ws.Binary!.Format);
        Assert.Equal(CpuArchitecture.X64, ws.Binary.Architecture);
        Assert.True(ws.HasNativeCode);

        var t = ws.FindTypes("AILocationSelectorScript").Single();
        var cs = ws.Render(t, null, CodeView.CSharp);
        Assert.Contains("Mathf.RoundToInt", cs);
        Assert.DoesNotContain(sink.Snapshot(), e => e.Severity == DiagnosticSeverity.Error);
    }

    [Fact]
    public void UnityInlineRecognizer_CollapsesBankersRound_WithDoubleCastOnTruncate()
    {
        var methodBody = new BlockStatement
        {
            new VariableDeclarationStatement(
                new PrimitiveType("float"),
                "num",
                new InvocationExpression(
                    new MemberReferenceExpression(
                        new MemberReferenceExpression(new IdentifierExpression("UnityEngine"), "Random"),
                        "Range"),
                    new PrimitiveExpression(0f),
                    new PrimitiveExpression(28f))),
            new VariableDeclarationStatement(
                new PrimitiveType("double"),
                "num2",
                new InvocationExpression(
                    new MemberReferenceExpression(new IdentifierExpression("Math"), "Truncate"),
                    new CastExpression(new PrimitiveType("double"), new IdentifierExpression("num")))),
            new VariableDeclarationStatement(
                new PrimitiveType("double"),
                "num3",
                new BinaryOperatorExpression(
                    new CastExpression(new PrimitiveType("double"), new IdentifierExpression("num")),
                    BinaryOperatorType.Subtract,
                    new IdentifierExpression("num2"))),
            new VariableDeclarationStatement(new PrimitiveType("double"), "num4", new IdentifierExpression("num")),
            new VariableDeclarationStatement(new PrimitiveType("double"), "num5", new PrimitiveExpression(0.0)),
            new IfElseStatement(
                new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.LessThan, new PrimitiveExpression(0f)),
                new BlockStatement
                {
                    new IfElseStatement(
                        new BinaryOperatorExpression(new IdentifierExpression("num3"), BinaryOperatorType.InEquality, new PrimitiveExpression(-0.5)),
                        new BlockStatement
                        {
                            new ExpressionStatement(new AssignmentExpression(
                                new IdentifierExpression("num3"),
                                new InvocationExpression(
                                    new MemberReferenceExpression(new IdentifierExpression("Math"), "Ceiling"),
                                    new BinaryOperatorExpression(new IdentifierExpression("num4"), BinaryOperatorType.Add, new PrimitiveExpression(-0.5))))),
                        },
                        new BlockStatement
                        {
                            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num3"), new IdentifierExpression("num2"))),
                            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num5"), new PrimitiveExpression(-1.0))),
                            new GotoStatement("IL_00b8"),
                        }),
                },
                new BlockStatement
                {
                    new IfElseStatement(
                        new BinaryOperatorExpression(new IdentifierExpression("num3"), BinaryOperatorType.InEquality, new PrimitiveExpression(0.5)),
                        new BlockStatement
                        {
                            new ExpressionStatement(new AssignmentExpression(
                                new IdentifierExpression("num3"),
                                new InvocationExpression(
                                    new MemberReferenceExpression(new IdentifierExpression("Math"), "Floor"),
                                    new BinaryOperatorExpression(new IdentifierExpression("num4"), BinaryOperatorType.Add, new PrimitiveExpression(0.5))))),
                        },
                        new BlockStatement
                        {
                            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num3"), new IdentifierExpression("num2"))),
                            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num5"), new PrimitiveExpression(1.0))),
                            new GotoStatement("IL_00b8"),
                        }),
                }),
            new GotoStatement("IL_0115"),
            new LabelStatement { Label = "IL_00b8" },
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("num3"),
                new ConditionalExpression(
                    new BinaryOperatorExpression(
                        new BinaryOperatorExpression(
                            new CastExpression(new PrimitiveType("long"), new IdentifierExpression("num3")),
                            BinaryOperatorType.BitwiseAnd,
                            new PrimitiveExpression(1)),
                        BinaryOperatorType.InEquality,
                        new PrimitiveExpression(0L)),
                    new BinaryOperatorExpression(new IdentifierExpression("num3"), BinaryOperatorType.Add, new IdentifierExpression("num5")),
                    new IdentifierExpression("num3")))),
            new GotoStatement("IL_0115"),
            new LabelStatement { Label = "IL_0115" },
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("id"),
                new ConditionalExpression(
                    new BinaryOperatorExpression(
                        new IdentifierExpression("num3"),
                        BinaryOperatorType.InEquality,
                        new MemberReferenceExpression(new TypeReferenceExpression(new PrimitiveType("double")), "PositiveInfinity")),
                    new CastExpression(new PrimitiveType("int"), new IdentifierExpression("num3")),
                    new MemberReferenceExpression(new TypeReferenceExpression(new PrimitiveType("int")), "MinValue")))),
        };

        var type = new TypeDeclaration
        {
            Name = "AILocationSelectorScript",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration { ReturnType = new PrimitiveType("int"), Variables = { new VariableInitializer("id") } },
                new MethodDeclaration
                {
                    Name = "GetNewTarget",
                    Modifiers = Modifiers.Public,
                    ReturnType = new PrimitiveType("void"),
                    Body = methodBody,
                },
            },
        };
        var tree = new SyntaxTree();
        tree.Members.Add(new UsingDeclaration("UnityEngine"));
        tree.Members.Add(type);

        UnityInlineRecognizer.Apply(tree);

        using var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        var output = sw.ToString();

        Assert.Contains("id = Mathf.RoundToInt(UnityEngine.Random.Range(0f, 28f));", output);
        Assert.DoesNotContain("Math.Truncate", output);
        Assert.DoesNotContain("PositiveInfinity", output);
    }

    [Fact]
    public void BaldiApk_AiLocationSelectorScript_IdenticalWithAndWithoutBcl()
    {
        var root = TemplateBuildFixture.RepositoryRoot;
        if (root is null)
            Assert.Skip("Repository root not found.");
        var apk = Path.Combine(root!, "testdata", "otherGames", "Original_versions_of_baldi", "Baldis-Basics-Classic_1.4.5_apkcube.apk");
        if (!File.Exists(apk))
            Assert.Skip($"Baldi APK fixture not found at '{apk}'.");

        using var wsWithBcl = Il2CppWorkspace.Load(apk, Sink(), new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(wsWithBcl);
        var csWithBcl = wsWithBcl.Render(wsWithBcl.FindTypes("AILocationSelectorScript").Single(), null, CodeView.CSharp);

        using var wsWithoutBcl = Il2CppWorkspace.Load(apk, Sink(), new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = false });
        WorkspaceSetup.Attach(wsWithoutBcl);
        var csWithoutBcl = wsWithoutBcl.Render(wsWithoutBcl.FindTypes("AILocationSelectorScript").Single(), null, CodeView.CSharp);

        Assert.Contains("Mathf.RoundToInt(UnityEngine.Random.Range(0f, 28f))", csWithBcl);
        Assert.DoesNotContain("Math.Truncate", csWithoutBcl);
        Assert.Equal(csWithBcl, csWithoutBcl);
    }

    [Fact]
    public void UnityInlineRecognizer_CollapsesSimpleMathRound_SingleUseLocalAndDirect()
    {
        var methodBody = new BlockStatement
        {
            new VariableDeclarationStatement(
                new PrimitiveType("double"),
                "num4",
                new InvocationExpression(
                    new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("Math")), "Round"),
                    new InvocationExpression(
                        new MemberReferenceExpression(new MemberReferenceExpression(new IdentifierExpression("UnityEngine"), "Random"), "Range"),
                        new PrimitiveExpression(0f),
                        new PrimitiveExpression(28f)))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("id"),
                new CastExpression(new PrimitiveType("int"), new IdentifierExpression("num4")))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("id2"),
                new CastExpression(
                    new PrimitiveType("int"),
                    new InvocationExpression(
                        new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("Math")), "Round"),
                        new InvocationExpression(
                            new MemberReferenceExpression(new MemberReferenceExpression(new IdentifierExpression("UnityEngine"), "Random"), "Range"),
                            new PrimitiveExpression(1f),
                            new PrimitiveExpression(15f)))))),
        };

        var type = new TypeDeclaration
        {
            Name = "AILocationSelectorScript",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration { ReturnType = new PrimitiveType("int"), Variables = { new VariableInitializer("id") } },
                new FieldDeclaration { ReturnType = new PrimitiveType("int"), Variables = { new VariableInitializer("id2") } },
                new MethodDeclaration
                {
                    Name = "GetNewTarget",
                    Modifiers = Modifiers.Public,
                    ReturnType = new PrimitiveType("void"),
                    Body = methodBody,
                },
            },
        };
        var tree = new SyntaxTree();
        tree.Members.Add(new UsingDeclaration("UnityEngine"));
        tree.Members.Add(type);

        UnityInlineRecognizer.Apply(tree);

        using var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        var output = sw.ToString();

        Assert.Contains("id = Mathf.RoundToInt(UnityEngine.Random.Range(0f, 28f));", output);
        Assert.Contains("id2 = Mathf.RoundToInt(UnityEngine.Random.Range(1f, 15f));", output);
        Assert.DoesNotContain("Math.Round", output);
    }

    [Fact]
    public void ProjectFileWriter_DisablesTargetFrameworkAttributeGeneration()
    {
        var tmp = Path.Combine(Path.GetTempPath(), $"il2cppstudio-csproj-{Guid.NewGuid():N}");
        Directory.CreateDirectory(tmp);
        try
        {
            var path = ProjectFileWriter.Write(tmp, "Assembly-CSharp", []);
            var csproj = File.ReadAllText(path);
            Assert.Contains("<GenerateTargetFrameworkAttribute>false</GenerateTargetFrameworkAttribute>", csproj);
        }
        finally
        {
            try { Directory.Delete(tmp, recursive: true); } catch { }
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void ProjectFileWriter_NativeShim_OmitsRestrictedRefStructConstraint(bool defineUnscopedRef)
    {
        var tmp = Path.Combine(Path.GetTempPath(), $"il2cppstudio-shim-{Guid.NewGuid():N}");
        Directory.CreateDirectory(tmp);
        try
        {
            ProjectFileWriter.Write(tmp, "Assembly-CSharp", [], defineUnscopedRef);
            var shim = File.ReadAllText(Path.Combine(tmp, "Il2CppStudio.Native.cs"));
            Assert.DoesNotContain("allows ref struct", shim);
            Assert.Contains("public static ref T AsRef<T>", shim);
            Assert.Contains("public static unsafe T* AsPointer<T>", shim);
            Assert.Equal(defineUnscopedRef, shim.Contains("UnscopedRefAttribute", StringComparison.Ordinal));
        }
        finally
        {
            try { Directory.Delete(tmp, recursive: true); } catch { }
        }
    }

    [Fact]
    public void ProjectFileWriter_OmitsAllowsRefStructOnMono_AndEmitsOnCoreClr()
    {
        var tmp = Path.Combine(Path.GetTempPath(), $"il2cppstudio-shim-{Guid.NewGuid():N}");
        Directory.CreateDirectory(tmp);
        try
        {
            ProjectFileWriter.Write(tmp, "Assembly-CSharp", []);
            var monoShim = File.ReadAllText(Path.Combine(tmp, "Il2CppStudio.Native.cs"));
            Assert.DoesNotContain("allows ref struct", monoShim);

            ProjectFileWriter.Write(tmp, "Assembly-CSharp", [typeof(object).Assembly.Location]);
            var coreClrShim = File.ReadAllText(Path.Combine(tmp, "Il2CppStudio.Native.cs"));
            Assert.Contains("allows ref struct", coreClrShim);
        }
        finally
        {
            try { Directory.Delete(tmp, recursive: true); } catch { }
        }
    }

    [Fact]
    public void CompileFixups_MaterializeRefArguments_HandlesNestedNonAssignableRefs()
    {
        var innerDiff = new BinaryOperatorExpression(
            new IdentifierExpression("position5"),
            BinaryOperatorType.Subtract,
            new IdentifierExpression("position6"));
        var lookRot = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("Quaternion"), "Internal_LookRotation"),
            new DirectionExpression(FieldDirection.Ref, innerDiff),
            new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("current")));
        var lerp = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("Quaternion"), "Internal_Lerp"),
            new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("rotation")),
            new DirectionExpression(FieldDirection.Ref, lookRot),
            new IdentifierExpression("dt"));

        var tree = new SyntaxTree
        {
            Members =
            {
                new TypeDeclaration
                {
                    Name = "CamTest",
                    ClassType = ClassType.Class,
                    Members =
                    {
                        new MethodDeclaration
                        {
                            Name = "UpdateRot",
                            ReturnType = new PrimitiveType("void"),
                            Body = new BlockStatement
                            {
                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("rot"), lerp)),
                            },
                        },
                    },
                },
            },
        };

        CompileFixups.MaterializeRefArguments(tree, materializeAllNonAssignable: true);

        using var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        var output = sw.ToString();

        Assert.Contains("var __ref1 = position5 - position6;", output);
        Assert.Contains("var __ref2 = Quaternion.Internal_LookRotation(ref __ref1, ref current);", output);
        Assert.Contains("rot = Quaternion.Internal_Lerp(ref rotation, ref __ref2, dt);", output);
    }

    [Fact]
    public void UnityInlineRecognizer_CollapsesStructuredInlineTieBankersRound()
    {
        var methodBody = new BlockStatement
        {
            new VariableDeclarationStatement(
                new PrimitiveType("float"),
                "num",
                new InvocationExpression(
                    new MemberReferenceExpression(new MemberReferenceExpression(new IdentifierExpression("UnityEngine"), "Random"), "Range"),
                    new PrimitiveExpression(0f),
                    new PrimitiveExpression(28f))),
            new VariableDeclarationStatement(
                new PrimitiveType("double"),
                "num2",
                new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Math"), "Truncate"), new IdentifierExpression("num"))),
            new VariableDeclarationStatement(
                new PrimitiveType("double"),
                "num3",
                new BinaryOperatorExpression(
                    new CastExpression(new PrimitiveType("double"), new IdentifierExpression("num")),
                    BinaryOperatorType.Subtract,
                    new IdentifierExpression("num2"))),
            new IfElseStatement(
                new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.LessThan, new PrimitiveExpression(0f)),
                new BlockStatement
                {
                    new IfElseStatement(
                        new BinaryOperatorExpression(new IdentifierExpression("num3"), BinaryOperatorType.Equality, new PrimitiveExpression(-0.5)),
                        new BlockStatement
                        {
                            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num3"), new IdentifierExpression("num2"))),
                            new IfElseStatement(
                                new BinaryOperatorExpression(
                                    new BinaryOperatorExpression(
                                        new CastExpression(new PrimitiveType("int"), new CastExpression(new PrimitiveType("long"), new IdentifierExpression("num2"))),
                                        BinaryOperatorType.BitwiseAnd,
                                        new PrimitiveExpression(1)),
                                    BinaryOperatorType.InEquality,
                                    new PrimitiveExpression(0)),
                                new BlockStatement
                                {
                                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num3"), AssignmentOperatorType.Add, new PrimitiveExpression(-1.0))),
                                }),
                        },
                        new BlockStatement
                        {
                            new ExpressionStatement(new AssignmentExpression(
                                new IdentifierExpression("num3"),
                                new InvocationExpression(
                                    new MemberReferenceExpression(new IdentifierExpression("Math"), "Ceiling"),
                                    new BinaryOperatorExpression(new CastExpression(new PrimitiveType("double"), new IdentifierExpression("num")), BinaryOperatorType.Add, new PrimitiveExpression(-0.5))))),
                        }),
                },
                new BlockStatement
                {
                    new IfElseStatement(
                        new BinaryOperatorExpression(new IdentifierExpression("num3"), BinaryOperatorType.Equality, new PrimitiveExpression(0.5)),
                        new BlockStatement
                        {
                            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num3"), new IdentifierExpression("num2"))),
                            new IfElseStatement(
                                new BinaryOperatorExpression(
                                    new BinaryOperatorExpression(
                                        new CastExpression(new PrimitiveType("int"), new CastExpression(new PrimitiveType("long"), new IdentifierExpression("num2"))),
                                        BinaryOperatorType.BitwiseAnd,
                                        new PrimitiveExpression(1)),
                                    BinaryOperatorType.InEquality,
                                    new PrimitiveExpression(0)),
                                new BlockStatement
                                {
                                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num3"), AssignmentOperatorType.Add, new PrimitiveExpression(1.0))),
                                }),
                        },
                        new BlockStatement
                        {
                            new ExpressionStatement(new AssignmentExpression(
                                new IdentifierExpression("num3"),
                                new InvocationExpression(
                                    new MemberReferenceExpression(new IdentifierExpression("Math"), "Floor"),
                                    new BinaryOperatorExpression(new CastExpression(new PrimitiveType("double"), new IdentifierExpression("num")), BinaryOperatorType.Add, new PrimitiveExpression(0.5))))),
                        }),
                }),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("id"),
                new CastExpression(new PrimitiveType("int"), new IdentifierExpression("num3")))),
        };

        var tree = new SyntaxTree();
        tree.Members.Add(new UsingDeclaration("UnityEngine"));
        tree.Members.Add(new TypeDeclaration
        {
            Name = "AILocationSelectorScript",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration { ReturnType = new PrimitiveType("int"), Variables = { new VariableInitializer("id") } },
                new MethodDeclaration { Name = "GetNewTarget", Modifiers = Modifiers.Public, ReturnType = new PrimitiveType("void"), Body = methodBody },
            },
        });

        UnityInlineRecognizer.Apply(tree);

        using var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        var output = sw.ToString();

        Assert.Contains("id = Mathf.RoundToInt(UnityEngine.Random.Range(0f, 28f));", output);
        Assert.DoesNotContain("Math.Truncate", output);
        Assert.DoesNotContain("Math.Ceiling", output);
    }

    [Fact]
    public void UnityInlineRecognizer_CollapsesInlineTieBankersRoundWithPostIncrement()
    {
        var methodBody = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("float"), "num",
                new InvocationExpression(
                    new MemberReferenceExpression(
                        new TypeReferenceExpression(new MemberType(new SimpleType("UnityEngine"), "Random")),
                        "Range"),
                    new PrimitiveExpression(1f), new PrimitiveExpression(15f))),
            new VariableDeclarationStatement(new PrimitiveType("double"), "num2",
                new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Math"), "Truncate"), new IdentifierExpression("num"))),
            new VariableDeclarationStatement(new PrimitiveType("double"), "num3",
                new BinaryOperatorExpression(
                    new CastExpression(new PrimitiveType("double"), new IdentifierExpression("num")),
                    BinaryOperatorType.Subtract,
                    new IdentifierExpression("num2"))),
            new IfElseStatement(
                new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.LessThan, new PrimitiveExpression(0f)),
                new BlockStatement
                {
                    new IfElseStatement(
                        new BinaryOperatorExpression(new IdentifierExpression("num3"), BinaryOperatorType.Equality, new PrimitiveExpression(-0.5)),
                        new BlockStatement
                        {
                            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num3"), new IdentifierExpression("num2"))),
                            new IfElseStatement(
                                new BinaryOperatorExpression(
                                    new BinaryOperatorExpression(
                                        new CastExpression(new PrimitiveType("int"), new CastExpression(new PrimitiveType("long"), new IdentifierExpression("num2"))),
                                        BinaryOperatorType.BitwiseAnd,
                                        new PrimitiveExpression(1)),
                                    BinaryOperatorType.InEquality,
                                    new PrimitiveExpression(0)),
                                new BlockStatement
                                {
                                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num3"), AssignmentOperatorType.Add, new PrimitiveExpression(-1.0))),
                                }),
                        },
                        new BlockStatement
                        {
                            new ExpressionStatement(new AssignmentExpression(
                                new IdentifierExpression("num3"),
                                new InvocationExpression(
                                    new MemberReferenceExpression(new IdentifierExpression("Math"), "Ceiling"),
                                    new BinaryOperatorExpression(new CastExpression(new PrimitiveType("double"), new IdentifierExpression("num")), BinaryOperatorType.Add, new PrimitiveExpression(-0.5))))),
                        }),
                },
                new BlockStatement
                {
                    new IfElseStatement(
                        new BinaryOperatorExpression(new IdentifierExpression("num3"), BinaryOperatorType.Equality, new PrimitiveExpression(0.5)),
                        new BlockStatement
                        {
                            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num3"), new IdentifierExpression("num2"))),
                            new IfElseStatement(
                                new BinaryOperatorExpression(
                                    new BinaryOperatorExpression(
                                        new CastExpression(new PrimitiveType("int"), new CastExpression(new PrimitiveType("long"), new IdentifierExpression("num2"))),
                                        BinaryOperatorType.BitwiseAnd,
                                        new PrimitiveExpression(1)),
                                    BinaryOperatorType.InEquality,
                                    new PrimitiveExpression(0)),
                                new BlockStatement
                                {
                                    new ExpressionStatement(new UnaryOperatorExpression(UnaryOperatorType.PostIncrement, new IdentifierExpression("num3"))),
                                }),
                        },
                        new BlockStatement
                        {
                            new ExpressionStatement(new AssignmentExpression(
                                new IdentifierExpression("num3"),
                                new InvocationExpression(
                                    new MemberReferenceExpression(new IdentifierExpression("Math"), "Floor"),
                                    new BinaryOperatorExpression(new CastExpression(new PrimitiveType("double"), new IdentifierExpression("num")), BinaryOperatorType.Add, new PrimitiveExpression(0.5))))),
                        }),
                }),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("id"),
                new CastExpression(new PrimitiveType("int"), new IdentifierExpression("num3")))),
        };

        var tree = new SyntaxTree();
        tree.Members.Add(new UsingDeclaration("UnityEngine"));
        tree.Members.Add(new TypeDeclaration
        {
            Name = "AILocationSelectorScript",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration { ReturnType = new PrimitiveType("int"), Variables = { new VariableInitializer("id") } },
                new MethodDeclaration { Name = "QuarterExclusive", Modifiers = Modifiers.Public, ReturnType = new PrimitiveType("void"), Body = methodBody },
            },
        });

        UnityInlineRecognizer.Apply(tree);

        using var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        var output = sw.ToString();

        Assert.Contains("id = Mathf.RoundToInt(UnityEngine.Random.Range(1f, 15f));", output);
        Assert.DoesNotContain("Math.Truncate", output);
        Assert.DoesNotContain("Math.Ceiling", output);
    }

    [Fact]
    public void LinuxX64_AiLocationSelectorScript_CollapsesToMathfRoundToInt()
    {
        var root = TemplateBuildFixture.RepositoryRoot;
        if (root is null) Assert.Skip("Repository root not found.");
        var linuxDir = Path.Combine(root!, "testdata", "template", "2022362f3", "linux", "64");
        if (!Directory.Exists(linuxDir)) Assert.Skip($"Linux x64 fixture not found at '{linuxDir}'.");

        using var ws = Il2CppWorkspace.Load(linuxDir, Sink(), new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);
        var cs = ws.Render(ws.FindTypes("AILocationSelectorScript").Single(), null, CodeView.CSharp);

        Assert.Contains("Mathf.RoundToInt(UnityEngine.Random.Range(0f, 28f))", cs);
        Assert.Contains("Mathf.RoundToInt(UnityEngine.Random.Range(0f, 15f))", cs);
        Assert.Contains("Mathf.RoundToInt(UnityEngine.Random.Range(1f, 15f))", cs);
        Assert.DoesNotContain("Math.Truncate", cs);
    }

    [Fact]
    public void BclReferenceProvider_DistinguishesCoreClrFromMonoModelsAndSearchDirs()
    {
        var emptyStats = new MetadataStatistics("112", "7000.0", 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
        var coreClrModel = new MetadataModel(
            [
                new AssemblyModel(0, "System.Private.CoreLib", "10.0.0.0", "", "7cec85d7bea7798e", "System.Private.CoreLib.dll", [], [], 1651),
                new AssemblyModel(1, "mscorlib", "4.0.0.0", "", "b77a5c561934e089", "mscorlib.dll", [], [], 0),
            ],
            [], emptyStats);
        var monoModel = new MetadataModel(
            [
                new AssemblyModel(0, "mscorlib", "4.0.0.0", "", "b77a5c561934e089", "mscorlib.dll", [], [], 1661),
            ],
            [], emptyStats);

        Assert.True(BclReferenceProvider.IsCoreClrModel(coreClrModel));
        Assert.False(BclReferenceProvider.IsCoreClrModel(monoModel));

        var tmp = Path.Combine(Path.GetTempPath(), $"il2cppstudio-coreclr-dir-{Guid.NewGuid():N}");
        Directory.CreateDirectory(tmp);
        try
        {
            var fakeCoreLib = Path.Combine(tmp, "System.Private.CoreLib.dll");
            File.WriteAllBytes(fakeCoreLib, []);
            var nonExistentHub = Path.Combine(tmp, "empty-explicit");

            // With an explicit CoreCLR dir containing only System.Private.CoreLib.dll, CoreCLR mode finds it.
            var coreProvider = new BclReferenceProvider(tmp, null, null, NullDiagnosticSink.Instance, isCoreClr: true);
            Assert.True(coreProvider.IsCoreClr);
            Assert.Equal(fakeCoreLib, coreProvider.Find("System.Private.CoreLib"));
            Assert.False(ProjectReferences.SkipDuplicateUnsafe("System.Private.CoreLib", coreProvider));

            // In Mono mode, the synthetic directory (lacking mscorlib.dll) is rejected.
            var monoProvider = new BclReferenceProvider(nonExistentHub, null, null, NullDiagnosticSink.Instance, isCoreClr: false);
            Assert.False(monoProvider.IsCoreClr);
            if (monoProvider.Find("mscorlib") is not null)
                Assert.True(ProjectReferences.SkipDuplicateUnsafe("System.Private.CoreLib", monoProvider));
        }
        finally
        {
            try { Directory.Delete(tmp, recursive: true); } catch { }
        }
    }

    [Fact]
    public void Unity7CoreClr_SetsCoreLibScopeAndMaterializesSystemPrivateCoreLib()
    {
        var root = TemplateBuildFixture.RepositoryRoot;
        if (root is null) Assert.Skip("Repository root not found.");
        var winDir = Path.Combine(root!, "testdata", "template", "700000a23", "windows", "64");
        if (!Directory.Exists(winDir)) Assert.Skip($"Unity 7 Win64 fixture not found at '{winDir}'.");

        using var ws = Il2CppWorkspace.Load(winDir, Sink(), new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = false });
        WorkspaceSetup.Attach(ws);

        Assert.True(BclReferenceProvider.IsCoreClrModel(ws.Model));
        Assert.True(ws.Bcl.IsCoreClr);
        var asmCSharp = ws.Model.Assemblies.First(a => a.Name == "Assembly-CSharp");
        var mod = ws.Stubs.GetModule(ws.Stubs.FindImage(asmCSharp.ImageName)).Module;
        Assert.Equal("System.Private.CoreLib", mod.CorLibTypeFactory.CorLibScope?.Name);

        var tmpRefs = Path.Combine(Path.GetTempPath(), $"il2cppstudio-u7refs-{Guid.NewGuid():N}");
        Directory.CreateDirectory(tmpRefs);
        try
        {
            var refs = ProjectReferences.Materialize(ws, asmCSharp, tmpRefs, ws.Bcl);
            Assert.Contains(refs, r => Path.GetFileName(r).Equals("System.Private.CoreLib.dll", StringComparison.OrdinalIgnoreCase));
        }
        finally
        {
            try { Directory.Delete(tmpRefs, recursive: true); } catch { }
        }
    }
}
