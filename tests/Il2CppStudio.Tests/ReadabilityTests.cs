using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Fingerprinting;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

/// <summary>Readability transforms, SIMD/constant lifting, toolchain detection and the C/C++ type view.</summary>
[Collection(TemplateBuildCollection.Name)]
public sealed class ReadabilityTests(TemplateBuildFixture fx)
{
    private string Render(string type, string? method = null, CodeView view = CodeView.CSharp)
    {
        var ws = fx.Workspace;
        var t = ws.FindTypes(type).Single();
        return ws.Render(t, method is null ? null : t.Methods.First(m => m.Name == method), view);
    }

    [Fact]
    public void StringEquality_And_BoolNormalization()
    {
        Assert.Contains("!audioDevice.isPlaying", Render("AmbienceScript"));
        Assert.DoesNotContain("? 1u : 0u", Render("AmbienceScript"));
        Assert.Contains("hitInfo.transform.tag == \"Player\"", Render("FirstPrizeScript"));
    }

    [Fact]
    public void Simd_VectorCollapse_And_NamedConstants()
    {
        var cam = Render("CameraScript");
        Assert.Contains("offset = transform.position - player.transform.position;", cam);
        Assert.DoesNotContain("unpcklps", cam);
        Assert.Contains("gc.ExitReached();", Render("NearExitTriggerScript"));
        Assert.Contains("RenderSettings.ambientLight = Color.red;", Render("GameControllerScript"));
        Assert.Contains("itemSelect.anchoredPosition = new Vector2(", Render("GameControllerScript"));
        var click = Render("ClickableTest", "Update");
        Assert.Contains("Vector3.Distance(player.position,", click);
        Assert.DoesNotContain("Math.Sqrt", click);
    }

    [Fact]
    public void StaticFields_StringEmpty_And_NoRawGlobals()
    {
        var chat = Render("ChatController");
        Assert.Contains("string.Empty", chat);
        Assert.DoesNotContain("static_fields", chat);
        Assert.DoesNotContain("global_", Render("PlaytimeScript"));
    }

    [Fact]
    public void VtableTailCall_IsLifted()
    {
        var cs = Render("UIController", "SelectDummy");
        Assert.DoesNotContain("throw null", cs);
    }

    [Fact]
    public void ArrayStoreCheck_IsNotANativeCall()
    {
        var cs = Render("EndlessTextScript");
        Assert.DoesNotContain("CallNative", cs);
        Assert.DoesNotContain("!= null)\n\t\t{\n\t\t}", cs.Replace("\r", ""));
    }

    [Fact]
    public void Toolchain_IsMsvcFromRichHeader()
    {
        var tc = fx.Workspace.Toolchain;
        Assert.Equal(NativeCompiler.Msvc, tc.Compiler);
        Assert.Equal("x86-64", tc.Architecture);
    }

    [Fact]
    public void CppTypeView_ShowsHeaderAndImplementation()
    {
        var cpp = Render("DefaultSettingsScript", view: CodeView.Cpp);
        Assert.Contains("DefaultSettingsScript.h", cpp);
        Assert.Contains("DefaultSettingsScript.cpp", cpp);
        Assert.Contains("DefaultSettingsScript_CloseOptions_m", cpp);
    }

    [Fact]
    public void Output_HasOnlyLegalIdentifiers()
    {
        var cs = Render("ControlsMenu");
        Assert.DoesNotContain("<>1__state", cs);
        Assert.DoesNotContain("System_Collections_IEnumerator_Current", cs);
    }

    [Fact]
    public void NoBackup_2018Win_And_2022Win_ProduceCleanMathGameScriptAndInputManager()
    {
        var root = TemplateBuildFixture.RepositoryRoot;
        if (root is null) Assert.Skip("Repository root not found.");

        var dir2018 = Path.Combine(root!, "testdata", "template il2cpp 2018 win");
        if (!Directory.Exists(dir2018)) Assert.Skip($"Test target '{dir2018}' not found.");
        var sink2018 = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using (var ws2018 = Il2CppWorkspace.Load(dir2018, sink2018, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true }))
        {
            WorkspaceSetup.Attach(ws2018);
            var math2018Cs = ws2018.Render(Assert.Single(ws2018.FindTypes("MathGameScript")), null, CodeView.CSharp);
            Assert.Contains("Input.GetKeyDown(\"return\")", math2018Cs);
            Assert.DoesNotContain("GetKeyDownString", math2018Cs);

            // Ensure MemoryResolver handles nested value-type sub-fields without recursion/stack overflow.
            var skewCs = ws2018.Render(Assert.Single(ws2018.FindTypes("SkewTextExample")), null, CodeView.CSharp);
            Assert.Contains("class SkewTextExample", skewCs);
        }

        var dir2022 = Path.Combine(root!, "testdata", "template il2cpp 2022 win");
        if (!Directory.Exists(dir2022)) Assert.Skip($"Test target '{dir2022}' not found.");
        var sink2022 = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using (var ws2022 = Il2CppWorkspace.Load(dir2022, sink2022, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true }))
        {
            WorkspaceSetup.Attach(ws2022);
            var agent = Assert.Single(ws2022.FindTypes("AgentTest"));
            var startCs = ws2022.Render(agent, agent.Methods.First(m => m.Name == "Start"), CodeView.CSharp);
            Assert.Contains("agent = GetComponent<NavMeshAgent>();", startCs);
            Assert.DoesNotContain("CallNative", startCs);

            var mathCs = ws2022.Render(Assert.Single(ws2022.FindTypes("MathGameScript")), null, CodeView.CSharp);
            Assert.DoesNotContain("sub_1A4110", mathCs);
            Assert.DoesNotContain("sub_1A4D80", mathCs);
        }
    }

    [Fact]
    public void NoBackup_AndroidArm64_ElidesCovarianceAndColdThrowStubs()
    {
        var root = TemplateBuildFixture.RepositoryRoot;
        if (root is null) Assert.Skip("Repository root not found.");

        var apk = Path.Combine(root!, "testdata", "Template il2cpp android", "Baldi's Basics Classic.arm64-v8a.apk");
        if (!File.Exists(apk)) Assert.Skip($"Test APK not found at '{apk}'.");

        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var ws = Il2CppWorkspace.Load(apk, sink, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        var mathCs = ws.Render(Assert.Single(ws.FindTypes("MathGameScript")), null, CodeView.CSharp);
        Assert.DoesNotContain("sub_E6F7FC", mathCs);

        var bullyCs = ws.Render(Assert.Single(ws.FindTypes("BullyScript")), null, CodeView.CSharp);
        Assert.DoesNotContain("sub_E6F914", bullyCs);

        // Call return values spilled to stack before ToString / Box / float getters
        var scoreCs = ws.Render(Assert.Single(ws.FindTypes("ScoreScript")), null, CodeView.CSharp);
        Assert.Contains("PlayerPrefs.GetInt(\"CurrentBooks\")", scoreCs);
        Assert.DoesNotContain("default(int)", scoreCs);

        var endlessTextCs = ws.Render(Assert.Single(ws.FindTypes("EndlessTextScript")), null, CodeView.CSharp);
        Assert.Contains("PlayerPrefs.GetInt(\"HighBooks\")", endlessTextCs);
        Assert.DoesNotContain("default(int)", endlessTextCs);

        var detentionCs = ws.Render(Assert.Single(ws.FindTypes("DetentionTextScript")), null, CodeView.CSharp);
        Assert.Contains("Math.Ceiling", detentionCs);
        Assert.DoesNotContain("default(int)", detentionCs);

        var mouseSliderCs = ws.Render(Assert.Single(ws.FindTypes("MouseSliderScript")), null, CodeView.CSharp);
        Assert.Contains("slider.value = PlayerPrefs.GetFloat(\"MouseSensitivity\")", mouseSliderCs);

        // Merge points (csel, external/virtual tail calls, converged field pointers)
        var moveCs = ws.Render(Assert.Single(ws.FindTypes("PlayerMovement")), null, CodeView.CSharp);
        Assert.Contains("runSpeed : walkSpeed", moveCs);
        Assert.DoesNotContain("= 0L;", moveCs);

        var camCs = ws.Render(Assert.Single(ws.FindTypes("CameraScript")), null, CodeView.CSharp);
        Assert.Contains(".rotation = new Quaternion(", camCs);

        var uiSettingsCs = ws.Render(Assert.Single(ws.FindTypes("UiSettings")), null, CodeView.CSharp);
        Assert.Contains("PlayerPrefs.SetInt(\"UiHeight\", value);", uiSettingsCs);
        Assert.DoesNotContain("PlayerPrefs.SetInt(\"UiHeight\", default(int))", uiSettingsCs);

        var startBtnCs = ws.Render(Assert.Single(ws.FindTypes("StartButton")), null, CodeView.CSharp);
        Assert.Contains("\"endless\"", startBtnCs);
        Assert.Contains("\"story\"", startBtnCs);

        var principalCs = ws.Render(Assert.Single(ws.FindTypes("PrincipalScript")), null, CodeView.CSharp);
        Assert.Contains("audNoFaculty", principalCs);
        Assert.Contains("audNoRunning", principalCs);
        Assert.Contains("audNoDrinking", principalCs);
        Assert.Contains("audNoEscaping", principalCs);

        // Large struct returns/args (Ray) & array indexing / loop bounds / packed stores / base calls
        var notebookCs = ws.Render(Assert.Single(ws.FindTypes("NotebookScript")), null, CodeView.CSharp);
        Assert.Contains("ScreenPointToRay", notebookCs);
        Assert.Contains("Physics.Raycast(ray, out RaycastHit hitInfo)", notebookCs);
        Assert.DoesNotContain("default(Ray)", notebookCs);

        var uiMgrCs = ws.Render(Assert.Single(ws.FindTypes("UiManager")), null, CodeView.CSharp);
        Assert.Contains("referenceResolution", uiMgrCs);
        Assert.Contains("array[num5]", uiMgrCs);
        Assert.Contains("< array.Length", uiMgrCs);
        Assert.DoesNotContain("/ 8", uiMgrCs);
        Assert.DoesNotContain("num5 + 1", uiMgrCs);

        var alarmCs = ws.Render(Assert.Single(ws.FindTypes("AlarmClockScript")), null, CodeView.CSharp);
        Assert.Contains("timeLeft = 30f;", alarmCs);
        Assert.Contains("lifeSpan = 35f;", alarmCs);

        var inputMgrCs = ws.Render(Assert.Single(ws.FindTypes("InputManager")), null, CodeView.CSharp);
        Assert.Contains("base.Awake();", inputMgrCs);
        Assert.Contains("!= 13", inputMgrCs);
        Assert.DoesNotContain("/ 8", inputMgrCs);

        // Coroutine factory reconstruction (state machine class hidden), 16-byte SIMD field init
        var defSettingsCs = ws.Render(Assert.Single(ws.FindTypes("DefaultSettingsScript")), null, CodeView.CSharp);
        Assert.Contains("coroutine reconstructed from <CloseOptions>d__1.MoveNext", defSettingsCs);
        Assert.Contains("yield return new WaitForEndOfFrame();", defSettingsCs);
        Assert.DoesNotContain("_CloseOptions_d__1", defSettingsCs);
        Assert.DoesNotContain("throw null;", defSettingsCs);
        Assert.DoesNotContain("sub_E6F90C", defSettingsCs);

        var dpScalerCs = ws.Render(Assert.Single(ws.FindTypes("DpCanvasScaler")), null, CodeView.CSharp);
        Assert.Contains("100f", dpScalerCs);
        Assert.Contains("96f", dpScalerCs);
        Assert.DoesNotContain("m_ReferencePixelsPerUnit = 0L;", dpScalerCs);

        // Inlined IEEE banker's rounding (Mathf.RoundToInt) + dead label/temp pruning
        var aiLocCs = ws.Render(Assert.Single(ws.FindTypes("AILocationSelectorScript")), null, CodeView.CSharp);
        Assert.Contains("id = Mathf.RoundToInt(", aiLocCs);
        Assert.DoesNotContain("((Mathf.RoundToInt(", aiLocCs);
        Assert.DoesNotContain("goto IL_", aiLocCs);
        Assert.DoesNotContain("Math.Truncate", aiLocCs);

        var ambienceCs = ws.Render(Assert.Single(ws.FindTypes("AmbienceScript")), null, CodeView.CSharp);
        Assert.Contains("Mathf.RoundToInt(", ambienceCs);
        Assert.DoesNotContain("goto IL_", ambienceCs);
        Assert.DoesNotContain("double num6 = default(double);", ambienceCs);

        var debugFirstCs = ws.Render(Assert.Single(ws.FindTypes("DebugFirstPrizeScript")), null, CodeView.CSharp);
        Assert.Contains("Mathf.RoundToInt(", debugFirstCs);
        Assert.DoesNotContain("goto IL_", debugFirstCs);
        Assert.DoesNotContain("double num5 = default(double);", debugFirstCs);

        Assert.Contains("Mathf.RoundToInt(", bullyCs);
        Assert.DoesNotContain("9218868437227405312L", bullyCs);

        // Compile-breaking AST fixes (--16, undeclared locals after Mathf.RoundToInt collapse)
        var firstSpriteCs = ws.Render(Assert.Single(ws.FindTypes("FirstPrizeSpriteScript")), null, CodeView.CSharp);
        Assert.DoesNotContain("--16", firstSpriteCs);

        var firstPrizeCs = ws.Render(Assert.Single(ws.FindTypes("FirstPrizeScript")), null, CodeView.CSharp);
        Assert.DoesNotContain("float value = 5f;", firstPrizeCs);
        Assert.Contains("double num3 = default(double);", firstPrizeCs);

        Assert.DoesNotContain("sub_21703EC", mathCs);
        Assert.Contains("questionText3.text =", mathCs);
        Assert.Contains("\")+\"", mathCs);
        Assert.Contains("\"X\"", mathCs);
        Assert.DoesNotContain("~value", mathCs);
        Assert.Contains("audioQueue[audioInQueue] = sound;", mathCs);
        Assert.Contains("audioQueue[num3 / 8 - 4] = audioQueue[", mathCs);

        // Tail-calls & ARM64 jump tables (switch statements)
        var audioQCs = ws.Render(Assert.Single(ws.FindTypes("AudioQueueScript")), null, CodeView.CSharp);
        Assert.Contains("PlayQueue();", audioQCs);
        Assert.Contains("audioQueue[audioInQueue] = sound;", audioQCs);
        Assert.Contains("audioQueue[num3 / 8 - 4] = audioQueue[", audioQCs);

        var gcCs = ws.Render(Assert.Single(ws.FindTypes("GameControllerScript")), null, CodeView.CSharp);
        Assert.Contains("switch (item[itemSelected] - 1)", gcCs);
        Assert.Contains("SetActive(value: true)", gcCs);
        Assert.Contains("item[itemSelected] = 0;", gcCs);
        Assert.Contains("item[id] = 0;", gcCs);
        Assert.Contains("if (exitsReached == 1)", gcCs);
        Assert.DoesNotContain("if (exitsReached == 0)", gcCs);

        Assert.Contains("case 0:", uiSettingsCs);
        Assert.Contains("toggle = sAuto;", uiSettingsCs);
        Assert.Contains("toggle = sSmall;", uiSettingsCs);

        // Array element stores & field swap coherence
        Assert.Contains("currentKeyStates[(int)num] =", inputMgrCs);
        Assert.DoesNotContain("previousKeyStates = currentKeyStates;\r\n\t\tcurrentKeyStates = previousKeyStates;", inputMgrCs);
        Assert.DoesNotContain("previousKeyStates = currentKeyStates;\n\t\tcurrentKeyStates = previousKeyStates;", inputMgrCs);

        // Packed 16-bit strh bool stores
        var jumpRopeCs = ws.Render(Assert.Single(ws.FindTypes("JumpRopeScript")), null, CodeView.CSharp);
        Assert.Contains("ropeHit = true;", jumpRopeCs);
        Assert.Contains("jumpStarted = false;", jumpRopeCs);

        Assert.Contains("active = false;", bullyCs);
        Assert.Contains("spoken = false;", bullyCs);

        var playerCs = ws.Render(Assert.Single(ws.FindTypes("PlayerScript")), null, CodeView.CSharp);
        Assert.Contains("hugging = false;", playerCs);
        Assert.Contains("\"1st Prize\"", playerCs);

        // ORN string == + distance conditions & PrincipalScript compound field condition
        var pickupCs = ws.Render(Assert.Single(ws.FindTypes("PickupScript")), null, CodeView.CSharp);
        Assert.Contains("\"Pickup_EnergyFlavoredZestyBar\"", pickupCs);
        Assert.Contains("\"Pickup_BSODA\"", pickupCs);

        Assert.Contains("== \"Notebook\"", notebookCs);
        var endlessNbCs = ws.Render(Assert.Single(ws.FindTypes("EndlessNotebookScript")), null, CodeView.CSharp);
        Assert.Contains("== \"Notebook\"", endlessNbCs);
        var clickableCs = ws.Render(Assert.Single(ws.FindTypes("ClickableTest")), null, CodeView.CSharp);
        Assert.Contains("== \"Notebook\"", clickableCs);

        Assert.DoesNotContain("timeSeenRuleBreak + deltaTime >= 0.5f", principalCs);
        Assert.Contains("timeSeenRuleBreak >= 0.5f", principalCs);

        // Group 1: String/constant merge points, .rodata switch tables, bit-reinterpreted floats, ref deref
        var controlsCs = ws.Render(Assert.Single(ws.FindTypes("ControlsMenu")), null, CodeView.CSharp);
        Assert.Contains("result = \"ESC\";", controlsCs);
        Assert.Contains("result = \"Middle Mouse Button\";", controlsCs);
        Assert.Contains("inputMan.KeyboardMapping", controlsCs);

        Assert.Contains("case InputAction.MoveLeft:", inputMgrCs);
        Assert.Contains("case InputAction.PauseOrCancel:", inputMgrCs);
        Assert.Contains("return action.ToString();", inputMgrCs);
        Assert.Contains("KeyboardMapping[(InputAction)num] = defaultBinding;", inputMgrCs);
        Assert.Contains("result = \"Left Mouse Button\";", inputMgrCs);

        Assert.Contains("\"/7 Notebooks\"", gcCs);
        Assert.Contains("\" Notebooks\"", gcCs);
        Assert.Contains("\"BSODAMachine\"", gcCs);
        Assert.Contains("\"ZestyMachine\"", gcCs);
        Assert.Contains("\"PayPhone\"", gcCs);
        Assert.Contains("\"1st Prize\"", gcCs);

        var gameOverCs = ws.Render(Assert.Single(ws.FindTypes("GameOverScript")), null, CodeView.CSharp);
        Assert.Contains("sprite = images[(int)num3];", gameOverCs);
        Assert.DoesNotContain("rare = ref", gameOverCs);

        Assert.Contains("640f", uiMgrCs);
        Assert.Contains("480f", uiMgrCs);
        Assert.Contains("800f", uiMgrCs);
        Assert.Contains("600f", uiMgrCs);
        Assert.Contains("900f", uiMgrCs);
        Assert.Contains("720f", uiMgrCs);
        Assert.Contains("1024f", uiMgrCs);
        Assert.DoesNotContain("NativeIntrinsics.Reinterpret<float>", uiMgrCs);

        // Group 2: Vector3/NEON, FMAXNM, coroutine state preservation, z component preservation
        var baldiCs = ws.Render(Assert.Single(ws.FindTypes("BaldiScript")), null, CodeView.CSharp);
        Assert.Contains("position.z", baldiCs);
        var craftersCs = ws.Render(Assert.Single(ws.FindTypes("CraftersScript")), null, CodeView.CSharp);
        Assert.Contains("position.z", craftersCs);
        Assert.Contains("Math.Max(stamina - staminaDrop", moveCs);
        Assert.Contains("Vector3.up", playerCs);
        Assert.Contains("yield return null;", gcCs);
        Assert.Contains("coroutine reconstructed from <BootAnimation>d__19.MoveNext", gcCs);
        Assert.DoesNotContain("_BootAnimation_d__19", gcCs);
        Assert.Contains("yield break;", gcCs);

        Assert.Contains("coroutine reconstructed from <CheatText>d__11.MoveNext", mathCs);
        Assert.Contains("yield return new WaitForEndOfFrame();", mathCs);
        Assert.DoesNotContain("_CheatText_d__11", mathCs);

        Assert.Contains("coroutine reconstructed from <RebindCoroutine>d__15.MoveNext", controlsCs);
        Assert.DoesNotContain("_RebindCoroutine_d__15", controlsCs);

        Assert.Contains("Quaternion.Euler(", playerCs);
        Assert.Contains("eulerAngles", playerCs);
        Assert.DoesNotContain("0.017453292f", playerCs);

        Assert.Contains("ref RaycastHit reference = ref hitInfo2;", gcCs);
        Assert.Contains("reference = ref hitInfo2;", gcCs);
        Assert.DoesNotContain("m_FaceID = 0", gcCs);

        var envMapCs = ws.Render(Assert.Single(ws.FindTypes("EnvMapAnimator")), null, CodeView.CSharp);
        Assert.Contains("Vector3.one", envMapCs);

        // Group 3: Struct/enumerator recovery, interface diamonds, HasFieldRva / InitializeArray
        Assert.Contains("KeyboardMapping.GetEnumerator()", inputMgrCs);
        Assert.Contains("enumerator.MoveNext()", inputMgrCs);
        Assert.DoesNotContain("enumerator2 = enumerator;", inputMgrCs);
        Assert.Contains("enumerator.Current", inputMgrCs);
        Assert.Contains("enumerator.Current.Key", inputMgrCs);
        Assert.DoesNotContain("current.Value.secondaryKey =", inputMgrCs);
        Assert.Contains("new List<KeyCode>(simulatedKeys.Keys).GetEnumerator()", inputMgrCs);

        var debugCs = ws.Render(Assert.Single(ws.FindTypes("DebugScript")), null, CodeView.CSharp);
        Assert.Contains("enumerator.MoveNext()", debugCs);
        Assert.Contains("(KeyCode)enumerator.Current", debugCs);
        Assert.DoesNotContain("sub_E6F804", debugCs);
        Assert.Contains("Dispose();", debugCs);
        Assert.DoesNotContain("arm64_indirect", debugCs);

        Assert.Contains("15, 30, 45, 60, 99", principalCs);
        Assert.DoesNotContain("_outSlot", principalCs);
        var monoScriptCs = ws.FindTypes("UnitySourceGeneratedAssemblyMonoScriptTypes_v1")
            .Select(t => ws.Render(t, null, CodeView.CSharp))
            .First(s => s.Contains("new byte[6521]"));
        Assert.Contains("new byte[6521]", monoScriptCs);
        Assert.DoesNotContain("LdMemberToken", monoScriptCs);

        // Group 4: Custom attributes, generic constraints, optional parameter defaults
        Assert.Contains("[Header(\"UI Elements\")]", controlsCs);
        Assert.Contains("[SerializeField]", controlsCs);
        Assert.Contains("KeyCode secondaryKey = KeyCode.None", inputMgrCs);
        Assert.Contains("[RequireComponent(typeof(Canvas))]", dpScalerCs);
        Assert.Contains("[ExecuteInEditMode]", dpScalerCs);
        Assert.Contains("[AddComponentMenu(\"Layout/DP Canvas Scaler\")]", dpScalerCs);
        Assert.Contains("[Tooltip(", dpScalerCs);
        var singletonCs = ws.Render(ws.FindTypes("Singleton`1").First(), null, CodeView.CSharp);
        Assert.Contains("where T : Component", singletonCs);
        Assert.Contains("[RuntimeInitializeOnLoadMethod]", singletonCs);

        // Group 5: Precise AccessRelaxer visibility & stripped-const Rad2Deg fallback
        Assert.Contains("private IEnumerator RebindCoroutine(", controlsCs);
        Assert.DoesNotContain("internal IEnumerator RebindCoroutine", controlsCs);
        Assert.Contains("private IEnumerator BootAnimation()", gcCs);
        Assert.Contains("private IEnumerator Teleporter()", gcCs);
        Assert.Contains("private IEnumerator CheatText(", mathCs);
        Assert.Contains("private IEnumerator BootTimer()", playerCs);
        Assert.Contains("private IEnumerator LogDissappear()", debugCs);
        Assert.Contains("private IEnumerator Start()", envMapCs);

        Assert.Contains("protected virtual void Awake()", singletonCs);
        Assert.DoesNotContain("protected internal", singletonCs);
        Assert.Contains("protected override void Awake()", inputMgrCs);
        Assert.DoesNotContain("protected internal", inputMgrCs);

        Assert.Contains("private int audioInQueue;", audioQCs);
        Assert.DoesNotContain("widened because", audioQCs);
        var doorCs = ws.Render(Assert.Single(ws.FindTypes("DoorScript")), null, CodeView.CSharp);
        Assert.Contains("private bool bDoorLocked;", doorCs);
        Assert.DoesNotContain("widened because", doorCs);

        var vertexShakeACs = ws.Render(Assert.Single(ws.FindTypes("VertexShakeA")), null, CodeView.CSharp);
        Assert.Contains("Quaternion.Euler(", vertexShakeACs);
        Assert.DoesNotContain("Mathf.Rad2Deg", vertexShakeACs);
        var vertexShakeBCs = ws.Render(Assert.Single(ws.FindTypes("VertexShakeB")), null, CodeView.CSharp);
        Assert.Contains("Quaternion.Euler(", vertexShakeBCs);
        Assert.DoesNotContain("Mathf.Rad2Deg", vertexShakeBCs);
    }

    [Fact]
    public void NoBackup_2022Win_ZeroErrorLogs_AndCleanLifting()
    {
        var root = TemplateBuildFixture.RepositoryRoot;
        if (root is null) Assert.Skip("Repository root not found.");

        var dir2022 = Path.Combine(root!, "testdata", "template il2cpp 2022 win");
        if (!Directory.Exists(dir2022)) Assert.Skip($"Test target '{dir2022}' not found.");

        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var ws = Il2CppWorkspace.Load(dir2022, sink, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        var tempDir = Path.Combine(Path.GetTempPath(), $"il2cpp_test_2022_{Guid.NewGuid():N}");
        try
        {
            var summary = ExportService.ExportAll(
                ws,
                tempDir,
                includeIl: false,
                filter: a => string.Equals(Path.GetFileNameWithoutExtension(a.Name), "Assembly-CSharp", StringComparison.OrdinalIgnoreCase));
            Assert.Single(summary.Assemblies);
            var errLog = Path.Combine(tempDir, "Assembly-CSharp_Error_Logs.txt");
            Assert.False(File.Exists(errLog), File.Exists(errLog) ? File.ReadAllText(errLog) : string.Empty);
        }
        finally
        {
            if (Directory.Exists(tempDir)) Directory.Delete(tempDir, recursive: true);
        }

        var moveCs = ws.Render(Assert.Single(ws.FindTypes("PlayerMovement")), null, CodeView.CSharp);
        Assert.Contains(".normalized", moveCs);
        Assert.Contains("walkSpeed", moveCs);
        Assert.Contains("runSpeed", moveCs);
        Assert.DoesNotContain("default(int)", moveCs);
        Assert.DoesNotContain("new Ray(", moveCs);
        Assert.DoesNotContain("NativeIntrinsics", moveCs);

        var startBtnCs = ws.Render(Assert.Single(ws.FindTypes("StartButton")), null, CodeView.CSharp);
        Assert.Contains("\"story\"", startBtnCs);
        Assert.Contains("\"endless\"", startBtnCs);

        var gcCs = ws.Render(Assert.Single(ws.FindTypes("GameControllerScript")), null, CodeView.CSharp);
        Assert.Contains("\"/7 Notebooks\"", gcCs);
        Assert.Contains("\" Notebooks\"", gcCs);
        Assert.Contains("if (itemSelected < 0)", gcCs);
        Assert.DoesNotContain("itemSelected - 1 < 0", gcCs);

        var mathCs = ws.Render(Assert.Single(ws.FindTypes("MathGameScript")), null, CodeView.CSharp);
        Assert.Contains("tMP_InputField.text + value", mathCs);
        Assert.DoesNotContain("int num = default(int)", mathCs);
        Assert.DoesNotContain("questionText3.text = default(string)", mathCs);

        var detentionCs = ws.Render(Assert.Single(ws.FindTypes("DetentionTextScript")), null, CodeView.CSharp);
        Assert.Contains("string.Empty", detentionCs);
        Assert.DoesNotContain("default(string)", detentionCs);

        var inputMgrCs = ws.Render(Assert.Single(ws.FindTypes("InputManager")), null, CodeView.CSharp);
        Assert.Contains("new List<KeyCode>(simulatedKeys.Keys).GetEnumerator()", inputMgrCs);
        Assert.DoesNotContain("default(System.Collections.Generic.ICollection<", inputMgrCs);
        Assert.Contains("value.previousFrame = simulatedKeyState.currentFrame;", inputMgrCs);
        Assert.Contains("out var result", inputMgrCs);
        Assert.Contains("primaryKey = result;", inputMgrCs);
        Assert.Contains("secondaryKey = result2;", inputMgrCs);
        Assert.Contains("value.primaryKey = (KeyCode)primaryKey;", inputMgrCs);
        Assert.Contains("value.secondaryKey = (KeyCode)secondaryKey;", inputMgrCs);
        Assert.DoesNotContain("\t\t\tprimaryKey = default(int);", inputMgrCs);
        Assert.Contains("value.primaryKey = KeyCode.None;", inputMgrCs);
        Assert.Contains("value.secondaryKey = KeyCode.None;", inputMgrCs);
        Assert.DoesNotContain("0L >>> 32", inputMgrCs);
        Assert.Contains("(newKey == KeyCode.None) ? value.primaryKey : newKey", inputMgrCs);
        Assert.Contains("(secondaryKey == KeyCode.None) ? value.secondaryKey : secondaryKey", inputMgrCs);
        Assert.Contains("value.currentFrame = true;", inputMgrCs);
        Assert.DoesNotContain("value2.previousFrame = false;", inputMgrCs);
        Assert.Contains("flag = true;", inputMgrCs);
        Assert.Contains("GetKeyState(value.secondaryKey)", inputMgrCs);
        Assert.Contains("return KeyCodeToDisplayString(key);", inputMgrCs);
        Assert.DoesNotContain("return KeyCodeToDisplayString(inputBinding.primaryKey);", inputMgrCs);

        var controlsCs = ws.Render(Assert.Single(ws.FindTypes("ControlsMenu")), null, CodeView.CSharp);
        Assert.Contains("inputMan.ClearSecondaryKey(", controlsCs);
        Assert.Contains("inputMan.ClearPrimaryKey(", controlsCs);
        Assert.DoesNotContain("0L >>> 32", controlsCs);
        Assert.Contains("+ 323", controlsCs);
        Assert.Contains("value.secondaryKey = ((keyCode2 == KeyCode.None) ? value.secondaryKey : keyCode2);", controlsCs);

        var playerCs = ws.Render(Assert.Single(ws.FindTypes("PlayerScript")), null, CodeView.CSharp);
        Assert.Contains(".normalized", playerCs);
        Assert.DoesNotContain("new Ray(", playerCs);
        Assert.DoesNotContain("NativeIntrinsics", playerCs);

        var pickupCs = ws.Render(Assert.Single(ws.FindTypes("PickupAnimationScript")), null, CodeView.CSharp);
        Assert.Contains("Math.Sin", pickupCs);
        Assert.DoesNotContain("NativeIntrinsics", pickupCs);

        var simpleCs = ws.Render(Assert.Single(ws.FindTypes("SimpleScript")), null, CodeView.CSharp);
        Assert.Contains("% 1000f", simpleCs);
        Assert.DoesNotContain("CallNative", simpleCs);
        Assert.DoesNotContain("NativeIntrinsics", simpleCs);

        var validatorCs = ws.Render(Assert.Single(ws.FindTypes("TMP_PhoneNumberValidator")), null, CodeView.CSharp);
        Assert.Contains("switch (", validatorCs);
        Assert.DoesNotContain("NativeIntrinsics", validatorCs);
    }

    [Fact]
    public void GlobalReadabilityPasses_CleanConcatVectorOperatorsAndDeadDefaultLocals()
    {
        var mathNewProblem = Render("MathGameScript", "NewProblem");
        Assert.Contains("\"SOLVE MATH Q\" + problem", mathNewProblem);
        Assert.DoesNotContain("new object[", mathNewProblem);

        var endlessStart = Render("EndlessTextScript", "Start");
        Assert.Contains("\"\\nHigh Score: \" + PlayerPrefs.GetInt(\"HighBooks\") + \" Notebooks\"", endlessStart);
        Assert.DoesNotContain("new object[", endlessStart);
        Assert.DoesNotContain("string.Concat", endlessStart);

        var quarterStart = Render("QuarterSpawnScript", "Start");
        Assert.Contains("transform.position = Vector3.up * 4f + location.position;", quarterStart);
        Assert.DoesNotContain("new Vector3(", quarterStart);

        var billboardLate = Render("Billboard", "LateUpdate");
        Assert.Contains("m_Camera.transform.rotation * Vector3.forward", billboardLate);
        Assert.DoesNotContain("new Vector3(", billboardLate);

        var principalFixed = Render("PrincipalScript", "FixedUpdate");
        Assert.Contains("aim = player.position - transform.position;", principalFixed);
        Assert.Contains("aim = bully.position - transform.position;", principalFixed);
        Assert.DoesNotContain("new Vector3(", principalFixed);

        var inputLoad = Render("InputManager", "Load");
        Assert.Contains("int num = 0;", inputLoad);
        Assert.DoesNotContain("int num = default(int);", inputLoad);

        var controlsReset = Render("ControlsMenu", "ResetKey");
        Assert.Contains("int key = currentActionIndex;", controlsReset);
        Assert.DoesNotContain("int key = default(int);", controlsReset);

        var playerMove = Render("PlayerScript", "PlayerMove");
        Assert.DoesNotContain("float num2 = default(float);", playerMove);
    }

    [Fact]
    public void StringConcatFolder_NonStringFirstTwoArgs_EmitsStringConcatCall()
    {
        var tree = new SyntaxTree();
        var body = new BlockStatement();
        body.Statements.Add(new VariableDeclarationStatement(
            new PrimitiveType("object").MakeArrayType(),
            "array",
            new ArrayCreateExpression { Type = new PrimitiveType("object"), Arguments = { new PrimitiveExpression(2) } }));
        body.Statements.Add(new ExpressionStatement(new AssignmentExpression(
            new IndexerExpression(new IdentifierExpression("array"), new PrimitiveExpression(0)),
            new PrimitiveExpression(1))));
        body.Statements.Add(new ExpressionStatement(new AssignmentExpression(
            new IndexerExpression(new IdentifierExpression("array"), new PrimitiveExpression(1)),
            new PrimitiveExpression(2))));
        body.Statements.Add(new VariableDeclarationStatement(
            new PrimitiveType("string"),
            "s",
            new InvocationExpression(
                new MemberReferenceExpression(new TypeReferenceExpression(new PrimitiveType("string")), "Concat"),
                new IdentifierExpression("array"))));

        tree.Members.Add(new MethodDeclaration
        {
            Name = "M",
            ReturnType = new PrimitiveType("void"),
            Body = body,
        });

        StringConcatFolder.Apply(tree);

        var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        var output = sw.ToString();
        Assert.Contains("string.Concat(1, 2)", output);
        Assert.DoesNotContain("1 + 2", output);
    }

    [Fact]
    public void NullGuardCleaner_RewritesObjectCastAndUnwrapsThrowNullGuards()
    {
        var tree = new SyntaxTree();

        var unwrapMethod = new MethodDeclaration { Name = "Unwrap", ReturnType = new PrimitiveType("void"), Body = new BlockStatement() };
        unwrapMethod.Body.Statements.Add(new IfElseStatement(
            new BinaryOperatorExpression(
                new CastExpression(new PrimitiveType("object"), new IdentifierExpression("x")),
                BinaryOperatorType.InEquality,
                new NullReferenceExpression()),
            new BlockStatement
            {
                Statements =
                {
                    new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Foo"))),
                    new ReturnStatement(),
                },
            }));
        unwrapMethod.Body.Statements.Add(new ThrowStatement(new NullReferenceExpression()));
        tree.Members.Add(unwrapMethod);

        var conservMethod = new MethodDeclaration { Name = "Conservative", ReturnType = new PrimitiveType("void"), Body = new BlockStatement() };
        conservMethod.Body.Statements.Add(new IfElseStatement(
            new BinaryOperatorExpression(
                new CastExpression(new PrimitiveType("object"), new IdentifierExpression("u")),
                BinaryOperatorType.InEquality,
                new NullReferenceExpression()),
            new BlockStatement
            {
                Statements = { new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Foo"))) },
            }));
        tree.Members.Add(conservMethod);

        NullGuardCleaner.Apply(tree);

        var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        var output = sw.ToString();
        Assert.DoesNotContain("throw null", output);
        Assert.DoesNotContain("(object)", output);
        Assert.Contains("if (u is not null)", output);
    }

    [Fact]
    public void NullGuardCleaner_RespellsNullConditionalAssignmentAndVarNullOut()
    {
        var method = new MethodDeclaration
        {
            Name = "M",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new ExpressionStatement(new AssignmentExpression(
                    new IndexerExpression(
                        new UnaryOperatorExpression(UnaryOperatorType.NullConditional,
                            new IdentifierExpression("args")),
                        new PrimitiveExpression("key")),
                    new PrimitiveExpression(1))),
                new VariableDeclarationStatement(new SimpleType("var"), "value",
                    new NullReferenceExpression()),
                new ExpressionStatement(new InvocationExpression(
                    new MemberReferenceExpression(new IdentifierExpression("map"), "TryGetValue"),
                    new PrimitiveExpression(0),
                    new DirectionExpression(FieldDirection.Out, new IdentifierExpression("value")))),
            },
        };
        var tree = new SyntaxTree { Members = { method } };

        NullGuardCleaner.Apply(tree);
        NullGuardCleaner.RespellVarNullOutLocals(tree);

        var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        var output = sw.ToString();
        Assert.Contains("if (args != null)", output);
        Assert.Contains("args[\"key\"] = 1;", output);
        Assert.DoesNotContain("args?[", output);
        Assert.Contains("out var value", output);
        Assert.DoesNotContain("var value = null", output);
    }

    [Fact]
    public void NullGuardCleaner_CollapsesObjectCastChainToSlotType()
    {
        var dictObject = new SimpleType("Dictionary",
            new PrimitiveType("string"), new PrimitiveType("object"));
        var dictT = new SimpleType("Dictionary",
            new PrimitiveType("string"), new SimpleType("T"));
        var type = new TypeDeclaration
        {
            Name = "Widget",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration
                {
                    ReturnType = (AstType)dictObject.Clone(),
                    Variables = { new VariableInitializer("_json") },
                },
                new MethodDeclaration
                {
                    Name = "Set",
                    ReturnType = new PrimitiveType("void"),
                    Parameters =
                    {
                        new ParameterDeclaration
                        {
                            Type = (AstType)dictObject.Clone(), Name = "value",
                        },
                    },
                    Body = new BlockStatement
                    {
                        new ExpressionStatement(new AssignmentExpression(
                            new MemberReferenceExpression(new ThisReferenceExpression(), "_json"),
                            new CastExpression((AstType)dictT.Clone(),
                                new CastExpression(new PrimitiveType("object"),
                                    new CastExpression((AstType)dictObject.Clone(),
                                        new CastExpression(new PrimitiveType("object"),
                                            new CastExpression((AstType)dictT.Clone(),
                                                new CastExpression(new PrimitiveType("object"),
                                                    new IdentifierExpression("value"))))))))),
                    },
                },
            },
        };
        var tree = new SyntaxTree { Members = { type } };

        NullGuardCleaner.CollapseObjectCastChains(tree);

        var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        Assert.Contains("this._json = value;", sw.ToString());
    }

    [Fact]
    public void NullGuardCleaner_RepairsArgumentSlotShapes()
    {
        var dictObject = new SimpleType("Dictionary",
            new PrimitiveType("string"), new PrimitiveType("object"));
        var type = new TypeDeclaration
        {
            Name = "Widget",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration
                {
                    ReturnType = new SimpleType("Action",
                        new SimpleType("Holder"), (AstType)dictObject.Clone()),
                    Variables = { new VariableInitializer("_act") },
                },
                new FieldDeclaration
                {
                    ReturnType = new SimpleType("Holder"),
                    Variables = { new VariableInitializer("_holder") },
                },
                new MethodDeclaration
                {
                    Name = "Run",
                    ReturnType = new PrimitiveType("void"),
                    Body = new BlockStatement
                    {
                        new VariableDeclarationStatement((AstType)dictObject.Clone(), "map",
                            new ObjectCreateExpression((AstType)dictObject.Clone())),
                        new ExpressionStatement(new InvocationExpression(
                            new IdentifierExpression("_act"),
                            new CastExpression(new ComposedType { BaseType = new PrimitiveType("byte") },
                                new CastExpression(new PrimitiveType("object"),
                                    new IdentifierExpression("_holder"))),
                            new InvocationExpression(
                                new MemberReferenceExpression(
                                    new IdentifierExpression("NativeIntrinsics"), "Reinterpret",
                                    new PrimitiveType("int")),
                                new IdentifierExpression("map")))),
                        new VariableDeclarationStatement(new PrimitiveType("int"), "code",
                            new PrimitiveExpression(0)),
                        new ExpressionStatement(new InvocationExpression(
                            new MemberReferenceExpression(new IdentifierExpression("map"), "TryGetValue"),
                            new PrimitiveExpression("code"),
                            new DirectionExpression(FieldDirection.Out, new IdentifierExpression("code")))),
                        new VariableDeclarationStatement(
                            new ComposedType { BaseType = new SimpleType("Item") }, "items",
                            new InvocationExpression(
                                new MemberReferenceExpression(new IdentifierExpression("_holder"),
                                    "GetComponentsInChildren", new SimpleType("Item")),
                                new NamedArgumentExpression("includeInactive", new PrimitiveExpression(false)),
                                new CastExpression(
                                    new SimpleType("List", new SimpleType("Item")),
                                    new NullReferenceExpression()))),
                    },
                },
            },
        };
        // Array rank on the items declaration.
        var run = (MethodDeclaration)type.Members[2];
        var itemsDecl = (VariableDeclarationStatement)run.Body!.Statements.ElementAt(4);
        ((ComposedType)itemsDecl.Type).ArraySpecifiers.Add(new ArraySpecifier(1));
        var tree = new SyntaxTree { Members = { type } };

        NullGuardCleaner.RepairArgumentSlotShapes(tree);

        var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        var output = sw.ToString();
        Assert.Contains("_act(_holder, map);", output);
        // A printed Dictionary name alone cannot prove the value slot.
        Assert.Contains("int code = 0;", output);
        Assert.Contains("GetComponentsInChildren<Item>(includeInactive: false);", output);
        Assert.DoesNotContain("Reinterpret", output);
    }

    private sealed class StaticTemplateProvider(Dictionary<string, IReadOnlyList<CalleeTemplate>> map)
        : IInlinedCallTemplateProvider
    {
        public IReadOnlyList<CalleeTemplate> GetTemplatesForType(string typeFullName) =>
            map.GetValueOrDefault(typeFullName) ?? [];
    }

    [Fact]
    public void InlinedCallReconstructor_SyntheticGuards_PreventCyclesAndSideEffectDuplication()
    {
        // 1. Anti-self-recursion (inside TypeDeclaration AND standalone single-method SyntaxTree)
        //    plus anti-false-positive on 1-statement `this` field setter (`bDoorLocked = false;`).
        var classTree = new SyntaxTree();
        var td = new TypeDeclaration { Name = "SampleDoor", ClassType = ClassType.Class };
        td.Members.Add(new FieldDeclaration
        {
            ReturnType = new PrimitiveType("bool"),
            Variables = { new VariableInitializer("bDoorLocked") },
        });
        td.Members.Add(new FieldDeclaration
        {
            ReturnType = new PrimitiveType("int"),
            Variables = { new VariableInitializer("counter") },
        });
        td.Members.Add(new MethodDeclaration
        {
            Name = "UnlockDoor",
            Modifiers = Modifiers.Public,
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                Statements =
                {
                    new ExpressionStatement(new AssignmentExpression(
                        new IdentifierExpression("bDoorLocked"), new PrimitiveExpression(false))),
                },
            },
        });
        td.Members.Add(new MethodDeclaration
        {
            Name = "Helper",
            Modifiers = Modifiers.Private,
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                Statements =
                {
                    new ExpressionStatement(new AssignmentExpression(
                        new IdentifierExpression("bDoorLocked"), new PrimitiveExpression(true))),
                    new ExpressionStatement(new AssignmentExpression(
                        new IdentifierExpression("counter"), new PrimitiveExpression(1))),
                },
            },
        });
        td.Members.Add(new MethodDeclaration
        {
            Name = "Caller",
            Modifiers = Modifiers.Public,
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                Statements =
                {
                    // 1-stmt setter on `this` must stay `bDoorLocked = false;` (NOT `UnlockDoor();`).
                    new ExpressionStatement(new AssignmentExpression(
                        new IdentifierExpression("bDoorLocked"), new PrimitiveExpression(false))),
                    // Multi-stmt helper on `this` DOES outline to `Helper();` when caller is larger.
                    new ExpressionStatement(new AssignmentExpression(
                        new IdentifierExpression("bDoorLocked"), new PrimitiveExpression(true))),
                    new ExpressionStatement(new AssignmentExpression(
                        new IdentifierExpression("counter"), new PrimitiveExpression(1))),
                },
            },
        });
        classTree.Members.Add(td);

        Assert.True(InlinedCallReconstructor.Apply(classTree));
        var sw = new StringWriter();
        classTree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        var classOut = sw.ToString();
        Assert.DoesNotContain("UnlockDoor();", classOut);
        Assert.Contains("bDoorLocked = false;", classOut);
        Assert.Contains("Helper();", classOut);
        Assert.DoesNotContain("Helper()\n\t{\n\t\tHelper();", classOut);

        // Standalone single-method SyntaxTree matching its own provider template must NEVER rewrite to self-call.
        var templates = TemplateExtractor.ExtractFromType(classTree, "SampleDoor");
        var provider = new StaticTemplateProvider(new Dictionary<string, IReadOnlyList<CalleeTemplate>>(StringComparer.Ordinal)
        {
            ["SampleDoor"] = templates,
        });
        var standaloneTree = new SyntaxTree();
        standaloneTree.Members.Add(new MethodDeclaration
        {
            Name = "Helper",
            Modifiers = Modifiers.Private,
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                Statements =
                {
                    new ExpressionStatement(new AssignmentExpression(
                        new IdentifierExpression("bDoorLocked"), new PrimitiveExpression(true))),
                    new ExpressionStatement(new AssignmentExpression(
                        new IdentifierExpression("counter"), new PrimitiveExpression(1))),
                },
            },
        });
        Assert.False(InlinedCallReconstructor.Apply(standaloneTree, provider, "SampleDoor"));

        // 2. Anti-false-positive: side-effecting argument `NextVal()` must NOT outline into a 2-use parameter `x + x`.
        var sideEffectTree = new SyntaxTree();
        var seType = new TypeDeclaration { Name = "MathUtil", ClassType = ClassType.Class };
        seType.Members.Add(new MethodDeclaration
        {
            Name = "DoubleWithPadding",
            Modifiers = Modifiers.Public | Modifiers.Static,
            ReturnType = new PrimitiveType("int"),
            Parameters = { new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "x" } },
            Body = new BlockStatement
            {
                Statements =
                {
                    new ReturnStatement(new BinaryOperatorExpression(
                        new IdentifierExpression("x"),
                        BinaryOperatorType.Add,
                        new IdentifierExpression("x"))),
                },
            },
        });
        seType.Members.Add(new MethodDeclaration
        {
            Name = "Compute",
            Modifiers = Modifiers.Public | Modifiers.Static,
            ReturnType = new PrimitiveType("int"),
            Body = new BlockStatement
            {
                Statements =
                {
                    new ReturnStatement(new BinaryOperatorExpression(
                        new InvocationExpression(new IdentifierExpression("NextVal")),
                        BinaryOperatorType.Add,
                        new InvocationExpression(new IdentifierExpression("NextVal")))),
                },
            },
        });
        sideEffectTree.Members.Add(seType);

        Assert.False(InlinedCallReconstructor.Apply(sideEffectTree));
    }

    [Fact]
    public void InlinedCallReconstructor_NullSyntaxGuards_DoNotThrow()
    {
        // Declarations without a type or initializer must not fault the referenced-type scan.
        var declarationTree = new SyntaxTree();
        var declarationType = new TypeDeclaration { Name = "NullDeclaration", ClassType = ClassType.Class };
        // Constructors are never extracted as templates, so the malformed declaration is only seen by
        // the referenced-type scan and cannot reach TemplateExtractor's ToString-based dedup key.
        declarationType.Members.Add(new ConstructorDeclaration
        {
            Name = "NullDeclaration",
            Modifiers = Modifiers.Public,
            Body = new BlockStatement
            {
                Statements =
                {
                    new VariableDeclarationStatement { Type = null!, Variables = { new VariableInitializer("x") } },
                    new VariableDeclarationStatement { Type = new PrimitiveType("int"), Variables = { new VariableInitializer("y") } },
                },
            },
        });
        declarationTree.Members.Add(declarationType);
        Assert.False(InlinedCallReconstructor.Apply(declarationTree));

        static CalleeTemplate Template(string name, Expression pureReturn) => new()
        {
            DeclaringTypeFullName = "NullGuard",
            DeclaringTypeName = "NullGuard",
            BaseTypeFullNames = new HashSet<string>(StringComparer.Ordinal),
            Name = name,
            IsPropertyGetter = false,
            IsStatic = true,
            IsVoid = false,
            ReturnTypeFullName = "System.Int32",
            Accessibility = Accessibility.Public,
            Parameters = [],
            Statements = [],
            PureReturnExpression = pureReturn,
            FixedArgs = null,
            AccessesPrivateMembers = false,
            ContainsControlFlow = false,
            HasCompoundSingleStatement = false,
            IsUniquePublicZeroArgConstantSetter = false,
            Weight = 100,
            CalleeSignatureKey = name + "()",
        };

        static SyntaxTree CallerTree(Expression returned)
        {
            var tree = new SyntaxTree();
            var type = new TypeDeclaration { Name = "NullGuard", ClassType = ClassType.Class };
            type.Members.Add(new MethodDeclaration
            {
                Name = "Run",
                Modifiers = Modifiers.Public | Modifiers.Static,
                ReturnType = new PrimitiveType("int"),
                Body = new BlockStatement
                {
                    Statements =
                    {
                        new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Noop"))),
                        new ReturnStatement(returned),
                    },
                },
            });
            tree.Members.Add(type);
            return tree;
        }

        // Parenthesized expressions with no inner expression strip to null in the matcher.
        var parenProvider = new StaticTemplateProvider(new Dictionary<string, IReadOnlyList<CalleeTemplate>>(StringComparer.Ordinal)
        {
            ["NullGuard"] = [Template("OtherParen", new ParenthesizedExpression(null!))],
        });
        Assert.False(InlinedCallReconstructor.Apply(
            CallerTree(new ParenthesizedExpression(new PrimitiveExpression(1))), parenProvider, "NullGuard"));

        // Default expressions without a type syntax must be rejected rather than dereferenced.
        var defaultProvider = new StaticTemplateProvider(new Dictionary<string, IReadOnlyList<CalleeTemplate>>(StringComparer.Ordinal)
        {
            ["NullGuard"] = [Template("OtherDefault", new DefaultValueExpression(null!))],
        });
        Assert.False(InlinedCallReconstructor.Apply(
            CallerTree(new DefaultValueExpression(new SimpleType("int"))), defaultProvider, "NullGuard"));
    }

    [Fact]
    public void InlinedCallReconstructor_SingleReturnPeerBodiesDoNotCallEachOther()
    {
        // Two same-type methods with the same whole-body single-return expression (ICF duplicate)
        // must stay as expressions instead of each rewriting into a call to the other.
        var tree = new SyntaxTree();
        var td = new TypeDeclaration { Name = "SampleFlag", ClassType = ClassType.Class };
        td.Members.Add(new FieldDeclaration
        {
            ReturnType = new PrimitiveType("string"),
            Variables = { new VariableInitializer("values") },
        });
        static MethodDeclaration SizeLike(string name) => new()
        {
            Name = name,
            Modifiers = Modifiers.Public,
            ReturnType = new PrimitiveType("int"),
            Body = new BlockStatement
            {
                Statements =
                {
                    new ReturnStatement(new MemberReferenceExpression(
                        new IdentifierExpression("values"), "Length")),
                },
            },
        };
        td.Members.Add(SizeLike("size"));
        td.Members.Add(SizeLike("getBufferSize"));
        tree.Members.Add(td);

        Assert.False(InlinedCallReconstructor.Apply(tree));
        var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        var output = sw.ToString();
        Assert.DoesNotContain("return size();", output);
        Assert.DoesNotContain("return getBufferSize();", output);
        Assert.Equal(2, output.Split("return values.Length;").Length - 1);
    }

    [Fact]
    public void InlinedCallReconstructor_RejectsVectorArgumentForFloatTemplate()
    {
        var tree = new SyntaxTree();
        var td = new TypeDeclaration { Name = "WrapGrid", ClassType = ClassType.Class };
        td.Members.Add(new FieldDeclaration
        {
            ReturnType = new PrimitiveType("float"),
            Variables = { new VariableInitializer("itemSizeAdjust") },
        });
        td.Members.Add(new MethodDeclaration
        {
            Name = "GetSize",
            Modifiers = Modifiers.Private,
            ReturnType = new PrimitiveType("float"),
            Parameters = { new ParameterDeclaration { Type = new PrimitiveType("float"), Name = "value" } },
            Body = new BlockStatement
            {
                new ReturnStatement(new BinaryOperatorExpression(
                    new IdentifierExpression("value"), BinaryOperatorType.Multiply, new IdentifierExpression("itemSizeAdjust"))),
            },
        });
        td.Members.Add(new MethodDeclaration
        {
            Name = "Update",
            Modifiers = Modifiers.Public,
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(new SimpleType("Vector3"), "value", new DefaultValueExpression(new SimpleType("Vector3"))),
                new ExpressionStatement(new AssignmentExpression(
                    new IdentifierExpression("value"),
                    new BinaryOperatorExpression(
                        new MemberReferenceExpression(new IdentifierExpression("Vector3"), "one"),
                        BinaryOperatorType.Multiply,
                        new IdentifierExpression("itemSizeAdjust")))),
            },
        });
        tree.Members.Add(td);

        Assert.False(InlinedCallReconstructor.Apply(tree));
        var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        var output = sw.ToString();
        Assert.Contains("Vector3.one * itemSizeAdjust", output);
        Assert.DoesNotContain("GetSize(Vector3.one)", output);
    }

    [Theory]
    [InlineData("num2", false)]
    [InlineData("callerIndex", false)]
    [InlineData("mode", true)]
    public void InlinedCallReconstructor_RejectsArgumentReferencingTemplateLocal(string argumentName, bool shouldOutline)
    {
        var tree = new SyntaxTree();
        var td = new TypeDeclaration { Name = "DispPanel", ClassType = ClassType.Class };

        static Expression LoopCondition(string name) => new BinaryOperatorExpression(
            new IdentifierExpression(name), BinaryOperatorType.LessThan, new PrimitiveExpression(32));
        static Statement LogLoopIndex(string name) => new ExpressionStatement(new InvocationExpression(
            new MemberReferenceExpression(new ThisReferenceExpression(), "Log"),
            new IdentifierExpression(name)));
        static Statement PostIncrementLoopsIndex(string name) => new ExpressionStatement(
            new UnaryOperatorExpression(UnaryOperatorType.PostIncrement, new IdentifierExpression(name)));

        // Template body mirrors SetDispAllButton(bool flag): it declares its own loop local `num2`.
        td.Members.Add(new MethodDeclaration
        {
            Name = "SetDispAllButton",
            Modifiers = Modifiers.Public,
            ReturnType = new PrimitiveType("void"),
            Parameters = { new ParameterDeclaration { Type = new PrimitiveType("bool"), Name = "flag" } },
            Body = new BlockStatement
            {
                Statements =
                {
                    new VariableDeclarationStatement(new PrimitiveType("int"), "num2", new PrimitiveExpression(0)),
                    new WhileStatement
                    {
                        Condition = LoopCondition("num2"),
                        EmbeddedStatement = new BlockStatement
                        {
                            Statements =
                            {
                                new IfElseStatement
                                {
                                    Condition = new IdentifierExpression("flag"),
                                    TrueStatement = new BlockStatement { Statements = { LogLoopIndex("num2") } },
                                },
                                PostIncrementLoopsIndex("num2"),
                            },
                        },
                    },
                },
            },
        });

        // The caller may rename the loop index or use an argument from outside the loop.
        var callerIndex = argumentName == "num2" ? "num2" : "callerIndex";
        var condition = new BinaryOperatorExpression(
            new MemberReferenceExpression(
                new IndexerExpression(
                    new IdentifierExpression("buttons"),
                    new BinaryOperatorExpression(
                        new BinaryOperatorExpression(
                            new IdentifierExpression(argumentName), BinaryOperatorType.Divide, new PrimitiveExpression(8)),
                        BinaryOperatorType.Subtract,
                        new PrimitiveExpression(4))),
                "engineParam"),
            BinaryOperatorType.Equality,
            new IdentifierExpression("standType"));
        td.Members.Add(new MethodDeclaration
        {
            Name = "SetDispButton",
            Modifiers = Modifiers.Public,
            ReturnType = new PrimitiveType("void"),
            Parameters =
            {
                new ParameterDeclaration { Type = new PrimitiveType("uint"), Name = "standType" },
                new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "mode" },
            },
            Body = new BlockStatement
            {
                Statements =
                {
                    new VariableDeclarationStatement(new PrimitiveType("int"), callerIndex, new PrimitiveExpression(0)),
                    new WhileStatement
                    {
                        Condition = LoopCondition(callerIndex),
                        EmbeddedStatement = new BlockStatement
                        {
                            Statements =
                            {
                                new IfElseStatement
                                {
                                    Condition = condition,
                                    TrueStatement = new BlockStatement { Statements = { LogLoopIndex(callerIndex) } },
                                },
                                PostIncrementLoopsIndex(callerIndex),
                            },
                        },
                    },
                },
            },
        });
        tree.Members.Add(td);

        Assert.Equal(shouldOutline, InlinedCallReconstructor.Apply(tree));
        var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        var output = sw.ToString();
        Assert.Equal(shouldOutline ? 2 : 1, output.Split("SetDispAllButton(").Length - 1);
        Assert.Contains("while", output);
        Assert.Contains("engineParam == standType", output);
    }

    private sealed class ReceiverPanelFixture
    {
    }

    [Fact]
    public void InlinedCallReconstructor_RejectsReceiverReferencingTemplateLocal()
    {
        using var pe = new PEFile(typeof(ReceiverPanelFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var panelType = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(ReceiverPanelFixture));

        var tree = new SyntaxTree();
        var td = new TypeDeclaration { Name = "DispPanel", ClassType = ClassType.Class };
        td.AddAnnotation(new TypeResolveResult(panelType));

        static Expression LoopCondition(string name) => new BinaryOperatorExpression(
            new IdentifierExpression(name), BinaryOperatorType.LessThan, new PrimitiveExpression(32));
        static Statement PostIncrementLoopsIndex(string name) => new ExpressionStatement(
            new UnaryOperatorExpression(UnaryOperatorType.PostIncrement, new IdentifierExpression(name)));

        td.Members.Add(new MethodDeclaration
        {
            Name = "SetDispAllButton",
            Modifiers = Modifiers.Public,
            ReturnType = new PrimitiveType("void"),
            Parameters = { new ParameterDeclaration { Type = new PrimitiveType("bool"), Name = "flag" } },
            Body = new BlockStatement
            {
                Statements =
                {
                    new VariableDeclarationStatement(new PrimitiveType("int"), "num2", new PrimitiveExpression(0)),
                    new WhileStatement
                    {
                        Condition = LoopCondition("num2"),
                        EmbeddedStatement = new BlockStatement
                        {
                            Statements =
                            {
                                new IfElseStatement
                                {
                                    Condition = new IdentifierExpression("flag"),
                                    TrueStatement = new BlockStatement
                                    {
                                        Statements =
                                        {
                                            new ExpressionStatement(new InvocationExpression(
                                                new MemberReferenceExpression(new ThisReferenceExpression(), "Log"),
                                                new IdentifierExpression("num2"))),
                                        },
                                    },
                                },
                                PostIncrementLoopsIndex("num2"),
                            },
                        },
                    },
                },
            },
        });

        var receiver = new IndexerExpression(
            new IdentifierExpression("panels"), new IdentifierExpression("callerIndex"));
        receiver.AddAnnotation(new ResolveResult(panelType));
        var condition = new BinaryOperatorExpression(
            new IdentifierExpression("standType"),
            BinaryOperatorType.Equality,
            new PrimitiveExpression(1u));
        td.Members.Add(new MethodDeclaration
        {
            Name = "SetDispButton",
            Modifiers = Modifiers.Public,
            ReturnType = new PrimitiveType("void"),
            Parameters =
            {
                new ParameterDeclaration { Type = new PrimitiveType("uint"), Name = "standType" },
                new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "mode" },
            },
            Body = new BlockStatement
            {
                Statements =
                {
                    new VariableDeclarationStatement(new PrimitiveType("int"), "callerIndex", new PrimitiveExpression(0)),
                    new WhileStatement
                    {
                        Condition = LoopCondition("callerIndex"),
                        EmbeddedStatement = new BlockStatement
                        {
                            Statements =
                            {
                                new IfElseStatement
                                {
                                    Condition = condition,
                                    TrueStatement = new BlockStatement
                                    {
                                        Statements =
                                        {
                                            new ExpressionStatement(new InvocationExpression(
                                                new MemberReferenceExpression(receiver, "Log"),
                                                new IdentifierExpression("callerIndex"))),
                                        },
                                    },
                                },
                                PostIncrementLoopsIndex("callerIndex"),
                            },
                        },
                    },
                },
            },
        });
        tree.Members.Add(td);

        Assert.False(InlinedCallReconstructor.Apply(tree));
        var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        var output = sw.ToString();
        Assert.Equal(1, output.Split("SetDispAllButton(").Length - 1);
        Assert.Contains("panels[callerIndex].Log(callerIndex)", output);
    }

    [Fact]
    public void SyntheticAstCleanup_PreIncrementSnapshot_DeadWriteOnlyLocals_And_Unreachable()
    {
        static string RenderTree(SyntaxTree t)
        {
            var w = new StringWriter();
            t.AcceptVisitor(new CSharpOutputVisitor(w, FormattingOptionsFactory.CreateAllman()));
            return w.ToString();
        }

        // 1. PreIncrementSnapshotNormalizer: normalizes tmp==0 -> x==1, skips int.MaxValue overflow and multi-use tmp.
        static MethodDeclaration MakeSnapMethod(string name, int cmpConst, bool useTmpInBody) => new()
        {
            Name = name,
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                Statements =
                {
                    new VariableDeclarationStatement(new PrimitiveType("int"), "tmp", new IdentifierExpression("x")),
                    new ExpressionStatement(new UnaryOperatorExpression(UnaryOperatorType.PostIncrement, new IdentifierExpression("x"))),
                    new IfElseStatement(
                        new BinaryOperatorExpression(new IdentifierExpression("tmp"), BinaryOperatorType.Equality, new PrimitiveExpression(cmpConst)),
                        new BlockStatement
                        {
                            Statements =
                            {
                                new ExpressionStatement(new InvocationExpression(
                                    new IdentifierExpression(useTmpInBody ? "Use" : "DoOne"),
                                    useTmpInBody ? new Expression[] { new IdentifierExpression("tmp") } : Array.Empty<Expression>())),
                            },
                        }),
                },
            },
        };

        var snapTree = new SyntaxTree();
        snapTree.Members.Add(new TypeDeclaration
        {
            Name = "S",
            ClassType = ClassType.Class,
            Members =
            {
                MakeSnapMethod("Norm", 0, useTmpInBody: false),
                MakeSnapMethod("SkipOverflow", int.MaxValue, useTmpInBody: false),
                MakeSnapMethod("SkipMultiUse", 0, useTmpInBody: true),
            },
        });
        PreIncrementSnapshotNormalizer.Apply(snapTree);
        var snapOut = RenderTree(snapTree).Replace("\r\n", "\n");
        Assert.Contains("if (x == 1)", snapOut, StringComparison.Ordinal);
        Assert.Contains("if (tmp == 2147483647)", snapOut, StringComparison.Ordinal);
        Assert.Contains("Use(tmp);", snapOut, StringComparison.Ordinal);

        // 2. PruneDeadWriteOnlyLocals: removes pure write-only local + declaration, preserves side-effecting calls and read locals.
        var deadTree = new SyntaxTree();
        deadTree.Members.Add(new TypeDeclaration
        {
            Name = "D",
            ClassType = ClassType.Class,
            Members =
            {
                new MethodDeclaration
                {
                    Name = "Test",
                    ReturnType = new PrimitiveType("void"),
                    Body = new BlockStatement
                    {
                        Statements =
                        {
                            new VariableDeclarationStatement(new PrimitiveType("int"), "dead",
                                new BinaryOperatorExpression(new IdentifierExpression("field"), BinaryOperatorType.Add, new PrimitiveExpression(1))),
                            new VariableDeclarationStatement(new PrimitiveType("int"), "keptSideEffect",
                                new InvocationExpression(new IdentifierExpression("SideEffectCall"))),
                            new VariableDeclarationStatement(new PrimitiveType("int"), "used",
                                new BinaryOperatorExpression(new IdentifierExpression("field"), BinaryOperatorType.Add, new PrimitiveExpression(2))),
                            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("dead"),
                                new BinaryOperatorExpression(new IdentifierExpression("field"), BinaryOperatorType.Add, new PrimitiveExpression(3)))),
                            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Use"), new IdentifierExpression("used"))),
                        },
                    },
                },
            },
        });
        Assert.True(LocalDeclarationCleaner.PruneDeadWriteOnlyLocals(deadTree));
        var deadOut = RenderTree(deadTree);
        Assert.DoesNotContain("dead", deadOut, StringComparison.Ordinal);
        Assert.Contains("SideEffectCall()", deadOut, StringComparison.Ordinal);
        Assert.Contains("Use(used);", deadOut, StringComparison.Ordinal);

        // 3. PruneUnreachable: drops unreachable statement after return, stops at LabelStatement.
        var reachTree = new SyntaxTree();
        reachTree.Members.Add(new TypeDeclaration
        {
            Name = "U",
            ClassType = ClassType.Class,
            Members =
            {
                new MethodDeclaration
                {
                    Name = "Test",
                    ReturnType = new PrimitiveType("void"),
                    Parameters = { new ParameterDeclaration { Type = new PrimitiveType("bool"), Name = "b" } },
                    Body = new BlockStatement
                    {
                        Statements =
                        {
                            new IfElseStatement(
                                new IdentifierExpression("b"),
                                new BlockStatement
                                {
                                    Statements =
                                    {
                                        new ReturnStatement(),
                                        new ExpressionStatement(new InvocationExpression(new IdentifierExpression("UnreachableCall"))),
                                    },
                                }),
                            new ReturnStatement(),
                            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("DroppedTail"))),
                            new LabelStatement { Label = "L_target" },
                            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("KeptAfterLabel"))),
                        },
                    },
                },
            },
        });
        Assert.True(LocalDeclarationCleaner.PruneUnreachable(reachTree));
        var reachOut = RenderTree(reachTree);
        Assert.DoesNotContain("UnreachableCall()", reachOut, StringComparison.Ordinal);
        Assert.DoesNotContain("DroppedTail()", reachOut, StringComparison.Ordinal);
        Assert.Contains("KeptAfterLabel()", reachOut, StringComparison.Ordinal);
    }
}
