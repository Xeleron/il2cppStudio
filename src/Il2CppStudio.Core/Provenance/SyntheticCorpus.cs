namespace Il2CppStudio.Core.Provenance;

/// <summary>
/// Checked-in synthetic corpus for the census/compile/determinism gates: generic fixture
/// methods (Widget/Gadget/NativeLib) covering every census category with known residue,
/// plus the reconstructed C# output for the same methods. The baseline ratchet is measured
/// over this corpus only — never over a real build — so gate numbers are reproducible
/// anywhere. Fixture ledgers are booked through the same <see cref="LedgerBuilder"/> and
/// classified through the same <see cref="CensusClassifier"/> as workspace methods.
/// </summary>
public static class SyntheticCorpus
{
    public const string AssemblyName = "Synthetic";

    private static MethodIdentity Id(string type, string method, string rva) =>
        new(AssemblyName, type, method, $"int {method}(int value)", Rva: rva);

    /// <summary>Builds the corpus census report. Pure and deterministic.</summary>
    public static CensusReport BuildReport()
    {
        var methods = new List<(string, CensusMethod)>
        {
            // Restored: proven probe elision booked as boilerplate, recovered inlined call
            // booked as inlined-callee, the rest reconstructed, no residue.
            (AssemblyName, CensusClassifier.Classify(new CensusMethodInput(
                Id("Widget", "ComputeValue", "0x1000"),
                LedgerBuilder.Build(null, 40,
                [
                    new LedgerEntry(LedgerDisposition.Reconstructed, 30),
                    new LedgerEntry(LedgerDisposition.BoilerplateElided, 9,
                        ProofRuleId: LedgerProofRules.PInvokeCacheProbe,
                        Evidence: new LedgerEvidence(Target: "NativeLib!ComputeValue", SiteRva: "0x1010")),
                    new LedgerEntry(LedgerDisposition.InlinedCallee, 1,
                        Evidence: new LedgerEvidence(Target: "NativeLib!ComputeValue", SiteRva: "0x1050")),
                ]),
                LiftAttempted: true, LiftSucceeded: true, LiftError: null,
                HasBody: true, IsPlaceholderBody: false, IsTrivialBody: false,
                CilInstructions: 18, NonMarkerInstructions: 12,
                IntrinsicCounts: new Dictionary<string, int>(),
                IsDeclarationOnly: false, IsSubstitutedAssembly: false))),

            // Partial: real body, one unresolved call and one unsupported instruction remain
            // as visible intrinsic residue with evidence.
            (AssemblyName, CensusClassifier.Classify(new CensusMethodInput(
                Id("Widget", "ComputePartial", "0x1100"),
                LedgerBuilder.Build(null, 36,
                [
                    new LedgerEntry(LedgerDisposition.Reconstructed, 31),
                    new LedgerEntry(LedgerDisposition.BoilerplateElided, 3,
                        ProofRuleId: LedgerProofRules.RuntimeGuard),
                    new LedgerEntry(LedgerDisposition.Unresolved, 1, LedgerReasonCodes.UnresolvedCall,
                        Evidence: new LedgerEvidence(
                            Target: "Call to sub_2000 (no metadata method)",
                            TargetRva: "0x2000", SiteRva: "0x1140",
                            MissingProof: "call target identity was not proven to be a metadata method or known runtime helper",
                            Callers: ["Widget::ComputeValue(int value)"],
                            Callees: ["NativeLib!ComputeValue"])),
                    new LedgerEntry(LedgerDisposition.Unresolved, 1, LedgerReasonCodes.UnsupportedInstruction,
                        Evidence: new LedgerEvidence(
                            Target: "vpermb zmm0, zmm1, zmm2", SiteRva: "0x1150",
                            MissingProof: "no translation rule covers this instruction shape")),
                ]),
                LiftAttempted: true, LiftSucceeded: true, LiftError: null,
                HasBody: true, IsPlaceholderBody: false, IsTrivialBody: false,
                CilInstructions: 22, NonMarkerInstructions: 14,
                IntrinsicCounts: new Dictionary<string, int> { ["Asm"] = 1, ["CallNative"] = 1 },
                IsDeclarationOnly: false, IsSubstitutedAssembly: false))),

            // Marker-only: nothing reconstructed, only an intrinsic marker remains.
            (AssemblyName, CensusClassifier.Classify(new CensusMethodInput(
                Id("Widget", "ComputeMarker", "0x1200"),
                LedgerBuilder.FromCounts(null, 14, unsupported: 1, unresolvedCalls: 0, elidedInstructions: 0),
                LiftAttempted: true, LiftSucceeded: true, LiftError: null,
                HasBody: true, IsPlaceholderBody: false, IsTrivialBody: false,
                CilInstructions: 3, NonMarkerInstructions: 0,
                IntrinsicCounts: new Dictionary<string, int> { ["Asm"] = 1 },
                IsDeclarationOnly: false, IsSubstitutedAssembly: false))),

            // Stub: lift failed, placeholder body with the reason recorded.
            (AssemblyName, CensusClassifier.Classify(new CensusMethodInput(
                Id("Widget", "ComputeStub", "0x1300"),
                LedgerBuilder.Unlifted(null, 28, LedgerReasonCodes.LiftFailed, "lifting threw"),
                LiftAttempted: true, LiftSucceeded: false, LiftError: "synthetic lift failure",
                HasBody: true, IsPlaceholderBody: true, IsTrivialBody: true,
                CilInstructions: 2, NonMarkerInstructions: 0,
                IntrinsicCounts: new Dictionary<string, int>(),
                IsDeclarationOnly: false, IsSubstitutedAssembly: false))),

            // Empty-silent: substantial native body, trivial output, no recorded reason.
            // This is the headline metric the ratchet must never let grow.
            (AssemblyName, CensusClassifier.Classify(new CensusMethodInput(
                Id("Widget", "ComputeSilent", "0x1400"),
                LedgerBuilder.FromCounts(null, 30, unsupported: 0, unresolvedCalls: 0, elidedInstructions: 0),
                LiftAttempted: true, LiftSucceeded: true, LiftError: null,
                HasBody: true, IsPlaceholderBody: false, IsTrivialBody: true,
                CilInstructions: 1, NonMarkerInstructions: 0,
                IntrinsicCounts: new Dictionary<string, int>(),
                IsDeclarationOnly: false, IsSubstitutedAssembly: false))),

            // Legit-empty: declaration only, no managed body expected.
            (AssemblyName, CensusClassifier.Classify(new CensusMethodInput(
                Id("Widget", "ComputeDeclaration", "0x1500"),
                LedgerBuilder.Build(null, 12,
                    [new LedgerEntry(LedgerDisposition.InlinedCallee, 12,
                        Evidence: new LedgerEvidence(Target: "NativeLib!ComputeDeclaration"))]),
                LiftAttempted: true, LiftSucceeded: true, LiftError: null,
                HasBody: false, IsPlaceholderBody: false, IsTrivialBody: true,
                CilInstructions: 0, NonMarkerInstructions: 0,
                IntrinsicCounts: new Dictionary<string, int>(),
                IsDeclarationOnly: true, IsSubstitutedAssembly: false))),

            // Restored: plain arithmetic, no plumbing, no residue.
            (AssemblyName, CensusClassifier.Classify(new CensusMethodInput(
                Id("Gadget", "ComputeValue", "0x1600"),
                LedgerBuilder.FromCounts(null, 10, unsupported: 0, unresolvedCalls: 0, elidedInstructions: 0),
                LiftAttempted: true, LiftSucceeded: true, LiftError: null,
                HasBody: true, IsPlaceholderBody: false, IsTrivialBody: false,
                CilInstructions: 8, NonMarkerInstructions: 6,
                IntrinsicCounts: new Dictionary<string, int>(),
                IsDeclarationOnly: false, IsSubstitutedAssembly: false))),

            // Legit-empty: genuinely trivial native body (bare return).
            (AssemblyName, CensusClassifier.Classify(new CensusMethodInput(
                Id("Gadget", "ComputeTrivial", "0x1700"),
                LedgerBuilder.FromCounts(null, 1, unsupported: 0, unresolvedCalls: 0, elidedInstructions: 0),
                LiftAttempted: true, LiftSucceeded: true, LiftError: null,
                HasBody: true, IsPlaceholderBody: false, IsTrivialBody: true,
                CilInstructions: 1, NonMarkerInstructions: 0,
                IntrinsicCounts: new Dictionary<string, int>(),
                IsDeclarationOnly: false, IsSubstitutedAssembly: false))),
        };
        return CensusClassifier.BuildReport(methods);
    }

    /// <summary>
    /// Reconstructed C# output for the corpus methods, as the compile gate sees it: restored
    /// and partial bodies, intrinsic markers, the visible stub, the silent empty body and the
    /// declaration. It must compile with zero syntax and zero binding errors; residue is
    /// accounted in the census, not hidden by making the output uncompilable.
    /// </summary>
    public static IReadOnlyDictionary<string, string> Sources { get; } =
        new Dictionary<string, string>(StringComparer.Ordinal)
        {
            ["Synthetic.cs"] = """
                using System;
                using System.Runtime.InteropServices;

                namespace Il2CppStudio.Native
                {
                    internal static class NativeIntrinsics
                    {
                        public static long Asm(string text) => throw null;
                        public static void Stmt(string text) => throw null;
                        public static long CallNative(string target, long a = 0, long b = 0, long c = 0, long d = 0) => throw null;
                        public static T Reinterpret<T>(object value) => throw null;
                        public static ref T AsRef<T>(object value) => throw null;
                    }
                }

                public static class NativeLib
                {
                    [DllImport("NativeLib", EntryPoint = "ComputeValue")]
                    public static extern int ComputeValue(int value);

                    [DllImport("NativeLib", EntryPoint = "ComputeDeclaration")]
                    public static extern int ComputeDeclaration(int value);
                }

                public sealed class Widget
                {
                    public int ComputeValue(int value) => NativeLib.ComputeValue(value) + 1;

                    public int ComputePartial(int value)
                    {
                        var total = value * 2;
                        total += (int)Il2CppStudio.Native.NativeIntrinsics.CallNative("sub_2000", value);
                        total += (int)Il2CppStudio.Native.NativeIntrinsics.Asm("vpermb zmm0, zmm1, zmm2");
                        return total;
                    }

                    public int ComputeMarker(int value)
                    {
                        return (int)Il2CppStudio.Native.NativeIntrinsics.Asm("unsupported instruction");
                    }

                    public int ComputeStub(int value)
                    {
                        // Fallback: throw null; emitted because lifting failed.
                        throw null;
                    }

                    public int ComputeSilent(int value)
                    {
                        return default;
                    }
                }

                public sealed class Gadget
                {
                    public int ComputeValue(int value) => value * 3 + 2;

                    public int ComputeTrivial(int value)
                    {
                        return default;
                    }
                }
                """,
        };
}
