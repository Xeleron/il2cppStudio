namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Diagnostic ablation switch for the AST pass pipeline: set
/// <c>IL2CPPSTUDIO_DISABLED_PASSES</c> to a comma-separated list of pass keys
/// (<c>Class.Method</c>, e.g. <c>UnityInlineRecognizer.Apply</c>) to skip those calls in
/// DecompilerService. Default (unset/empty) runs every pass. Used to bisect pass-interaction
/// regressions without editing the pipeline.
/// </summary>
internal static class PassSwitch
{
    private sealed record Snapshot(string Raw, HashSet<string> Names);
    private static volatile Snapshot? _snapshot;

    public static bool IsEnabled(string pass)
    {
        var raw = EnvSwitches.GetValue(EnvSwitches.DisabledPasses);
        if (string.IsNullOrWhiteSpace(raw)) return true;
        var snapshot = _snapshot;
        if (snapshot is null || !string.Equals(snapshot.Raw, raw, StringComparison.Ordinal))
        {
            var names = new HashSet<string>(
                raw.Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries),
                StringComparer.OrdinalIgnoreCase);
            snapshot = new Snapshot(raw, names);
            _snapshot = snapshot;
        }
        return !snapshot.Names.Contains(pass);
    }
}
