using System.CommandLine;
using System.Text.Json.Nodes;
using Il2CppStudio.Core;

namespace Il2CppStudio.Cli.Commands;

/// <summary>
/// <c>switches [--json]</c>: list every registered <c>IL2CPPSTUDIO_*</c>
/// environment switch with its kind, purpose, default and current state.
/// States only, never values, so the listing is safe to paste into a report.
/// Unknown <c>IL2CPPSTUDIO_*</c> names in the environment are called out:
/// they change nothing and are almost always a typo.
/// </summary>
internal static class SwitchCommands
{
    public static Command Switches(Option<bool> json)
    {
        var cmd = new Command("switches",
            "List registered IL2CPPSTUDIO_* environment switches (kind, purpose, default, current state).");
        cmd.SetAction(pr =>
        {
            var states = EnvSwitches.Describe();
            var unknown = EnvSwitches.UnknownNames();
            if (pr.GetValue(json))
            {
                var payload = new JsonObject
                {
                    ["switches"] = new JsonArray(states.Select(s => (JsonNode)new JsonObject
                    {
                        ["name"] = s.Switch.Name,
                        ["kind"] = s.Switch.Kind.ToString(),
                        ["purpose"] = s.Switch.Purpose,
                        ["default"] = s.Switch.Default,
                        ["owner"] = s.Switch.Owner,
                        ["addedIn"] = s.Switch.AddedIn,
                        ["expiry"] = s.Switch.Expiry,
                        ["documented"] = s.Switch.Documented,
                        ["state"] = s.State,
                        ["nonDefault"] = s.NonDefault,
                    }).ToArray()),
                    ["unknownNames"] = new JsonArray(
                        unknown.Select(k => (JsonNode)JsonValue.Create(k)!).ToArray()),
                };
                Console.WriteLine(payload.ToJsonString(
                    new System.Text.Json.JsonSerializerOptions { WriteIndented = true }));
                return 0;
            }

            foreach (var group in states.GroupBy(s => s.Switch.Kind).OrderBy(g => g.Key))
            {
                Console.WriteLine($"{group.Key}:");
                foreach (var s in group)
                {
                    var marker = s.NonDefault ? "*" : " ";
                    Console.WriteLine(
                        $" {marker} {s.Switch.Name} [{s.State}] default: {s.Switch.Default}");
                    Console.WriteLine($"     {s.Switch.Purpose} (owner: {s.Switch.Owner})");
                    if (s.Switch.Expiry is { } expiry)
                        Console.WriteLine($"     expiry: {expiry}");
                }
            }
            Console.WriteLine("* = non-default in this process. Values are never shown.");
            if (unknown.Count > 0)
                Console.WriteLine(
                    $"Unknown switch name(s) in the environment (ignored, likely a typo): {string.Join(", ", unknown)}");
            return 0;
        });
        return cmd;
    }
}
