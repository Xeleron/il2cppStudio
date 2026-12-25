using System.Text.Json;
using System.Text.Json.Serialization;

namespace Il2CppStudio.Gui.Services;

/// <summary>
/// Persists user-provided local tool settings (e.g. remembered Switch keyset path).
/// Secret values are never persisted: the metadata XOR key is session-only
/// (<see cref="JsonIgnoreAttribute"/>), so it cannot land in plaintext settings.json.
/// </summary>
public sealed class UserSettings
{
    public string? SwitchKeysetPath { get; set; }

    [JsonIgnore]
    public string? MetadataXorKey { get; set; }

    public static string SettingsFilePath
    {
        get
        {
            var baseDir = Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData);
            if (string.IsNullOrWhiteSpace(baseDir))
                baseDir = Path.GetTempPath();
            return Path.Combine(baseDir, "Il2CppStudio", "settings.json");
        }
    }

    public static UserSettings Load()
    {
        try
        {
            var path = SettingsFilePath;
            if (!File.Exists(path)) return new UserSettings();
            var json = File.ReadAllText(path);
            return JsonSerializer.Deserialize(json, UserSettingsJsonContext.Default.UserSettings) ?? new UserSettings();
        }
        catch
        {
            return new UserSettings();
        }
    }

    public void Save()
    {
        try
        {
            var path = SettingsFilePath;
            Directory.CreateDirectory(Path.GetDirectoryName(path)!);
            var tmp = path + "." + Guid.NewGuid().ToString("N") + ".tmp";
            File.WriteAllText(tmp, JsonSerializer.Serialize(this, UserSettingsJsonContext.Default.UserSettings));
            if (!OperatingSystem.IsWindows())
            {
                try { File.SetUnixFileMode(tmp, UnixFileMode.UserRead | UnixFileMode.UserWrite); }
                catch { /* best effort */ }
            }
            File.Move(tmp, path, overwrite: true);
        }
        catch
        {
            // Best-effort preference persistence.
        }
    }
}

[JsonSourceGenerationOptions(WriteIndented = true)]
[JsonSerializable(typeof(UserSettings))]
internal sealed partial class UserSettingsJsonContext : JsonSerializerContext;
