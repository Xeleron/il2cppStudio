using System.Diagnostics;
using System.Text;

namespace Il2CppStudio.Core.Diagnostics;

/// <summary>Result of a bounded child-process run with both output streams drained concurrently.
/// <see cref="Started"/> is true once the child process exists; <see cref="TimedOut"/> is separate.
/// <see cref="Error"/> describes a start failure or timeout, never a successful run.</summary>
public sealed record ProcessRunResult(bool Started, int ExitCode, bool TimedOut, string Stdout, string Stderr, string? Error = null)
{
    public bool Succeeded => Started && !TimedOut && ExitCode == 0;
}

/// <summary>
/// Runs one child process with stdout and stderr redirected and drained concurrently.
/// Draining both streams while the child runs prevents a full pipe buffer (64 KiB on
/// Windows, often less on Unix) from deadlocking the child before the timeout applies.
/// The timeout kills the process tree; output collected before the timeout is returned.
/// </summary>
public static class ProcessRunner
{
    public static ProcessRunResult Run(ProcessStartInfo startInfo, int timeoutMs)
    {
        ArgumentNullException.ThrowIfNull(startInfo);
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(timeoutMs);
        startInfo.UseShellExecute = false;
        startInfo.RedirectStandardOutput = true;
        startInfo.RedirectStandardError = true;
        startInfo.CreateNoWindow = true;

        Process? process;
        try
        {
            process = Process.Start(startInfo);
        }
        catch (Exception ex) when (ex is System.ComponentModel.Win32Exception or InvalidOperationException
            or IOException or PlatformNotSupportedException)
        {
            return new ProcessRunResult(false, -1, false, "", "", ex.Message);
        }
        if (process is null)
            return new ProcessRunResult(false, -1, false, "", "", "process failed to start");

        using (process)
        {
            var stdout = new StringBuilder();
            var stderr = new StringBuilder();
            using var stdoutDone = new ManualResetEventSlim(false);
            using var stderrDone = new ManualResetEventSlim(false);
            process.OutputDataReceived += (_, e) =>
            {
                if (e.Data is null) stdoutDone.Set();
                else lock (stdout) stdout.AppendLine(e.Data);
            };
            process.ErrorDataReceived += (_, e) =>
            {
                if (e.Data is null) stderrDone.Set();
                else lock (stderr) stderr.AppendLine(e.Data);
            };
            try
            {
                process.BeginOutputReadLine();
                process.BeginErrorReadLine();
            }
            catch (InvalidOperationException ex)
            {
                try { if (!process.HasExited) process.Kill(entireProcessTree: true); } catch { }
                return new ProcessRunResult(false, -1, false, "", "", ex.Message);
            }

            var timedOut = false;
            try
            {
                if (!process.WaitForExit(timeoutMs))
                {
                    timedOut = true;
                    try { process.Kill(entireProcessTree: true); } catch { }
                    try { process.WaitForExit(5000); } catch { }
                }
            }
            catch (Exception ex) when (ex is InvalidOperationException or System.ComponentModel.Win32Exception)
            {
                try { if (!process.HasExited) process.Kill(entireProcessTree: true); } catch { }
                return new ProcessRunResult(true, -1, false, Snapshot(stdout), Snapshot(stderr), ex.Message);
            }

            // The async readers raise their null-data completion event when the pipes close.
            stdoutDone.Wait(TimeSpan.FromSeconds(5));
            stderrDone.Wait(TimeSpan.FromSeconds(5));
            var exitCode = -1;
            try
            {
                if (process.HasExited) exitCode = process.ExitCode;
            }
            catch (InvalidOperationException)
            {
                // Process handle unavailable; keep -1 and report the timeout/error state.
            }
            return new ProcessRunResult(true, exitCode, timedOut, Snapshot(stdout), Snapshot(stderr),
                timedOut ? $"process timed out after {timeoutMs} ms" : null);
        }
    }

    private static string Snapshot(StringBuilder value)
    {
        lock (value) return value.ToString();
    }
}
