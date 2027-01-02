using System.Diagnostics;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Tests;

public sealed class ProcessRunnerTests
{
    [Fact]
    public void Run_DrainsLargeStdoutAndStderrConcurrently()
    {
        var start = OperatingSystem.IsWindows()
            ? new ProcessStartInfo("cmd.exe")
            {
                ArgumentList =
                {
                    "/d", "/c",
                    // Parenthesize each loop: an unparenthesized FOR..DO body
                    // extends to end of line in cmd.exe, so the second loop
                    // would run inside the first (3000 x 3000 lines).
                    "(for /L %i in (1,1,3000) do @echo ooooooooooooooooooooooooooooooooooooooooooooooooooooooooooooooooooooooooooooo)" +
                    // Redirect the block, not echo: "echo text 1>&2" echoes
                    // the space, and "echo text1>&2" echoes the 1.
                    "&(for /L %i in (1,1,3000) do @echo eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee)1>&2",
                },
            }
            : new ProcessStartInfo("/bin/sh")
            {
                ArgumentList = { "-c", "(head -c 100000 /dev/zero | tr '\\0' o) & (head -c 100000 /dev/zero | tr '\\0' e >&2) & wait" },
            };

        var run = ProcessRunner.Run(start, 30_000);

        Assert.True(run.Started, run.Error);
        Assert.False(run.TimedOut, run.Error);
        Assert.Equal(0, run.ExitCode);
        Assert.True(run.Stdout.Length > 65_536, $"stdout length {run.Stdout.Length}");
        Assert.True(run.Stderr.Length > 65_536, $"stderr length {run.Stderr.Length}");
        Assert.True(run.Stdout.All(c => c is 'o' or '\n' or '\r'),
            $"unexpected stdout: {run.Stdout[^Math.Min(300, run.Stdout.Length)..]}");
        Assert.True(run.Stderr.All(c => c is 'e' or '\n' or '\r'),
            $"unexpected stderr: {run.Stderr[^Math.Min(300, run.Stderr.Length)..]}");
    }

    [Fact]
    public void Run_Timeout_KillsTreeAndReturnsPartialOutput()
    {
        var start = OperatingSystem.IsWindows()
            ? new ProcessStartInfo("cmd.exe")
            {
                ArgumentList = { "/d", "/c", "echo started& ping -n 30 127.0.0.1 >nul" },
            }
            : new ProcessStartInfo("/bin/sh")
            {
                ArgumentList = { "-c", "echo started; sleep 30" },
            };

        var sw = Stopwatch.StartNew();
        var run = ProcessRunner.Run(start, 300);
        sw.Stop();

        Assert.True(run.Started, run.Error);
        Assert.True(run.TimedOut);
        Assert.NotNull(run.Error);
        Assert.Contains("started", run.Stdout);
        Assert.True(sw.Elapsed < TimeSpan.FromSeconds(10), $"elapsed {sw.Elapsed}");
    }
}
