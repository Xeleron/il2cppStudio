using System.Diagnostics;
using System.IO.Pipes;
using System.Net.Sockets;
using System.Text.Json;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Cli.Daemon;

internal static class DaemonClient
{
    public static DaemonResponse? TrySend(
        DaemonRequest request,
        int connectTimeoutMs = 150,
        int readTimeoutMs = 120_000,
        string? cacheRootOverride = null)
    {
        try
        {
            return TrySendAsync(request, connectTimeoutMs, readTimeoutMs, cacheRootOverride)
                .GetAwaiter()
                .GetResult();
        }
        catch
        {
            return null;
        }
    }

    public static async Task<DaemonResponse?> TrySendAsync(
        DaemonRequest request,
        int connectTimeoutMs = 150,
        int readTimeoutMs = 120_000,
        string? cacheRootOverride = null,
        CancellationToken ct = default)
    {
        var cacheRoot = cacheRootOverride ?? request.CacheRoot;
        var endpoint = DaemonProtocol.EndpointName(cacheRoot);

        Stream? stream = null;
        Socket? socket = null;
        try
        {
            using var connectCts = CancellationTokenSource.CreateLinkedTokenSource(ct);
            connectCts.CancelAfter(connectTimeoutMs);
            if (OperatingSystem.IsWindows())
            {
                var pipe = new NamedPipeClientStream(".", endpoint, PipeDirection.InOut, PipeOptions.Asynchronous | PipeOptions.CurrentUserOnly);
                stream = pipe;
                await pipe.ConnectAsync(connectCts.Token).ConfigureAwait(false);
            }
            else
            {
                var socketDir = Path.GetDirectoryName(endpoint);
                if (!string.IsNullOrWhiteSpace(socketDir) && SecureCache.IsSymlink(socketDir))
                    return null;
                if (!File.Exists(endpoint) || SecureCache.IsSymlink(endpoint))
                    return null;
                socket = new Socket(AddressFamily.Unix, SocketType.Stream, ProtocolType.Unspecified);
                await socket.ConnectAsync(new UnixDomainSocketEndPoint(endpoint), connectCts.Token).ConfigureAwait(false);
                stream = new NetworkStream(socket, ownsSocket: true);
                socket = null;
            }

            using var ioCts = CancellationTokenSource.CreateLinkedTokenSource(ct);
            ioCts.CancelAfter(readTimeoutMs);
            var json = JsonSerializer.Serialize(request, DaemonJsonContext.Default.DaemonRequest);
            await DaemonProtocol.WriteLineJsonAsync(stream, json, ioCts.Token).ConfigureAwait(false);
            var line = await DaemonProtocol.ReadLineBoundedNoCloseAsync(stream, DaemonProtocol.MaxMessageBytes, ioCts.Token).ConfigureAwait(false);
            if (string.IsNullOrEmpty(line))
                return null;
            return JsonSerializer.Deserialize(line, DaemonJsonContext.Default.DaemonResponse);
        }
        catch
        {
            return null;
        }
        finally
        {
            if (stream is not null) await stream.DisposeAsync().ConfigureAwait(false);
            socket?.Dispose();
        }
    }

    public static DaemonResponse? Status(string? cacheRoot = null) =>
        TrySend(new DaemonRequest(DaemonProtocol.StatusCommand, [], Environment.CurrentDirectory, false, false, false, false, cacheRoot),
            connectTimeoutMs: 250, readTimeoutMs: 5000, cacheRootOverride: cacheRoot);

    public static bool Stop(string? cacheRoot = null, int waitMs = 3000)
    {
        var resp = TrySend(new DaemonRequest(DaemonProtocol.StopCommand, [], Environment.CurrentDirectory, false, false, false, false, cacheRoot),
            connectTimeoutMs: 250, readTimeoutMs: 5000, cacheRootOverride: cacheRoot);
        var statePath = DaemonProtocol.StateFilePath(cacheRoot);
        if (resp is not null)
        {
            var sw = Stopwatch.StartNew();
            while (sw.ElapsedMilliseconds < waitMs)
            {
                if (TrySend(new DaemonRequest(DaemonProtocol.PingCommand, [], Environment.CurrentDirectory, false, false, false, false, cacheRoot),
                        connectTimeoutMs: 80, readTimeoutMs: 500, cacheRootOverride: cacheRoot) is null)
                    break;
                Thread.Sleep(50);
            }
            CleanupStaleFiles(cacheRoot, statePath);
            return true;
        }
        CleanupStaleFiles(cacheRoot, statePath);
        return false;
    }

    public static bool StartBackground(int idleSeconds, out DaemonResponse? status, string? cacheRoot = null)
    {
        status = Status(cacheRoot);
        if (status is not null) return true;

        var exe = Environment.ProcessPath;
        if (string.IsNullOrWhiteSpace(exe))
            return false;

        var psi = new ProcessStartInfo(exe)
        {
            UseShellExecute = false,
            CreateNoWindow = true,
            RedirectStandardInput = true,
            RedirectStandardOutput = true,
            RedirectStandardError = true,
        };
        psi.ArgumentList.Add("daemon");
        psi.ArgumentList.Add("start");
        psi.ArgumentList.Add("--foreground");
        psi.ArgumentList.Add("--idle-seconds");
        psi.ArgumentList.Add(idleSeconds.ToString());
        if (!string.IsNullOrWhiteSpace(cacheRoot))
            psi.Environment[Core.EnvSwitches.CacheRoot] = cacheRoot;

        var proc = Process.Start(psi);
        if (proc is null)
            return false;
        try { proc.StandardInput.Close(); } catch { }
        // Drain both pipes for the daemon's lifetime: if the daemon ever writes
        // more than a pipe buffer, an unread stream would block it forever.
        _ = DrainPipeAsync(proc.StandardOutput);
        _ = DrainPipeAsync(proc.StandardError);

        var sw = Stopwatch.StartNew();
        while (sw.ElapsedMilliseconds < 5000)
        {
            status = Status(cacheRoot);
            if (status is not null) return true;
            if (HasExited(proc))
            {
                proc.Dispose();
                return false;
            }
            Thread.Sleep(60);
        }
        status = Status(cacheRoot);
        if (status is null) proc.Dispose();
        return status is not null;
    }

    private static bool HasExited(Process proc)
    {
        try { return proc.HasExited; }
        catch (InvalidOperationException) { return true; }
    }

    private static async Task DrainPipeAsync(StreamReader reader)
    {
        try { await reader.BaseStream.CopyToAsync(Stream.Null).ConfigureAwait(false); }
        catch (Exception ex) when (ex is IOException or ObjectDisposedException or OperationCanceledException) { }
    }

    private static void CleanupStaleFiles(string? cacheRoot, string statePath)
    {
        try { if (File.Exists(statePath) && !SecureCache.IsSymlink(statePath)) File.Delete(statePath); } catch { }
        if (!OperatingSystem.IsWindows())
        {
            var sock = DaemonProtocol.EndpointName(cacheRoot);
            try { if (File.Exists(sock) && !SecureCache.IsSymlink(sock)) File.Delete(sock); } catch { }
            var socketDir = Path.GetDirectoryName(sock);
            var daemonDir = DaemonProtocol.DaemonDirectory(cacheRoot);
            if (!string.IsNullOrWhiteSpace(socketDir)
                && !string.Equals(Path.GetFullPath(socketDir), Path.GetFullPath(daemonDir), StringComparison.Ordinal)
                && Directory.Exists(socketDir)
                && !SecureCache.IsSymlink(socketDir))
            {
                try { Directory.Delete(socketDir, recursive: false); } catch { }
            }
        }
    }
}
