using System.CommandLine;
using Il2CppStudio.Cli;
using Il2CppStudio.Cli.Commands;
using Il2CppStudio.Cli.Mcp;
using Il2CppStudio.Core;

// Il2CppStudio CLI. Every GUI operation maps to a verb here and runs through the same Core services
// (Il2CppWorkspace + WorkspaceSetup), so CLI and GUI produce identical results.

// A typo'd IL2CPPSTUDIO_* switch changes nothing; say so once, names only.
EnvSwitches.WarnUnknownOnce();

if (args.Length > 0 && args.Contains("--mcp", StringComparer.Ordinal))
    return McpServer.RunStdio();

var verbose = new Option<bool>("--verbose", "-v") { Description = "Show debug/verbose diagnostics on the console.", Recursive = true };
var json = new Option<bool>("--json") { Description = "Write machine-readable JSON to stdout.", Recursive = true };
var mcpOption = new Option<bool>("--mcp") { Description = "Run the built-in stdio MCP server (JSON-RPC 2.0)." };

var root = new RootCommand("Il2CppStudio — Unity IL2CPP build inspection, verification and decompilation suite");
root.Options.Add(verbose);
root.Options.Add(json);
root.Options.Add(mcpOption);

var mcpCmd = new Command("mcp", "Run the built-in stdio MCP server (JSON-RPC 2.0).");
mcpCmd.SetAction(_ => McpServer.RunStdio());
root.Subcommands.Add(mcpCmd);

root.Subcommands.Add(SwitchCommands.Switches(json));
root.Subcommands.Add(CodeCommands.Load(verbose, json));
root.Subcommands.Add(CodeCommands.Inspect(verbose, json));
root.Subcommands.Add(CodeCommands.Census(verbose, json));
root.Subcommands.Add(CodeCommands.CensusGateCommand(verbose, json));
root.Subcommands.Add(CodeCommands.DllCensus(verbose, json));
root.Subcommands.Add(XrefCommands.Xrefs(verbose, json));
root.Subcommands.Add(XrefCommands.ExportScripts(verbose, json));
root.Subcommands.Add(ToolCommands.Extract(verbose, json));
root.Subcommands.Add(ToolCommands.EnableDebug(verbose, json));
root.Subcommands.Add(ToolCommands.TestAccuracy(verbose, json));
root.Subcommands.Add(ToolCommands.OpenHex(verbose, json));
root.Subcommands.Add(InfoCommands.Metadata(verbose, json));
root.Subcommands.Add(InfoCommands.Pe(verbose, json));
root.Subcommands.Add(InfoCommands.Disasm(verbose, json));
root.Subcommands.Add(InfoCommands.Helpers(verbose, json));
root.Subcommands.Add(ExportCommands.Validate(verbose, json));
root.Subcommands.Add(ExportCommands.Decls(verbose, json));
root.Subcommands.Add(ExportCommands.Interop(verbose, json));
root.Subcommands.Add(ExportCommands.DiffSplit(verbose, json));
root.Subcommands.Add(ExportCommands.EvidenceCardsCommand(verbose, json));
root.Subcommands.Add(ExportCommands.Formats(verbose, json));
root.Subcommands.Add(ExportCommands.Processors(verbose, json));
root.Subcommands.Add(ExportCommands.Apply(verbose, json));
root.Subcommands.Add(SignatureCommands.Info(verbose, json));
root.Subcommands.Add(SignatureCommands.Decompile(verbose, json));
root.Subcommands.Add(SignatureCommands.GenerateSignatures(verbose, json));
root.Subcommands.Add(SignatureCommands.UseSignatures(verbose, json));

return root.Parse(args).Invoke();
