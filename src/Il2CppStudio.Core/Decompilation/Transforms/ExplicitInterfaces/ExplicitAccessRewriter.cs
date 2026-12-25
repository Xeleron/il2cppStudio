using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;

/// <summary>Rewrites an access through a dotted metadata name into a cast to the interface.</summary>
internal static class ExplicitAccessRewriter
{
    public static void Apply(List<(MemberReferenceExpression Access, string Interface, string Name)> accesses)
    {
        foreach (var (access, rawIface, name) in accesses)
        {
            if (access.Parent is null) continue;
            var iface = ExplicitMemberNames.StripExternAlias(rawIface);
            var target = access.Target is ThisReferenceExpression or BaseReferenceExpression ? new ThisReferenceExpression() : access.Target.Detach();
            if (ExplicitMemberNames.ContainsOpenTypeParam(iface))
            {
                while (target is CastExpression or ParenthesizedExpression)
                    target = target is CastExpression c ? c.Expression.Detach() : ((ParenthesizedExpression)target).Expression.Detach();
                access.Target = target;
                access.MemberName = name;
            }
            else
            {
                access.Target = new ParenthesizedExpression(new CastExpression(ExplicitMemberNames.QualifiedType(iface), target));
                access.MemberName = name;
            }

            if (access.Parent is InvocationExpression inv && inv.Target == access)
            {
                var args = inv.Arguments.ToList();
                if (name == "get_Item" && args.Count >= 1)
                {
                    Expression rep = new IndexerExpression(access.Target.Detach(), args.Select(a => a.Detach()));
                    if (inv.Annotation<ResolveResult>() is { } rr) rep.AddAnnotation(rr);
                    inv.ReplaceWith(rep);
                }
                else if (name == "set_Item" && args.Count >= 2)
                {
                    inv.ReplaceWith(new AssignmentExpression(
                        new IndexerExpression(access.Target.Detach(), args.Take(args.Count - 1).Select(a => a.Detach())),
                        args[^1].Detach()));
                }
                else if (name.StartsWith("get_", StringComparison.Ordinal) && name.Length > 4 && args.Count == 0)
                {
                    access.MemberName = name[4..];
                    Expression rep = access.Detach();
                    if (inv.Annotation<ResolveResult>() is { } rr) rep.AddAnnotation(rr);
                    inv.ReplaceWith(rep);
                }
                else if (name.StartsWith("set_", StringComparison.Ordinal) && name.Length > 4 && args.Count == 1)
                {
                    access.MemberName = name[4..];
                    inv.ReplaceWith(new AssignmentExpression(access.Detach(), args[0].Detach()));
                }
                else if (name.StartsWith("add_", StringComparison.Ordinal) && name.Length > 4 && args.Count == 1)
                {
                    access.MemberName = name[4..];
                    inv.ReplaceWith(new AssignmentExpression(access.Detach(), AssignmentOperatorType.Add, args[0].Detach()));
                }
                else if (name.StartsWith("remove_", StringComparison.Ordinal) && name.Length > 7 && args.Count == 1)
                {
                    access.MemberName = name[7..];
                    inv.ReplaceWith(new AssignmentExpression(access.Detach(), AssignmentOperatorType.Subtract, args[0].Detach()));
                }
            }
        }
    }
}
