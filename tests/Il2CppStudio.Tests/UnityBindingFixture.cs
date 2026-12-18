namespace UnityEngine;

internal sealed class UnmarshalBindingFixture
{
    internal sealed class Mesh
    {
    }

    public Mesh mesh { get; set; } = new Mesh();

    private static void set_mesh_Injected(ref UnmarshalBindingFixture self, IntPtr value)
    {
    }
}
