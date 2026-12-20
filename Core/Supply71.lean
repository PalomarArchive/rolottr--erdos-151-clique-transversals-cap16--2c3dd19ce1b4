module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.SupSelect
public import Core.Leaf71
public import Core.Leaf71Finish
public import Core.Adapt71

@[expose] public section

namespace Th14.Stage71

/-- An induced four-vertex path is a sufficient representative of a rigid leaf.
    Points not selected for it stay in the set of discarded vertices. -/
theorem supplyParam (n r k : Nat) : Supply n r k := by
  apply Construction.finish
  intro g f h m v x y z vx vy vz
  exact Construction.combine h.sg h.ig (adapters h.sg h.ig h.k4)
    (options h m vx) (options h m vy) (options h m vz)

end Th14.Stage71
