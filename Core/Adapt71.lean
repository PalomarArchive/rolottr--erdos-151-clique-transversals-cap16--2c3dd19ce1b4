module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Adapt71Path
public import Core.LabelsFour

@[expose] public section

/-!
Select up to five marks covering all edges in the three reserves.
The cases of four marks are labelled by the pentagon result. The
five-mark case puts a bipartite induced path on labels 2 and 3, then
uses the three remaining labels for the two outside edges.
-/
namespace Th14.Stage71

theorem adapters {n : Nat} {g : Graph n} (sg : Sym g) (ig : Irr g)
    (kf : K4Free g) : Adapters g :=
  adaptersOfFour sg ig kf (fun _ valid tf len => labelsFour sg ig kf valid tf len)

end Th14.Stage71

