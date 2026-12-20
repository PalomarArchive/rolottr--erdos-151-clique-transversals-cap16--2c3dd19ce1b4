module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.NewColor
public import Core.Link

@[expose] public section

namespace Th14
variable {numV : Nat}

open Casibus.Erdos151.Residual

/-- Convert the bound on the number of selected vertices into the
    absence of an injection of eight points into the selection. -/
theorem linkBound {s : (Fin numV → Prop)} (h : card s ≤ 7) : Pure.Bound s := by
  classical
  rintro ⟨f,fi,fs⟩
  let l := (List.finRange numV).filter (fun x => decide (s x))
  have hl : l.length ≤ 7 := h
  have nd : ((List.finRange 8).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {i j} hij h => hij (fi i j h)) (List.nodup_finRange _)
  have incl : (List.finRange 8).map f ⊆ l := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    simp [l,fs i]
  have len := nd.length_le_of_subset incl
  simp only [List.length_map, List.length_finRange] at len
  omega

/-- Every colouring of the edges in a triangle-free link of size ≤ 7 can
    be extended to its cone without a monochromatic triangle. -/
theorem allLinks : Links (numV:=numV) := by
  classical
  intro E c s se irr sc hs tri
  apply Classical.byContradiction
  intro bad
  exact Pure.contradiction (E := E) (s := s) se irr tri (linkBound hs)
    (Pure.forced (c := c) se sc irr bad)

end Th14
