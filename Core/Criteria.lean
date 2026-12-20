module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Extend

@[expose] public section

namespace Th14
variable {n : Nat} {g : Graph n} {P : Marks n} {U R : SetV n}

private theorem survive (a b : Fin n) : (a,b) ∈ live P R ↔ (a,b) ∈ P ∧ R a ∧ R b := by
  classical
  simp [live]

theorem projectedWin {r k : Nat} (ram : Bound n r k) (sz : r ≤ card R)
    (sg : Sym g) (ig : Irr g) (valid : ∀ a b, (a,b) ∈ P → g a b)
    {c : Graph n} (ok : adm g c R) (rp : red c P) : wins g R P k := by
  obtain ⟨j,sj,ij,tj,pr,_,add⟩ := project sg ig ok
  obtain ⟨A,sa,ia,na⟩ := ram j sj ij tj R sz
  refine ⟨A,sa,pr _ sa ia,?_,na⟩
  intro x y xy ax ay
  exact ia _ _ ax ay (add _ _ (sa _ ax) (sa _ ay) (valid _ _ xy) (rp _ _ xy))

end Th14
