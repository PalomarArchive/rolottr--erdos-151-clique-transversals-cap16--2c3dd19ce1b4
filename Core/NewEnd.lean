module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.NewRank
public import Core.NewCore
public import Core.NewLinks

@[expose] public section

namespace Th14
variable {n : Nat}
local notation "GraphN" => Fin n → Fin n → Prop

/-- The only possible minimal obstruction satisfying the star inequality
    is a graph in which every edge belongs to exactly three triangles. -/
theorem regular {g f : GraphN} (h : Base g f) (star : Star g f) (m : Minimal f) :
    ∀ x y, f x y → co f x y = 3 := by
  classical
  have mass := massOfMinimal h.sf (fun x xx => h.ig _ (h.incl _ _ xx)) m
  intro u v uv
  apply Classical.byContradiction
  intro hn
  let j : GraphN := fun x y => f x y ∧ co f x y = 3
  have sj : Sym j := fun x y e => ⟨h.sf _ _ e.1,(co_sym f y x).trans e.2⟩
  obtain ⟨c,sc,ok⟩ := m.2 j sj (fun _ _ e => e.1) ⟨u,v,uv,fun w => hn w.2⟩
  let d : GraphN := fun x y => co f x y = 2 ∨ (co f x y = 3 ∧ c x y)
  apply m.1
  refine ⟨d,?_,?_⟩
  · intro x y e
    unfold d
    rw [co_sym f y x]
    exact e.imp_right (fun k => ⟨k.1,sc _ _ k.2⟩)
  · intro a b x ab bx xa
    rcases triangleTypes h star mass a b x ab bx xa with
      ⟨i,k,l⟩|⟨i,k,l⟩|⟨i,k,l⟩|⟨i,k,l⟩
    · simpa [d,i,k,l] using ok a b x ⟨ab,i⟩ ⟨bx,k⟩ ⟨xa,l⟩
    all_goals simp [d,i,k,l]

end Th14
