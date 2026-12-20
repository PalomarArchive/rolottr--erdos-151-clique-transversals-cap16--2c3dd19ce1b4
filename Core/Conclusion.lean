module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Main151

@[expose] public section

namespace Th14
variable {n k : Nat}

theorem smaller {l : Nat} (a : Guarantee n k) (b : l ≤ k) : Guarantee n l := by
  intro j sj ij tj
  obtain ⟨B,h,c⟩ := a j sj ij tj
  exact ⟨B,h,Nat.le_trans b c⟩

theorem larger {r : Nat} (a : Guarantee n k) (b : n ≤ r) : Guarantee r k := by
  intro j sj ij tj
  obtain ⟨B,_,h,c⟩ := onSubset a j sj ij tj Univ (by rwa [universeN])
  exact ⟨B,h,c⟩

theorem feasible (a : Guarantee n k) : k ≤ n := by
  obtain ⟨B,_,c⟩ := a (fun _ _ => False) (fun _ _ => id)
    (fun _ => id) (fun _ _ _ h => h.elim)
  exact Nat.le_trans c (Nat.le_trans (mono (B:=Univ) (fun _ _ => trivial)) (Nat.le_of_eq universeN))

open Classical in
noncomputable def best (n : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => if Guarantee n (m+1) then m+1 else best n m

theorem best_spec (n m : Nat) :
    Guarantee n (best n m) ∧ best n m ≤ m ∧ ∀ l ≤ m, Guarantee n l → l ≤ best n m := by
  induction m with
  | zero =>
    rw [best]
    refine ⟨?_,Nat.le_refl _,fun _ le _ => le⟩
    exact fun _ _ _ _ => ⟨fun _ => False,fun _ _ h => h.elim,Nat.zero_le _⟩
  | succ m ih =>
    rw [best]
    split
    · exact ⟨by assumption,Nat.le_refl _,fun _ le _ => le⟩
    · rename_i h
      refine ⟨ih.1,Nat.le_succ_of_le ih.2.1,?_⟩
      intro l le a
      have ne : l ≠ m+1 := fun e => h (e ▸ a)
      exact ih.2.2 l (by omega) a

/-- The largest k guaranteed in every triangle-free graph on n vertices. -/
noncomputable def H (n : Nat) := best n n

theorem characterize (n k : Nat) : Guarantee n k ↔ k ≤ H n :=
  ⟨fun a => (best_spec n n).2.2 k (feasible a) a,smaller (best_spec n n).1⟩

theorem exactMinimum (n : Nat) : ExactH n (H n) := by
  refine ⟨(best_spec n n).1,fun a => ?_⟩
  exact Nat.not_succ_le_self _ ((characterize _ _).mp a)

end Th14
