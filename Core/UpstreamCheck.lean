module

/-
Restricted transfer following the upstream-bridge template (see NOTICE).
Only the definitions are imported, not the conjecture or its proof.
-/
public import Core.Compare
public import Core.Boost

@[expose] public section

namespace OrderBounds
open Comparison SimpleGraph
variable {n : ℕ}

theorem fifteen (r5 : Ramsey 14 5) (r7 : Ramsey 23 7)
    (r9 : Ramsey 36 9) (r11 : Ramsey 50 11)
    (hn : 85 ≤ n) (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - min (Erdos151.H n) 15 := by
  apply (complement G hg (le_trans (min_le_left _ _) (H_attained n).2)).mp
  rw [H_eq]
  exact Th14.freeFifteen (ramsey_iff.mp r5) (ramsey_iff.mp r7)
    (ramsey_iff.mp r9) (ramsey_iff.mp r11) hn G.Adj (fun _ _ => Adj.symm)
    (fun _ => G.irrefl) (kFour G hg)

theorem sixteen (r6 : Ramsey 18 6) (r8 : Ramsey 28 8)
    (r10 : Ramsey 42 10) (r12 : Ramsey 59 12)
    (hn : 97 ≤ n) (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - min (Erdos151.H n) 16 := by
  apply (complement G hg (le_trans (min_le_left _ _) (H_attained n).2)).mp
  rw [H_eq]
  exact Th14.Stage71.sixteen97 (ramsey_iff.mp r6) (ramsey_iff.mp r8)
    (ramsey_iff.mp r10) (ramsey_iff.mp r12) hn G.Adj (fun _ _ => Adj.symm)
    (fun _ => G.irrefl) (kFour G hg)

theorem guaranteeFifteen (r5 : Ramsey 14 5) (r7 : Ramsey 23 7)
    (r9 : Ramsey 36 9) (r11 : Ramsey 50 11) (r15 : Ramsey 87 15)
    (hn : 87 ≤ n) (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - 15 := by
  have lower : 15 ≤ Erdos151.H n := by
    rw [H_eq]
    exact (Th14.characterize _ _).mp (Th14.larger (ramsey_iff.mp r15) hn)
  have bound := fifteen r5 r7 r9 r11 (by omega : 85 ≤ n) G hg
  rwa [min_eq_right lower] at bound

theorem guaranteeSixteen (r6 : Ramsey 18 6) (r8 : Ramsey 28 8)
    (r10 : Ramsey 42 10) (r12 : Ramsey 59 12) (r16 : Ramsey 98 16)
    (hn : 98 ≤ n) (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - 16 := by
  have lower : 16 ≤ Erdos151.H n := by
    rw [H_eq]
    exact (Th14.characterize _ _).mp (Th14.larger (ramsey_iff.mp r16) hn)
  have bound := sixteen r6 r8 r10 r12 (by omega : 97 ≤ n) G hg
  rwa [min_eq_right lower] at bound

/-- Only where the cap does not discard a required vertex. -/
theorem transfer (r5 : Ramsey 14 5) (r6 : Ramsey 18 6)
    (r7 : Ramsey 23 7) (r8 : Ramsey 28 8)
    (r9 : Ramsey 36 9) (r10 : Ramsey 42 10)
    (r11 : Ramsey 50 11) (r12 : Ramsey 59 12)
    (scope : (85 ≤ n ∧ Erdos151.H n ≤ 15) ∨ (97 ≤ n ∧ Erdos151.H n ≤ 16))
    (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  rcases scope with ⟨hn,cap⟩|⟨hn,cap⟩
  · simpa only [min_eq_left cap] using fifteen r5 r7 r9 r11 hn G hg
  · simpa only [min_eq_left cap] using sixteen r6 r8 r10 r12 hn G hg

theorem nonemptyDomain (n : ℕ) : ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 :=
  ⟨⊥,cliqueFree_bot (by decide)⟩

theorem zero : Erdos151.H 0 = 0 := Nat.eq_zero_of_le_zero (H_attained 0).2

theorem isolated (n : ℕ) : (⊥ : SimpleGraph (Fin n)).cliqueTransversalNumber = 0 := by
  have hk : (⊥ : SimpleGraph (Fin n)).CliqueFree 4 := cliqueFree_bot (by decide)
  have hf : Th14.HasFree (⊥ : SimpleGraph (Fin n)).Adj n := by
    exact ⟨Th14.Univ,⟨fun _ _ _ _ e => e.1,fun _ _ _ _ _ _ e => False.elim e⟩,Th14.universeN.ge⟩
  have ht := (complement _ hk (Nat.le_refl n)).mp hf
  simpa using ht

end OrderBounds
