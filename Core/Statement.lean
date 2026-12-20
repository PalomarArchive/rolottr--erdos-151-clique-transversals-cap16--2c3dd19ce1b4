module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Extend

@[expose] public section

namespace Th14
variable {numV : Nat}

/-- T meets each inclusion-maximal clique of g with at least two vertices. -/
def Transversal (g : Graph numV) (T : SetV numV) : Prop :=
  ∀ C : SetV numV, 2 ≤ card C →
    (∀ x y, C x → C y → x ≠ y → g x y) →
    (∀ D : SetV numV, sub C D → (∀ x y, D x → D y → x ≠ y → g x y) → sub D C) →
    ∃ x, C x ∧ T x

def HasFree (g : Graph numV) (k : Nat) := ∃ A : SetV numV, free g A ∧ k ≤ card A

namespace LiteralAux
variable {g : Graph numV} {x y z : Fin numV}

private theorem complement (A : SetV numV) : card (fun x => ¬A x) + card A = numV := by
  have ht := diff_eq (fun _ : Fin numV => True) A
  have h1 : card (fun i => True ∧ ¬A i) = card (fun i => ¬A i) :=
    ceq fun i => ⟨fun h => h.2, fun h => ⟨trivial,h⟩⟩
  have h2 : card (fun i => True ∧ A i) = card A :=
    ceq fun i => ⟨fun h => h.2, fun h => ⟨trivial,h⟩⟩
  rw [h1,h2] at ht
  have h3 : card (fun _ : Fin numV => True) = numV := by
    simp [card]
    rw [List.filter_eq_self.mpr (by simp), List.length_finRange]
  exact ht.trans h3

private abbrev tri (x y z : Fin numV) : SetV numV := fun u => u = x ∨ u = y ∨ u = z

private theorem triangle (sg : Sym g) (xy : g x y) (xz : g x z) (yz : g y z) :
    ∀ u v, tri x y z u → tri x y z v → u ≠ v → g u v := by
  rintro u v (rfl|rfl|rfl) (rfl|rfl|rfl) ne
  all_goals first | contradiction | assumption | (apply sg; assumption)

private theorem free_to_hit (sg : Sym g) {A : SetV numV} (ha : free g A) :
    Transversal g (fun x => ¬A x) := by
  intro C hc cl mx
  apply Classical.byContradiction
  intro avoid
  have inside : sub C A := by
    intro u hu
    exact Classical.byContradiction (fun h => avoid ⟨u,hu,h⟩)
  obtain ⟨x,y,hx,hy,nxy⟩ := of_two hc
  have xy := cl x y hx hy nxy
  have pair : ∀ t, C t → t = x ∨ t = y := by
    intro t ht
    by_cases tx : t = x
    · exact .inl tx
    by_cases ty : t = y
    · exact .inr ty
    exact False.elim (ha.2 _ _ _ (inside _ hx) (inside _ hy) (inside _ ht)
      xy (cl _ _ hy ht (Ne.symm ty)) (cl _ _ ht hx tx))
  apply ha.1 x y (inside _ hx) (inside _ hy)
  refine ⟨xy,?_⟩
  rintro ⟨z,xz,yz⟩
  have hsub : sub C (tri x y z) := by
    intro t ht
    exact (pair t ht).elim (fun h => .inl h) (fun h => .inr (.inl h))
  have hz : C z := mx _ hsub (triangle sg xy xz yz) z (.inr (.inr rfl))
  exact ha.2 _ _ _ (inside _ hx) (inside _ hy) (inside _ hz) xy yz (sg _ _ xz)

/- In a K₄-free graph a triangle is maximal. The other maximal cliques
   of size at least two are the edges that have no common neighbour. -/
private theorem hit_to_free (sg : Sym g) (ig : Irr g) (k4 : K4Free g)
    {T : SetV numV} (ht : Transversal g T) : free g (fun i => ¬T i) := by
  have neq : ∀ a b, g a b → a ≠ b := by
    rintro a b e rfl
    exact ig a e
  constructor
  · intro x y hx hy hxy
    let C : SetV numV := fun u => u = x ∨ u = y
    have hc : card C = 2 := card2 (neq _ _ hxy.1)
    have cl : ∀ u v, C u → C v → u ≠ v → g u v := by
      rintro u v (rfl|rfl) (rfl|rfl) ne
      all_goals first | contradiction | exact hxy.1 | exact sg _ _ hxy.1
    have mx : ∀ D : SetV numV, sub C D → (∀ u v, D u → D v → u ≠ v → g u v) → sub D C := by
      intro D hd cd u hu
      by_cases ux : u = x
      · exact .inl ux
      by_cases uy : u = y
      · exact .inr uy
      exact False.elim (hxy.2 ⟨u,cd _ _ (hd x (.inl rfl)) hu (Ne.symm ux),
        cd _ _ (hd y (.inr rfl)) hu (Ne.symm uy)⟩)
    obtain ⟨u,hu,tu⟩ := ht C (Nat.le_of_eq hc.symm) cl mx
    exact hu.elim (fun e => hx (e ▸ tu)) (fun e => hy (e ▸ tu))
  · intro x y z hx hy hz xy yz zx
    have xz := sg _ _ zx
    have hc : card (tri x y z) = 3 := card3 (neq _ _ xy) (neq _ _ xz) (neq _ _ yz)
    have mx : ∀ D : SetV numV, sub (tri x y z) D →
        (∀ u v, D u → D v → u ≠ v → g u v) → sub D (tri x y z) := by
      intro D hd cd u hu
      by_cases ux : u = x
      · exact .inl ux
      by_cases uy : u = y
      · exact .inr (.inl uy)
      by_cases uz : u = z
      · exact .inr (.inr uz)
      exact False.elim (k4 x y z u xy xz (cd _ _ (hd x (.inl rfl)) hu (Ne.symm ux))
        yz (cd _ _ (hd y (.inr (.inl rfl))) hu (Ne.symm uy))
        (cd _ _ (hd z (.inr (.inr rfl))) hu (Ne.symm uz)))
    obtain ⟨u,hu,tu⟩ := ht (tri x y z) (by omega) (triangle sg xy xz yz) mx
    rcases hu with e|e|e
    · exact hx (e ▸ tu)
    · exact hy (e ▸ tu)
    · exact hz (e ▸ tu)

end LiteralAux
open LiteralAux

/-- Literal formulation of the bound on the size of a clique transversal. -/
theorem literal {g : Graph numV} (sg : Sym g) (ig : Irr g) (k4 : K4Free g)
    (k : Nat) (hk : k ≤ numV) :
    HasFree g k ↔ ∃ T : SetV numV, Transversal g T ∧ card T ≤ numV - k := by
  constructor
  · rintro ⟨A,ha,n⟩
    refine ⟨_,free_to_hit sg ha,?_⟩
    have h := complement A
    omega
  · rintro ⟨T,ht,n⟩
    refine ⟨_,hit_to_free sg ig k4 ht,?_⟩
    have h := complement T
    omega

end Th14
