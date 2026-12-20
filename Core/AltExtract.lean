module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.AltDefs

@[expose] public section

/-!
Select an edge-minimal obstruction on the original vertex set.  Isolated
points are harmless.  A deleted vertex can be restored using Links, and
an edge in at most one triangle can always be recoloured.
-/
namespace Th14
variable {numV : Nat}
namespace AltExtract
variable {g f j : (Fin numV → Fin numV → Prop)}

private noncomputable def mass (f : (Fin numV → Fin numV → Prop)) : List (Fin numV) → Nat
  | [] => 0
  | a :: L => card (f a) + mass f L

private theorem mass_le (s : ∀ a b, j a b → f a b) (L : List (Fin numV)) :
    mass j L ≤ mass f L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih => exact Nat.add_le_add (mono (A := j a) (B := f a) (s a)) ih

private theorem mass_lt (s : ∀ a b, j a b → f a b) {a b : (Fin numV)}
    (e : f a b) (ne : ¬ j a b) (L : List (Fin numV)) (m : a ∈ L) :
    mass j L < mass f L := by
  induction L with
  | nil => cases m
  | cons u L ih =>
    rw [mass, mass]
    rcases List.mem_cons.mp m with rfl | m
    · have h : card (j a) < card (f a) := by
        have h1 := mono (A := j a) (B := f a) (s a)
        have h2 : card (j a) ≠ card (f a) := fun eq =>
          ne (sub_eq (A := j a) (B := f a) (s a) eq b e)
        omega
      exact Nat.add_lt_add_of_lt_of_le h (mass_le s L)
    · exact Nat.add_lt_add_of_le_of_lt (mono (A := j u) (B := f u) (s u)) (ih m)


theorem extractAlt {v a b c d : Fin numV} (sf : Sym f) (nc : ¬Colorable f)
    (sq : Ring4 f v a b c d) :
    ∃ L : Graph numV, Sym L ∧ (∀ x y, L x y → f x y) ∧
        spokes L v a b c d ∧ AltMin L v a b c d := by
  let D := List.finRange numV
  have ha : ¬alternating f v a b c d := by
    rintro ⟨k,sk,ok,_⟩
    exact nc ⟨k,sk,ok⟩
  suffices H : ∀ t : Nat, ∀ j : Graph numV, Sym j → (∀ x y, j x y → f x y) →
      spokes j v a b c d → ¬alternating j v a b c d → mass j D ≤ t →
      ∃ L : Graph numV, Sym L ∧ (∀ x y, L x y → f x y) ∧
        spokes L v a b c d ∧ AltMin L v a b c d from
    H _ f sf (fun _ _ x => x) ⟨sq.va,sq.vb,sq.vc,sq.vd⟩ ha (Nat.le_refl _)
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro j sj inc sp nj le
    by_cases h : AltMin j v a b c d
    · exact ⟨j,sj,inc,sp,h⟩
    apply Classical.byContradiction
    intro no
    apply h
    refine ⟨nj, ?_⟩
    rintro L sl s ⟨i,k,e,ne⟩ spl
    apply Classical.byContradiction
    intro nf
    have low := mass_lt s e ne D (by simp [D])
    exact no (ih (mass L D) (by omega) L sl (fun x y t => inc x y (s _ _ t))
      spl nf (Nat.le_refl _))

end AltExtract
end Th14
