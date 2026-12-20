module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.NewBasic

@[expose] public section

namespace Th14
variable {numV : Nat}
variable {A B : (Fin numV → Prop)} {x y z w : (Fin numV)}
theorem mono (h : sub A B) : card A ≤ card B := by
  classical
  unfold card
  generalize List.finRange numV = L
  induction L with
  | nil => exact Nat.le_refl _
  | cons y l ih =>
    by_cases ha : A y <;> by_cases hb : B y
    · simpa [ha,hb] using ih
    · exact False.elim (hb (h y ha))
    · simp [ha,hb]; omega
    · simpa [ha,hb] using ih

theorem ceq (h : ∀ i, A i ↔ B i) : card A = card B := by
  rw [show A = B from funext fun i => propext (h i)]

theorem union_eq (A B : (Fin numV → Prop)) : card (fun i => A i ∨ B i) + card (fun i => A i ∧ B i) = card A + card B := by
  classical
  unfold card
  generalize List.finRange numV = L
  induction L with
  | nil => rfl
  | cons x l ih =>
    by_cases ha : A x <;> by_cases hb : B x <;> simp [ha,hb] at ih ⊢ <;> omega

theorem union_le (A B : (Fin numV → Prop)) : card (fun i => A i ∨ B i) ≤ card A + card B := by
  have := union_eq A B
  omega

theorem diff_eq (A B : (Fin numV → Prop)) : card (fun i => A i ∧ ¬ B i) + card (fun i => A i ∧ B i) = card A := by
  classical
  unfold card
  generalize List.finRange numV = L
  induction L with
  | nil => rfl
  | cons x l ih =>
    by_cases ha : A x <;> by_cases hb : B x <;> simp [ha,hb] at ih ⊢ <;> omega

theorem single (x : (Fin numV)) : card (fun i => i = x) = 1 := by
  classical
  unfold card
  let L := (List.finRange numV).filter (fun i => @decide (i = x) (Classical.propDecidable _))
  have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
  have p := (List.perm_ext_iff_of_nodup nd (by simp : [x].Nodup)).mpr (by simp [L])
  exact p.length_eq

theorem insert_eq (x : (Fin numV)) (A : (Fin numV → Prop)) (hx : ¬ A x) : card (fun i => i = x ∨ A i) = card A + 1 := by
  have e := union_eq (fun i => i = x) A
  rw [single,show card (fun i => i = x ∧ A i) = 0 by
    unfold card
    rw [List.filter_eq_nil_iff.mpr (by simp; grind)]
    rfl] at e
  omega

theorem of_pos (h : 0 < card A) : ∃ x, A x := by
  classical
  apply Classical.byContradiction
  intro hn
  apply hn
  simpa [card] using h

theorem of_two (h : 2 ≤ card A) : ∃ x y, A x ∧ A y ∧ x ≠ y := by
  obtain ⟨x,hx⟩ := of_pos (A:=A) (by omega)
  have eq := diff_eq A (fun i => i=x)
  have sm := mono (A:=fun i => A i ∧ i=x) (B:=fun i => i=x) (fun _ z => z.2)
  rw [single] at sm
  obtain ⟨y,hy,ny⟩ := of_pos (A:=fun i => A i ∧ ¬i=x) (by omega)
  exact ⟨x,y,hx,hy,Ne.symm ny⟩

theorem of_three (h : 3 ≤ card A) : ∃ x y z, A x ∧ A y ∧ A z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x,hx⟩ := of_pos (A:=A) (by omega)
  have eq := diff_eq A (fun i => i=x)
  have sm := mono (A:=fun i => A i ∧ i=x) (B:=fun i => i=x) (fun _ z => z.2)
  rw [single] at sm
  obtain ⟨y,z,⟨hy,ny⟩,⟨hz,nz⟩,neq⟩ := of_two (A:=fun i => A i ∧ ¬i=x) (by omega)
  exact ⟨x,y,z,hx,hy,hz,Ne.symm ny,Ne.symm nz,neq⟩

theorem of_four (h : 4 ≤ card A) : ∃ x y z w, A x ∧ A y ∧ A z ∧ A w ∧ x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w := by
  obtain ⟨x,hx⟩ := of_pos (A:=A) (by omega)
  have eq := diff_eq A (fun i => i=x)
  have sm := mono (A:=fun i => A i ∧ i=x) (B:=fun i => i=x) (fun _ z => z.2)
  rw [single] at sm
  obtain ⟨y,z,w,⟨hy,ny⟩,⟨hz,nz⟩,⟨hw,nw⟩,a,b,c⟩ := of_three (A:=fun i => A i ∧ ¬i=x) (by omega)
  exact ⟨x,y,z,w,hx,hy,hz,hw,Ne.symm ny,Ne.symm nz,Ne.symm nw,a,b,c⟩

theorem card2 (h : x ≠ y) : card (fun i => i = x ∨ i = y) = 2 := by
  rw [insert_eq x (fun i => i=y) h, single]

theorem card3 (h : x ≠ y) (i : x ≠ z) (j : y ≠ z) : card (fun u => u = x ∨ u = y ∨ u = z) = 3 := by
  rw [insert_eq x (fun u => u=y ∨ u=z) (by simp [h,i]),card2 j]

theorem card4 (a : x ≠ y) (b : x ≠ z) (c : x ≠ w) (d : y ≠ z) (e : y ≠ w) (f : z ≠ w) : card (fun i => i = x ∨ i = y ∨ i = z ∨ i = w) = 4 := by
  rw [insert_eq x (fun i => i=y ∨ i=z ∨ i=w) (by simp [a,b,c]),card3 d e f]

theorem sub_eq (h : sub A B) (eq : card A = card B) : sub B A := by
  intro i hi
  by_cases ha : A i
  · exact ha
  have he := mono (A:=fun u => u=i ∨ A u) (B:=B) (by
    rintro u (rfl|hu)
    · exact hi
    · exact h u hu)
  rw [insert_eq i A ha] at he
  omega

theorem co_sym (g : (Fin numV → Fin numV → Prop)) (x y : (Fin numV)) : co g x y = co g y x := by
  exact ceq (fun _ => and_comm)

theorem co_le {g f : (Fin numV → Fin numV → Prop)} (h : Base g f) (x y : (Fin numV)) : co f x y ≤ co g x y := by
  exact mono (A:=both f x y) (B:=both g x y) fun i hi => ⟨h.incl x i hi.1,h.incl y i hi.2⟩

end Th14
