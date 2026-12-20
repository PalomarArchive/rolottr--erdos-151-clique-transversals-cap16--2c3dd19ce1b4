module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.NewEnd
public import Core.Shared

@[expose] public section

namespace Th14
variable {n : Nat}

/-- A counting tool for disjoint branches of the breadth-first search. -/
private theorem cardinal_union_disjoint {A B : SetV n}
    (disj : ∀ i, A i → B i → False) :
    card (fun i => A i ∨ B i) = card A + card B := by
  have empty : card (fun i => A i ∧ B i) = 0 := by
    unfold card
    rw [List.filter_eq_nil_iff.mpr (by
      intro i _ e
      have hit := @of_decide_eq_true _ (Classical.propDecidable _) e
      exact disj i hit.1 hit.2)]
    rfl
  have h := union_eq A B
  rw [empty, Nat.add_zero] at h
  exact h

/-- At each vertex the link is cubic on eight vertices. In the absence
    of a square its first three distance layers would have sizes 1,3,6. -/
theorem cubicSquare {n : Nat} {g f : Graph n} (h : Base g f)
    (reg : ∀ a b, f a b → co f a b = 3)
    (eight : ∀ a, core f a → card (f a) = 8) :
    ∃ v a b c d, f v a ∧ f v b ∧ f v c ∧ f v d ∧
      f a b ∧ f b c ∧ f c d ∧ f d a ∧ a ≠ c ∧ b ≠ d := by
  apply Classical.byContradiction
  intro no
  obtain ⟨v,a,va⟩ := h.nonempty
  have link : card (f v) = 8 := eight _ ⟨a,va⟩
  let L := both f v a
  let B (b : Fin n) : SetV n := fun i => both f v b i ∧ i ≠ a
  have sizeL : card L = 3 := reg v a va
  have sizeB (b : Fin n) (hb : L b) : card (B b) = 2 := by
    have split := diff_eq (both f v b) (fun i => i = a)
    have one : card (fun i => both f v b i ∧ i = a) = 1 := by
      refine Eq.trans (ceq (B:=fun i => i = a) ?_) (single a)
      intro i
      refine ⟨And.right, ?_⟩
      rintro rfl
      exact ⟨⟨va,h.sf _ _ hb.2⟩,rfl⟩
    rw [one, show card (both f v b) = 3 from reg v b hb.1] at split
    change card (B b) + 1 = 3 at split
    omega
  have disj (b d : Fin n) (hb : L b) (hd : L d) (bd : b ≠ d)
      (i : Fin n) (bi : B b i) (di : B d i) : False :=
    no ⟨v,a,b,i,d,va,hb.1,bi.1.1,hd.1,hb.2,bi.1.2,
        h.sf _ _ di.1.2,h.sf _ _ hd.2,Ne.symm bi.2,bd⟩
  have out (b : Fin n) (hb : L b) (i : Fin n) (li : L i) (bi : B b i) : False :=
    h.k4 v a b i (h.incl _ _ va) (h.incl _ _ hb.1) (h.incl _ _ li.1)
      (h.incl _ _ hb.2) (h.incl _ _ li.2) (h.incl _ _ bi.1.2)
  obtain ⟨b,c,d,hb,hc,hd,bc,bd,cd⟩ := of_three (Nat.le_of_eq sizeL.symm)
  let W : SetV n := fun i => B b i ∨ B c i ∨ B d i
  have six : card W = 6 := by
    have two := cardinal_union_disjoint (A:=B c) (B:=B d) (disj _ _ hc hd cd)
    have three := cardinal_union_disjoint (A:=B b) (B:=fun i => B c i ∨ B d i)
      (fun i bi p => p.elim (disj _ _ hb hc bc i bi) (disj _ _ hb hd bd i bi))
    change card W = _ at three
    rw [three, two, sizeB _ hb, sizeB _ hc, sizeB _ hd]
  have nine := cardinal_union_disjoint (A:=L) (B:=W) (by
    intro i li wi
    rcases wi with bi | ci | di
    · exact out b hb i li bi
    · exact out c hc i li ci
    · exact out d hd i li di)
  have notA : ¬ (L a ∨ W a) := by
    rintro (la|ba|ca|da)
    · exact h.ig a (h.incl _ _ la.2)
    · exact ba.2 rfl
    · exact ca.2 rfl
    · exact da.2 rfl
  have ten := insert_eq a (fun i => L i ∨ W i) notA
  have upper := mono (A:=fun i => i = a ∨ L i ∨ W i) (B:=f v) (by
    intro i hi
    rcases hi with rfl | li | bi | ci | di
    · exact va
    · exact li.1
    · exact bi.1.1
    · exact ci.1.1
    · exact di.1.1)
  rw [ten,nine,six,sizeL,link] at upper
  omega

end Th14
