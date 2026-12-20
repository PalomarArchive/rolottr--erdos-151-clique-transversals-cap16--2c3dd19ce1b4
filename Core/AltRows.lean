module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.AltDefs

@[expose] public section

namespace Th14
variable {n : Nat}

def In3 (t : Fin n × Fin n × Fin n) (x : Fin n) : Prop :=
  x = t.1 ∨ x = t.2.1 ∨ x = t.2.2

def skipped (v a b c d : Fin n) (t : Fin n × Fin n × Fin n) : Prop :=
  In3 t v ∧ (In3 t a ∨ In3 t c) ∧ (In3 t b ∨ In3 t d)

noncomputable def kept (L : Graph n) (v a b c d : Fin n) : List (Fin n × Fin n × Fin n) :=
  by
    classical
    exact (triangles L).filter fun t => decide (¬skipped v a b c d t)

private noncomputable def numberOf {α : Type} (l : List α) (p : α → Prop) : Nat := by
  classical
  exact (l.filter fun t => decide (p t)).length

/-- Split the omitted rows twice, by membership of a and of b. This
    counts the four possible corners of the square in disjoint classes. -/
private theorem splitRows {α : Type} (l : List α) (s A B : α → Prop) :
    numberOf l (fun t => ¬s t) +
    numberOf l (fun t => s t ∧ A t ∧ B t) +
    numberOf l (fun t => s t ∧ ¬A t ∧ B t) +
    numberOf l (fun t => s t ∧ ¬A t ∧ ¬B t) +
    numberOf l (fun t => s t ∧ A t ∧ ¬B t) = l.length := by
  classical
  induction l with
  | nil => simp [numberOf]
  | cons u us ih =>
    unfold numberOf at ih ⊢
    by_cases hs : s u <;> by_cases ha : A u <;> by_cases hb : B u <;>
      simp [hs,ha,hb] at ih ⊢ <;> omega

/-- Every surviving rim edge yields a row in its own class, whatever
    the order of the three vertex labels. -/
private theorem rimRow {L : Graph n} (sl : Sym L) (il : Irr L)
    {v p q : Fin n} (vp : L v p) (vq : L v q)
    (P : Fin n × Fin n × Fin n → Prop)
    (select : ∀ t, (∀ i, In3 t i ↔ i = v ∨ i = p ∨ i = q) → P t) :
    flagN (L p q) ≤ numberOf (triangles L) P := by
  classical
  by_cases pq : L p q
  · have row (x y z : Fin n) (xy : L x y) (yz : L y z) (zx : L z x)
        (lt : x < y) (lt' : y < z)
        (order : ∀ i, i = x ∨ i = y ∨ i = z ↔ i = v ∨ i = p ∨ i = q) :
        flagN (L p q) ≤ numberOf (triangles L) P := by
      have mem : (x,y,z) ∈ (triangles L).filter (fun t => decide (P t)) :=
        List.mem_filter.mpr ⟨tri_mem.mpr ⟨⟨xy,yz,zx⟩,lt,lt'⟩,
          decide_eq_true (select _ order)⟩
      simp only [flagN,ite_eq_left pq,numberOf]
      exact List.length_pos_of_mem mem
    have ne1 : v ≠ p := by rintro rfl; exact il _ vp
    have ne2 : v ≠ q := by rintro rfl; exact il _ vq
    have ne3 : p ≠ q := by rintro rfl; exact il _ pq
    have orders : v < p ∧ p < q ∨ p < q ∧ q < v ∨ q < v ∧ v < p ∨
        p < v ∧ v < q ∨ v < q ∧ q < p ∨ q < p ∧ p < v := by omega
    rcases orders with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
    · exact row _ _ _ vp pq (sl _ _ vq) i j (fun _ => Iff.rfl)
    · apply row _ _ _ pq (sl _ _ vq) vp i j
      grind
    · apply row _ _ _ (sl _ _ vq) vp pq i j
      grind
    · apply row _ _ _ (sl _ _ vp) vq (sl _ _ pq) i j
      grind
    · apply row _ _ _ vq (sl _ _ pq) (sl _ _ vp) i j
      grind
    · apply row _ _ _ (sl _ _ pq) (sl _ _ vp) vq i j
      grind
  · simp [flagN,pq]

theorem rowCount {g f L : Graph n} {v a b c d : Fin n} (h : Base g f)
    (sq : Ring4 f v a b c d) (sl : Sym L) (subL : ∀ i j, L i j → f i j)
    (sp : spokes L v a b c d) :
    (kept L v a b c d).length + cycleCount L a b c d ≤ (triangles L).length := by
  have ne : ∀ i j, f i j → i ≠ j := by
    rintro i j ij rfl
    exact h.ig _ (h.incl _ _ ij)
  have il : Irr L := fun i e => ne i i (subL _ _ e) rfl
  have av := (ne _ _ sq.va).symm
  have bv := (ne _ _ sq.vb).symm
  have ab := ne _ _ sq.ab
  have ac := sq.ac
  have ad := (ne _ _ sq.da).symm
  have bc := ne _ _ sq.bc
  have bd := sq.bd
  obtain ⟨va,vb,vc,vd⟩ := sp
  let s := skipped v a b c d
  let A := fun t => In3 t a
  let B := fun t => In3 t b
  have one := rimRow sl il va vb (fun t => s t ∧ A t ∧ B t) (by
    intro t ht
    simp [s,A,B,skipped,ht])
  have two := rimRow sl il vb vc (fun t => s t ∧ ¬A t ∧ B t) (by
    intro t ht
    simp [s,A,B,skipped,ht,av,ab,ac])
  have three := rimRow sl il vc vd (fun t => s t ∧ ¬A t ∧ ¬B t) (by
    intro t ht
    simp [s,A,B,skipped,ht,av,ac,ad,bv,bc,bd])
  have four := rimRow sl il vd va (fun t => s t ∧ A t ∧ ¬B t) (by
    intro t ht
    simp [s,A,B,skipped,ht,bv,bd,ab.symm])
  have parts := splitRows (triangles L) s A B
  have off : (kept L v a b c d).length = numberOf (triangles L) (fun t => ¬s t) := by
    unfold kept numberOf
    apply congrArg List.length
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp [s]
  rw [off]
  unfold cycleCount
  omega

end Th14
