module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.NewEnd
public import Core.Shared

@[expose] public section

namespace Th14
variable {n : Nat}
variable {g f : Graph n} {v x : Fin n} {A B : SetV n}

/- Directed counts of link edges. The sets at the two ends may overlap. -/
private noncomputable def cutCount (f : Graph n) (A B : SetV n) : Nat :=
  sumV fun x => card fun y => A x ∧ B y ∧ f x y

private theorem cutAdd (p q : Fin n → Nat) :
    sumV (fun i => p i + q i) = sumV p + sumV q := by
  unfold sumV
  induction List.finRange n with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem cutLe {p q : Fin n → Nat} (h : ∀ i, p i ≤ q i) :
    sumV p ≤ sumV q := by
  unfold sumV
  induction List.finRange n with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a) ih

private theorem cutZero : sumV (fun _ : Fin n => 0) = 0 := by
  unfold sumV
  induction List.finRange n with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem cutSwap (a : Fin n → Fin n → Nat) :
    sumV (fun i => sumV (a i)) = sumV (fun j => sumV fun i => a i j) := by
  suffices ∀ l : List (Fin n), (l.map (fun i => sumV (a i))).sum =
      sumV (fun j => (l.map fun i => a i j).sum) from this _
  intro l
  induction l with
  | nil => simp [cutZero]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, cutAdd, ih]

private theorem cutCard (A : SetV n) [DecidablePred A] (k : Nat) :
    sumV (fun i => if A i then k else 0) = k * card A := by
  classical
  unfold sumV card
  induction List.finRange n with
  | nil => simp
  | cons i l ih =>
    by_cases h : A i
    · simp [h,ih,Nat.mul_add,Nat.add_comm]
    · simp [h,ih]

private theorem cutUnit (A : SetV n) [DecidablePred A] :
    card A = sumV (fun i => if A i then 1 else 0) := by
  rw [cutCard,Nat.one_mul]

private theorem cutSym (sf : Sym f) (A B : SetV n) : cutCount f A B = cutCount f B A := by
  classical
  unfold cutCount
  simp only [cutUnit]
  rw [cutSwap (fun x y => if A x ∧ B y ∧ f x y then 1 else 0)]
  apply congrArg sumV
  funext y
  apply congrArg sumV
  funext x
  have eq : A x ∧ B y ∧ f x y ↔ B y ∧ A x ∧ f y x :=
    ⟨fun t => ⟨t.2.1,t.1,sf _ _ t.2.2⟩,fun t => ⟨t.2.1,t.1,sf _ _ t.2.2⟩⟩
  simp [eq]

private theorem cutSplit (reg : ∀ a b, f a b → co f a b = 3)
    (side : ∀ i, f v i ↔ A i ∨ B i) (disj : ∀ i, A i → B i → False) :
    cutCount f A A + cutCount f A B = 3 * card A := by
  classical
  unfold cutCount
  rw [← cutAdd,← cutCard]
  apply congrArg sumV
  funext x
  by_cases ax : A x
  · have c := reg v x ((side x).mpr (.inl ax))
    rw [ite_eq_left ax,← c]
    unfold co
    let P := fun y => A x ∧ A y ∧ f x y
    let Q := fun y => A x ∧ B y ∧ f x y
    have eq : card (fun y => P y ∨ Q y) = card (both f v x) := by
      apply ceq
      intro y
      simp only [P,Q,both,ax,true_and,side]
      grind
    have zero : card (fun y => P y ∧ Q y) = 0 := by
      have empty : (fun y => P y ∧ Q y) = (fun _ : Fin n => False) :=
        funext fun y => propext ⟨fun e => disj y e.1.2.1 e.2.2.1,fun e => e.elim⟩
      rw [empty]
      simp [card]
    have count := union_eq P Q
    rw [eq,zero,Nat.add_zero] at count
    exact count.symm
  · simp [ax,card]

private noncomputable def cutDeg (f : Graph n) (A : SetV n) (x : Fin n) :=
  card (fun y => A y ∧ f x y)

private theorem cutRowBound {k : Nat} (bd : ∀ x, A x → cutDeg f A x ≤ k) :
    cutCount f A A ≤ k * card A := by
  classical
  rw [← cutCard]
  apply cutLe
  intro x
  by_cases hx : A x
  · simpa [hx,cutDeg] using bd x hx
  · simp [hx,card]

/- In a triangle-free link on a side of size ≤ 4, a vertex of
   internal degree 3 forces every other vertex to be a leaf. -/
private theorem cutSmall (h : Base g f) (sa : sub A (f v)) (lo : 1 ≤ card A)
    (hi : card A ≤ 4) : cutCount f A A + 3 ≤ 3 * card A := by
  classical
  have simple : ∀ x, A x → cutDeg f A x + 1 ≤ card A := by
    intro x ax
    have ins : ¬ (fun y => A y ∧ f x y) x := fun t => h.ig _ (h.incl _ _ t.2)
    unfold cutDeg
    rw [← insert_eq x (fun y => A y ∧ f x y) ins]
    apply mono
    rintro u (rfl|e)
    · exact ax
    · exact e.1
  by_cases one : card A = 1
  · have t := cutRowBound (A := A) (f := f) (k := 0)
      (fun x ax => by have := simple x ax; omega)
    omega
  by_cases two : card A = 2
  · have t := cutRowBound (A := A) (f := f) (k := 1)
      (fun x ax => by have := simple x ax; omega)
    omega
  by_cases ex : ∃ w, A w ∧ 3 ≤ cutDeg f A w
  · obtain ⟨w,aw,large⟩ := ex
    have uw := simple w aw
    have rev : ∀ x, A x → x ≠ w → f w x := by
      have ins : ¬ (fun y => A y ∧ f w y) w := fun t => h.ig _ (h.incl _ _ t.2)
      have sw : sub (fun y => y = w ∨ (A y ∧ f w y)) A := by
        rintro u (rfl|e)
        · exact aw
        · exact e.1
      have eq : card (fun y => y = w ∨ (A y ∧ f w y)) = card A := by
        rw [insert_eq w _ ins]
        change cutDeg f A w + 1 = card A
        omega
      exact fun x ax ne => ((sub_eq sw eq x ax).resolve_left ne).2
    have leaves : ∀ x, A x → x ≠ w → cutDeg f A x ≤ 1 := by
      intro x ax nw
      rw [← single w]
      apply mono
      intro y ay
      by_cases yw : y = w
      · exact yw
      · exact False.elim (h.k4 v w x y (h.incl _ _ (sa _ aw))
          (h.incl _ _ (sa _ ax)) (h.incl _ _ (sa _ ay.1))
          (h.incl _ _ (rev x ax nw)) (h.incl _ _ (rev y ay.1 yw)) (h.incl _ _ ay.2))
    have cap : cutCount f A A ≤
        sumV (fun i => (if A i then 1 else 0) + (if i = w then 2 else 0)) := by
      apply cutLe
      intro x
      by_cases ax : A x
      · by_cases eq : x = w
        · subst x
          have bound : cutDeg f A w ≤ 3 := by omega
          simpa [aw,cutDeg] using bound
        · simpa [ax,eq,cutDeg] using leaves x ax eq
      · have nw : x ≠ w := fun e => ax (e.symm ▸ aw)
        simp [ax,card,nw]
    rw [cutAdd, cutCard, cutCard (fun i => i = w) 2, single] at cap
    omega
  · have t := cutRowBound (A := A) (f := f) (k := 2) (fun x ax => by
      have small : ¬3 ≤ cutDeg f A x := fun d => ex ⟨x,ax,d⟩
      omega)
    omega

/-- The selected neighbors of a mixed vertex lose at least three
    directed incidences in its cubic eight-vertex link. -/
theorem mixedCut {n : Nat} {g f : Graph n} (h : Base g f)
    (reg : ∀ a b, f a b → co f a b = 3) (eight : ∀ a, core f a → card (f a) = 8)
    {L : Graph n} (sl : Sym L) (subL : ∀ a b, L a b → f a b)
    (v : Fin n) (pos : ∃ x, L v x) (neg : ∃ y, f v y ∧ ¬L v y) :
    sumV (edgeWt L (co L) v) + 3 ≤ 3 * sumV (edgeWt L (fun _ _ => 1) v) := by
  classical
  let A := L v
  let B : SetV n := fun u => f v u ∧ ¬ L v u
  have sa : sub A (f v) := subL v
  have sb : sub B (f v) := fun _ e => e.1
  have side : ∀ i, f v i ↔ A i ∨ B i := by
    intro i
    constructor
    · intro fi
      by_cases ai : A i
      · exact .inl ai
      · exact .inr ⟨fi,ai⟩
    · exact fun t => t.elim (sa i) (sb i)
  have disj : ∀ i, A i → B i → False := fun _ a b => b.2 a
  obtain ⟨x,hx⟩ := pos
  obtain ⟨y,fy,ny⟩ := neg
  have ea := mono (A := fun i => i = x) (B := A) (by rintro i rfl; exact hx)
  have eb := mono (A := fun i => i = y) (B := B) (by rintro i rfl; exact ⟨fy,ny⟩)
  rw [single] at ea eb
  have total : card A + card B = 8 := by
    have d := diff_eq (f v) A
    have eq := ceq (A := fun i => f v i ∧ A i) (B := A)
      (fun i => ⟨fun p => p.2,fun p => ⟨sa i p,p⟩⟩)
    rw [eq,eight v ⟨y,fy⟩] at d
    exact (Nat.add_comm _ _).trans d
  have ca := cutSplit reg side disj
  have enough : cutCount f A A + 3 ≤ 3 * card A := by
    by_cases sm : card A ≤ 4
    · exact cutSmall h sa ea sm
    have cb := cutSplit (v := v) (A := B) (B := A) reg
      (fun i => (side i).trans or_comm) (fun i a b => disj i b a)
    rw [cutSym h.sf B A] at cb
    have smB := cutSmall h sb eb (by omega)
    omega
  have w : sumV (edgeWt L (fun _ _ => 1) v) = card A := (cutUnit A).symm
  have subw : sumV (edgeWt L (co L) v) ≤ cutCount f A A := by
    apply cutLe
    intro z
    by_cases az : L v z
    · simp [edgeWt,az,co,A]
      exact mono (A := both L v z) (B := fun i => L v i ∧ f z i)
        (fun i t => ⟨t.1,h.sf _ _ (subL _ _ (sl _ _ t.2))⟩)
    · simp [edgeWt,az,A,card]
  rw [w]
  omega

end Th14
