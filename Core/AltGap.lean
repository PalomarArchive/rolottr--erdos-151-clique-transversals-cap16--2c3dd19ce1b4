module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.AltDefs

@[expose] public section

namespace Th14
namespace Alt
variable {n : Nat} {g f L : Graph n} {v a b c d : Fin n}

private theorem addSum (x y : Fin n → Nat) :
    sumV (fun i => x i + y i) = sumV x + sumV y := by
  unfold sumV
  induction List.finRange n with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem scale3 (x : Fin n → Nat) : sumV (fun i => 3*x i) = 3*sumV x := by
  unfold sumV
  induction List.finRange n with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem atOne (v : Fin n) (k : Nat) :
    sumV (fun i => if i = v then k else 0) = k := by
  have aux (l : List (Fin n)) (hl : l.Nodup) :
      (l.map (fun i => if i = v then k else 0)).sum = if v ∈ l then k else 0 := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have p := List.nodup_cons.mp hl
      rw [List.map_cons, List.sum_cons, ih p.2]
      by_cases eq : x=v
      · subst x
        simp [p.1]
      · simp [eq,Ne.symm eq]
  unfold sumV
  simpa using aux _ (List.nodup_finRange n)

private theorem subsetSum (w : Fin n → Nat) (l : List (Fin n)) (nd : l.Nodup) :
    (l.map w).sum ≤ sumV w := by
  induction l generalizing w with
  | nil => simp
  | cons x l ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp nd
    let r (i : Fin n) := if i=x then 0 else w i
    have e : w = fun i => (if i=x then w x else 0) + r i := by
      funext i
      by_cases eq : i = x <;> simp [eq,r]
    have el : l.map w = l.map r := by
      apply List.map_congr_left
      intro i hi
      have ne : i ≠ x := by rintro rfl; contradiction
      simp [r,ne]
    have tot : sumV w = w x + sumV r := by
      exact (congrArg sumV e).trans ((addSum (fun i => if i=x then w x else 0) r).trans
        (by rw [atOne]))
    rw [List.map_cons,List.sum_cons,el,tot]
    exact Nat.add_le_add_left (ih r nd) _

private noncomputable def gap (L : Graph n) (u x : Fin n) :=
  3 * edgeWt L (fun _ _ => 1) u x - edgeWt L (co L) u x

private noncomputable def loss (L : Graph n) (u : Fin n) := sumV (gap L u)

private theorem local_sum (reg : ∀ a b, f a b → co f a b = 3)
    (inc : ∀ i j, L i j → f i j) (u : Fin n) :
    loss L u + sumV (edgeWt L (co L) u) = 3 * sumV (edgeWt L (fun _ _ => 1) u) := by
  unfold loss
  rw [←addSum, ←scale3]
  apply congrArg sumV
  funext x
  by_cases ux : L u x
  · have le : co L u x ≤ co f u x := mono (A:=both L u x) (B:=both f u x)
      (fun i p => ⟨inc _ _ p.1,inc _ _ p.2⟩)
    rw [reg _ _ (inc _ _ ux)] at le
    simp only [gap,edgeWt,ite_eq_left ux]
    omega
  · simp [gap,edgeWt,ux]

private theorem global_sum (reg : ∀ a b, f a b → co f a b = 3)
    (inc : ∀ i j, L i j → f i j) :
    sumV (loss L) + sumE (edgeWt L (co L)) = 3 * sumE (edgeWt L (fun _ _ => 1)) := by
  unfold sumE
  rw [←addSum, ←scale3]
  exact congrArg sumV (funext (local_sum reg inc))

private theorem missing2 (reg : ∀ a b, f a b → co f a b = 3)
    (inc : ∀ i j, L i j → f i j) (sl : Sym L)
    {u x y z : Fin n} (ux : L u x) (uy : L u y) (uz : L u z)
    (xy : f x y) (xz : f x z) (ne : y ≠ z) :
    2 ≤ gap L u x + flagN (L x y) + flagN (L z x) := by
  let A := both f u x
  let B := both L u x
  let X : SetV n := fun i => A i ∧ ¬ B i
  have ct : card X + co L u x = 3 := by
    have t := diff_eq A B
    have e : card (fun i => A i ∧ B i) = co L u x :=
      ceq (fun i => ⟨And.right,fun p => ⟨⟨inc _ _ p.1,inc _ _ p.2⟩,p⟩⟩)
    rw [e] at t
    exact t.trans (reg _ _ (inc _ _ ux))
  have one (i : Fin n) (p : X i) : 1 ≤ card X := by
    rw [←single i]
    exact mono (by rintro _ rfl; exact p)
  have hy (q : ¬L x y) : X y := ⟨⟨inc _ _ uy,xy⟩,fun p => q p.2⟩
  have hz (q : ¬L z x) : X z := ⟨⟨inc _ _ uz,xz⟩,fun p => q (sl _ _ p.2)⟩
  have two (q : ¬L x y) (r : ¬L z x) : 2 ≤ card X := by
    rw [←card2 ne]
    exact mono (by rintro _ (rfl|rfl); exact hy q; exact hz r)
  simp only [gap,edgeWt,ite_eq_left ux,flagN]
  by_cases q : L x y
  · rw [ite_eq_left q]
    by_cases r : L z x
    · rw [ite_eq_left r]; omega
    · have := one _ (hz r)
      omega
  · have := one _ (hy q)
    by_cases r : L z x
    · rw [ite_eq_left r]; omega
    · have := two q r
      omega

def CutOK (f L : Graph n) := ∀ v, (∃ x, L v x) → (∃ y, f v y ∧ ¬L v y) →
    (sumV (edgeWt L (co L) v)) + 3 ≤ 3 * sumV (edgeWt L (fun _ _ => 1) v)

theorem gap_large (h : Base g f) (reg : ∀ a b, f a b → co f a b = 3)
    (sq : Ring4 f v a b c d) (sl : Sym L) (inc : ∀ i j, L i j → f i j)
    (sp : spokes L v a b c d) (mix : CutOK f L) :
    sumE (edgeWt L (co L)) + 18 <
      3 * sumE (edgeWt L (fun _ _ => 1)) + 6 * cycleCount L a b c d := by
  have ne {i j} (e : f i j) : i ≠ j := by
    rintro rfl
    exact h.ig _ (h.incl _ _ e)
  have nad : a ≠ d := Ne.symm (ne sq.da)
  have nd : [a,b,c,d].Nodup := by
    simp [ne sq.ab,sq.ac,nad,ne sq.bc,sq.bd,ne sq.cd]
  have nv : [v,a,b,c,d].Nodup := List.nodup_cons.mpr
    ⟨by simp [ne sq.va,ne sq.vb,ne sq.vc,ne sq.vd],nd⟩
  have ctr : 8 ≤ loss L v + 2 * cycleCount L a b c d := by
    obtain ⟨va,vb,vc,vd⟩ := sp
    have sa := missing2 reg inc sl va vb vd sq.ab (h.sf _ _ sq.da) sq.bd
    have sb := missing2 reg inc sl vb vc va sq.bc (h.sf _ _ sq.ab) (Ne.symm sq.ac)
    have sc := missing2 reg inc sl vc vd vb sq.cd (h.sf _ _ sq.bc) (Ne.symm sq.bd)
    have sd := missing2 reg inc sl vd va vc sq.da (h.sf _ _ sq.cd) sq.ac
    have eq := subsetSum (gap L v) _ nd
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at eq
    unfold loss cycleCount
    omega
  have rim (x y : Fin n) (vx : L v x) (xy : f x y) :
      3 ≤ loss L x + 3*flagN (L x y) := by
    by_cases lxy : L x y
    · simp [flagN,lxy]
    · have := mix x ⟨v,sl _ _ vx⟩ ⟨y,xy,lxy⟩
      have := local_sum reg inc x
      omega
  have rims : 12 ≤ loss L a + loss L b + loss L c + loss L d +
      3 * cycleCount L a b c d := by
    obtain ⟨va,vb,vc,vd⟩ := sp
    have := rim _ _ va sq.ab
    have := rim _ _ vb sq.bc
    have := rim _ _ vc sq.cd
    have := rim _ _ vd sq.da
    unfold cycleCount
    omega
  have tot := subsetSum (loss L) _ nv
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at tot
  have eq := global_sum reg inc
  omega

end Alt
end Th14
