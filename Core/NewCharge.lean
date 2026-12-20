module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.NewCounting

@[expose] public section

namespace Th14
variable {numV : Nat}

noncomputable def sumV (a : (Fin numV) → Nat) : Nat :=
  ((List.finRange numV).map a).sum

noncomputable def sumE (a : (Fin numV) → (Fin numV) → Nat) : Nat :=
  sumV fun x => sumV (a x)

noncomputable def edgeWt (f : (Fin numV → Fin numV → Prop)) (a : (Fin numV) → (Fin numV) → Nat) (x y : (Fin numV)) : Nat := by
  classical
  exact if f x y then a x y else 0

/-- Each unoriented edge occurs twice on both sides. -/
def Mass (f : (Fin numV → Fin numV → Prop)) : Prop :=
  3 * sumE (edgeWt f (fun _ _ => 1)) ≤ sumE (edgeWt f (co f))

private theorem sumV_add (a b : (Fin numV) → Nat) :
    sumV (fun i => a i + b i) = sumV a + sumV b := by
  unfold sumV
  induction List.finRange numV with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sumE_add (a b : (Fin numV) → (Fin numV) → Nat) :
    sumE (fun i j => a i j + b i j) = sumE a + sumE b := by
  unfold sumE
  simp only [sumV_add]

private theorem sumV_zero : sumV (fun _ : (Fin numV) => 0) = 0 := by
  unfold sumV
  induction List.finRange numV with
  | nil => simp
  | cons _ _ ih => simp [ih]

private theorem sumE_mul (a : (Fin numV) → (Fin numV) → Nat) (n : Nat) :
    sumE (fun i j => n * a i j) = n * sumE a := by
  induction n with
  | zero => simp [sumE, sumV_zero]
  | succ n ih => simp only [Nat.succ_mul, sumE_add, ih]

private theorem sumV_swap (a : (Fin numV) → (Fin numV) → Nat) :
    sumV (fun i => sumV (a i)) = sumV (fun j => sumV fun i => a i j) := by
  suffices ∀ l : List (Fin numV), (l.map (fun i => sumV (a i))).sum =
      sumV (fun j => (l.map fun i => a i j).sum) from this _
  intro l
  induction l with
  | nil => simp [sumV_zero]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, sumV_add, ih]

private theorem sumV_tight (a b : (Fin numV) → Nat) (le : ∀ i, a i ≤ b i)
    (rev : sumV b ≤ sumV a) : ∀ i, a i = b i := by
  have aux (l : List (Fin numV)) : (l.map a).sum ≤ (l.map b).sum ∧
      ((l.map b).sum ≤ (l.map a).sum → ∀ i ∈ l, a i = b i) := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      have hx := le x
      constructor
      · omega
      intro h i hi
      rcases hi with rfl | hi
      · omega
      exact ih.2 (by omega) i hi
  intro i
  exact (aux _).2 rev i (by simp)

private theorem sumV_le (a b : (Fin numV) → Nat) (le : ∀ i, a i ≤ b i) :
    sumV a ≤ sumV b := by
  unfold sumV
  induction List.finRange numV with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (le x) ih

private theorem sumE_tight (a b : (Fin numV) → (Fin numV) → Nat) (le : ∀ x y, a x y ≤ b x y)
    (rev : sumE b ≤ sumE a) : ∀ x y, a x y = b x y := by
  have t := sumV_tight (fun x => sumV (a x)) (fun x => sumV (b x))
    (fun x => sumV_le _ _ (le x)) rev
  intro x
  exact sumV_tight _ _ (le x) (Nat.le_of_eq (t x).symm)

private theorem card_sumV (p : (Fin numV → Prop)) [DecidablePred p] :
    card p = sumV (fun i => if p i then 1 else 0) := by
  classical
  unfold card sumV
  induction List.finRange numV with
  | nil => simp
  | cons x xs ih => by_cases h : p x <;> simp [h,ih,Nat.add_comm]


/-- For an oriented high edge ab, count a low edge ax in a common triangle. -/
private def sends (f : (Fin numV → Fin numV → Prop)) (a b x : (Fin numV)) :=
  f a b ∧ 4 ≤ co f a b ∧ both f a b x ∧ co f a x = 2

private noncomputable def given (f : (Fin numV → Fin numV → Prop)) (a b : (Fin numV)) := card (sends f a b)
private noncomputable def taken (f : (Fin numV → Fin numV → Prop)) (a b : (Fin numV)) := card (fun x => sends f a x b)

private theorem conservation (f : (Fin numV → Fin numV → Prop)) :
    sumE (given f) = sumE (taken f) := by
  classical
  unfold given taken sumE
  apply congrArg sumV
  funext a
  simp only [card_sumV]
  exact sumV_swap (fun b x => if sends f a b x then 1 else 0)

private theorem balance (f : (Fin numV → Fin numV → Prop)) (mass : Mass f)
    (budget : ∀ a b, 2 * edgeWt f (co f) a b + taken f a b ≤
        6 * edgeWt f (fun _ _ => 1) a b + given f a b) :
    ∀ a b, 2 * edgeWt f (co f) a b + taken f a b =
        6 * edgeWt f (fun _ _ => 1) a b + given f a b := by
  apply sumE_tight _ _ budget
  rw [sumE_add, sumE_add, sumE_mul, sumE_mul, conservation]
  unfold Mass at mass
  omega


private theorem anotherTwo (A : (Fin numV → Prop)) (x : (Fin numV)) (size : 3 ≤ card A) :
    ∃ y z, A y ∧ A z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have eq := diff_eq A (fun i => i=x)
  have sm := mono (A:=fun i => A i ∧ i=x) (B:=fun i => i=x) (fun _ z => z.2)
  rw [single] at sm
  obtain ⟨y,z,⟨hy,ny⟩,⟨hz,nz⟩,ne⟩ := of_two (A:=fun i => A i ∧ ¬i=x) (by omega)
  exact ⟨y,z,hy,hz,Ne.symm ny,Ne.symm nz,ne⟩

private theorem anotherOne (A : (Fin numV → Prop)) {x y : (Fin numV)} (ne : x ≠ y) (size : 3 ≤ card A) :
    ∃ z, A z ∧ x ≠ z ∧ y ≠ z := by
  have eq := diff_eq A (fun i => i=x ∨ i=y)
  have sm := mono (A:=fun i => A i ∧ (i=x ∨ i=y)) (B:=fun i => i=x ∨ i=y) (fun _ z => z.2)
  rw [card2 ne] at sm
  obtain ⟨z,hz,nz⟩ := of_pos (A:=fun i => A i ∧ ¬ (i=x ∨ i=y)) (by omega)
  exact ⟨z,hz,fun h => nz (.inl h.symm),fun h => nz (.inr h.symm)⟩

variable {g f : (Fin numV → Fin numV → Prop)}

private theorem nonlowWeight (h : Base g f) {a x : (Fin numV)} (ax : f a x) (l : ¬co f a x = 2) :
    1 ≤ min 1 (co g a x - 2) := by
  have := co_le h a x
  have := h.codeg _ _ ax
  omega

private theorem highGives (h : Base g f) (star : Star g f) {a b : (Fin numV)} (ab : f a b)
    (high : 4 ≤ co f a b) : 2 * co f a b ≤ 6 + given f a b := by
  let J := both f a b
  let N := fun x => J x ∧ ¬co f a x = 2
  have size : 3 ≤ card J := Nat.le_trans (by decide : 3 ≤ 4) high
  have split : card N + given f a b = co f a b := by
    have eq : given f a b = card (fun x => J x ∧ co f a x = 2) :=
      ceq (A:=sends f a b) (fun _ => ⟨fun hx => hx.2.2, fun hx => ⟨ab, high, hx⟩⟩)
    rw [eq]
    exact diff_eq J (fun x => co f a x = 2)
  by_cases t3 : 3 ≤ card N
  · obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := of_three t3
    have sx := nonlowWeight h hx.1.1 hx.2
    have sy := nonlowWeight h hy.1.1 hy.2
    have sz := nonlowWeight h hz.1.1 hz.2
    have := star a b ab _ _ _ hx.1 hy.1 hz.1 xy xz yz
    omega
  by_cases t2 : 2 ≤ card N
  · obtain ⟨x,y,hx,hy,xy⟩ := of_two t2
    obtain ⟨z,hz,xz,yz⟩ := anotherOne J xy size
    have sx := nonlowWeight h hx.1.1 hx.2
    have sy := nonlowWeight h hy.1.1 hy.2
    have := star a b ab _ _ _ hx.1 hy.1 hz xy xz yz
    omega
  by_cases t1 : 0 < card N
  · obtain ⟨x,hx⟩ := of_pos t1
    obtain ⟨y,z,hy,hz,xy,xz,yz⟩ := anotherTwo J x size
    have sx := nonlowWeight h hx.1.1 hx.2
    have := star a b ab _ _ _ hx.1 hy hz xy xz yz
    omega
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := of_three size
  have := star a b ab _ _ _ hx hy hz xy xz yz
  omega


private theorem takeSub (h : Base g f) (a b : (Fin numV)) :
    sub (fun x => sends f a x b) (both f a b) := by
  intro x hx
  exact ⟨hx.1, h.sf _ _ hx.2.2.1.2⟩

private theorem budget (h : Base g f) (star : Star g f) (a b : (Fin numV)) :
    2 * edgeWt f (co f) a b + taken f a b ≤
        6 * edgeWt f (fun _ _ => 1) a b + given f a b := by
  by_cases ab : f a b
  · simp only [edgeWt, ite_eq_left ab]
    by_cases low : co f a b = 2
    · have lt : taken f a b ≤ co f a b := mono (takeSub h a b)
      omega
    have none : taken f a b = 0 := by
      by_cases pos : 0 < taken f a b
      · obtain ⟨x,hx⟩ := of_pos (A:=fun x => sends f a x b) pos
        exact False.elim (low hx.2.2.2)
      omega
    by_cases high : 4 ≤ co f a b
    · have := highGives h star ab high
      omega
    omega
  · simp only [edgeWt, ite_eq_right ab]
    by_cases pos : 0 < taken f a b
    · obtain ⟨x,hx⟩ := of_pos (A:=fun x => sends f a x b) pos
      exact False.elim (ab hx.2.2.1.1)
    omega

/-- At equality, a low edge receives from every triangle at the given endpoint. -/
private theorem lowForces (h : Base g f) (star : Star g f) (mass : Mass f)
    {a b x : (Fin numV)} (ab : f a b) (low : co f a b = 2) (hx : both f a b x) :
    4 ≤ co f a x := by
  have tight := balance f mass (budget h star) a b
  simp only [edgeWt, ite_eq_left ab] at tight
  have small : taken f a b ≤ co f a b := mono (takeSub h a b)
  have eq : taken f a b = co f a b := by omega
  exact (sub_eq (takeSub h a b) eq _ hx).2.1


theorem neighborsHeavy (h : Base g f) (star : Star g f) (mass : Mass f)
    {a b x : Fin numV} (ab : f a b) (low : co f a b = 2) (hx : both f a b x) :
    4 ≤ co f a x ∧ 4 ≤ co f b x := by
  exact ⟨lowForces h star mass ab low hx,
    lowForces h star mass (h.sf _ _ ab) ((co_sym f b a).trans low) hx.symm⟩

theorem heavySplit (h : Base g f) (star : Star g f) (mass : Mass f)
    {a b : Fin numV} (ab : f a b) (high : 4 ≤ co f a b) :
    co f a b = 4 ∧ ∀ x, both f a b x → co f a x = 2 ∨ co f b x = 2 := by
  have eq := co_sym f b a
  have lo := highGives h star ab high
  have hi := highGives h star (h.sf a b ab) (by omega)
  rw [eq] at hi
  let A := sends f a b
  let B := sends f b a
  have dis : card (fun x => A x ∧ B x) = 0 := by
    by_cases q : 0 < card (fun x => A x ∧ B x)
    · obtain ⟨x,p,r⟩ := of_pos q
      have t := (neighborsHeavy h star mass p.2.2.1.1 p.2.2.2
        (x:=b) ⟨ab,h.sf _ _ p.2.2.1.2⟩).2
      have t' : co f b x = 2 := r.2.2.2
      rw [co_sym f x b] at t
      omega
    omega
  have inc : sub (fun x => A x ∨ B x) (both f a b) :=
    fun _ e => e.elim (fun p => p.2.2.1) (fun q => q.2.2.1.symm)
  have size := mono inc
  have add := union_eq A B
  rw [dis, Nat.add_zero] at add
  change 2 * co f a b ≤ 6 + card A at lo
  change 2 * co f a b ≤ 6 + card B at hi
  change card (fun x => A x ∨ B x) ≤ co f a b at size
  have full : card (fun x => A x ∨ B x) = co f a b := by omega
  refine ⟨by omega,?_⟩
  intro x hx
  exact (sub_eq inc full x hx).elim (fun p => .inl p.2.2.2) (fun q => .inr q.2.2.2)

theorem triangleTypes (h : Base g f) (star : Star g f) (mass : Mass f)
    (a b x : Fin numV) (ab : f a b) (bx : f b x) (xa : f x a) :
    (co f a b = 3 ∧ co f b x = 3 ∧ co f x a = 3) ∨
    (co f a b = 2 ∧ co f b x = 4 ∧ co f x a = 4) ∨
    (co f a b = 4 ∧ co f b x = 2 ∧ co f x a = 4) ∨
    (co f a b = 4 ∧ co f b x = 4 ∧ co f x a = 2) := by
  have ctrl (u v w : Fin numV) (uv : f u v) (vw : f v w) (wu : f w u) :
      2 ≤ co f u v ∧
      (co f u v = 2 → 4 ≤ co f v w ∧ 4 ≤ co f w u) ∧
      (4 ≤ co f u v → co f u v = 4 ∧ (co f w u = 2 ∨ co f v w = 2)) := by
    have e : both f u v w := ⟨h.sf _ _ wu,vw⟩
    rw [co_sym f w u]
    exact ⟨h.codeg _ _ uv,fun p => (neighborsHeavy h star mass uv p e).symm,
      fun p => ⟨(heavySplit h star mass uv p).1,(heavySplit h star mass uv p).2 _ e⟩⟩
  have c1 := ctrl a b x ab bx xa
  have c2 := ctrl b x a bx xa ab
  have c3 := ctrl x a b xa ab bx
  omega

end Th14
