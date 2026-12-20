module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Shared

@[expose] public section

namespace Th14
namespace AltEight
variable {n : Nat}
local notation "Vert" => Fin n
local notation "Edge" => Fin n → Fin n → Prop

private theorem assembly_complement (D : SetV n) :
    card (fun i => ¬ D i) + card D = n := by
  have split := diff_eq (fun _ : Vert => True) D
  have e₁ : card (fun i => True ∧ ¬ D i) = card (fun i => ¬ D i) :=
    ceq fun _ => ⟨And.right, fun hx => ⟨trivial, hx⟩⟩
  have e₂ : card (fun i => True ∧ D i) = card D := ceq fun _ => ⟨And.right, fun hx => ⟨trivial, hx⟩⟩
  rw [e₁, e₂] at split
  rw [split]
  unfold card
  rw [List.filter_eq_self.mpr (by simp), List.length_finRange]

/-- Adjoin a group of pairwise nonadjacent vertices to a free set. -/
private theorem assembly_adjoin {g : Edge} {A T : SetV n}
    (sg : Sym g) (ht : free g T) (hi : indep g A)
    (edges : ∀ a, A a → ∀ u, T u → ¬ lone g a u)
    (links : ∀ a, A a → ∀ u v, T u → T v → g a u → g a v → ¬ g u v) :
    free g (fun i => A i ∨ T i) := by
  have extra (a u v : Vert) (ha : A a) (hu : A u ∨ T u) (hv : A v ∨ T v)
      (au : g a u) (uv : g u v) (va : g v a) : False := by
    have hu' := hu.resolve_left (fun h => hi a u ha h au)
    have hv' := hv.resolve_left (fun h => hi v a h ha va)
    exact links a ha u v hu' hv' au (sg _ _ va) uv
  constructor
  · intro a u ha hu e
    rcases ha with ha | ha <;> rcases hu with hu | hu
    · exact hi _ _ ha hu e.1
    · exact edges _ ha _ hu e
    · exact edges _ hu _ ha ⟨sg _ _ e.1, fun ⟨z, uz, az⟩ => e.2 ⟨z, az, uz⟩⟩
    · exact ht.1 _ _ ha hu e
  · intro a u v ha hu hv au uv va
    by_cases h : A a
    · exact extra a u v h hu hv au uv va
    by_cases j : A u
    · exact extra u v a j hv ha uv va au
    by_cases k : A v
    · exact extra v a u k ha hu va au uv
    exact ht.2 a u v (ha.resolve_left h) (hu.resolve_left j) (hv.resolve_left k) au uv va


private def hubRemoved (g : Graph n) (a : Fin n) (J L : SetV n) : SetV n :=
  fun i => i = a ∨ L i ∨ (g a i ∧ ¬ J i)

private theorem hub_count {g f : Graph n} (h : Base g f) (a : Fin n) (J L : SetV n)
    (subJ : sub J (f a)) (size : card L = 3) : card (hubRemoved g a J L) + card J ≤ 4 + card (g a) := by
  let W : SetV n := fun i => g a i ∧ ¬ J i
  have split : card W + card J = card (g a) := by
    have eq := diff_eq (g a) J
    have e : card (fun i => g a i ∧ J i) = card J :=
      ceq fun i => ⟨And.right, fun hx => ⟨h.incl _ _ (subJ _ hx), hx⟩⟩
    rw [e] at eq
    exact eq
  have h₁ := union_le L W
  have h₂ : card (hubRemoved g a J L) ≤
      card (fun i => i = a) + card (fun i => L i ∨ W i) :=
    union_le (fun i => i = a) (fun i => L i ∨ W i)
  rw [single] at h₂
  omega

private def leafRemoved (g : Graph n) (a x : Fin n) (P : SetV n) : SetV n :=
  fun i => ext g a x i ∧ ¬ P i

/-- All surviving neighbours of a leaf come from its reserve. -/
private theorem assembly_leaf {g : Graph n}
    {a x : Fin n} {J P L T : SetV n} (ji : indep g J) (hx : J x)
    (rs : reserve g a x P) (ind : indep g (fun i => P i ∧ T i))
    (off : ∀ i, T i → ¬ hubRemoved g a J L i)
    (out : ∀ i, T i → ¬ leafRemoved g a x P i) :
    (∀ i, T i → ¬ lone g x i) ∧
    (∀ i j, T i → T j → g x i → g x j → ¬ g i j) := by
  have kept (i : Fin n) (hi : T i) (xi : g x i) : P i := by
    have ne : i ≠ a := fun e => off i hi (Or.inl e)
    have no : ¬ g a i := by
      intro ai
      have bothi : J i := Classical.byContradiction
        (fun ni => off i hi (Or.inr (Or.inr ⟨ai,ni⟩)))
      exact ji _ _ hx bothi xi
    exact Classical.byContradiction (fun pi => out i hi ⟨⟨xi, ne, no⟩, pi⟩)
  constructor
  · intro i hi le
    exact (rs.1 i (kept i hi le.1)).2.2.2 le
  · intro i j hi hj xi xj
    exact ind i j ⟨kept i hi xi, hi⟩ ⟨kept j hj xj, hj⟩


/-- Adapt the three reserves to any independent four points in a core link.
    There is no requirement that these points have a second common neighbor. -/
theorem noFour {g f : Graph n} {r k : Nat} (hn : r + 4*k ≤ n + 9) (deg : ∀ a, card (g a) ≤ k+3) (h : Base g f)
    (t : TripleInput g f r k) (bad : ¬ (∃ A, free g A ∧ k+4 ≤ card A))
    (reg : ∀ a b, f a b → co f a b = 3)
    {a : Fin n} {J : SetV n} (subJ : sub J (f a)) (hi : indep g J)
    (large : 4 ≤ card J) : False := by
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := of_three (A:=J) (by omega)
  obtain ⟨P,Q,R,hP,hQ,hR,pick⟩ := t a x y z (subJ x hx) (subJ y hy) (subJ z hz)
  let L : SetV n := fun i => i = x ∨ i = y ∨ i = z
  have size : card L = 3 := card3 xy xz yz
  have common : sub L J := by
    intro i li
    rcases li with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have saving (u : Fin n) (hu : J u) : min 1 (co g a u - 2) = 1 := by
    have low := co_le h a u
    rw [reg _ _ (subJ u hu)] at low
    omega
  let H := hubRemoved g a J L
  let X := leafRemoved g a x P
  let Y := leafRemoved g a y Q
  let Z := leafRemoved g a z R
  let D : SetV n := fun i => H i ∨ X i ∨ Y i ∨ Z i
  have room : r ≤ card (fun i => ¬ D i) := by
    have ch : card H + card J ≤ 4 + card (g a) := hub_count h a J L subJ size
    have cx : card X + min 1 (co g a x - 2) + 6 ≤ card (g x) := hP.2
    have cy : card Y + min 1 (co g a y - 2) + 6 ≤ card (g y) := hQ.2
    have cz : card Z + min 1 (co g a z - 2) + 6 ≤ card (g z) := hR.2
    have s₁ := union_le Y Z
    have s₂ := union_le X (fun i => Y i ∨ Z i)
    have s₃ : card D ≤ card H + card (fun i => X i ∨ Y i ∨ Z i) :=
      union_le H (fun i => X i ∨ Y i ∨ Z i)
    rw [saving _ hx] at cx
    rw [saving _ hy] at cy
    rw [saving _ hz] at cz
    have da := deg a
    have dx := deg x
    have dy := deg y
    have dz := deg z
    have count := assembly_complement D
    omega
  obtain ⟨T,avail,ten,safe,ip,iq,ir⟩ := pick _ room
  have off : ∀ i, T i → ¬ H i := fun i ti hh => avail i ti (Or.inl hh)
  have leafx := assembly_leaf hi hx hP ip off
    (fun i ti r => avail i ti (Or.inr (Or.inl r)))
  have leafy := assembly_leaf hi hy hQ iq off
    (fun i ti r => avail i ti (Or.inr (Or.inr (Or.inl r))))
  have leafz := assembly_leaf hi hz hR ir off
    (fun i ti r => avail i ti (Or.inr (Or.inr (Or.inr r))))
  let B : SetV n := fun i => L i ∨ T i
  have ft : free g B := by
    apply assembly_adjoin h.sg safe (A:=L)
    · exact fun i j li lj => hi _ _ (common i li) (common j lj)
    · intro i li
      rcases li with rfl | rfl | rfl
      · exact leafx.1
      · exact leafy.1
      · exact leafz.1
    · intro i li
      rcases li with rfl | rfl | rfl
      · exact leafx.2
      · exact leafy.2
      · exact leafz.2
  have bothOf (i : Fin n) (bi : B i) (ai : g a i) : J i := by
    rcases bi with li | ti
    · exact common i li
    · exact Classical.byContradiction fun no => off i ti (Or.inr (Or.inr ⟨ai,no⟩))
  have allFree : free g (fun i => i = a ∨ B i) := by
    apply assembly_adjoin h.sg ft (A:=fun i => i = a)
    · rintro i j rfl rfl
      exact h.ig _
    · rintro i rfl j bj e
      have ax := subJ _ (bothOf j bj e.1)
      have pos : 0 < card (both f i j) := by
        change 0 < co f i j
        rw [reg _ _ ax]
        decide
      obtain ⟨u,au,ju⟩ := of_pos pos
      exact e.2 ⟨u,h.incl _ _ au,h.incl _ _ ju⟩
    · rintro i rfl j k bj bk aj ak
      exact hi _ _ (bothOf _ bj aj) (bothOf _ bk ak)
  have notB : ¬ B a := by
    rintro (la|ta)
    · exact h.ig a (h.incl _ _ (subJ _ (common a la)))
    · exact off a ta (Or.inl rfl)
  have disjoint : card B = card L + card T := by
    have iszero : card (fun i => L i ∧ T i) = 0 := by
      unfold card
      rw [List.filter_eq_nil_iff.mpr (by
        intro i _
        intro e
        have hit := @of_decide_eq_true _ (Classical.propDecidable _) e
        exact off i hit.2 (Or.inr (Or.inl hit.1)))]
      rfl
    have count := union_eq L T
    rw [iszero, Nat.add_zero] at count
    exact count
  apply bad
  refine ⟨_, allFree, ?_⟩
  rw [insert_eq a B notB, disjoint, size]
  omega

private theorem splitAtVertex (W : SetV n) (g : Graph n) (x : Fin n) :
    card W ≤ card (fun i => W i ∧ ¬(i = x ∨ g x i)) +
      card (fun i => W i ∧ g x i) + 1 := by
  have split := diff_eq W (fun i => i = x ∨ g x i)
  have incl := mono (A := fun i => W i ∧ (i = x ∨ g x i))
    (B := fun i => i = x ∨ (W i ∧ g x i)) (by
      rintro i ⟨wi, h | h⟩
      · exact Or.inl h
      · exact Or.inr ⟨wi, h⟩)
  have count := union_le (fun i => i = x) (fun i => W i ∧ g x i)
  rw [single] at count
  omega

/-- Elementary R(3,3) bound inside a link of G. -/
private theorem independentThree {g f : Graph n} {a : Fin n} {W : SetV n}
    (h : Base g f) (subW : sub W (g a)) (size : 6 ≤ card W) :
    ∃ J : SetV n, sub J W ∧ indep g J ∧ 3 ≤ card J := by
  obtain ⟨x,hx⟩ := of_pos (A:=W) (by omega)
  let A : SetV n := fun i => W i ∧ g x i
  by_cases large : 3 ≤ card A
  · exact ⟨A, fun _ z => z.1, fun y z hy hz yz =>
      h.k4 a x y z (subW _ hx) (subW _ hy.1) (subW _ hz.1) hy.2 hz.2 yz, large⟩
  let B : SetV n := fun i => W i ∧ ¬(i = x ∨ g x i)
  have rest : card W ≤ card B + card A + 1 := splitAtVertex W g x
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr⟩ := of_three (A:=B) (by omega)
  have pair : ∃ y z, B y ∧ B z ∧ y ≠ z ∧ ¬g y z := by
    by_cases e : g p q
    · by_cases j : g p r
      · exact ⟨q,r,hq,hr,qr,h.k4 a p q r (subW _ hp.1) (subW _ hq.1) (subW _ hr.1) e j⟩
      · exact ⟨p,r,hp,hr,pr,j⟩
    · exact ⟨p,q,hp,hq,pq,e⟩
  obtain ⟨y,z,⟨hy,ny⟩,⟨hz,nz⟩,yz,nonedge⟩ := pair
  have xy : x ≠ y := fun e => ny (.inl e.symm)
  have xz : x ≠ z := fun e => nz (.inl e.symm)
  refine ⟨fun i => i = x ∨ i = y ∨ i = z, ?_, ?_, Nat.le_of_eq (card3 xy xz yz).symm⟩
  · rintro i (rfl|rfl|rfl) <;> assumption
  · intro i j hi hj e
    have e' := h.sg _ _ e
    have irr := h.ig
    unfold Irr at irr
    grind

/-- Count edges on a list by incidence, without orienting the edges. -/
private noncomputable def degL (f : Graph n) (L : List (Fin n)) (x : Fin n) : Nat := by
  classical
  exact (L.filter (fun y => decide (f x y))).length

private theorem shift {f : Graph n} (sf : Sym f) (x : Fin n) (L T : List (Fin n)) :
    (T.map (degL f (x::L))).sum = (T.map (degL f L)).sum + degL f T x := by
  classical
  induction T with
  | nil => simp [degL]
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    have hxy : f y x ↔ f x y := ⟨sf _ _, sf _ _⟩
    by_cases hf : f x y <;> simp [degL, hxy, hf] <;> omega

private theorem evenSum {f : Graph n} (sf : Sym f) (irr : Irr f) (L : List (Fin n)) :
    ∃ k, (L.map (degL f L)).sum = 2 * k := by
  induction L with
  | nil => exact ⟨0,rfl⟩
  | cons x L ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k + degL f L x, ?_⟩
    rw [List.map_cons, List.sum_cons, shift sf, hk]
    have eq : degL f (x::L) x = degL f L x := by simp [degL,irr x]
    rw [eq]
    omega

/-- A cubic link in F has even order. -/
private theorem cubicParity {g f : Graph n} (h : Base g f)
    (reg : ∀ a b, f a b → co f a b = 3) (a : Fin n) :
    ∃ k, 3 * card (f a) = 2 * k := by
  classical
  let L := (List.finRange n).filter (fun x => decide (f a x))
  have len : L.length = card (f a) := rfl
  have d : ∀ x ∈ L, degL f L x = 3 := by
    intro x hx
    have ax : f a x := by simpa [L] using hx
    rw [← reg _ _ ax]
    unfold degL co card both
    simp [L,List.filter_filter,Bool.and_comm]
  have aux (T : List (Fin n)) (incl : T ⊆ L) : (T.map (degL f L)).sum = 3 * T.length := by
    induction T with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, d x (incl (by simp)),
        ih (fun _ hy => incl (by simp [hy]))]
      omega
  obtain ⟨m,hm⟩ := evenSum h.sf (fun x fx => h.ig x (h.incl x x fx)) L
  rw [aux L (fun _ z => z), len] at hm
  exact ⟨m,hm⟩

end AltEight

/-- In a counterexample of the specified order with cubic core links,
    every nonisolated core vertex has degree eight. -/
theorem allEight {n : Nat} {g f : Graph n} {r k : Nat} (hn : r + 4*k ≤ n + 9) (deg : ∀ a, card (g a) ≤ k+3) (h : Base g f)
    (t : TripleInput g f r k) (bad : ¬ (∃ A, free g A ∧ k+4 ≤ card A))
    (reg : ∀ a b, f a b → co f a b = 3) :
    ∀ a, core f a → card (f a) = 8 := by
  intro a ha
  have low := h.mindeg a ha
  obtain ⟨par,hk⟩ := AltEight.cubicParity h reg a
  apply Classical.byContradiction
  intro ne
  have ten : 10 ≤ card (f a) := by omega
  obtain ⟨x,hx⟩ := ha
  let A : SetV n := fun i => f a i ∧ g x i
  by_cases large : 4 ≤ card A
  · exact AltEight.noFour hn deg h t bad reg (a:=a) (J:=A) (fun _ z => z.1)
      (fun y z hy hz yz => h.k4 a x y z (h.incl _ _ hx) (h.incl _ _ hy.1)
        (h.incl _ _ hz.1) hy.2 hz.2 yz) large
  let W : SetV n := fun i => f a i ∧ ¬(i = x ∨ g x i)
  have rest : card (f a) ≤ card W + card A + 1 := AltEight.splitAtVertex (f a) g x
  obtain ⟨J,subJ,ind,size⟩ := AltEight.independentThree h (a:=a) (W:=W)
    (fun _ wi => h.incl _ _ wi.1) (by omega)
  apply AltEight.noFour hn deg h t bad reg (a:=a) (J:=fun i => i = x ∨ J i)
  · rintro i (rfl|ji)
    · exact hx
    · exact (subJ _ ji).1
  · rintro i j (rfl|ji) (rfl|jj) e
    · exact h.ig _ e
    · exact (subJ _ jj).2 (Or.inr e)
    · exact (subJ _ ji).2 (Or.inr (h.sg _ _ e))
    · exact ind _ _ ji jj e
  · rw [insert_eq x J (fun jx => (subJ _ jx).2 (Or.inl rfl))]
    omega


end Th14
