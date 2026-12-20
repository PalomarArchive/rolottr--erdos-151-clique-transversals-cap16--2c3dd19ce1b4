module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Shared

@[expose] public section

namespace Th14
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

private def hubRemoved (g f : Edge) (a b : Vert) (L : SetV n) : SetV n :=
  fun i => i = a ∨ L i ∨ (g a i ∧ ¬ both f a b i)

private theorem hub_count {g f : Edge} (h : Base g f) (a b : Vert) (L : SetV n)
    (size : card L = 3) : card (hubRemoved g f a b L) + co f a b ≤ 4 + card (g a) := by
  let W : SetV n := fun i => g a i ∧ ¬ both f a b i
  have split : card W + co f a b = card (g a) := by
    have eq := diff_eq (g a) (both f a b)
    have e : card (fun i => g a i ∧ both f a b i) = co f a b :=
      ceq fun i => ⟨And.right, fun hx => ⟨h.incl _ _ hx.1, hx⟩⟩
    rw [e] at eq
    exact eq
  have h₁ := union_le L W
  have h₂ : card (hubRemoved g f a b L) ≤
      card (fun i => i = a) + card (fun i => L i ∨ W i) :=
    union_le (fun i => i = a) (fun i => L i ∨ W i)
  rw [single] at h₂
  omega

private def leafRemoved (g : Graph n) (a x : Fin n) (P : SetV n) : SetV n :=
  fun i => ext g a x i ∧ ¬ P i

/-- All surviving neighbours of a leaf come from its reserve. -/
private theorem assembly_leaf {g f : Graph n} (h : Base g f)
    {a b x : Fin n} {P L T : SetV n} (ab : f a b) (hx : both f a b x)
    (rs : reserve g a x P) (ind : indep g (fun i => P i ∧ T i))
    (off : ∀ i, T i → ¬ hubRemoved g f a b L i)
    (out : ∀ i, T i → ¬ leafRemoved g a x P i) :
    (∀ i, T i → ¬ lone g x i) ∧
    (∀ i j, T i → T j → g x i → g x j → ¬ g i j) := by
  have kept (i : Fin n) (hi : T i) (xi : g x i) : P i := by
    have ne : i ≠ a := fun e => off i hi (Or.inl e)
    have no : ¬ g a i := by
      intro ai
      have bothi : both f a b i := Classical.byContradiction
        (fun ni => off i hi (Or.inr (Or.inr ⟨ai,ni⟩)))
      exact h.k4 a b x i (h.incl _ _ ab) (h.incl _ _ hx.1) ai
        (h.incl _ _ hx.2) (h.incl _ _ bothi.2) xi
    exact Classical.byContradiction (fun pi => out i hi ⟨⟨xi, ne, no⟩, pi⟩)
  constructor
  · intro i hi le
    exact (rs.1 i (kept i hi le.1)).2.2.2 le
  · intro i j hi hj xi xj
    exact ind i j ⟨kept i hi xi, hi⟩ ⟨kept j hj xj, hj⟩

/-- A centre with three leaves violating the star inequality leaves at least
    r available vertices. Adjoining the leaves, then the centre, to the
    selected k vertices contradicts the assumed absence of a free (k+4)-set. -/
theorem assemble {g f : Graph n} {r k : Nat} (hn : r + 4*k ≤ n + 9) (deg : ∀ a, card (g a) ≤ k+3) (h : Base g f)
    (t : TripleInput g f r k) (bad : ¬ (∃ A, free g A ∧ k+4 ≤ card A)) : Star g f := by
  intro a b ab x y z hx hy hz xy xz yz
  apply Classical.byContradiction
  intro big
  obtain ⟨P,Q,R,hP,hQ,hR,pick⟩ := t a x y z hx.1 hy.1 hz.1
  let L : SetV n := fun i => i = x ∨ i = y ∨ i = z
  have size : card L = 3 := card3 xy xz yz
  have common : sub L (both f a b) := by
    intro i hi
    rcases hi with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have hi : indep g (both f a b) := by
    intro i j ii jj ij
    exact h.k4 a b i j (h.incl _ _ ab) (h.incl _ _ ii.1) (h.incl _ _ jj.1)
      (h.incl _ _ ii.2) (h.incl _ _ jj.2) ij
  let H := hubRemoved g f a b L
  let X := leafRemoved g a x P
  let Y := leafRemoved g a y Q
  let Z := leafRemoved g a z R
  let D : SetV n := fun i => H i ∨ X i ∨ Y i ∨ Z i
  have room : r ≤ card (fun i => ¬ D i) := by
    have ch : card H + co f a b ≤ 4 + card (g a) := hub_count h a b L size
    have cx : card X + min 1 (co g a x - 2) + 6 ≤ card (g x) := hP.2
    have cy : card Y + min 1 (co g a y - 2) + 6 ≤ card (g y) := hQ.2
    have cz : card Z + min 1 (co g a z - 2) + 6 ≤ card (g z) := hR.2
    have s₁ := union_le Y Z
    have s₂ := union_le X (fun i => Y i ∨ Z i)
    have s₃ : card D ≤ card H + card (fun i => X i ∨ Y i ∨ Z i) :=
      union_le H (fun i => X i ∨ Y i ∨ Z i)
    have da := deg a
    have dx := deg x
    have dy := deg y
    have dz := deg z
    have count := assembly_complement D
    omega
  obtain ⟨T,avail,ten,safe,ip,iq,ir⟩ := pick _ room
  have off : ∀ i, T i → ¬ H i := fun i ti hh => avail i ti (Or.inl hh)
  have leafx := assembly_leaf h ab hx hP ip off
    (fun i ti r => avail i ti (Or.inr (Or.inl r)))
  have leafy := assembly_leaf h ab hy hQ iq off
    (fun i ti r => avail i ti (Or.inr (Or.inr (Or.inl r))))
  have leafz := assembly_leaf h ab hz hR ir off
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
  have bothOf (i : Fin n) (bi : B i) (ai : g a i) : both f a b i := by
    rcases bi with li | ti
    · exact common i li
    · exact Classical.byContradiction fun no => off i ti (Or.inr (Or.inr ⟨ai,no⟩))
  have allFree : free g (fun i => i = a ∨ B i) := by
    apply assembly_adjoin h.sg ft (A:=fun i => i = a)
    · rintro i j rfl rfl
      exact h.ig _
    · rintro i rfl j bj e
      exact e.2 ⟨b,h.incl _ _ ab,h.sg _ _ (h.incl _ _ (bothOf j bj e.1).2)⟩
    · rintro i rfl j k bj bk aj ak
      exact hi _ _ (bothOf _ bj aj) (bothOf _ bk ak)
  have notB : ¬ B a := by
    rintro (la|ta)
    · exact h.ig a (h.incl _ _ (common a la).1)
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

end Th14
