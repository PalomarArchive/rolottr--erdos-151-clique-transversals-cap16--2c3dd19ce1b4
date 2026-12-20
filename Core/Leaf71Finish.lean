module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.SupPlan

@[expose] public section

namespace Th14.Stage71.Construction
variable {n : Nat}
local notation "Vert" => Fin n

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


private theorem kept {g : Graph n} {a x : Vert} {J P L U : SetV n}
    (hi : indep g J) (hx : J x)
    (off : ∀ i, U i → ¬hubRemoved g a J L i) (out : ∀ i, U i → ¬del g a x P i)
    (i : Vert) (ui : U i) (xi : g x i) : P i := by
  have ne : i ≠ a := fun e => off i ui (Or.inl e)
  have no : ¬ g a i := by
    intro ai
    have bothi : J i := Classical.byContradiction
      (fun ni => off i ui (Or.inr (Or.inr ⟨ai,ni⟩)))
    exact hi _ _ hx bothi xi
  exact Classical.byContradiction (fun pi => out i ui ⟨⟨xi, ne, no⟩, pi⟩)

/-- The marked residual region has at least r points. The bound on the
    union of exterior deletions in the plan already accounts for overlaps. -/
theorem finish {n r k : Nat} (makePlan : ∀ (g f : Graph n), Base g f → Minimal f →
    ∀ v x y z, f v x → f v y → f v z → Plan g v x y z) : Supply n r k := by
  intro g f hn deg h m a J subJ hi x y z hx hy hz xy xz yz total7
  obtain ⟨P,Q,R,p,q,rsub,limit,prep⟩ :=
    makePlan g f h m a x y z (subJ x hx) (subJ y hy) (subJ z hz)
  let L := leaves x y z
  let H := hubRemoved g a J L
  let C := cuts (del g a x P) (del g a y Q) (del g a z R)
  let D : SetV n := fun i => H i ∨ C i
  let U : SetV n := fun i => ¬D i
  have room : r ≤ card U := by
    have size : card L = 3 := card3 xy xz yz
    have ch : card H + card J ≤ 4 + card (g a) := hub_count h a J L subJ size
    have bound : card D ≤ card H + card C := union_le H C
    have count : card U + card D = n := assembly_complement D
    change card C + bit g a x + bit g a y + bit g a z + 19 ≤ card (g x) + card (g y) + card (g z) at limit
    have da := deg a
    have dx := deg x
    have dy := deg y
    have dz := deg z
    change 7 ≤ card J + bit g a x + bit g a y + bit g a z at total7
    omega
  obtain ⟨M,ok,cover⟩ := prep U
  have off : ∀ i, U i → ¬hubRemoved g a J L i := fun _ ui hh => ui (.inl hh)
  have px := kept (P:=P) hi hx off (fun _ ui e => ui (.inr (.inl e)))
  have qy := kept (P:=Q) hi hy off (fun _ ui e => ui (.inr (.inr (.inl e))))
  have rz := kept (P:=R) hi hz off (fun _ ui e => ui (.inr (.inr (.inr e))))
  refine ⟨U,M,room,ok,off,?_,?_⟩
  · rintro b (rfl|rfl|rfl) i ui e
    · exact (p _ (px i ui e.1)).2.2.2 e
    · exact (q _ (qy i ui e.1)).2.2.2 e
    · exact (rsub _ (rz i ui e.1)).2.2.2 e
  · rintro b (rfl|rfl|rfl) i j ui uj bi bj ij
    · exact cover i j ui uj ij (.inl ⟨px i ui bi, px j uj bj⟩)
    · exact cover i j ui uj ij (.inr (.inl ⟨qy i ui bi, qy j uj bj⟩))
    · exact cover i j ui uj ij (.inr (.inr ⟨rz i ui bi, rz j uj bj⟩))

end Th14.Stage71.Construction
