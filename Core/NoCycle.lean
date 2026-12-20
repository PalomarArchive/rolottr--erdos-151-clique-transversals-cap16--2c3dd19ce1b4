module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Shared

@[expose] public section

namespace Th14
open Casibus.Erdos151.Residual
variable {n : Nat}
local notation "V" => Fin n
local notation "GraphN" => Fin n → Fin n → Prop
variable {g f : Fin n → Fin n → Prop}

namespace SquareExclusion

private def mixed (c : GraphN) (a b d : V) :=
  ¬ (c a b ∧ c b d ∧ c d a) ∧ ¬ (¬c a b ∧ ¬c b d ∧ ¬c d a)

private theorem rotate {c : GraphN} {a b d : V} (t : mixed c a b d) : mixed c d a b :=
  ⟨fun u => t.1 ⟨u.2.1, u.2.2, u.1⟩, fun u => t.2 ⟨u.2.1, u.2.2, u.1⟩⟩

/-- Deleting the spokes at a core vertex gives a colouring. If the
    ambient link admitted a compatible assignment, restoring the spokes
    would contradict minimality. -/
private theorem forcedLink (h : Base g f) (m : Minimal f) {v y : V}
    (vy : f v y) : Pure.Forced g (f y) := by
  let j : GraphN := fun a b => f a b ∧ a ≠ y ∧ b ≠ y
  have sj : Sym j := fun _ _ e => ⟨h.sf _ _ e.1,e.2.2,e.2.1⟩
  obtain ⟨c,sc,hc⟩ := m.2 j sj (fun _ _ e => e.1) ⟨v,y,vy,fun e => e.2.2 rfl⟩
  apply Pure.forced (c := c) h.sg sc h.ig
  rintro ⟨p,hp⟩
  let C : GraphN := fun a b => if a = y then p b else if b = y then p a else c a b
  have sC : Sym C := by
    intro x z e
    by_cases hx : x = y
    · subst x
      by_cases hz : z = y
      · subst z
        exact e
      · simpa [C,hz] using e
    by_cases hz : z = y
    · subst z
      simpa [C,hx] using e
    · simp [C,hx,hz] at e ⊢
      exact sc x z e
  have start (x z : V) (yx : f y x) (xz : f x z) (zy : f z y) :
      mixed C y x z := by
    have nx : x ≠ y := by rintro rfl; exact h.ig _ (h.incl _ _ yx)
    have nz : z ≠ y := by rintro rfl; exact h.ig _ (h.incl _ _ zy)
    have q := hp x z yx (h.sf _ _ zy) (h.incl _ _ xz)
    simp only [C,mixed,ite_eq_right nx,ite_eq_right nz,ite_true,eq_self]
    exact ⟨fun u => q.1 ⟨u.1,u.2.2,u.2.1⟩,
           fun u => q.2 ⟨u.1,u.2.2,u.2.1⟩⟩
  apply m.1
  refine ⟨C,sC,?_⟩
  intro x z w xz zw wx
  change mixed C x z w
  by_cases hx : x = y
  · subst x
    exact start _ _ xz zw wx
  by_cases hz : z = y
  · subst z
    exact rotate (start _ _ zw wx xz)
  by_cases hw : w = y
  · subst w
    exact rotate (rotate (start _ _ wx xz zw))
  · simpa [mixed,C,hx,hz,hw] using hc x z w ⟨xz,hx,hz⟩ ⟨zw,hz,hw⟩ ⟨wx,hw,hx⟩

private def meetsSide (g : GraphN) (v y : V) (A : V → Prop) (x : V) :=
  both g v y x ∧ ∃ a, A a ∧ g x a

/-- Put one side of the square and all common neighbours missing that
    side into an independent class. Every remaining edge has endpoint v.
    Hence two distinct common neighbours must meet the chosen side. -/
private theorem twoOnSide (h : Base g f) {v y : V} (vy : f v y)
    (forced : Pure.Forced g (f y)) {A B : V → Prop}
    (ia : indep g A) (ib : indep g B) (nb : ∀ b, B b → ¬g v b)
    (cover : ∀ z, f y z → z = v ∨ both g v y z ∨ A z ∨ B z)
    (sep : ∀ z b, meetsSide g v y A z → B b → ¬g z b) :
    ∃ r s, meetsSide g v y A r ∧ meetsSide g v y A s ∧ r ≠ s := by
  let J : V → Prop := fun z => A z ∨ (both g v y z ∧ ¬∃ a, A a ∧ g z a)
  have ij : Pure.Independent g (f y) J := by
    rintro x z _ _ (xa|⟨xc,xn⟩) (za|⟨zc,zn⟩) xz
    · exact ia _ _ xa za xz
    · exact zn ⟨x,xa,h.sg _ _ xz⟩
    · exact xn ⟨z,za,xz⟩
    · exact h.k4 v y x z (h.incl _ _ vy) xc.1 zc.1 xc.2 zc.2 xz
  have outside : ∀ x, Pure.Out (f y) J x → x = v ∨ meetsSide g v y A x ∨ B x := by
    intro x hx
    rcases cover x hx.1 with rfl|u|u|u
    · exact .inl rfl
    · exact .inr (.inl ⟨u,Classical.byContradiction fun w => hx.2 (.inr ⟨u,w⟩)⟩)
    · exact False.elim (hx.2 (.inl u))
    · exact .inr (.inr u)
  have edges : ∀ x z, Pure.Out (f y) J x → Pure.Out (f y) J z → g x z →
      (x = v ∧ meetsSide g v y A z) ∨ (z = v ∧ meetsSide g v y A x) := by
    intro x z hx hz xz
    rcases outside x hx with rfl|u|u <;> rcases outside z hz with s|w|w
    · subst z; exact False.elim (h.ig _ xz)
    · exact .inl ⟨rfl,w⟩
    · exact False.elim (nb _ w xz)
    · exact .inr ⟨s,u⟩
    · exact False.elim (h.k4 v y x z (h.incl _ _ vy) u.1.1 w.1.1 u.1.2 w.1.2 xz)
    · exact False.elim (sep _ _ u w xz)
    · subst z; exact False.elim (nb _ u (h.sg _ _ xz))
    · exact False.elim (sep _ _ w u (h.sg _ _ xz))
    · exact False.elim (ib _ _ u w xz)
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,cd,ca,cb⟩ := forced J ij
  rcases edges a b ha hb ab with ⟨av,q⟩|⟨bv,q⟩ <;>
      rcases edges c d hc hd cd with ⟨cv,_⟩|⟨_,r⟩
  · exact False.elim (ca (cv.trans av.symm))
  · exact ⟨c,b,r,q,cb⟩
  · exact False.elim (cb (cv.trans bv.symm))
  · exact ⟨c,a,r,q,ca⟩

private theorem splitLink (h : Base g f) (m : Minimal f) {v y : V}
    (vy : f v y) (code : co g v y = 3) {A B : V → Prop}
    (ha : sub A (candidates g v y)) (hb : sub B (candidates g v y))
    (ia : indep g A) (ib : indep g B)
    (link : ∀ a b, A a → B b → g a b)
    (split : ∀ z, candidates g v y z → A z ∨ B z) : False := by
  have cover : ∀ z, f y z → z = v ∨ both g v y z ∨ A z ∨ B z := by
    intro z yz
    by_cases zv : z = v
    · exact .inl zv
    right
    by_cases vz : g v z
    · exact .inl ⟨vz,h.incl y z yz⟩
    right
    apply split
    refine ⟨h.incl y z yz,zv,vz,?_⟩
    have d := h.codeg _ _ yz
    obtain ⟨w,uw⟩ := of_pos (A := both f y z) (by unfold co at d; omega)
    exact fun p => p.2 ⟨w,h.incl _ _ uw.1,h.incl _ _ uw.2⟩
  have sep : ∀ z b, meetsSide g v y A z → B b → ¬g z b := by
    rintro z b ⟨hz,a,aa,za⟩ bb zb
    exact h.k4 y z a b hz.2 (ha a aa).1 (hb b bb).1 za zb (link a b aa bb)
  have rev : ∀ z a, meetsSide g v y B z → A a → ¬g z a := by
    rintro z a ⟨hz,b,bb,zb⟩ aa za
    exact h.k4 y z a b hz.2 (ha a aa).1 (hb b bb).1 za zb (link a b aa bb)
  have forced := forcedLink h m vy
  obtain ⟨r,s,hr,hs,rs⟩ := twoOnSide h vy forced ia ib
    (fun b bb => (hb b bb).2.2.1) cover sep
  obtain ⟨t,u,ht,hu,tu⟩ := twoOnSide h vy forced ib ia
    (fun a aa => (ha a aa).2.2.1) (fun z hz =>
      (cover z hz).imp_right (fun k => k.imp_right Or.symm)) rev
  have disjoint : ∀ i j, meetsSide g v y A i → meetsSide g v y B j → i ≠ j := by
    rintro i j ai ⟨_,b,bb,jb⟩ rfl
    exact sep i b ai bb jb
  have count := card4 rs (disjoint _ _ hr ht) (disjoint _ _ hr hu)
    (disjoint _ _ hs ht) (disjoint _ _ hs hu) tu
  have large := mono (A := fun i => i = r ∨ i = s ∨ i = t ∨ i = u)
      (B := both g v y) (by
        rintro i (rfl|rfl|rfl|rfl)
        · exact hr.1
        · exact hs.1
        · exact ht.1
        · exact hu.1)
  unfold co at code
  omega

end SquareExclusion

/-- Four candidates forming a cycle cannot exhaust the exterior
    non-solitary neighbours of a leaf with exactly three common neighbours. -/
theorem noCycle (h : Base g f) (m : Minimal f) {v y : V} (vy : f v y)
    (code : co g v y = 3) (size : card (candidates g v y) = 4) {a b c d : V}
    (ha : candidates g v y a) (hb : candidates g v y b)
    (hc : candidates g v y c) (hd : candidates g v y d)
    (ac : a ≠ c) (bd : b ≠ d) (ab : g a b) (bc : g b c) (cd : g c d) (da : g d a) :
    False := by
  let A : V → Prop := fun i => i = a ∨ i = c
  let B : V → Prop := fun i => i = b ∨ i = d
  have ha' : sub A (candidates g v y) := by
    rintro _ (rfl|rfl)
    · exact ha
    · exact hc
  have hb' : sub B (candidates g v y) := by
    rintro _ (rfl|rfl)
    · exact hb
    · exact hd
  have link : ∀ i j, A i → B j → g i j := by
    rintro _ _ (rfl|rfl) (rfl|rfl)
    · exact ab
    · exact h.sg _ _ da
    · exact h.sg _ _ bc
    · exact cd
  have ia : indep g A := by
    intro i j hi hj ij
    exact h.k4 y i j b (ha' i hi).1 (ha' j hj).1 hb.1 ij
      (link _ _ hi (.inl rfl)) (link _ _ hj (.inl rfl))
  have ib : indep g B := by
    intro i j hi hj ij
    exact h.k4 y a i j ha.1 (hb' i hi).1 (hb' j hj).1
      (link _ _ (.inl rfl) hi) (link _ _ (.inl rfl) hj) ij
  have ne : ∀ i j, g i j → i ≠ j := by
    rintro i j ij rfl
    exact h.ig _ ij
  have four := card4 ac (ne _ _ ab) (ne _ _ (h.sg _ _ da))
    (ne _ _ (h.sg _ _ bc)) (ne _ _ cd) bd
  have all := sub_eq (A := fun i => i = a ∨ i = c ∨ i = b ∨ i = d)
      (B := candidates g v y) (by
        rintro _ (rfl|rfl|rfl|rfl)
        · exact ha
        · exact hc
        · exact hb
        · exact hd) (four.trans size.symm)
  apply SquareExclusion.splitLink h m vy code ha' hb' ia ib link
  intro i hi
  exact or_assoc.mpr (all i hi)

end Th14
