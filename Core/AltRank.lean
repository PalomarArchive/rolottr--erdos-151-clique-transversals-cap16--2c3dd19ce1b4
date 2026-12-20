module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.AltRows

@[expose] public section

/-!
For a minimal obstruction with four alternately coloured spokes, impose one
zero-sum equation per retained triangle and three equations identifying the
four spoke weights up to alternating signs. This avoids quotient variables.
When the spoke weights vanish, the smaller alternating obstruction supplies
the colouring on the zero-weight graph. Otherwise ordinary minimality suffices.
-/

namespace Th14
namespace AltElim
variable {n : Nat}
private abbrev Edge (n : Nat) := Fin n × Fin n
private abbrev Triple (n : Nat) := Fin n × Fin n × Fin n
private abbrev Row (n : Nat) := Sum (Edge n) (Triple n)
variable {v a b c d : Fin n} {g f L : Graph n}

/- Keeping all edge variables and adding these three rows gives precisely
   one alternating parameter for the four spokes. -/
private noncomputable def rows (L : Graph n) (v a b c d : Fin n) : List (Row n) :=
  Sum.inl (a,b) :: Sum.inl (b,c) :: Sum.inl (c,d) ::
    (kept L v a b c d).map Sum.inr

private def equations (v : Fin n) (w : Edge n → Int) : Row n → Int
  | .inl (x,y) => wt w v x + wt w v y
  | .inr t => sums w t

private theorem eqLinear (v : Fin n) : LinearZ (equations v) := by
  intro w z p q r
  cases r with
  | inr t => exact lin_sums w z p q t
  | inl e =>
    obtain ⟨x,y⟩ := e
    have comp (x : Fin n) :
        wt (fun i => p * w i - q * z i) v x = p * wt w v x - q * wt z v x := by
      unfold wt
      split <;> rfl
    simp only [equations,comp]
    grind

private def pattern (k : Graph n) (v a b c d : Fin n) :=
  (k v a ∧ ¬k v b ∧ k v c ∧ ¬k v d) ∨ (¬k v a ∧ k v b ∧ ¬k v c ∧ k v d)

private def ok (k : Graph n) (x y z : Fin n) :=
  ¬ (k x y ∧ k y z ∧ k z x) ∧ ¬ (¬k x y ∧ ¬k y z ∧ ¬k z x)

private theorem skippedSafe {k : Graph n} (sk : Sym k) (ig : Irr L)
    (sp : spokes L v a b c d) (pat : pattern k v a b c d)
    {x y z : Fin n} (skip : skipped v a b c d (x,y,z)) : ok k x y z := by
  obtain ⟨hv,hl,hr⟩ := skip
  have va : v ≠ a := by rintro rfl; exact ig _ sp.1
  have vb : v ≠ b := by rintro rfl; exact ig _ sp.2.1
  have vc : v ≠ c := by rintro rfl; exact ig _ sp.2.2.1
  have vd : v ≠ d := by rintro rfl; exact ig _ sp.2.2.2
  have mono : ∀ i j, In3 (x,y,z) i → In3 (x,y,z) j → i ≠ j →
      (k x y ∧ k y z ∧ k z x → k i j) ∧
      (¬k x y ∧ ¬k y z ∧ ¬k z x → ¬k i j) := by
    intro i j hi hj ne
    have p : k x y ↔ k y x := ⟨sk x y,sk y x⟩
    have q : k y z ↔ k z y := ⟨sk y z,sk z y⟩
    have r : k z x ↔ k x z := ⟨sk z x,sk x z⟩
    simp only [In3] at hi hj
    grind
  unfold ok
  rcases hl with ha | hc
  · have u := mono v a hv ha va
    rcases hr with hb | hd
    · have h := mono v b hv hb vb
      unfold pattern at pat
      grind
    · have h := mono v d hv hd vd
      unfold pattern at pat
      grind
  · have u := mono v c hv hc vc
    rcases hr with hb | hd
    · have h := mono v b hv hb vb
      unfold pattern at pat
      grind
    · have h := mono v d hv hd vd
      unfold pattern at pat
      grind

private theorem permute {k : Graph n} (sk : Sym k) (sl : Sym L) (il : Irr L)
    (sorted : ∀ x y z, (x,y,z) ∈ triangles L → ok k x y z) :
    ∀ x y z, L x y → L y z → L z x → ok k x y z := by
  intro x y z xy yz zx
  have take (u i j : Fin n) (ui : L u i) (ij : L i j) (ju : L j u)
      (lt : u < i) (lt' : i < j) : ok k u i j :=
    sorted u i j (tri_mem.mpr ⟨⟨ui,ij,ju⟩,lt,lt'⟩)
  have nx : x ≠ y := by rintro rfl; exact il x xy
  have ny : y ≠ z := by rintro rfl; exact il y yz
  have nz : z ≠ x := by rintro rfl; exact il z zx
  have orders : x < y ∧ y < z ∨ y < z ∧ z < x ∨ z < x ∧ x < y ∨
      y < x ∧ x < z ∨ x < z ∧ z < y ∨ z < y ∧ y < x := by omega
  have p : k x y ↔ k y x := ⟨sk x y,sk y x⟩
  have q : k y z ↔ k z y := ⟨sk y z,sk z y⟩
  have r : k z x ↔ k x z := ⟨sk z x,sk x z⟩
  rcases orders with ⟨l,r'⟩|⟨l,r'⟩|⟨l,r'⟩|⟨l,r'⟩|⟨l,r'⟩|⟨l,r'⟩
  · exact take _ _ _ xy yz zx l r'
  · have := take _ _ _ yz zx xy l r'
    grind [ok]
  · have := take _ _ _ zx xy yz l r'
    grind [ok]
  · have := take _ _ _ (sl _ _ xy) (sl _ _ zx) (sl _ _ yz) l r'
    grind [ok]
  · have := take _ _ _ (sl _ _ zx) (sl _ _ yz) (sl _ _ xy) l r'
    grind [ok]
  · have := take _ _ _ (sl _ _ yz) (sl _ _ xy) (sl _ _ zx) l r'
    grind [ok]


private def weightColor (w : Edge n → Int) (k : Graph n) : Graph n :=
  fun x y => 0 < wt w x y ∨ (wt w x y = 0 ∧ k x y)

private theorem symColor (w : Edge n → Int) {k : Graph n} (sk : Sym k) :
    Sym (weightColor w k) := by
  intro x y h
  unfold weightColor
  rw [wt_sym]
  exact h.imp_right fun h => ⟨h.1,sk _ _ h.2⟩

private def nullGraph (L : Graph n) (w : Edge n → Int) : Graph n :=
  fun x y => L x y ∧ wt w x y = 0

private theorem colorWhenZero (w : Edge n → Int) {k : Graph n}
    (valid : ∀ x y z, nullGraph L w x y → nullGraph L w y z →
      nullGraph L w z x → ok k x y z)
    {x y z : Fin n} (xy : L x y) (yz : L y z) (zx : L z x)
    (sum : wt w x y + wt w y z + wt w z x = 0) : ok (weightColor w k) x y z := by
  let D := weightColor w k
  have zero (u i j : Fin n) (ui : D u i) (ij : D i j) (ju : D j u)
      (s : wt w u i + wt w i j + wt w j u = 0) : wt w u i = 0 ∧ k u i := by
    unfold D weightColor at ui ij ju
    rcases ui with hp | h
    · rcases ij with hp' | ⟨hz',_⟩ <;> rcases ju with hp'' | ⟨hz'',_⟩ <;> omega
    exact h
  have neg (u i j : Fin n) (ui : ¬D u i) (ij : ¬D i j) (ju : ¬D j u)
      (s : wt w u i + wt w i j + wt w j u = 0) : wt w u i = 0 ∧ ¬k u i := by
    have hu : ¬ 0 < wt w u i := fun h => ui (.inl h)
    have hv : ¬ 0 < wt w i j := fun h => ij (.inl h)
    have hr : ¬ 0 < wt w j u := fun h => ju (.inl h)
    exact ⟨by omega,fun h => ui (.inr ⟨by omega,h⟩)⟩
  constructor
  · rintro ⟨h1,h2,h3⟩
    obtain ⟨p1,q1⟩ := zero x y z h1 h2 h3 sum
    obtain ⟨p2,q2⟩ := zero y z x h2 h3 h1 (by omega)
    obtain ⟨p3,q3⟩ := zero z x y h3 h1 h2 (by omega)
    exact (valid x y z ⟨xy,p1⟩ ⟨yz,p2⟩ ⟨zx,p3⟩).1 ⟨q1,q2,q3⟩
  · rintro ⟨h1,h2,h3⟩
    obtain ⟨p1,q1⟩ := neg x y z h1 h2 h3 sum
    obtain ⟨p2,q2⟩ := neg y z x h2 h3 h1 (by omega)
    obtain ⟨p3,q3⟩ := neg z x y h3 h1 h2 (by omega)
    exact (valid x y z ⟨xy,p1⟩ ⟨yz,p2⟩ ⟨zx,p3⟩).2 ⟨q1,q2,q3⟩

private theorem signPattern {w : Edge n → Int} {k : Graph n}
    (eq1 : wt w v a + wt w v b = 0) (eq2 : wt w v b + wt w v c = 0)
    (eq3 : wt w v c + wt w v d = 0)
    (base : wt w v a = 0 → pattern k v a b c d) : pattern (weightColor w k) v a b c d := by
  rcases Int.lt_trichotomy (wt w v a) 0 with lt|eq|gt
  · right
    unfold weightColor
    have na : ¬ 0 < wt w v a := by omega
    have nb : 0 < wt w v b := by omega
    have nc : ¬ 0 < wt w v c := by omega
    have nd : 0 < wt w v d := by omega
    have ea : wt w v a ≠ 0 := by omega
    have ec : wt w v c ≠ 0 := by omega
    simp [na,nb,nc,nd,ea,ec]
  · have eb : wt w v b = 0 := by omega
    have ec : wt w v c = 0 := by omega
    have ed : wt w v d = 0 := by omega
    simpa [pattern,weightColor,eq,eb,ec,ed] using base eq
  · left
    unfold weightColor
    have na : 0 < wt w v a := gt
    have nb : ¬ 0 < wt w v b := by omega
    have nc : 0 < wt w v c := by omega
    have nd : ¬ 0 < wt w v d := by omega
    have eb : wt w v b ≠ 0 := by omega
    have ed : wt w v d ≠ 0 := by omega
    simp [na,nb,nc,nd,eb,ed]

private theorem rankBound (m : Minimal f) (il : Irr L) (sl : Sym L)
    (subL : ∀ i j, L i j → f i j)
    (sp : spokes L v a b c d) (am : AltMin L v a b c d) :
    (edges L).length ≤ (kept L v a b c d).length + 3 := by
  classical
  have len : (rows L v a b c d).length = (kept L v a b c d).length + 3 := by
    simp [rows]
  rw [← len]
  apply countRank _ _ (edge_nd L) (equations v) (eqLinear v)
  intro w supp ker e
  apply Classical.byContradiction
  intro ne
  have em : e ∈ edges L := Classical.byContradiction fun h => ne (supp _ h)
  obtain ⟨i,j⟩ := e
  obtain ⟨ij,lt⟩ := edge_mem.mp em
  have eq1 : wt w v a + wt w v b = 0 := ker (.inl (a,b)) (by simp [rows])
  have eq2 : wt w v b + wt w v c = 0 := ker (.inl (b,c)) (by simp [rows])
  have eq3 : wt w v c + wt w v d = 0 := ker (.inl (c,d)) (by simp [rows])
  let J := nullGraph L w
  have sj : Sym J := by
    intro x y h
    exact ⟨sl x y h.1,by rw [wt_sym]; exact h.2⟩
  have strict : ¬J i j := by
    intro h
    exact ne (by simpa [wt,lt] using h.2)
  have pick : ∃ k : Graph n, Sym k ∧ (∀ x y z, J x y → J y z → J z x → ok k x y z) ∧
      (wt w v a = 0 → pattern k v a b c d) := by
    by_cases zero : wt w v a = 0
    · have spokesJ : spokes J v a b c d :=
        ⟨⟨sp.1,zero⟩,⟨sp.2.1,by omega⟩,⟨sp.2.2.1,by omega⟩,⟨sp.2.2.2,by omega⟩⟩
      obtain ⟨k,sk,good,pat⟩ := am.2 J sj (fun _ _ h => h.1) ⟨i,j,ij,strict⟩ spokesJ
      exact ⟨k,sk,good,fun _ => pat⟩
    · obtain ⟨k,sk,good⟩ := m.2 J sj (fun x y h => subL x y h.1) ⟨i,j,subL _ _ ij,strict⟩
      exact ⟨k,sk,good,fun h => False.elim (zero h)⟩
  obtain ⟨k,sk,good,base⟩ := pick
  have pat := signPattern eq1 eq2 eq3 base
  have sym := symColor w sk
  apply am.1
  refine ⟨weightColor w k,sym,?_,pat⟩
  apply permute sym sl il
  intro x y z hr
  by_cases skip : skipped v a b c d (x,y,z)
  · exact skippedSafe sym il sp pat skip
  have row : (x,y,z) ∈ kept L v a b c d := List.mem_filter.mpr ⟨hr,decide_eq_true skip⟩
  have e0 : sums w (x,y,z) = 0 := ker (.inr (x,y,z))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨(x,y,z),row,rfl⟩))))
  obtain ⟨⟨xy,yz,zx⟩,_⟩ := tri_mem.mp hr
  exact colorWhenZero w good xy yz zx e0


end AltElim
open AltElim

/-- Edge-triangle inequality with three extra rows for alternating weights. -/
theorem altRank {n : Nat} {g f L : Graph n} {v a b c d : Fin n}
    (h : Base g f) (m : Minimal f) (sq : Ring4 f v a b c d) (sl : Sym L)
    (subL : ∀ i j, L i j → f i j) (sp : spokes L v a b c d)
    (am : AltMin L v a b c d) :
    3 * sumE (edgeWt L (fun _ _ => 1)) + 6 * cycleCount L a b c d ≤
      sumE (edgeWt L (co L)) + 18 := by
  have il : Irr L := fun i ii => h.ig _ (h.incl _ _ (subL _ _ ii))
  have bound := rankBound m il sl subL sp am
  have small := rowCount h sq sl subL sp
  rw [twice_edges sl il,six_triangles sl il]
  omega

end Th14
