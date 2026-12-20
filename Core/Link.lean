module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Residual151

@[expose] public section

namespace Casibus.Erdos151.Residual

def K4Free (E : Graph) := ∀ v x y z,
    E v x → E v y → E v z → E x y → E y z → E z x → False

def AtMost7 (s : R → Prop) :=
  ¬ ∃ f : Fin 8 → R, (∀ i j, f i = f j → i = j) ∧ (∀ i, s (f i))

def Link7 := ∀ (E c : Graph) (s : R → Prop),
  Symm E → (∀ x, ¬E x x) → Symm c → AtMost7 s →
  (∀ x y z, s x → s y → s z → E x y → E y z → E z x → False) →
  ∃ d : R → Prop, ∀ x y, s x → s y → E x y →
    ¬ (d x ∧ d y ∧ c x y) ∧ ¬ (¬d x ∧ ¬d y ∧ ¬c x y)

theorem stepViaLink (E L : Graph) (se : Symm E) (irr : ∀ x, ¬E x x)
    (lone : ∀ x y z, L x y → E y z → E z x → False)
    (k4 : K4Free E) (bikov : Link7) (small : ∀ f, ¬ Free8 E L f) : Step E := by
  classical
  intro c s v good
  by_cases hv : s v
  · refine ⟨c, ⟨good.1, ?_⟩, fun _ _ _ _ => Iff.rfl⟩
    intro x y z hx hy hz
    exact good.2 x y z (hx.elim id fun e => e.symm ▸ hv)
      (hy.elim id fun e => e.symm ▸ hv) (hz.elim id fun e => e.symm ▸ hv)
  let t := fun x => s x ∧ E v x
  have ht : AtMost7 t := by
    rintro ⟨f,fi,ft⟩
    exact small f ⟨fi, fun i j h => lone _ _ v h (se _ _ (ft j).2) (ft i).2,
      fun i j k => k4 v _ _ _ (ft i).2 (ft j).2 (ft k).2⟩
  obtain ⟨d,hd⟩ := bikov E c t se irr good.1 ht
    (fun x y z hx hy hz => k4 v x y z hx.2 hy.2 hz.2)
  let e : Graph := fun x y => if x = v then d y else if y = v then d x else c x y
  have nev : ∀ x, s x → x ≠ v := by
    intro x hx h
    exact hv (h ▸ hx)
  have old : Extends c e s := by
    intro x y hx hy
    simp [e, nev x hx, nev y hy]
  have atV : ∀ x y, s x → s y → E v x → E x y → E y v → NonMono e v x y := by
    intro x y hx hy h1 h2 h3
    have H := hd x y ⟨hx,h1⟩ ⟨hy,se _ _ h3⟩ h2
    simp [NonMono, e, nev x hx, nev y hy]
    grind
  have rotate : ∀ x y z, NonMono e x y z → NonMono e y z x := by
    unfold NonMono
    grind
  refine ⟨e, ⟨?_, ?_⟩, old⟩
  · intro x y a
    by_cases h : x = v
    · subst x
      by_cases j : y = v
      · subst y; exact a
      · simpa [e, j] using a
    · by_cases j : y = v
      · subst y
        simpa [e, h] using a
      · simp [e,h,j] at a ⊢
        exact good.1 _ _ a
  · intro x y z hx hy hz h1 h2 h3
    have hxy : x ≠ y := by rintro rfl; exact irr x h1
    have hyz : y ≠ z := by rintro rfl; exact irr y h2
    have hzx : z ≠ x := by rintro rfl; exact irr z h3
    rcases hx with hx | rfl
    · rcases hy with hy | rfl
      · rcases hz with hz | rfl
        · unfold NonMono
          rw [old x y hx hy, old y z hy hz, old z x hz hx]
          exact good.2 x y z hx hy hz h1 h2 h3
        · exact rotate _ _ _ (atV x y hx hy h3 h1 h2)
      · exact rotate _ _ _ (rotate _ _ _ (atV z x (hz.resolve_right hyz.symm) hx h2 h3 h1))
    · exact atV y z (hy.resolve_right hxy.symm) (hz.resolve_right hzx) h1 h2 h3

theorem residualViaLink (E L : Graph) (r : R)
    (se : Symm E) (sl : Symm L) (irr : ∀ x, ¬E x x)
    (le : ∀ x y, L x y → E x y)
    (lone : ∀ x y z, L x y → E y z → E z x → False)
    (k4 : K4Free E) (bikov : Link7) (ram : Ramsey23)
    (small : ∀ f, ¬ Free8 E L f) :
    ¬ ∃ b : Fin 3 → R, ∀ x, L r x → ∃ i, b i = x :=
  residual E L r se sl irr le lone (k4 r)
    (stepViaLink E L se irr lone k4 bikov small) ram small


end Casibus.Erdos151.Residual

namespace Casibus.Erdos151.Residual
namespace Pure

/- The small-link argument is uniform in the size of the ambient graph. -/
variable {n : Nat}
abbrev Edges (n : Nat) := Fin n → Fin n → Prop
def Symmetric (E : Edges n) := ∀ x y, E x y → E y x
def Bound (s : Fin n → Prop) :=
  ¬ ∃ f : Fin 8 → Fin n, (∀ i j, f i = f j → i = j) ∧ (∀ i, s (f i))

def Independent (E : Edges n) (s J : Fin n → Prop) :=
  ∀ x y, s x → s y → J x → J y → E x y → False

def Colors (E c : Edges n) (s : Fin n → Prop) := ∃ d : Fin n → Prop,
  ∀ x y, s x → s y → E x y →
    ¬ (d x ∧ d y ∧ c x y) ∧ ¬ (¬d x ∧ ¬d y ∧ ¬c x y)

def Out (s J : Fin n → Prop) (x : Fin n) := s x ∧ ¬ J x

/-- If no colors work, the complement of every independent part contains
    an edge x-y and another edge with a new endpoint z. -/
def Forced (E : Edges n) (s : Fin n → Prop) :=
  ∀ J : Fin n → Prop, Independent E s J →
  ∃ x y z w, Out s J x ∧ Out s J y ∧ Out s J z ∧ Out s J w ∧
    E x y ∧ E z w ∧ z ≠ x ∧ z ≠ y

theorem forced {E c : Edges n} {s : Fin n → Prop} (se : Symmetric E) (sc : Symmetric c) (irr : ∀ x, ¬E x x)
    (bad : ¬Colors E c s) : Forced E s := by
  classical
  intro J ji
  by_cases h : ∃ x y, Out s J x ∧ Out s J y ∧ E x y
  · obtain ⟨x,y,hx,hy,e⟩ := h
    apply Classical.byContradiction
    intro no
    have only : ∀ z w, Out s J z → Out s J w → E z w → z = x ∨ z = y := by
      intro z w hz hw hzw
      by_cases ze : z = x
      · exact Or.inl ze
      · exact Or.inr (Classical.byContradiction fun zy =>
          no ⟨x,y,z,w,hx,hy,hz,hw,e,hzw,ze,zy⟩)
    have same : ∀ z w, Out s J z → Out s J w → E z w →
        E w z → (c z w ↔ c x y) := by
      intro z w hz hw hzw hwz
      have hz' := only z w hz hw hzw
      have hw' := only w z hw hz hwz
      have hne : z ≠ w := by rintro rfl; exact irr z hzw
      have eq : c y x ↔ c x y := ⟨sc _ _,sc _ _⟩
      grind
    apply bad
    by_cases red : c x y
    · refine ⟨J, ?_⟩
      intro z w hz hw ezw
      refine ⟨fun ⟨a,b,_⟩ => ji _ _ hz hw a b ezw, ?_⟩
      rintro ⟨a,b,p⟩
      exact p ((same z w ⟨hz,a⟩ ⟨hw,b⟩ ezw (se _ _ ezw)).mpr red)
    · refine ⟨fun u => ¬ J u, ?_⟩
      intro z w hz hw ezw
      constructor
      · rintro ⟨a,b,p⟩
        exact red ((same z w ⟨hz,a⟩ ⟨hw,b⟩ ezw (se _ _ ezw)).mp p)
      · rintro ⟨a,b,_⟩
        exact ji _ _ hz hw (Classical.byContradiction a) (Classical.byContradiction b) ezw
  · exact False.elim (bad ⟨J, fun x y hx hy e =>
      ⟨fun ⟨a,b,_⟩ => ji _ _ hx hy a b e, fun ⟨a,b,_⟩ => h ⟨x,y,⟨hx,a⟩,⟨hy,b⟩,e⟩⟩⟩)

theorem noEight {s : Fin n → Prop} (hs : Bound s) (a b c d e f g h : Fin n)
    (nd : [a,b,c,d,e,f,g,h].Nodup)
    (ha : s a) (hb : s b) (hc : s c) (hd : s d)
    (he : s e) (hf : s f) (hg : s g) (hh : s h) : False := by
  let l := [a,b,c,d,e,f,g,h]
  apply hs
  refine ⟨fun i => l.get i, ?_, ?_⟩
  · intro i j eq
    exact Fin.ext ((List.Nodup.getElem_inj (xs := l) (i := i.val) (j := j.val)
        nd (hi := i.isLt) (hj := j.isLt)).mp eq)
  · intro i
    have hx : l.get i ∈ l := List.get_mem l i
    have every : ∀ u ∈ l, s u := by simp [l,ha,hb,hc,hd,he,hf,hg,hh]
    exact every _ hx

section
variable {E : Edges n} {s : Fin n → Prop}
variable (se : Symmetric E) (irr : ∀ x, ¬E x x)
  (tri : ∀ x y z, s x → s y → s z → E x y → E y z → E z x → False)
  (hs : Bound s) (rich : Forced E s)

include se tri in
theorem indN {v : Fin n} (hv : s v) : Independent E s (E v) := by
  intro x y hx hy h1 h2 h3
  exact tri v x y hv hx hy h1 h3 (se _ _ h2)

include se irr tri hs rich in
theorem noFour {v a b c d : Fin n}
    (hv : s v) (ha : s a) (hb : s b) (hc : s c) (hd : s d)
    (ea : E v a) (eb : E v b) (ec : E v c) (ed : E v d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : False := by
  obtain ⟨x,y,z,w,⟨hx,nx⟩,⟨hy,ny⟩,⟨hz,nz⟩,⟨_,nw⟩,ex,ez,zx,zy⟩ :=
    rich (E v) (indN se tri hv)
  have ex' := se _ _ ex
  exact noEight hs v a b c d x y z (by simp; clear tri; grind (branches := 40)) hv ha hb hc hd hx hy hz

include se irr tri hs rich in
theorem noWedge {J : Fin n → Prop} (ji : Independent E s J) {p q r : Fin n}
    (hp : Out s J p) (hq : Out s J q) (hr : Out s J r)
    (pq : E p q) (pr : E p r) (qr : q ≠ r)
    (cover : ∀ t u, Out s J t → Out s J u → E t u → t = p ∨ t = q ∨ t = r) :
    False := by
  classical
  have nqr : ¬ E q r := fun e => tri p q r hp.1 hq.1 hr.1 pq e (se _ _ pr)
  have nrq : ¬ E r q := fun e => nqr (se _ _ e)
  let K := fun t => ¬(J t ∨ t = p)
  have ki : Independent E s K := by
    intro x y hx hy kx ky e
    have ox : Out s J x := ⟨hx,fun h => kx (.inl h)⟩
    have oy : Out s J y := ⟨hy,fun h => ky (.inl h)⟩
    have xx := cover x y ox oy e
    have yy := cover y x oy ox (se _ _ e)
    unfold K at kx ky
    grind
  obtain ⟨x,y,z,w,⟨hx,nx⟩,⟨hy,ny⟩,⟨hz,nz⟩,⟨hw,nw⟩,ex,ez,zx,zy⟩ := rich K ki
  unfold K at nx ny nz nw
  have xy : x = p ∨ y = p := by
    have := ji x y hx hy
    grind
  have zw : z = p ∨ w = p := by
    have := ji z w hz hw
    grind
  have jp : J z := by grind
  have pz : E p z := by have := se _ _ ez; grind
  have two : ∃ t, s t ∧ J t ∧ E p t ∧ t ≠ z := by
    rcases xy with rfl | rfl
    · exact ⟨y,hy,by grind,ex,zy.symm⟩
    · exact ⟨x,hx,by grind,se _ _ ex,zx.symm⟩
  obtain ⟨t,ht,jt,pt,tz⟩ := two
  have nq := hq.2
  have nr := hr.2
  exact noFour se irr tri hs rich hp.1 hq.1 hr.1 ht hz pq pr pt pz
    qr (by grind) (by grind) (by grind) (by grind) tz

/- An independent part of size at least three that contains the
    neighborhood of an outside vertex would leave at most three active
    vertices on its other side. -/
include se irr tri hs rich in
theorem noTriple {v a b c : Fin n} {J : Fin n → Prop}
    (hv : s v) (nv : ¬J v) (ji : Independent E s J)
    (all : ∀ t, s t → E v t → J t)
    (ha : s a) (hb : s b) (hc : s c)
    (ja : J a) (jb : J b) (jc : J c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
  classical
  obtain ⟨x,y,z,w,ox,oy,oz,ow,ex,ez,zx,zy⟩ := rich J ji
  have diff : ∀ t u, Out s J t → Out s J u → E t u → t ≠ v := by
    rintro t u _ hu e rfl
    exact hu.2 (all _ hu.1 e)
  have xv := diff _ _ ox oy ex
  have yv := diff _ _ oy ox (se _ _ ex)
  have zv := diff _ _ oz ow ez
  have cover : ∀ t u, Out s J t → Out s J u → E t u → t = x ∨ t = y ∨ t = z := by
    intro t u ot ou e
    have tv := diff t u ot ou e
    have nx := ox.2
    have ny := oy.2
    have nz := oz.2
    have nt := ot.2
    apply Classical.byContradiction
    intro bad
    exact noEight hs v a b c x y z t (by simp; clear tri; grind (branches := 40))
      hv ha hb hc ox.1 oy.1 oz.1 ot.1
  rcases cover _ _ ow oz (se _ _ ez) with wx | wy | wz
  · subst w
    exact noWedge se irr tri hs rich ji ox oy oz ex (se _ _ ez) zy.symm cover
  · subst w
    apply noWedge se irr tri hs rich ji oy ox oz (se _ _ ex) (se _ _ ez) zx.symm
    intro t u ot ou e
    have := cover _ _ ot ou e
    grind
  · subst w
    exact irr z ez

include se irr tri hs rich in
theorem noThree {v a b c : Fin n}
    (hv : s v) (ha : s a) (hb : s b) (hc : s c)
    (ea : E v a) (eb : E v b) (ec : E v c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False :=
  noTriple se irr tri hs rich hv (irr v) (indN se tri hv)
    (fun _ _ h => h) ha hb hc ea eb ec ab ac bc

include se irr tri hs rich in
theorem noTwo {v a b : Fin n} (hv : s v) (ha : s a) (hb : s b)
    (ea : E v a) (eb : E v b) (ab : a ≠ b) : False := by
  classical
  have cover : ∀ t, s t → E v t → t = a ∨ t = b := by
    intro t ht et
    by_cases h : t = a
    · exact .inl h
    · exact .inr (Classical.byContradiction fun tb =>
        noThree se irr tri hs rich hv ha hb ht ea eb et ab (Ne.symm h) (Ne.symm tb))
  have must : ∀ t, Out s (E v) t → t ≠ v → E a t ∨ E b t := by
    intro t ot tv
    apply Classical.byContradiction
    intro h
    let J := fun u => E v u ∨ u = t
    have ji : Independent E s J := by
      intro i j hi hj ui uj e
      rcases ui with ui | rfl <;> rcases uj with uj | rfl
      · exact indN se tri hv _ _ hi hj ui uj e
      · rcases cover _ hi ui with rfl | rfl
        · exact h (.inl e)
        · exact h (.inr e)
      · rcases cover _ hj uj with rfl | rfl
        · exact h (.inl (se _ _ e))
        · exact h (.inr (se _ _ e))
      · exact irr _ e
    have nt := ot.2
    exact noTriple se irr tri hs rich hv (show ¬J v by unfold J; grind) ji
      (fun _ _ h => .inl h) ha hb ot.1 (.inl ea) (.inl eb) (.inr rfl)
      ab (by grind) (by grind)
  obtain ⟨x,y,z,w,ox,oy,oz,ow,ex,ez,zx,zy⟩ := rich (E v) (indN se tri hv)
  have xv : x ≠ v := by rintro rfl; exact oy.2 ex
  have yv : y ≠ v := by rintro rfl; exact ox.2 (se _ _ ex)
  have zv : z ≠ v := by rintro rfl; exact ow.2 ez
  have xy : x ≠ y := by rintro rfl; exact irr x ex
  have unique : ∀ t u, s t → s u → t ≠ v → u ≠ v → t ≠ u →
      (¬(E a t ∧ E a u)) ∧ (¬(E b t ∧ E b u)) := by
    intro t u ht hu tv uv tu
    exact ⟨fun ⟨et,eu⟩ =>
      noThree se irr tri hs rich ha hv ht hu (se _ _ ea) et eu tv.symm uv.symm tu,
      fun ⟨et,eu⟩ =>
      noThree se irr tri hs rich hb hv ht hu (se _ _ eb) et eu tv.symm uv.symm tu⟩
  have hx := must x ox xv
  have hy := must y oy yv
  have hz := must z oz zv
  have hxy := unique x y ox.1 oy.1 xv yv xy
  have hzx := unique z x oz.1 ox.1 zv xv zx
  have hzy := unique z y oz.1 oy.1 zv yv zy
  grind

include se irr tri hs rich in
theorem contradiction : False := by
  classical
  let J := fun x => ∃ y, s y ∧ E x y ∧ x < y
  have left : ∀ x y, s x → s y → E x y → J x → x < y := by
    rintro x y hx hy e ⟨z,hz,ez,lt⟩
    by_cases zy : z = y
    · exact zy ▸ lt
    · exact False.elim (noTwo se irr tri hs rich hx hz hy ez e zy)
  have ji : Independent E s J := by
    intro x y hx hy jx jy e
    have h₁ := left _ _ hx hy e jx
    have h₂ := left _ _ hy hx (se _ _ e) jy
    change x.val < y.val at h₁
    change y.val < x.val at h₂
    omega
  obtain ⟨x,y,_,_,ox,oy,_,_,e,_⟩ := rich J ji
  have xy : x ≠ y := by rintro rfl; exact irr x e
  have hne : x.val ≠ y.val := fun h => xy (Fin.ext h)
  rcases (show x.val < y.val ∨ y.val < x.val by omega) with h | h
  · exact ox.2 ⟨y,oy.1,e,h⟩
  · exact oy.2 ⟨x,ox.1,se _ _ e,h⟩

end
end Pure

theorem linkSeven : Link7 := by
  classical
  intro E c s se irr sc hs tri
  apply Classical.byContradiction
  intro bad
  exact Pure.contradiction (E := E) (s := s) se irr tri hs (Pure.forced (c := c) se sc irr bad)

theorem residualViaRamsey (E L : Graph) (r : R)
    (se : Symm E) (sl : Symm L) (irr : ∀ x, ¬E x x)
    (le : ∀ x y, L x y → E x y)
    (lone : ∀ x y z, L x y → E y z → E z x → False)
    (k4 : K4Free E) (ram : Ramsey23)
    (small : ∀ f, ¬ Free8 E L f) :
    ¬ ∃ b : Fin 3 → R, ∀ x, L r x → ∃ i, b i = x :=
  residualViaLink E L r se sl irr le lone k4 linkSeven ram small

end Casibus.Erdos151.Residual
