module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.SupPlan

@[expose] public section

namespace Th14.Stage71.Construction
variable {n : Nat} {g : Graph n} {v x y z : Fin n} {P Q R : SetV n}
local notation "V" => Fin n

structure Chain (g : Graph n) where
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  gab : g a b
  gbc : g b c
  gcd : g c d
  gac : ¬g a c
  gad : ¬g a d
  gbd : ¬g b d

namespace Chain
variable (p : Chain g)

def vertices : SetV n := fun i => i = p.a ∨ i = p.b ∨ i = p.c ∨ i = p.d
def middle (w : V) := w = p.b ∨ w = p.c

theorem path4 : Path4 g p.vertices :=
  ⟨p.a,p.b,p.c,p.d,rfl,p.ab,p.ac,p.ad,p.bc,p.bd,p.cd,p.gab,p.gbc,p.gcd,p.gac,p.gad,p.gbd⟩

theorem wrap (h : Path4 g P) : ∃ q : Chain g, P = q.vertices := by
  obtain ⟨a,b,c,d,e,ab,ac,ad,bc,bd,cd,r,s,t,u,j,k⟩ := h
  exact ⟨⟨a,b,c,d,ab,ac,ad,bc,bd,cd,r,s,t,u,j,k⟩,e⟩

theorem size : card p.vertices = 4 := card4 p.ab p.ac p.ad p.bc p.bd p.cd

theorem middleIn {w : V} (h : p.middle w) : p.vertices w := by
  unfold middle at h
  unfold vertices
  grind (branches := 40)

theorem notMiddle {w : V} (h : p.vertices w) (j : ¬p.middle w) : w = p.a ∨ w = p.d := by
  unfold vertices at h
  unfold middle at j
  grind (branches := 40)

theorem hasA : p.vertices p.a := Or.inl rfl
theorem hasD : p.vertices p.d := Or.inr (Or.inr (Or.inr rfl))

/-- After omitting the third vertex of the path, the first edge is the only one left. -/
theorem first (sg : Sym g) (ig : Irr g) (h : Small g v x p.vertices 6) :
    ∃ B, Small g v x B 7 ∧ ¬B p.c ∧ ∀ i j, B i → B j → g i j → pairEq p.a p.b i j := by
  let B : SetV n := fun i => i=p.a ∨ i=p.b ∨ i=p.d
  have t : card B = 3 := card3 p.ab p.ad p.bd
  have j : sub B p.vertices := by unfold B sub vertices; grind (branches := 40)
  have no : ¬ B p.c := by
    have := p.ac; have := p.bc; have := p.cd
    unfold B; grind (branches := 40)
  refine ⟨B,narrows h j (by rw [p.size,t]; decide) (by decide),no,?_⟩
  have := p.gad
  have := p.gbd
  unfold B pairEq
  intro i j hi hj e
  have e' := sg _ _ e
  have ne : i ≠ j := by rintro rfl; exact ig i e
  grind (branches := 40)

/-- After omitting the second vertex, only the last edge remains. -/
theorem last (sg : Sym g) (ig : Irr g) (h : Small g v x p.vertices 6) :
    ∃ B, Small g v x B 7 ∧ ¬B p.b ∧ ∀ i j, B i → B j → g i j → pairEq p.c p.d i j := by
  let B : SetV n := fun i => i=p.a ∨ i=p.c ∨ i=p.d
  have t : card B = 3 := card3 p.ac p.ad p.cd
  have j : sub B p.vertices := by unfold B sub vertices; grind (branches := 40)
  have no : ¬ B p.b := by
    have := p.ab; have := p.bc; have := p.bd
    unfold B; grind (branches := 40)
  refine ⟨B,narrows h j (by rw [p.size,t]; decide) (by decide),no,?_⟩
  have := p.gac
  have := p.gad
  unfold B pairEq
  intro i j hi hj e
  have e' := sg _ _ e
  have ne : i ≠ j := by rintro rfl; exact ig i e
  grind (branches := 40)

theorem skipMiddle (sg : Sym g) (ig : Irr g) (h : Small g v x p.vertices 6)
    {w : V} (hw : p.middle w) :
    ∃ B, Small g v x B 7 ∧ ¬B w ∧ OneMark g B := by
  rcases hw with rfl|rfl
  · obtain ⟨B,b,r,k⟩ := p.last sg ig h
    exact ⟨B,b,r,_,_,k⟩
  · obtain ⟨B,b,r,k⟩ := p.first sg ig h
    exact ⟨B,b,r,_,_,k⟩

theorem skip (sg : Sym g) (ig : Irr g) (h : Small g v x p.vertices 6)
    {w : V} (hw : p.vertices w) :
    ∃ B, Small g v x B 7 ∧ ¬B w ∧ TwoMarks g B := by
  by_cases mid : p.middle w
  · obtain ⟨B,b,r,s,t,k⟩ := p.skipMiddle sg ig h mid
    exact ⟨B,b,r,s,t,s,t,fun i j hi hj e => Or.inl (k i j hi hj e)⟩
  rcases p.notMiddle hw mid with rfl|rfl
  · let B : SetV n := fun i => i=p.b ∨ i=p.c ∨ i=p.d
    have t : card B = 3 := card3 p.bc p.bd p.cd
    have j : sub B p.vertices := by unfold B sub vertices; grind (branches := 40)
    have no : ¬ B p.a := by
      have := p.ab; have := p.ac; have := p.ad
      unfold B; grind (branches := 40)
    refine ⟨B,narrows h j (by rw [p.size,t]; decide) (by decide),no,p.b,p.c,p.c,p.d,?_⟩
    have := p.gbd
    unfold B pairEq
    intro i j hi hj e
    have e' := sg _ _ e
    have ne : i ≠ j := by rintro rfl; exact ig i e
    grind (branches := 40)
  · let B : SetV n := fun i => i=p.a ∨ i=p.b ∨ i=p.c
    have t : card B = 3 := card3 p.ab p.ac p.bc
    have j : sub B p.vertices := by unfold B sub vertices; grind (branches := 40)
    have no : ¬ B p.d := by
      have := p.ad; have := p.bd; have := p.cd
      unfold B; grind (branches := 40)
    refine ⟨B,narrows h j (by rw [p.size,t]; decide) (by decide),no,p.a,p.b,p.b,p.c,?_⟩
    have := p.gac
    unfold B pairEq
    intro i j hi hj e
    have e' := sg _ _ e
    have ne : i ≠ j := by rintro rfl; exact ig i e
    grind (branches := 40)

theorem shrink (sg : Sym g) (ig : Irr g) (h : Small g v x p.vertices 6)
    (w : V) :
    ∃ B, Small g v x B 8 ∧ ¬B w ∧ indep g B := by
  have pair (i j : V) (ne : i ≠ j) (ii : p.vertices i) (jj : p.vertices j)
      (no : ¬ g i j) (wi : w ≠ i) (wj : w ≠ j) :
      ∃ B, Small g v x B 8 ∧ ¬B w ∧ indep g B := by
    let B : SetV n := fun a => a=i ∨ a=j
    have t : card B = 2 := card2 ne
    have k : sub B p.vertices := by unfold B sub; grind (branches := 40)
    refine ⟨B,narrows h k (by rw [p.size,t]; decide) (by decide),by unfold B; grind,?_⟩
    unfold B indep
    intro a b ha hb e
    have e' := sg _ _ e
    have ne' : a ≠ b := by rintro rfl; exact ig a e
    grind (branches := 40)
  by_cases wh : w=p.a ∨ w=p.c
  · apply pair p.b p.d p.bd (Or.inr (Or.inl rfl)) p.hasD p.gbd
    · have := p.ab; have := p.bc; grind (branches := 40)
    · have := p.ad; have := p.cd; grind (branches := 40)
  · exact pair p.a p.c p.ac p.hasA (Or.inr (Or.inr (Or.inl rfl))) p.gac
      (fun e => wh (Or.inl e)) (fun e => wh (Or.inr e))

def clear (P : SetV n) :=
  (¬ P p.a ∨ ¬P p.d) ∧ ∀ w, p.middle w → ¬P w

theorem away (sg : Sym g) (ig : Irr g) (h : Small g v x p.vertices 6)
    (clearP : p.clear P) :
    ∃ B, Small g v x B 7 ∧ Beyond g B P := by
  rcases clearP with ⟨left|right,mid⟩
  · obtain ⟨B,b,_,k⟩ := p.first sg ig h
    refine ⟨B,b,p.a,p.b,?_⟩
    intro i j hi hj ij
    have eq := k _ _ hi hj ij
    have no := mid p.b (Or.inl rfl)
    unfold pairEq at eq
    grind (branches := 40)
  · obtain ⟨B,b,_,k⟩ := p.last sg ig h
    refine ⟨B,b,p.c,p.d,?_⟩
    intro i j hi hj ij
    have eq := k _ _ hi hj ij
    have no := mid p.c (Or.inr rfl)
    unfold pairEq at eq
    grind (branches := 40)

end Chain
end Th14.Stage71.Construction
