module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.NewColor

@[expose] public section

/-!
Select an edge-minimal obstruction on the original vertex set.  Isolated
points are harmless.  A deleted vertex can be restored using Links, and
an edge in at most one triangle can always be recoloured.
-/
namespace Th14
variable {numV : Nat}
namespace CoreProof
variable {g f j : (Fin numV → Fin numV → Prop)}

private noncomputable def mass (f : (Fin numV → Fin numV → Prop)) : List (Fin numV) → Nat
  | [] => 0
  | a :: L => card (f a) + mass f L

private theorem mass_le (s : ∀ a b, j a b → f a b) (L : List (Fin numV)) :
    mass j L ≤ mass f L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih => exact Nat.add_le_add (mono (A := j a) (B := f a) (s a)) ih

private theorem mass_lt (s : ∀ a b, j a b → f a b) {a b : (Fin numV)}
    (e : f a b) (ne : ¬ j a b) (L : List (Fin numV)) (m : a ∈ L) :
    mass j L < mass f L := by
  induction L with
  | nil => cases m
  | cons u L ih =>
    rw [mass, mass]
    rcases List.mem_cons.mp m with rfl | m
    · have h : card (j a) < card (f a) := by
        have h1 := mono (A := j a) (B := f a) (s a)
        have h2 : card (j a) ≠ card (f a) := fun eq =>
          ne (sub_eq (A := j a) (B := f a) (s a) eq b e)
        omega
      exact Nat.add_lt_add_of_lt_of_le h (mass_le s L)
    · exact Nat.add_lt_add_of_le_of_lt (mono (A := j u) (B := f u) (s u)) (ih m)

private theorem extract (sg : Sym g) (bad : ¬Colorable g) :
    ∃ f : (Fin numV → Fin numV → Prop), Sym f ∧ (∀ a b, f a b → g a b) ∧ Minimal f := by
  let L := List.finRange numV
  suffices H : ∀ n : Nat, ∀ j : (Fin numV → Fin numV → Prop), Sym j → (∀ a b, j a b → g a b) →
      ¬Colorable j → mass j L ≤ n →
      ∃ f : (Fin numV → Fin numV → Prop), Sym f ∧ (∀ a b, f a b → g a b) ∧ Minimal f from
    H _ g sg (fun _ _ x => x) bad (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j sj inc nj le
    by_cases h : Minimal j
    · exact ⟨j,sj,inc,h⟩
    apply Classical.byContradiction
    intro no
    apply h
    refine ⟨nj, ?_⟩
    rintro f sf s ⟨a,b,e,ne⟩
    apply Classical.byContradiction
    intro nf
    have low := mass_lt s e ne L (by simp [L])
    exact no (ih (mass f L) (by omega) f sf (fun x y t => inc x y (s _ _ t))
      nf (Nat.le_refl _))

private def ok (c : (Fin numV → Fin numV → Prop)) (a b d : (Fin numV)) :=
  ¬ (c a b ∧ c b d ∧ c d a) ∧ ¬ (¬c a b ∧ ¬c b d ∧ ¬c d a)

private theorem rot {c : (Fin numV → Fin numV → Prop)} {a b d : (Fin numV)} (t : ok c a b d) : ok c d a b :=
  ⟨fun u => t.1 ⟨u.2.1, u.2.2, u.1⟩, fun u => t.2 ⟨u.2.1, u.2.2, u.1⟩⟩

private theorem rev {c : (Fin numV → Fin numV → Prop)} {a b d : (Fin numV)} (s : Sym c) (t : ok c a b d) : ok c b a d :=
  ⟨fun u => t.1 ⟨s _ _ u.1,s _ _ u.2.2,s _ _ u.2.1⟩,
   fun u => t.2 ⟨fun x => u.1 (s _ _ x),fun x => u.2.2 (s _ _ x),fun x => u.2.1 (s _ _ x)⟩⟩

private theorem min_degree (sf : Sym f) (iffree : Irr f) (kf : K4Free f)
    (m : Minimal f) (links : Links (numV:=numV)) (v : (Fin numV)) (active : core f v) :
    8 ≤ card (f v) := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨w, vw⟩ := active
  let j : (Fin numV → Fin numV → Prop) := fun a b => f a b ∧ a ≠ v ∧ b ≠ v
  have sj : Sym j := fun _ _ e => ⟨sf _ _ e.1,e.2.2,e.2.1⟩
  obtain ⟨c,sc,hc⟩ := m.2 j sj (fun _ _ e => e.1) ⟨v,w,vw,fun e => e.2.1 rfl⟩
  have tf : ∀ x y z, f v x → f v y → f v z → f x y → f y z → f z x → False :=
    fun x y z a b d e l r => kf v x y z a b d e (sf _ _ r) l
  obtain ⟨p,hp⟩ := links f c (f v) sf iffree sc (by omega) tf
  let C : (Fin numV → Fin numV → Prop) := fun a b => if a = v then p b else if b = v then p a else c a b
  have sC : Sym C := by
    intro x y e
    by_cases hx : x = v
    · subst x
      by_cases hy : y = v
      · subst y
        exact e
      · simpa [C,hy] using e
    by_cases hy : y = v
    · subst y
      simpa [C,hx] using e
    · simp [C,hx,hy] at e ⊢
      exact sc x y e
  have start (x y : (Fin numV)) (vx : f v x) (xy : f x y) (yv : f y v) :
      ok C v x y := by
    have nx : x ≠ v := by rintro rfl; exact iffree _ vx
    have ny : y ≠ v := by rintro rfl; exact iffree _ yv
    have q := hp x y vx (sf _ _ yv) xy
    simp only [C,ok,ite_eq_right nx,ite_eq_right ny,ite_true,eq_self]
    exact ⟨fun u => q.1 ⟨u.1,u.2.2,u.2.1⟩,
           fun u => q.2 ⟨u.1,u.2.2,u.2.1⟩⟩
  apply m.1
  refine ⟨C,sC,?_⟩
  intro x y z xy yz zx
  change ok C x y z
  by_cases hx : x = v
  · subst x
    exact start _ _ xy yz zx
  by_cases hy : y = v
  · subst y
    exact rot (start _ _ yz zx xy)
  by_cases hz : z = v
  · subst z
    exact rot (rot (start _ _ zx xy yz))
  · simpa [ok,C,hx,hy,hz] using hc x y z ⟨xy,hx,hy⟩ ⟨yz,hy,hz⟩ ⟨zx,hz,hx⟩

private def same (u v x y : (Fin numV)) := (x = u ∧ y = v) ∨ (x = v ∧ y = u)

private theorem flip {u v x y : (Fin numV)} (e : same u v x y) : same u v y x := by
  rcases e with a | b
  · exact .inr ⟨a.2,a.1⟩
  · exact .inl ⟨b.2,b.1⟩

private theorem min_codegree (sf : Sym f) (iffree : Irr f) (m : Minimal f)
    (u v : (Fin numV)) (uv : f u v) : 2 ≤ co f u v := by
  classical
  apply Nat.le_of_not_gt
  intro small
  have uniq {i j : (Fin numV)} (hi : both f u v i) (hj : both f u v j) : i = j := by
    apply Classical.byContradiction
    intro ne
    have low := mono (A := fun a => a = i ∨ a = j) (B := both f u v)
      (by rintro a (rfl | rfl) <;> assumption)
    rw [card2 ne] at low
    exact Nat.not_lt_of_ge low small
  let j : (Fin numV → Fin numV → Prop) := fun a b => f a b ∧ ¬same u v a b
  have sj : Sym j := fun _ _ e => ⟨sf _ _ e.1,fun t => e.2 (flip t)⟩
  have erased : ¬ j u v := fun e => e.2 (.inl ⟨rfl,rfl⟩)
  obtain ⟨c,sc,hc⟩ := m.2 j sj (fun _ _ e => e.1) ⟨u,v,uv,erased⟩
  let red := ∃ i, both f u v i ∧ ¬ c v i
  let C : (Fin numV → Fin numV → Prop) := fun a b => if same u v a b then red else c a b
  have sC : Sym C := by
    intro x y e
    by_cases h : same u v x y
    · simpa only [C,ite_eq_left h,ite_eq_left (flip h)] using e
    · have h' : ¬ same u v y x := fun t => h (flip t)
      simp only [C,ite_eq_right h,ite_eq_right h'] at e ⊢
      exact sc x y e
  have start (z : (Fin numV)) (vz : f v z) (zu : f z u) : ok C u v z := by
    have bothz : both f u v z := ⟨sf _ _ zu,vz⟩
    have ne1 : z ≠ u := by rintro rfl; exact iffree _ zu
    have ne2 : z ≠ v := by rintro rfl; exact iffree _ vz
    have ev : same u v u v := .inl ⟨rfl,rfl⟩
    have other : ¬ same u v v z := by
      rintro (a | b)
      · exact ne2 a.2
      · exact ne1 b.2
    have av : C u v ↔ red := by simp only [C,ite_eq_left ev]
    have az : C v z ↔ c v z := by simp only [C,ite_eq_right other]
    refine ⟨?_,?_⟩
    · intro t
      obtain ⟨i,hi,ni⟩ := av.mp t.1
      have eq := uniq hi bothz
      subst i
      exact ni (az.mp t.2.1)
    · intro t
      exact t.1 (av.mpr ⟨z,bothz,fun a => t.2.1 (az.mpr a)⟩)
  have contains (x y z : (Fin numV)) (e : same u v x y) (yz : f y z) (zx : f z x) :
      ok C x y z := by
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact start z yz zx
    · exact rev sC (start z (sf _ _ zx) (sf _ _ yz))
  apply m.1
  refine ⟨C,sC,?_⟩
  intro x y z xy yz zx
  change ok C x y z
  by_cases a : same u v x y
  · exact contains _ _ _ a yz zx
  by_cases b : same u v y z
  · exact rot (contains _ _ _ b zx xy)
  by_cases d : same u v z x
  · exact rot (rot (contains _ _ _ d xy yz))
  · simpa only [ok,C,ite_eq_right a,ite_eq_right b,ite_eq_right d]
      using hc x y z ⟨xy,a⟩ ⟨yz,b⟩ ⟨zx,d⟩

end CoreProof
open CoreProof

theorem getCore {g : (Fin numV → Fin numV → Prop)} (sg : Sym g) (ig : Irr g) (k4 : K4Free g)
    (bad : ¬Colorable g) (links : Links (numV:=numV)) :
    ∃ f : (Fin numV → Fin numV → Prop), Base g f ∧ Minimal f := by
  obtain ⟨f,sf,inc,m⟩ := extract sg bad
  have irr : Irr f := fun a e => ig a (inc _ _ e)
  have kf : K4Free f := fun a b c d ab ac ad bc bd cd =>
    k4 a b c d (inc _ _ ab) (inc _ _ ac) (inc _ _ ad)
      (inc _ _ bc) (inc _ _ bd) (inc _ _ cd)
  have active : ∃ a b, f a b := by
    apply Classical.byContradiction
    intro e
    apply m.1
    exact ⟨fun _ _ => False, fun _ _ h => h, fun x y _ xy => (e ⟨x,y,xy⟩).elim⟩
  exact ⟨f,⟨sg,ig,k4,sf,inc,active,min_degree sf irr kf m links,
    min_codegree sf irr m⟩,m⟩

end Th14
