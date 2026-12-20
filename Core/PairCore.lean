module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.PairTypes

@[expose] public section

/-!
Generic extraction of two adjacent unmarked vertices in a minimal
obstruction. This is the marked-core argument with no assumption that
the active region is the whole graph. Edges not in the obstruction are
not subject to the prescribed colours.
-/

namespace Th14.Stage71
open Casibus.Erdos151.Residual
variable {n : Nat}
namespace PC
variable {g f j : (Graph n)}

private noncomputable def mWeight (f : (Graph n)) : List (Fin n) → Nat
  | [] => 0
  | a :: L => card (f a) + mWeight f L

private theorem mWeight_le (s : ∀ a b, j a b → f a b) (L : List (Fin n)) :
    mWeight j L ≤ mWeight f L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih => exact Nat.add_le_add (mono (A := j a) (B := f a) (s a)) ih

private theorem mWeight_lt (s : ∀ a b, j a b → f a b) {a b : (Fin n)}
    (e : f a b) (ne : ¬ j a b) (L : List (Fin n)) (m : a ∈ L) :
    mWeight j L < mWeight f L := by
  induction L with
  | nil => cases m
  | cons u L ih =>
    rw [mWeight, mWeight]
    rcases List.mem_cons.mp m with rfl | m
    · have h : card (j a) < card (f a) := by
        have h1 := mono (A := j a) (B := f a) (s a)
        have h2 : card (j a) ≠ card (f a) := fun eq =>
          ne (sub_eq (A := j a) (B := f a) (s a) eq b e)
        omega
      exact Nat.add_lt_add_of_lt_of_le h (mWeight_le s L)
    · exact Nat.add_lt_add_of_le_of_lt (mono (A := j u) (B := f u) (s u)) (ih m)

private def MinimalFor (good : (Graph n) → Prop) (f : (Graph n)) : Prop :=
  ¬ good f ∧ ∀ j : (Graph n), Sym j → (∀ x y, j x y → f x y) →
    (∃ x y, f x y ∧ ¬ j x y) → good j

private theorem extract (good : (Graph n) → Prop) (sg : Sym g) (bad : ¬good g) :
    ∃ f : (Graph n), Sym f ∧ (∀ a b, f a b → g a b) ∧ MinimalFor good f := by
  let L := List.finRange n
  suffices H : ∀ t : Nat, ∀ j : (Graph n), Sym j → (∀ a b, j a b → g a b) →
      ¬good j → mWeight j L ≤ t →
      ∃ f : (Graph n), Sym f ∧ (∀ a b, f a b → g a b) ∧ MinimalFor good f from
    H _ g sg (fun _ _ x => x) bad (Nat.le_refl _)
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro j sj inc nj le
    by_cases h : MinimalFor good j
    · exact ⟨j,sj,inc,h⟩
    apply Classical.byContradiction
    intro no
    apply h
    refine ⟨nj, ?_⟩
    rintro f sf s ⟨a,b,e,ne⟩
    apply Classical.byContradiction
    intro nf
    have low := mWeight_lt s e ne L (by simp [L])
    exact no (ih (mWeight f L) (by omega) f sf (fun x y t => inc x y (s _ _ t))
      nf (Nat.le_refl _))

private def ok (c : (Graph n)) (a b d : (Fin n)) :=
  ¬ (c a b ∧ c b d ∧ c d a) ∧ ¬ (¬c a b ∧ ¬c b d ∧ ¬c d a)

private theorem rot {c : (Graph n)} {a b d : (Fin n)} (t : ok c a b d) : ok c d a b :=
  ⟨fun u => t.1 ⟨u.2.1, u.2.2, u.1⟩, fun u => t.2 ⟨u.2.1, u.2.2, u.1⟩⟩

private theorem rev {c : (Graph n)} {a b d : (Fin n)} (s : Sym c) (t : ok c a b d) : ok c b a d :=
  ⟨fun u => t.1 ⟨s _ _ u.1,s _ _ u.2.2,s _ _ u.2.1⟩,
   fun u => t.2 ⟨fun x => u.1 (s _ _ x),fun x => u.2.2 (s _ _ x),fun x => u.2.1 (s _ _ x)⟩⟩


private def coloured (P : Marks n) (f : Graph n) := ∃ c : Graph n, Sym c ∧
  (∀ x y z, f x y → f y z → f z x → ok c x y z) ∧
  ∀ e ∈ P, f e.1 e.2 → c e.1 e.2

private def outside (P : Marks n) (x : Fin n) :=
  ∀ e ∈ P, e.1 ≠ x ∧ e.2 ≠ x

variable {P : Marks n}
private theorem forceAt (sf : Sym f) (iffree : Irr f)
    (m : MinimalFor (coloured P) f) (v : Fin n) (active : core f v) (extv : outside P v) :
    Pure.Forced f (f v) := by
  obtain ⟨w, vw⟩ := active
  let j : (Graph n) := fun a b => f a b ∧ a ≠ v ∧ b ≠ v
  have sj : Sym j := fun _ _ e => ⟨sf _ _ e.1,e.2.2,e.2.1⟩
  obtain ⟨c,sc,hc,redOld⟩ := m.2 j sj (fun _ _ e => e.1) ⟨v,w,vw,fun e => e.2.1 rfl⟩
  apply Pure.forced (c := c) sf sc iffree
  rintro ⟨p,hp⟩
  let C : (Graph n) := fun a b => if a = v then p b else if b = v then p a else c a b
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
  have start (x y : (Fin n)) (vx : f v x) (xy : f x y) (yv : f y v) :
      ok C v x y := by
    have nx : x ≠ v := by rintro rfl; exact iffree _ vx
    have ny : y ≠ v := by rintro rfl; exact iffree _ yv
    have q := hp x y vx (sf _ _ yv) xy
    simp only [C,ok,ite_eq_right nx,ite_eq_right ny,ite_true,eq_self]
    exact ⟨fun u => q.1 ⟨u.1,u.2.2,u.2.1⟩,
           fun u => q.2 ⟨u.1,u.2.2,u.2.1⟩⟩
  apply m.1
  refine ⟨C,sC,?_,?_⟩
  case refine_2 =>
    intro e he hw
    obtain ⟨h1,h2⟩ := extv e he
    simpa [C,h1,h2] using redOld e he ⟨hw,h1,h2⟩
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

private def same (u v x y : (Fin n)) := (x = u ∧ y = v) ∨ (x = v ∧ y = u)

private theorem flip {u v x y : (Fin n)} (e : same u v x y) : same u v y x := by
  rcases e with a | b
  · exact .inr ⟨a.2,a.1⟩
  · exact .inl ⟨b.2,b.1⟩

private theorem min_codegree (sf : Sym f) (iffree : Irr f) (m : MinimalFor (coloured P) f)
    (u v : (Fin n)) (uv : f u v) (extu : outside P u) : 2 ≤ co f u v := by
  classical
  apply Nat.le_of_not_gt
  intro small
  have uniq {i j : (Fin n)} (hi : both f u v i) (hj : both f u v j) : i = j := by
    apply Classical.byContradiction
    intro ne
    have low := mono (A := fun a => a = i ∨ a = j) (B := both f u v)
      (by rintro a (rfl | rfl) <;> assumption)
    rw [card2 ne] at low
    exact Nat.not_lt_of_ge low small
  let j : (Graph n) := fun a b => f a b ∧ ¬same u v a b
  have sj : Sym j := fun _ _ e => ⟨sf _ _ e.1,fun t => e.2 (flip t)⟩
  have erased : ¬ j u v := fun e => e.2 (.inl ⟨rfl,rfl⟩)
  obtain ⟨c,sc,hc,redOld⟩ := m.2 j sj (fun _ _ e => e.1) ⟨u,v,uv,erased⟩
  let red := ∃ i, both f u v i ∧ ¬ c v i
  let C : (Graph n) := fun a b => if same u v a b then red else c a b
  have sC : Sym C := by
    intro x y e
    by_cases h : same u v x y
    · simpa only [C,ite_eq_left h,ite_eq_left (flip h)] using e
    · have h' : ¬ same u v y x := fun t => h (flip t)
      simp only [C,ite_eq_right h,ite_eq_right h'] at e ⊢
      exact sc x y e
  have start (z : (Fin n)) (vz : f v z) (zu : f z u) : ok C u v z := by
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
  have contains (x y z : (Fin n)) (e : same u v x y) (yz : f y z) (zx : f z x) :
      ok C x y z := by
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact start z yz zx
    · exact rev sC (start z (sf _ _ zx) (sf _ _ yz))
  apply m.1
  refine ⟨C,sC,?_,?_⟩
  case refine_2 =>
    intro e he hw
    obtain ⟨h1,h2⟩ := extu e he
    have ne : ¬ same u v e.1 e.2 := by simp [same,h1,h2]
    simpa [C,ne] using redOld e he ⟨hw,ne⟩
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


variable {U : SetV n}

private theorem firstEnd {x y : Fin n} (m : (x,y) ∈ P) : endpoint P x :=
  ⟨y,Or.inl m⟩

private theorem nextEnd {x y : Fin n} (m : (x,y) ∈ P) : endpoint P y :=
  ⟨x,Or.inr m⟩

private theorem ordOut {x : Fin n} (hx : ¬ endpoint P x) : outside P x := by
  rintro ⟨a,b⟩ he
  exact ⟨fun h => hx (h ▸ firstEnd he),fun h => hx (h ▸ nextEnd he)⟩


private theorem lowDegree (sf : Sym f) (iffree : Irr f) (kf : K4Free f)
    {x : Fin n} (fo : Pure.Forced f (f x)) : 8 ≤ card (f x) := by
  apply Nat.le_of_not_gt
  intro small
  have tri : ∀ a b c, f x a → f x b → f x c → f a b → f b c → f c a → False :=
    fun a b c xa xb xc ab bc ca => kf x a b c xa xb xc ab (sf _ _ ca) bc
  exact Pure.contradiction (E:=f) (s:=f x) sf iffree tri (linkBound (by omega)) fo

/-- An independent class of a forced link misses two different edges.
For the class of common neighbours the other class contains the other
endpoint and at least three further vertices. -/
private theorem fourMore (sf : Sym f) (iffree : Irr f) (kf : K4Free f)
    {x y : Fin n} (fo : Pure.Forced f (f x)) (xy : f x y) :
    co f x y + 4 ≤ card (f x) := by
  have ind : Pure.Independent f (f x) (f y) :=
    fun a b xa xb ya yb ab => kf x y a b xy xa xb ya yb ab
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,cd,ca,cb⟩ := fo (f y) ind
  have ya : y ≠ a := by rintro rfl; exact hb.2 ab
  have yb : y ≠ b := by rintro rfl; exact ha.2 (sf _ _ ab)
  have yc : y ≠ c := by rintro rfl; exact hd.2 cd
  have nab : a ≠ b := by rintro rfl; exact iffree _ ab
  have q := mono (A:=fun u => u=y ∨ u=a ∨ u=b ∨ u=c)
    (B:=fun u => f x u ∧ ¬f y u) (by
      rintro u (rfl|rfl|rfl|rfl)
      · exact ⟨xy,iffree _⟩
      · exact ha
      · exact hb
      · exact hc)
  rw [card4 ya yb yc nab ca.symm cb.symm] at q
  have count := diff_eq (f x) (f y)
  unfold co both
  omega

private theorem pairExists (sf : Sym f) (inc : ∀ x y, f x y → g x y) (kf : K4Free f)
    (few : card (endpoint P) ≤ 8) (labels : Labels3 g P)
    (low : ∀ x, ord f P x → 8 ≤ card (f x)) (no : ¬ coloured P f) :
    ∃ x y, f x y ∧ ¬endpoint P x ∧ ¬endpoint P y := by
  apply Classical.byContradiction
  intro bad
  apply no
  by_cases some : ∃ v, ord f P v
  · obtain ⟨v,hv⟩ := some
    have incl : sub (f v) (endpoint P) := by
      intro i vi
      exact Classical.byContradiction fun h => bad ⟨v,i,vi,hv.2,h⟩
    have big := low v hv
    have lim := mono incl
    have eq := sub_eq incl (by omega)
    let c : Graph n := fun i j => endpoint P i ∧ endpoint P j
    refine ⟨c,fun _ _ h => And.symm h,?_,?_⟩
    · intro a b d ab bd da
      constructor
      · rintro ⟨hab,hbd,_⟩
        exact kf v a b d (eq a hab.1) (eq b hab.2) (eq d hbd.2) ab (sf _ _ da) bd
      · rintro ⟨nab,nbd,nda⟩
        by_cases ha : endpoint P a
        · have hb : ¬ endpoint P b := fun h => nab ⟨ha,h⟩
          exact bad ⟨b,d,bd,hb,fun h => nda ⟨h,ha⟩⟩
        · have hb : endpoint P b := Classical.byContradiction fun h => bad ⟨a,b,ab,ha,h⟩
          exact bad ⟨d,a,da,fun h => nbd ⟨hb,h⟩,ha⟩
    · rintro ⟨a,b⟩ mem _
      exact ⟨firstEnd mem,nextEnd mem⟩
  · obtain ⟨c,⟨sc,good⟩,red⟩ := labels
    have ep : ∀ x y, f x y → endpoint P x := by
      intro x y xy
      exact Classical.byContradiction fun h => some ⟨x,⟨y,xy⟩,h⟩
    refine ⟨c,sc,?_,?_⟩
    · intro x y z xy yz zx
      exact good _ _ _ (ep _ _ xy) (ep _ _ yz) (ep _ _ zx)
        (inc _ _ xy) (inc _ _ yz) (inc _ _ zx)
    · rintro ⟨a,b⟩ mem _
      exact red a b mem


private def side (f : Graph n) (x y : Fin n) : SetV n := fun i => f x i ∧ i ≠ y
private def pool (g f : Graph n) (x y : Fin n) : SetV n := fun i => side f x y i ∧ ¬g y i

private theorem sideCount {x y : Fin n} (xy : f x y) :
    card (side f x y) + 1 = card (f x) := by
  have eq := diff_eq (f x) (fun i => i=y)
  have cut : card (fun i => f x i ∧ i = y) = 1 := by
    rw [ceq (B:=fun i => i=y) (fun _ => ⟨fun h => h.2, by rintro rfl; exact ⟨xy,rfl⟩⟩)]
    exact single y
  rw [cut] at eq
  exact eq

private theorem sideProp {x y : Fin n} (inc : ∀ i j, f i j → U i ∧ U j ∧ g i j)
    (cd : ∀ i, f x i → 2 ≤ co f x i) :
    ∀ i, pool g f x y i → U i ∧ g x i ∧ i ≠ y ∧ ¬g y i ∧ ¬lone g x i := by
  rintro i ⟨⟨xi,ny⟩,yi⟩
  have e := inc _ _ xi
  refine ⟨e.2.1,e.2.2,ny,yi,?_⟩
  intro l
  have d := cd i xi
  obtain ⟨a,xa,ia⟩ := of_pos (A:=both f x i) (by unfold co at d; omega)
  exact l.2 ⟨a,(inc _ _ xa).2.2,(inc _ _ ia).2.2⟩

private theorem poolData {x y : Fin n} (sg : Sym g) (k4 : K4Free g)
    (inc : ∀ i j, f i j → U i ∧ U j ∧ g i j)
    (xy : f x y) (low : 8 ≤ card (f x)) :
    Pool g (pool g f x y) (card (commonU g U x y)) := by
  constructor
  · intro a b d ha hb hd ab bd da
    exact k4 x a b d (inc _ _ ha.1.1).2.2 (inc _ _ hb.1.1).2.2
      (inc _ _ hd.1.1).2.2 ab (sg _ _ da) bd
  · have cover : sub (side f x y) (fun i => pool g f x y i ∨ commonU g U x y i) := by
      intro i hi
      by_cases yi : g y i
      · have hx := inc _ _ hi.1
        exact .inr ⟨hx.2.1,hx.2.2,yi⟩
      exact .inl ⟨hi,yi⟩
    have d := Nat.le_trans (mono cover) (union_le _ _)
    have h := sideCount xy
    omega

private theorem poolSum {x y : Fin n} (sf : Sym f)
    (inc : ∀ i j, f i j → U i ∧ U j ∧ g i j)
    (xy : f x y) (lx : 8 ≤ card (f x)) (dy : co f y x + 4 ≤ card (f y)) :
    10 ≤ card (commonU g U x y) + card (pool g f x y) + card (pool g f y x) := by
  let A := side f x y
  let B := side f y x
  let C := commonU g U x y
  let X := pool g f x y
  let Y := pool g f y x
  have coverage : sub (fun i => A i ∨ B i) (fun i => (C i ∨ X i) ∨ Y i) := by
    rintro i (hi|hi)
    · by_cases yi : g y i
      · have hx := inc _ _ hi.1
        exact .inl (.inl ⟨hx.2.1,hx.2.2,yi⟩)
      exact .inl (.inr ⟨hi,yi⟩)
    · by_cases xi : g x i
      · have hy := inc _ _ hi.1
        exact .inl (.inl ⟨hy.2.1,xi,hy.2.2⟩)
      exact .inr ⟨hi,xi⟩
  have upper := Nat.le_trans (mono coverage) (union_le _ _)
  have upper' := union_le C X
  have bound : card (fun i => A i ∧ B i) ≤ co f x y :=
    mono (B:=both f x y) (fun _ e => ⟨e.1.1,e.2.1⟩)
  have count := union_eq A B
  have ax : card A + 1 = card (f x) := sideCount xy
  have by' : card B + 1 = card (f y) := sideCount (sf _ _ xy)
  rw [co_sym f y x] at dy
  change 10 ≤ card C + card X + card Y
  omega

end PC
open PC

/-- If the free-set objective fails, projection and edge minimality
produce an ordinary pair whose two external pools meet both size bounds. -/
theorem extractPair {n r t : Nat} {g : Graph n} {U : SetV n} {P : Marks n}
    (sg : Sym g) (ig : Irr g) (k4 : K4Free g)
    (valid : ∀ a b, (a,b) ∈ P → U a ∧ U b ∧ g a b)
    (ends : card (endpoint P) ≤ 8) (lab : Labels3 g P)
    (ram : Guarantee r t) (size : r ≤ card U) (fail : ¬wins g U P t) :
    ∃ x y X Y c, PairData g U P x y X Y c := by
  let j : Graph n := fun a b => U a ∧ U b ∧ g a b
  have sj : Sym j := fun _ _ e => ⟨e.2.1,e.1,sg _ _ e.2.2⟩
  have obstruct : ¬coloured P j := by
    rintro ⟨c,sc,hc,redOld⟩
    apply fail
    apply projectedWin (onSubset ram) size sg ig (fun a b m => (valid a b m).2.2) (c:=c)
    · exact ⟨sc,fun a b d ua ub ud ab bd da =>
        hc _ _ _ ⟨ua,ub,ab⟩ ⟨ub,ud,bd⟩ ⟨ud,ua,da⟩⟩
    · exact fun a b m => redOld (a,b) m (valid _ _ m)
  obtain ⟨f,sf,inc,m⟩ := PC.extract (coloured P) sj obstruct
  have incl : ∀ i z, f i z → g i z := fun i z e => (inc i z e).2.2
  have fi : Irr f := fun i e => ig i (incl i i e)
  have fk : K4Free f := fun a b c d ab ac ad bc bd cd =>
    k4 a b c d (incl _ _ ab) (incl _ _ ac) (incl _ _ ad)
      (incl _ _ bc) (incl _ _ bd) (incl _ _ cd)
  have forced : ∀ i, ord f P i → Pure.Forced f (f i) :=
    fun i hi => forceAt sf fi m i hi.1 (ordOut hi.2)
  have low : ∀ i, ord f P i → 8 ≤ card (f i) :=
    fun i hi => lowDegree sf fi fk (forced i hi)
  obtain ⟨x,y,xy,ex,ey⟩ := pairExists sf incl fk ends lab low m.1
  have yx := sf _ _ xy
  have ox : ord f P x := ⟨⟨y,xy⟩,ex⟩
  have oy : ord f P y := ⟨⟨x,yx⟩,ey⟩
  have cd (i z : Fin n) (hi : ord f P i) (e : f i z) : 2 ≤ co f i z :=
    min_codegree sf fi m i z e (ordOut hi.2)
  have deg (i : Fin n) (hi : ord f P i) : 8 ≤ card (nb g U i) :=
    Nat.le_trans (low i hi) (mono (fun z hz => (inc i z hz).2))
  have gxy := inc _ _ xy
  have common : co f x y ≤ card (commonU g U x y) :=
    mono (A:=both f x y) (fun i hi =>
      ⟨(inc _ _ hi.1).2.1,incl _ _ hi.1,incl _ _ hi.2⟩)
  refine ⟨x,y,pool g f x y,pool g f y x,card (commonU g U x y),
    gxy.1,gxy.2.1,ex,ey,gxy.2.2,deg x ox,deg y oy,rfl,
    Nat.le_trans (cd x y ox xy) common,
    sideProp inc (fun i => cd x i ox),sideProp inc (fun i => cd y i oy),
    poolData sg k4 inc xy (low x ox),?_,?_⟩
  · have eq : card (commonU g U x y) = card (commonU g U y x) :=
      ceq (fun _ => and_congr_right (fun _ => and_comm))
    rw [eq]
    exact poolData sg k4 inc yx (low y oy)
  · exact poolSum sf inc xy (low x ox) (fourMore sf fi fk (forced y oy) yx)

end Th14.Stage71
