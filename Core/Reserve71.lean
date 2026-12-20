module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.CoverTypes

@[expose] public section

namespace Th14.Stage71
variable {n t c p q : Nat} {g : Graph n} {U X Y R A B : SetV n}
  {P M N : Marks n} {x y : Fin n}

def AllIn (g : Graph n) (U : SetV n) (P : Marks n) :=
  ∀ a b, (a,b) ∈ P → U a ∧ U b ∧ g a b

def misses (g : Graph n) (x y : Fin n) (a b : Fin n) :=
  ¬ (g x a ∧ g x b) ∧ ¬ (g y a ∧ g y b)

noncomputable def extras (g : Graph n) (x y : Fin n) (P : Marks n) : Marks n := by
  classical
  exact P.filter fun a => decide (misses g x y a.1 a.2)

theorem exmem {a b : Fin n} :
    (a,b) ∈ extras g x y P ↔ (a,b) ∈ P ∧ misses g x y a b := by
  classical
  simp [extras]

theorem extralen (k4 : K4Free g) (xy : g x y) (ok : AllIn g U P) :
    (extras g x y P).length + hits g P x + hits g P y = P.length := by
  classical
  induction P with
  | nil => simp [extras,hits]
  | cons ab P ih =>
    obtain ⟨a,b⟩ := ab
    have e := (ok a b (by simp)).2.2
    specialize ih (fun i j m => ok i j (List.mem_cons_of_mem _ m))
    by_cases i : g x a ∧ g x b <;> by_cases j : g y a ∧ g y b
    · exact (k4 x y a b xy i.1 i.2 j.1 j.2 e).elim
    all_goals
      unfold extras hits at ih ⊢
      simp only [List.filter_cons,decide_eq_true_eq,List.length_cons]
      simp only [misses,i,j,not_false_eq_true,not_true_eq_false,and_true,and_false,
        ite_false,ite_true,List.length_cons] at ih ⊢
      omega

theorem degCap (sg : Sym g) (k4 : K4Free g) (bad : ¬wins g U P t)
    (sh : shield P (nb g U x) p) : card (nb g U x) < t + p := by
  obtain ⟨D,sD,av⟩ := sh
  let W := fun i => nb g U x i ∧ ¬D i
  have sm : ¬ t ≤ card W := by
    intro ht
    refine bad ⟨W,fun _ e => e.1.1,⟨?_,?_⟩,av,ht⟩
    · intro a b ha hb e
      exact e.2 ⟨x, sg _ _ ha.1.2,sg _ _ hb.1.2⟩
    · intro a b d ha hb hd ab bd da
      exact k4 x a b d ha.1.2 hb.1.2 hd.1.2 ab (sg _ _ da) bd
  have z : card W + card (fun i => nb g U x i ∧ D i) = card (nb g U x) :=
    diff_eq _ _
  have j := mono (A:=fun i => nb g U x i ∧ D i) (B:=D) (fun _ z => z.2)
  omega

theorem shieldJoin (a : shield M R p) (b : shield N R q) : shield (M++N) R (p+q) := by
  obtain ⟨D,hD,wD⟩ := a
  obtain ⟨E,hE,wE⟩ := b
  refine ⟨fun i => D i ∨ E i, Nat.le_trans (union_le D E) (Nat.add_le_add hD hE),?_⟩
  intro i j ij hi hj
  rcases List.mem_append.mp ij with m|m
  · exact wD i j m ⟨hi.1, fun h => hi.2 (.inl h)⟩ ⟨hj.1, fun h => hj.2 (.inl h)⟩
  · exact wE i j m ⟨hi.1, fun h => hi.2 (.inr h)⟩ ⟨hj.1, fun h => hj.2 (.inr h)⟩

theorem hitsJoin (g : Graph n) (M N : Marks n) (x : Fin n) :
    hits g (M++N) x = hits g M x + hits g N x := by
  classical
  simp [hits,List.filter_append]

theorem liveMem {a b : Fin n} : (a,b) ∈ live P R ↔ (a,b) ∈ P ∧ R a ∧ R b := by
  classical
  simp [live]

theorem liveLen (P : Marks n) (R : SetV n) : (live P R).length ≤ P.length := by
  unfold live
  exact List.length_filter_le _ _

theorem shrinkBlock (a : Block g A M) (R : SetV n) :
    Block g (fun i => A i ∧ R i) (live M R) := by
  refine ⟨Nat.le_trans (mono (fun _ h => h.1)) a.small,?_,?_,?_⟩
  · exact fun i j k hi hj hk => a.tf i j k hi.1 hj.1 hk.1
  · intro i j m
    obtain ⟨m,ri,rj⟩ := liveMem.mp m
    obtain ⟨ai,aj,e⟩ := a.valid _ _ m
    exact ⟨⟨ai,ri⟩,⟨aj,rj⟩,e⟩
  · intro i j hi hj e
    rcases a.full _ _ hi.1 hj.1 e with ij|ji
    · exact .inl (liveMem.mpr ⟨ij,hi.2,hj.2⟩)
    · exact .inr (liveMem.mpr ⟨ji,hj.2,hi.2⟩)

theorem avoidMarked {i j : Fin n} (a : avoids M R) (ij : marked M i j) (ri : R i) (rj : R j) :
    False := ij.elim (fun h => a _ _ h ri rj) (fun h => a _ _ h rj ri)

theorem splitAv (h : avoids (M++N) R) : avoids M R ∧ avoids N R :=
  ⟨fun i j m => h i j (List.mem_append.mpr (.inl m)),fun i j m => h i j (List.mem_append.mpr (.inr m))⟩

theorem avLive {T : SetV n} (s : sub T R) (a : avoids (live P R) T) : avoids P T :=
  fun i j m hi hj => a i j (liveMem.mpr ⟨m,s _ hi,s _ hj⟩) hi hj

private theorem mpfull (h : sub X U) :
    card (fun a => U a ∧ ¬ X a) + card X = card U := by
  have t := diff_eq U X
  rw [ceq (A:=fun i => U i ∧ X i) (B:=X)
    (fun i => ⟨fun p => p.2, fun p => ⟨h i p,p⟩⟩)] at t
  exact t

private theorem mpDelete (R : SetV n) (a : Fin n) :
    card R ≤ card (fun x => R x ∧ ¬x=a) + 1 := by
  have t := diff_eq R (fun x => x=a)
  have l := mono (A:=fun x => R x ∧ x=a) (B:=fun x => x=a) (fun _ q => q.2)
  rw [single] at l
  omega

theorem mpTrim (P : Marks n) (R : SetV n) :
    ∃ T, sub T R ∧ avoids P T ∧ card R ≤ card T + (live P R).length ∧
      ∀ v, R v → ¬endpoint P v → T v := by
  classical
  induction P with
  | nil => exact ⟨R,fun _ e => e,by simp [avoids],by simp [live], fun _ e _ => e⟩
  | cons ab P ih =>
    obtain ⟨a,b⟩ := ab
    obtain ⟨T,ts,ta,tc,tp⟩ := ih
    have ep (v) (hn : ¬ endpoint ((a,b)::P) v) : ¬ endpoint P v := by
      rintro ⟨u,vu|uv⟩
      · exact hn ⟨u,Or.inl (List.mem_cons_of_mem _ vu)⟩
      · exact hn ⟨u,Or.inr (List.mem_cons_of_mem _ uv)⟩
    by_cases hab : R a ∧ R b
    · refine ⟨fun x => T x ∧ ¬x=a,fun _ e => ts _ e.1,?_,?_,?_⟩
      · intro x y he hx hy
        rcases List.mem_cons.mp he with h|h
        · exact hx.2 (Prod.mk.inj h).1
        · exact ta x y h hx.1 hy.1
      · have d := mpDelete T a
        simp [live,hab.1,hab.2] at tc ⊢
        omega
      · intro v hv hn
        refine ⟨tp v hv (ep v hn),?_⟩
        rintro rfl
        exact hn ⟨b,Or.inl (by simp)⟩
    · refine ⟨T,ts,?_,?_,fun v hv hn => tp v hv (ep v hn)⟩
      · intro x y he hx hy
        rcases List.mem_cons.mp he with h|h
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          exact hab ⟨ts _ hx,ts _ hy⟩
        · exact ta x y h hx hy
      · simpa [live,hab] using tc

private theorem mpInsert (sg : Sym g) (ig : Irr g)
    (ok : free g R) (nn : ∀ a, R a → ¬ lone g x a)
    (ii : indep g (fun a => R a ∧ g x a)) : free g (fun a => a=x ∨ R a) := by
  constructor
  · rintro a b (rfl|ha) (rfl|hb) e
    · exact ig _ e.1
    · exact nn _ hb e
    · exact nn _ ha ⟨sg _ _ e.1,fun t => e.2 (by
        obtain ⟨c,u,v⟩ := t
        exact ⟨c,v,u⟩)⟩
    · exact ok.1 _ _ ha hb e
  · rintro a b c (rfl|ha) (rfl|hb) (rfl|hc) ab bc ca
    · exact ig _ ab
    · exact ig _ ab
    · exact ig _ ca
    · exact ii _ _ ⟨hb,ab⟩ ⟨hc,sg _ _ ca⟩ bc
    · exact ig _ bc
    · exact ii _ _ ⟨hc,bc⟩ ⟨ha,sg _ _ ab⟩ ca
    · exact ii _ _ ⟨ha,ca⟩ ⟨hb,sg _ _ bc⟩ ab
    · exact ok.2 _ _ _ ha hb hc ab bc ca


theorem reservePair (sg : Sym g) (ig : Irr g) (valid : AllIn g U P)
    (d : PairData g U P x y X Y c) (ax : sub A X) (byy : sub B Y)
    (ma : Block g A M) (mb : Block g B N) :
    ∃ R : SetV n, sub R U ∧ sub A R ∧ sub B R ∧
      card R + card (nb g U x) + card (nb g U y) = card U + c + card A + card B ∧
      (∀ T, sub T R → free g T → avoids M T → avoids N T → avoids (extras g x y P) T →
        t ≤ card T → wins g U P (t+2)) := by
  let L : SetV n := fun i => nb g U x i ∧ ¬A i
  let D : SetV n := fun i => nb g U y i ∧ ¬B i
  let R : SetV n := fun i => U i ∧ ¬(L i ∨ D i)
  have l (i) (hi : A i) := d.left i (ax _ hi)
  have r (i) (hi : B i) := d.right i (byy _ hi)
  have su : sub R U := fun _ h => h.1
  have rx (i) (ri : R i) (xi : g x i) : A i :=
    Classical.byContradiction fun h => ri.2 (.inl ⟨⟨ri.1,xi⟩,h⟩)
  have ry (i) (ri : R i) (yi : g y i) : B i :=
    Classical.byContradiction fun h => ri.2 (.inr ⟨⟨ri.1,yi⟩,h⟩)
  refine ⟨R,su,?_,?_,?_,?_⟩
  · exact fun i hi => ⟨(l i hi).1,fun e => e.elim (fun u => u.2 hi)
        (fun v => (l i hi).2.2.2.1 v.1.2)⟩
  · exact fun i hi => ⟨(r i hi).1,fun e => e.elim (fun u => (r i hi).2.2.2.1 u.1.2)
        (fun v => v.2 hi)⟩
  · have total : card R + card (fun i => L i ∨ D i) = card U :=
      mpfull (fun _ h => h.elim (fun h => h.1.1) (fun h => h.1.1))
    have ld : card L + card A = card (nb g U x) := mpfull (fun i e => ⟨(l i e).1,(l i e).2.1⟩)
    have dd : card D + card B = card (nb g U y) := mpfull (fun i e => ⟨(r i e).1,(r i e).2.1⟩)
    have sh : card (fun i => L i ∧ D i) = c := by
      rw [d.code]
      apply ceq
      intro i
      exact ⟨fun e => ⟨e.1.1.1,e.1.1.2,e.2.1.2⟩,fun e =>
          ⟨⟨⟨e.1,e.2.1⟩,fun a => (l i a).2.2.2.1 e.2.2⟩,
           ⟨⟨e.1,e.2.2⟩,fun b => (r i b).2.2.2.1 e.2.1⟩⟩⟩
    have j := union_eq L D
    omega
  · intro T st fr avM avN avE num
    have nx : ¬T x := fun tx => (r _ (ry _ (st _ tx) (sg _ _ d.xy))).2.2.1 rfl
    have ny : ¬T y := fun ty => (l _ (rx _ (st _ ty) d.xy)).2.2.1 rfl
    have ne : x ≠ y := fun e => ig y (e ▸ d.xy)
    have ix : indep g (fun i => T i ∧ g x i) := by
      intro i j hi hj e
      exact avoidMarked avM (ma.full i j (rx _ (st _ hi.1) hi.2) (rx _ (st _ hj.1) hj.2) e) hi.1 hj.1
    have iy : indep g (fun i => T i ∧ g y i) := by
      intro i j hi hj e
      exact avoidMarked avN (mb.full i j (ry _ (st _ hi.1) hi.2) (ry _ (st _ hj.1) hj.2) e) hi.1 hj.1
    have fy : free g (fun i => i=y ∨ T i) :=
      mpInsert sg ig fr (fun i hi e => (r _ (ry _ (st _ hi) e.1)).2.2.2.2 e) iy
    have fx : free g (fun i => i=x ∨ i=y ∨ T i) := by
      refine mpInsert sg ig fy ?_ ?_
      · rintro a (rfl|ha) e
        · have lo := d.low
          rw [d.code] at lo
          obtain ⟨w,_,u,v⟩ := of_pos (A:=commonU g U x a) (by omega)
          exact e.2 ⟨w,u,v⟩
        · exact (l _ (rx _ (st _ ha) e.1)).2.2.2.2 e
      · rintro a b ⟨rfl|ha,ea⟩ ⟨rfl|hb,eb⟩ e
        · exact ig _ e
        · exact (l _ (rx _ (st _ hb) eb)).2.2.2.1 e
        · exact (l _ (rx _ (st _ ha) ea)).2.2.2.1 (sg _ _ e)
        · exact ix _ _ ⟨ha,ea⟩ ⟨hb,eb⟩ e
    refine ⟨_,?_,fx,?_,?_⟩
    · rintro i (rfl|rfl|hi)
      · exact d.ux
      · exact d.uy
      · exact su i (st i hi)
    · intro i j e hi hj
      rcases hi with rfl|rfl|hi
      · exact d.ex ⟨j,.inl e⟩
      · exact d.ey ⟨j,.inl e⟩
      rcases hj with rfl|rfl|hj
      · exact d.ex ⟨i,.inr e⟩
      · exact d.ey ⟨i,.inr e⟩
      exact avE i j (exmem.mpr ⟨e,fun z => ix i j ⟨hi,z.1⟩ ⟨hj,z.2⟩ (valid _ _ e).2.2,
        fun z => iy i j ⟨hi,z.1⟩ ⟨hj,z.2⟩ (valid _ _ e).2.2⟩) hi hj
    · rw [insert_eq x (fun a => a=y ∨ T a) (by simp [ne,nx]),insert_eq y T ny]
      omega

end Th14.Stage71
