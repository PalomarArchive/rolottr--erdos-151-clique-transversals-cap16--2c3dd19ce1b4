module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.CoverTypes

@[expose] public section

/-!
Bipartition and local covering bounds for the marked blocks on at most
four vertices. A single block contributes at most two to the sum of
the two covers at adjacent centres.
-/

namespace Th14.Stage71
namespace BlockAux
variable {n : Nat} {g : Graph n} {U A : SetV n} {M : Marks n} {x y : Fin n}

/-- If a block vertex sees at least two others, its neighbours form
one part. The other part has size at most two and contains that vertex.
Otherwise the block is a matching plus isolated vertices. -/
private theorem bipart (sg : Sym g) (ig : Irr g) (bl : Block g A M) :
    ∃ L : SetV n, ∀ i j, A i → A j → g i j → (L i ↔ ¬ L j) := by
  by_cases high : ∃ v, A v ∧ 2 ≤ card (nb g A v)
  · obtain ⟨v,av,degree⟩ := high
    refine ⟨g v,?_⟩
    intro i j ai aj ij
    refine ⟨fun vi vj => bl.tf v i j av ai aj vi ij (sg _ _ vj),?_⟩
    intro nj
    apply Classical.byContradiction
    intro ni
    have vi : v ≠ i := by rintro rfl; exact nj ij
    have vj : v ≠ j := by rintro rfl; exact ni (sg _ _ ij)
    have ne : i ≠ j := by rintro rfl; exact ig _ ij
    have q := mono (A:=fun u => u=v ∨ u=i ∨ u=j) (B:=fun u => A u ∧ ¬g v u) (by
      rintro u (rfl|rfl|rfl)
      · exact ⟨av,ig _⟩
      · exact ⟨ai,ni⟩
      · exact ⟨aj,nj⟩)
    rw [card3 vi vj ne] at q
    have bound := bl.small
    have count := diff_eq A (g v)
    unfold nb at degree
    omega
  · have unique (v a b : Fin n) (av : A v) (aa : A a) (ab : A b) (va : g v a) (vb : g v b) :
        a = b := by
      apply Classical.byContradiction
      intro ne
      apply high
      refine ⟨v,av,?_⟩
      have q := mono (A:=fun u => u=a ∨ u=b) (B:=nb g A v) (by
        rintro u (rfl|rfl)
        · exact ⟨aa,va⟩
        · exact ⟨ab,vb⟩)
      rwa [card2 ne] at q
    refine ⟨fun i => ∃ j, A j ∧ g i j ∧ i.val < j.val,?_⟩
    intro i j ai aj ij
    constructor
    · rintro ⟨u,au,iu,lt⟩ ⟨v,av,jv,gt⟩
      have uj := unique i u j ai au aj iu ij
      have vi := unique j v i aj av ai jv (sg _ _ ij)
      omega
    · intro h
      have ne : i ≠ j := by rintro rfl; exact ig _ ij
      have nlt : ¬ j.val < i.val := fun hj => h ⟨i,ai,sg _ _ ij,hj⟩
      exact ⟨j,aj,ij,by omega⟩

private theorem poolShield (sg : Sym g) (ig : Irr g) (bl : Block g A M) (R : SetV n) :
    ∃ p, shield M R p ∧ 2*p ≤ card (fun i => R i ∧ A i) := by
  obtain ⟨L,ok⟩ := bipart sg ig bl
  let S : SetV n := fun i => R i ∧ A i
  let E : SetV n := fun i => S i ∧ L i
  let F : SetV n := fun i => S i ∧ ¬L i
  have count : card F + card E = card S := diff_eq S L
  change ∃ p, shield M R p ∧ 2*p ≤ card S
  by_cases le : card E ≤ card F
  · refine ⟨card E,⟨E,Nat.le_refl _,?_⟩,by omega⟩
    rintro i j h ⟨ri,ni⟩ ⟨rj,nj⟩
    obtain ⟨ai,aj,ij⟩ := bl.valid i j h
    exact ni ⟨⟨ri,ai⟩,(ok i j ai aj ij).mpr (fun lj => nj ⟨⟨rj,aj⟩,lj⟩)⟩
  · refine ⟨card F,⟨F,Nat.le_refl _,?_⟩,by omega⟩
    rintro i j h ⟨ri,ni⟩ ⟨rj,nj⟩
    obtain ⟨ai,aj,ij⟩ := bl.valid i j h
    have li := Classical.byContradiction (p:=L i) (fun u => ni ⟨⟨ri,ai⟩,u⟩)
    exact nj ⟨⟨rj,aj⟩,(ok i j ai aj ij).mp li⟩

private theorem untouched (k4 : K4Free g) (bl : Block g A M) (xy : g x y)
    (all : sub A (g x)) : shield M (nb g U y) 0 := by
  refine ⟨fun _ => False,by simp [card],?_⟩
  rintro i j h ⟨⟨_,yi⟩,_⟩ ⟨⟨_,yj⟩,_⟩
  obtain ⟨ai,aj,ij⟩ := bl.valid i j h
  exact k4 x y i j xy (all i ai) (all j aj) yi yj ij

private theorem round (bl : Block g A M) (x : Fin n)
    (p : Nat) (sz : 2*p ≤ card (fun i => nb g U x i ∧ A i)) :
    p ≤ 2 ∧ (2 ≤ p → sub A (g x)) := by
  have q : sub (fun i => nb g U x i ∧ A i) A := fun _ h => h.2
  have up := mono q
  have cap := bl.small
  refine ⟨by omega,?_⟩
  intro hi i ai
  exact (sub_eq q (by omega) i ai).1.2

end BlockAux
open BlockAux

/-- Two disjoint blocks are labelled by consecutive pairs of colours
in a red pentagon. Edges between the two blocks impose no restriction
because their sets of labels are disjoint. -/
theorem blockLabels {n : Nat} {g : Graph n} {A B : SetV n} {M N : Marks n}
    (sg : Sym g) (ig : Irr g) (a : Block g A M) (b : Block g B N)
    (dis : ∀ i, A i → B i → False) : Labels3 g (M++N) := by
  classical
  obtain ⟨L,hL⟩ := bipart sg ig a
  obtain ⟨K,hK⟩ := bipart sg ig b
  let C : Fin n → Fin 5 := fun i =>
    if A i then (if L i then 0 else 1) else (if K i then 2 else 3)
  have ca (i : Fin n) (ai : A i) : C i = if L i then 0 else 1 := by simp [C,ai]
  have cb (i : Fin n) (bi : B i) : C i = if K i then 2 else 3 := by
    have na : ¬A i := fun ai => dis i ai bi
    simp [C,na]
  have ra (i j : Fin n) (ai : A i) (aj : A j) (ij : g i j) :
      C i ≠ C j ∧ Labels.red (C i) (C j) := by
    rw [ca i ai,ca j aj,hL i j ai aj ij]
    by_cases h : L j <;> simp only [h,not_true_eq_false,not_false_eq_true,
      ite_true,ite_false] <;> decide
  have rb (i j : Fin n) (bi : B i) (bj : B j) (ij : g i j) :
      C i ≠ C j ∧ Labels.red (C i) (C j) := by
    rw [cb i bi,cb j bj,hK i j bi bj ij]
    by_cases h : K j <;> simp only [h,not_true_eq_false,not_false_eq_true,
      ite_true,ite_false] <;> decide
  have diff (i j : Fin n) (ai : A i) (bj : B j) : C i ≠ C j := by
    rw [ca i ai,cb j bj]
    split <;> split <;> decide
  have cl (i : Fin n) (e : endpoint (M ++ N) i) : A i ∨ B i := by
    rcases e with ⟨j,ij|ji⟩
    · rcases List.mem_append.mp ij with h|h
      · exact .inl (a.valid _ _ h).1
      · exact .inr (b.valid _ _ h).1
    · rcases List.mem_append.mp ji with h|h
      · exact .inl (a.valid _ _ h).2.1
      · exact .inr (b.valid _ _ h).2.1
  refine ⟨Labels.pull C,Labels.color ?_,?_⟩
  · intro i j ei ej ij
    rcases cl _ ei with ai|bi <;> rcases cl _ ej with aj|bj
    · exact (ra _ _ ai aj ij).1
    · exact diff _ _ ai bj
    · exact (diff _ _ aj bi).symm
    · exact (rb _ _ bi bj ij).1
  · intro i j m
    rcases List.mem_append.mp m with h|h
    · obtain ⟨ai,aj,ij⟩ := a.valid i j h
      exact (ra i j ai aj ij).2
    · obtain ⟨bi,bj,ij⟩ := b.valid i j h
      exact (rb i j bi bj ij).2

/-- A direct cover with one chosen endpoint per complete mark.
There is no requirement that the block be induced or the list distinct. -/
theorem hitsShield {n : Nat} (g : Graph n) (U : SetV n) (M : Marks n) (x : Fin n) :
    shield M (nb g U x) (hits g M x) := by
  classical
  induction M with
  | nil => exact ⟨fun _ => False,by simp [card,hits],by simp [avoids]⟩
  | cons e l ih =>
    obtain ⟨D,sz,av⟩ := ih
    by_cases h : g x e.1 ∧ g x e.2
    · refine ⟨fun i => i=e.1 ∨ D i,?_,?_⟩
      · have u := union_le (fun i => i=e.1) D
        rw [single] at u
        unfold hits at sz ⊢
        simp only [List.filter_cons,decide_eq_true_eq,ite_eq_left h,List.length_cons]
        omega
      · rintro a b m ⟨na,da⟩ ⟨nb',db⟩
        rcases List.mem_cons.mp m with eq|m
        · exact da (.inl (congrArg Prod.fst eq))
        · exact av _ _ m ⟨na,fun k => da (.inr k)⟩ ⟨nb',fun k => db (.inr k)⟩
    · refine ⟨D,?_,?_⟩
      · simpa [hits,h] using sz
      · intro a b m ha hb
        rcases List.mem_cons.mp m with eq|m
        · subst e
          exact h ⟨ha.1.2,hb.1.2⟩
        · exact av a b m ha hb

/-- Two covers at adjacent centres have total cost at most two. If
one costs two, that centre sees the entire block, so the other centre
sees no complete mark by the K4 restriction. -/
theorem blockShield {n : Nat} {g : Graph n} {U A : SetV n} {M : Marks n}
    {x y : Fin n} (sg : Sym g) (ig : Irr g) (k4 : K4Free g) (bl : Block g A M)
    (xy : g x y) :
    ∃ p q : Nat, shield M (nb g U x) p ∧ shield M (nb g U y) q ∧
      p ≤ hits g M x ∧ q ≤ hits g M y ∧ p+q ≤ 2 := by
  obtain ⟨p,hp,sp⟩ := poolShield sg ig bl (nb g U x)
  obtain ⟨q,hq,sq⟩ := poolShield sg ig bl (nb g U y)
  obtain ⟨pp,px⟩ := BlockAux.round bl x p sp
  obtain ⟨qq,qy⟩ := BlockAux.round bl y q sq
  have adj (z : Fin n) (k : Nat) (h : shield M (nb g U z) k) :
      shield M (nb g U z) (min k (hits g M z)) := by
    by_cases le : k ≤ hits g M z
    · rwa [Nat.min_eq_left le]
    · rw [Nat.min_eq_right (by omega)]
      exact hitsShield g U M z
  by_cases lp : 2 ≤ p
  · exact ⟨_,0,adj x p hp,untouched k4 bl xy (px lp),Nat.min_le_right _ _,Nat.zero_le _,by omega⟩
  by_cases lq : 2 ≤ q
  · exact ⟨0,_,untouched k4 bl (sg _ _ xy) (qy lq),adj y q hq,Nat.zero_le _,Nat.min_le_right _ _,by omega⟩
  exact ⟨_,_,adj x p hp,adj y q hq,Nat.min_le_right _ _,Nat.min_le_right _ _,by omega⟩

end Th14.Stage71
