module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Adapt71Base

@[expose] public section

namespace Th14.Stage71
namespace Adapt
variable {n : Nat}
local notation "V" => Fin n
variable {g : Graph n} {P Q R : SetV n}

private theorem pathEncoding (sg : Sym g) (ig : Irr g) (path : Path4 g P) :
    ∃ M : Marks n, M.length ≤ 3 ∧ card P ≤ 4 ∧
      (∀ i j, part g P i j → marked M i j) ∧
      ∃ L : V → Fin 5, (∀ i, L i = 2 ∨ L i = 3) ∧
      (∀ i j, part g P i j → Labels.red (L i) (L j) ∧ L i ≠ L j) := by
  obtain ⟨a,b,c,d,eq,ab,ac,ad,bc,bd,cd,_,_,_,nac,nad,nbd⟩ := path
  subst P
  let L : V → Fin 5 := fun i => if i = a ∨ i = c then 2 else 3
  have edges (i j : V) (w : part g (fun t => t=a ∨ t=b ∨ t=c ∨ t=d) i j) :
      pairEq a b i j ∨ pairEq b c i j ∨ pairEq c d i j := by
    have ij := w.2.2
    have ji := sg i j ij
    have ne : i ≠ j := by rintro rfl; exact ig _ ij
    unfold part at w
    unfold pairEq
    grind (branches := 40)
  refine ⟨[(a,b),(b,c),(c,d)], by simp, Nat.le_of_eq (card4 ab ac ad bc bd cd), ?_, L, ?_, ?_⟩
  · intro i j w
    rcases edges i j w with e|e|e <;> exact pairCover (by simp) e
  · intro i; unfold L; split <;> simp
  · have ra : L a = 2 := by simp [L]
    have rb : L b = 3 := by simp [L,ab.symm,bc]
    have rc : L c = 2 := by simp [L]
    have rd : L d = 3 := by simp [L,ad.symm,cd.symm]
    intro i j w
    rcases edges i j w with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    all_goals simp only [ra,rb,rc,rd]; decide

private def outsideSet (g : Graph n) (Q R : SetV n) (i : V) : Prop :=
  ∃ j, part g Q i j ∨ part g R i j

private theorem pairOutside (sg : Sym g) (ig : Irr g) (kf : K4Free g)
    {a b c d : V} (ab : g a b) (cd : g c d)
    (cov : ∀ i j, part g Q i j ∨ part g R i j → pairEq a b i j ∨ pairEq c d i j) :
    ∃ L : V → Fin 5, Labels.Proper g (outsideSet g Q R) L ∧
      (∀ i, L i = 0 ∨ L i = 1 ∨ L i = 4) ∧
      ∀ i j, part g Q i j ∨ part g R i j → Labels.red (L i) (L j) := by
  obtain ⟨L,pr,range,h1,h2⟩ := Labels.pairs sg ig kf ab cd
  have subO : sub (outsideSet g Q R) (Labels.Four a b c d) := by
    rintro i ⟨j,h⟩
    have := cov _ _ h
    unfold Labels.Four
    unfold pairEq at this
    grind (branches := 40)
  refine ⟨L,fun i j hi hj => pr _ _ (subO i hi) (subO j hj),range,?_⟩
  intro i j e
  rcases cov _ _ e with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact h1
  · exact Labels.flip _ _ h1
  · exact h2
  · exact Labels.flip _ _ h2

private theorem exterior (sg : Sym g) (ig : Irr g) (kf : K4Free g)
    (bq : Beyond g Q P) (br : Beyond g R P) :
    ∃ M : Marks n, M.length ≤ 2 ∧ card (outsideSet g Q R) ≤ 4 ∧
      (∀ i j, part g Q i j ∨ part g R i j → marked M i j) ∧
      (∀ i j, part g Q i j ∨ part g R i j → ¬P i ∧ ¬P j) ∧
      ∃ L : V → Fin 5, Labels.Proper g (outsideSet g Q R) L ∧
      (∀ i, L i = 0 ∨ L i = 1 ∨ L i = 4) ∧
      ∀ i j, part g Q i j ∨ part g R i j → Labels.red (L i) (L j) := by
  obtain ⟨a,b,ha⟩ := bq
  obtain ⟨c,d,hc⟩ := br
  have cov (i j : V) (h : part g Q i j ∨ part g R i j) :
      (pairEq a b i j ∨ pairEq c d i j) ∧ ¬P i ∧ ¬P j := by
    rcases h with ⟨qi,qj,e⟩|⟨ri,rj,e⟩
    · have h := ha i j qi qj e
      exact ⟨.inl h.1,h.2⟩
    · have h := hc i j ri rj e
      exact ⟨.inr h.1,h.2⟩
  let M := [(a,b),(c,d)]
  have mark (i j : V) (h : part g Q i j ∨ part g R i j) : marked M i j := by
    rcases (cov _ _ h).1 with e|e <;> exact pairCover (by simp [M]) e
  have bound : card (outsideSet g Q R) ≤ 4 := by
    have subO : sub (outsideSet g Q R) (endpoint M) := by
      rintro i ⟨j,h⟩
      exact ⟨j,mark _ _ h⟩
    exact Nat.le_trans (mono subO) (Nat.le_trans (endsBound M) (by simp [M]))
  refine ⟨M,by simp [M],bound,mark,fun i j e => (cov i j e).2,?_⟩
  have edges (i j : V) (h : part g Q i j ∨ part g R i j) : g i j :=
    h.elim (fun h => h.2.2) (fun h => h.2.2)
  have imp (i j u v : V) (e : g i j) (eq : pairEq u v i j) : g u v := by
    rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    · exact sg _ _ e
  by_cases ab : g a b
  · by_cases cd : g c d
    · exact pairOutside sg ig kf ab cd (fun i j h => (cov i j h).1)
    · apply pairOutside sg ig kf ab ab
      intro i j h
      exact .inl ((cov _ _ h).1.resolve_right (fun k => cd (imp _ _ _ _ (edges _ _ h) k)))
  · by_cases cd : g c d
    · apply pairOutside sg ig kf cd cd
      intro i j h
      exact .inl ((cov _ _ h).1.resolve_left (fun k => ab (imp _ _ _ _ (edges _ _ h) k)))
    · have no (i j : V) (h : part g Q i j ∨ part g R i j) : False :=
        (cov i j h).1.elim (fun k => ab (imp _ _ _ _ (edges i j h) k))
          (fun k => cd (imp _ _ _ _ (edges i j h) k))
      refine ⟨fun _ => 0,?_,fun _ => .inl rfl,fun _ _ h => (no _ _ h).elim⟩
      rintro i _ ⟨j,h⟩
      exact (no i j h).elim

theorem pair311 (sg : Sym g) (ig : Irr g) (kf : K4Free g) (path : Path4 g P)
    (bq : Beyond g Q P) (br : Beyond g R P) : Prepared g P Q R := by
  classical
  obtain ⟨M,lM,sizeP,cp,A,rangeA,redA⟩ := pathEncoding sg ig path
  obtain ⟨N,lN,sizeO,co',off,B,pr,rangeB,redB⟩ := exterior sg ig kf bq br
  let O := outsideSet g Q R
  let c : V → Fin 5 := fun i => if P i then A i else B i
  have cover (i j : V) (h : collect g P Q R i j) : marked (M ++ N) i j := by
    unfold marked
    simp only [List.mem_append]
    rcases h with p | s
    · have w := cp i j p
      unfold marked at w; grind (branches := 40)
    · have w := co' i j s
      unfold marked at w; grind (branches := 40)
  intro U
  obtain ⟨L,len,valid,ok⟩ := realize sg cover U
  have incl : sub (endpoint L) (fun i => P i ∨ O i) := by
    rintro i ⟨j,h⟩
    have edge : collect g P Q R i j := by
      rcases h with e|e
      · exact (valid _ _ e).2.2
      · exact colSym sg _ _ (valid _ _ e).2.2
    exact edge.elim (fun w => .inl w.1) (fun w => .inr ⟨j,w⟩)
  have bound : card (endpoint L) ≤ 8 :=
    Nat.le_trans (mono incl) (Nat.le_trans (union_le P O) (Nat.add_le_add sizeP sizeO))
  have subO : ∀ i, endpoint L i → ¬P i → O i :=
    fun i hi np => (incl i hi).resolve_left np
  have neq (i j : V) : A i ≠ B j := by
    have := rangeA i
    have := rangeB j
    grind (branches := 40)
  have proper : Labels.Proper g (endpoint L) c := by
    intro i j hi hj ij
    by_cases pi : P i
    · by_cases pj : P j
      · simpa only [c,ite_eq_left pi,ite_eq_left pj] using (redA _ _ ⟨pi,pj,ij⟩).2
      · simpa only [c,ite_eq_left pi,ite_eq_right pj] using neq i j
    · by_cases pj : P j
      · simpa only [c,ite_eq_right pi,ite_eq_left pj] using (neq j i).symm
      · simpa only [c,ite_eq_right pi,ite_eq_right pj] using pr i j (subO _ hi pi) (subO _ hj pj) ij
  rw [List.length_append] at len
  refine ⟨L, ⟨by omega,bound,fun i j e => ⟨(valid i j e).1,(valid i j e).2.1,colG (valid i j e).2.2⟩,
    Labels.pull c,Labels.color proper,?_⟩,ok⟩
  intro i j e
  change Labels.red (c i) (c j)
  rcases (valid i j e).2.2 with pe | oe
  · simpa only [c,ite_eq_left pe.1,ite_eq_left pe.2.1] using (redA _ _ pe).1
  · have np := off _ _ oe
    simpa only [c,ite_eq_right np.1,ite_eq_right np.2] using redB _ _ oe

end Adapt

theorem adaptersOfFour {n : Nat} {g : Graph n} (sg : Sym g) (ig : Irr g) (kf : K4Free g)
    (four : Adapt.FourRule g) : Adapters g :=
  ⟨fun _ _ z _ _ => Adapt.pair211 sg kf four z,
   fun _ _ _ _ _ => Adapt.pair220 sg kf four,
   fun _ _ _ => Adapt.pair311 sg ig kf⟩

end Th14.Stage71

