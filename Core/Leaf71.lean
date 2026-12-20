module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.SupTypes
public import Core.Leaf71Core

@[expose] public section

/-!
The choice at a single leaf. We use only four candidates in the difficult
case: an edge ab, a point w isolated from ab, and a fourth point d.
Since d misses one endpoint of ab, this produces either at most two
internal edges or an induced path. Two disjoint potential single marks
are available for the ordinary budget.
-/

namespace Th14.Stage71
variable {n : Nat}
local notation "V" => Fin n

namespace LeafLocal
variable {g f : Graph n} {B : SetV n} {v y : Fin n}

private theorem nonedge (h : Base g f) (s : sub B (g y))
    (size : 3 ≤ card B) :
    ∃ a c, B a ∧ B c ∧ a ≠ c ∧ ¬g a c := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := of_three size
  by_cases e : g a b
  · by_cases w : g a c
    · exact ⟨b,c,hb,hc,bc,h.k4 y a b c (s _ ha) (s _ hb) (s _ hc) e w⟩
    · exact ⟨a,c,ha,hc,ac,w⟩
  · exact ⟨a,b,ha,hb,ab,e⟩

private theorem cand_count (h : Base g f) {v : Fin n} (vy : f v y) :
    7 ≤ card (candidates g v y) + co g v y := by
  let block : SetV n := fun i => i = v ∨ both g v y i
  have count : card block = co g v y + 1 :=
    insert_eq v (both g v y) (fun u => h.ig _ u.1)
  have size := h.mindeg y ⟨v,h.sf _ _ vy⟩
  have cover : sub (f y) (fun i => candidates g v y i ∨ block i) := by
    intro i fi
    by_cases vi : i = v
    · exact .inr (.inl vi)
    have yi := h.incl _ _ fi
    by_cases e : g v i
    · exact .inr (.inr ⟨e,yi⟩)
    obtain ⟨u, yu, iu⟩ := of_pos (A := both f y i)
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) (h.codeg _ _ fi))
    exact .inl ⟨yi,vi,e,fun a => a.2 ⟨u,h.incl _ _ yu,h.incl _ _ iu⟩⟩
  have l := mono cover
  have r := union_le (candidates g v y) block
  omega

private theorem budget {k : Nat} (h : Base g f) {v : Fin n} (vy : f v y)
    (s : sub B (candidates g v y))
    (size : 12 + min 1 (co g v y - 2) ≤ co g v y + card B + k) :
    sub B (candidates g v y) ∧ card (fun i => ext g v y i ∧ ¬ B i) + min 1 (co g v y - 2) + (13-k) ≤ card (g y) := by
  let block : SetV n := fun i => i = v ∨ both g v y i
  have count : card block = co g v y + 1 :=
    insert_eq v (both g v y) (fun u => h.ig _ u.1)
  have low : sub block (g y) := by
    rintro i (rfl | u)
    · exact h.incl _ _ (h.sf _ _ vy)
    · exact u.2
  have ex : card (ext g v y) = card (fun i => g y i ∧ ¬block i) := by
    apply ceq
    intro i
    exact ⟨fun z => ⟨z.1,fun u => u.elim z.2.1 (fun t => z.2.2 t.1)⟩,
      fun z => ⟨z.1,fun t => z.2 (.inl t),fun t => z.2 (.inr ⟨t,z.1⟩)⟩⟩
  have a := diff_eq (g y) block
  rw [←ex,ceq (A := fun i => g y i ∧ block i) (B := block)
    (fun i => ⟨And.right,fun t => ⟨low _ t,t⟩⟩),count] at a
  have r := diff_eq (ext g v y) B
  have inc : sub B (ext g v y) :=
    fun i u => ⟨(s i u).1,(s i u).2.1,(s i u).2.2.1⟩
  rw [ceq (A := fun i => ext g v y i ∧ B i) (B := B)
    (fun i => ⟨And.right,fun t => ⟨inc _ t,t⟩⟩)] at r
  have pos : 1 ≤ card (g y) := by
    have low := h.mindeg y ⟨v,h.sf _ _ vy⟩
    have upper := mono (A:=f y) (B:=g y) (h.incl y)
    omega
  have le : 1 + co g v y ≤ card (g y) := by have := mono low; omega
  exact ⟨s,by omega⟩


private theorem basic (h : Base g f) (vy : f v y)
    (s : sub B (candidates g v y))
    (size : 5 + min 1 (co g v y - 2) ≤ co g v y + card B) :
    reserve g v y B := budget (k:=7) h vy s (by omega)

private theorem boost (h : Base g f) (vy : f v y)
    (s : sub B (candidates g v y))
    (size : 6 + min 1 (co g v y - 2) ≤ co g v y + card B) :
    boosted g v y B := budget (k:=6) h vy s (by omega)

private theorem away_free (i : indep g B) (u : V) : Away g B u :=
  ⟨u,u,fun _ _ h1 h2 e => (i _ _ h1 h2 e).elim⟩

private theorem away_two (h : Base g f) {i j : V} (ij : ¬g i j) (u : V) :
    Away g (fun t => t=i ∨ t=j) u := by
  apply away_free
  rintro a b (rfl|rfl) (rfl|rfl) e
  · exact h.ig _ e
  · exact ij e
  · exact ij (h.sg _ _ e)
  · exact h.ig _ e

private theorem away_three (h : Base g f) {w i j u : V}
    (ni : ¬g w i) (nj : ¬g w j) (ok : g i j → i ≠ u ∧ j ≠ u) :
    Away g (fun z => z = w ∨ z = i ∨ z = j) u := by
  refine ⟨i,j,?_⟩
  rintro p q (rfl | rfl | rfl) (rfl | rfl | rfl) e
  · exact (h.ig _ e).elim
  · exact (ni e).elim
  · exact (nj e).elim
  · exact (ni (h.sg _ _ e)).elim
  · exact (h.ig _ e).elim
  · exact ⟨.inl ⟨rfl,rfl⟩,ok e⟩
  · exact (nj (h.sg _ _ e)).elim
  · exact ⟨.inr ⟨rfl,rfl⟩, (ok (h.sg _ _ e)).2, (ok (h.sg _ _ e)).1⟩
  · exact (h.ig _ e).elim

private theorem two_three (h : Base g f) {a b d : V} (ab : ¬g a b) :
    TwoMarks g (fun i => i=a ∨ i=b ∨ i=d) := by
  refine ⟨a,d,b,d,?_⟩
  rintro p q (rfl | rfl | rfl) (rfl | rfl | rfl) e
  · exact (h.ig _ e).elim
  · exact (ab e).elim
  · exact .inl (.inl ⟨rfl,rfl⟩)
  · exact (ab (h.sg _ _ e)).elim
  · exact (h.ig _ e).elim
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inl (.inr ⟨rfl,rfl⟩)
  · exact .inr (.inr ⟨rfl,rfl⟩)
  · exact (h.ig _ e).elim

private theorem on_four (h : Base g f) (vy : f v y)
    {w a b d : V} (hw : candidates g v y w) (ha : candidates g v y a)
    (hb : candidates g v y b) (hd : candidates g v y d)
    (wa : w ≠ a) (wb : w ≠ b) (wd : w ≠ d)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (nwa : ¬g w a) (nwb : ¬g w b) (ndb : ¬g d b) (eab : g a b) :
    LeafOptions g v y := by
  have c := co_le h v y
  have c' := h.codeg _ _ vy
  constructor
  · intro u
    by_cases ok : a ≠ u ∧ b ≠ u
    · refine ⟨fun i => i=w ∨ i=a ∨ i=b, basic h vy ?_ ?_,
          away_three h nwa nwb (fun _ => ok)⟩
      · rintro i (rfl|rfl|rfl) <;> assumption
      · rw [card3 wa wb ab]
        omega
    · have safe : w ≠ u ∧ d ≠ u := by grind
      refine ⟨fun i => i=b ∨ i=w ∨ i=d, basic h vy ?_ ?_,
        away_three h (fun e => nwb (h.sg _ _ e)) (fun e => ndb (h.sg _ _ e)) (fun _ => safe)⟩
      · rintro i (rfl|rfl|rfl) <;> assumption
      · rw [card3 wb.symm bd wd]
        omega
  · let P : SetV n := fun i => i=w ∨ i=d ∨ i=a ∨ i=b
    refine ⟨P,boost h vy ?_ ?_,?_⟩
    · rintro i (rfl|rfl|rfl|rfl) <;> assumption
    · unfold P
      rw [card4 wd wa wb ad.symm bd.symm ab]
      omega
    · have irr : ∀ i, ¬g i i := h.ig
      have sym : ∀ i j, g i j → g j i := h.sg
      by_cases ewd : g w d
      · by_cases eda : g d a
        · exact .inr ⟨w,d,a,b,rfl,wd,wa,wb,ad.symm,bd.symm,ab,
            ewd,eda,eab,nwa,nwb,ndb⟩
        · left
          refine ⟨w,d,a,b,?_⟩
          unfold P pairEq
          grind
      · left
        refine ⟨d,a,a,b,?_⟩
        unfold P pairEq
        grind

private theorem small (h : Base g f) (m : Minimal f) (vy : f v y)
    (low : co g v y ≤ 3) : LeafOptions g v y := by
  have size := cand_count h vy
  obtain ⟨w,a,b,hw,ha,hb,wa,wb,ab,nwa,nwb,eab⟩ := isolatedEdge h m vy low (by omega)
  let B := candidates g v y
  let T : SetV n := fun i => i=w ∨ i=a ∨ i=b
  have split := diff_eq B T
  have sm := mono (A:=fun u => B u ∧ T u) (B:=T) (fun _ z => z.2)
  have st : card T = 3 := card3 wa wb ab
  obtain ⟨d,hd,rd⟩ := of_pos (A:=fun i => B i ∧ ¬T i)
    (by change 7 ≤ card B + _ at size; omega)
  have wd : w ≠ d := fun e => rd (.inl e.symm)
  have ad : a ≠ d := fun e => rd (.inr (.inl e.symm))
  have bd : b ≠ d := fun e => rd (.inr (.inr e.symm))
  by_cases db : g d b
  · have da : ¬g d a :=
      h.k4 y b d a hb.1 hd.1 ha.1 (h.sg _ _ db) (h.sg _ _ eab)
    exact on_four h vy hw hb ha hd wb wa wd ab.symm bd ad nwb nwa da (h.sg _ _ eab)
  · exact on_four h vy hw ha hb hd wa wb wd ab ad bd nwa nwb db eab


private theorem large (h : Base g f) (vy : f v y)
    (hi : 4 ≤ co g v y) : LeafOptions g v y := by
  let B := candidates g v y
  have size : 7 ≤ card B + co g v y := cand_count h vy
  have avail : sub B (g y) := fun _ p => p.1
  by_cases four : co g v y = 4
  · obtain ⟨i,j,hi',hj,ij,nij⟩ := nonedge h avail (by omega)
    let T : SetV n := fun z => z=i ∨ z=j
    have split := diff_eq B T
    have sm := mono (A:=fun u => B u ∧ T u) (B:=T) (fun _ z => z.2)
    have st : card T = 2 := card2 ij
    obtain ⟨k,hk,rk⟩ := of_pos (A:=fun z => B z ∧ ¬T z) (by omega)
    have ik : i ≠ k := fun e => rk (.inl e.symm)
    have jk : j ≠ k := fun e => rk (.inr e.symm)
    constructor
    · intro u
      refine ⟨T, basic h vy ?_ (by rw [st]; omega), away_two h nij u⟩
      rintro t (rfl | rfl) <;> assumption
    · refine ⟨fun z => z=i ∨ z=j ∨ z=k, boost h vy ?_ ?_, Or.inl (two_three h nij)⟩
      · rintro t (rfl|rfl|rfl) <;> assumption
      · rw [card3 ij ik jk]
        omega
  by_cases five : co g v y = 5
  · obtain ⟨i,j,hi',hj,ij⟩ := of_two (A:=B) (by omega)
    constructor
    · intro u
      refine ⟨fun t => t=i, basic h vy ?_ ?_, away_free ?_ u⟩
      · rintro t rfl
        exact hi'
      · rw [single]
        omega
      · rintro x z rfl rfl
        exact h.ig _
    · refine ⟨fun z => z=i ∨ z=j, boost h vy ?_ ?_, Or.inl ⟨i,j,i,j,?_⟩⟩
      · rintro t (rfl|rfl) <;> assumption
      · rw [card2 ij]
        omega
      · rintro t u (rfl|rfl) (rfl|rfl) e
        · exact (h.ig _ e).elim
        · exact .inl (.inl ⟨rfl,rfl⟩)
        · exact .inl (.inr ⟨rfl,rfl⟩)
        · exact (h.ig _ e).elim
  constructor
  · intro u
    exact ⟨fun _ => False, basic h vy (fun _ z => z.elim) (by omega),
      away_free (fun _ _ z => z.elim) u⟩
  · by_cases six : co g v y = 6
    · obtain ⟨i,hi'⟩ := of_pos (A:=B) (by omega)
      refine ⟨fun z => z=i, boost h vy ?_ ?_, Or.inl ⟨i,i,i,i,?_⟩⟩
      · rintro t rfl
        exact hi'
      · rw [single]
        omega
      · rintro t u rfl rfl e
        exact (h.ig _ e).elim
    · exact ⟨fun _ => False, boost h vy (fun _ z => z.elim) (by omega),
        Or.inl ⟨v,v,v,v,fun _ _ z => z.elim⟩⟩

end LeafLocal

theorem options {n : Nat} {g f : Graph n} (h : Base g f) (m : Minimal f) {v y : Fin n}
    (vy : f v y) : LeafOptions g v y := by
  by_cases low : co g v y ≤ 3
  · exact LeafLocal.small h m vy low
  · exact LeafLocal.large h vy (by omega)

end Th14.Stage71
