module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Shared
public import Core.NoCycle

@[expose] public section

/-!
Reservations at one leaf of a three-leaf star.

The triple-selection argument avoids case enumeration. If no triple
works, every two distinct non-neighbours of the same point would give
the forbidden edge. A fourth point and triangle-freeness would then give
another, disjoint forbidden edge. Thus each point has at most one
non-neighbour. On at least four points this forces precisely a 4-cycle.
-/
namespace Th14
variable {n : Nat}

namespace LeafProof

variable {g f : Graph n} {B : SetV n} {y : Fin n}

private theorem nonedge (h : Base g f) (s : sub B (g y))
    (size : 3 ≤ card B) :
    ∃ a c, B a ∧ B c ∧ a ≠ c ∧ ¬g a c := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := of_three size
  by_cases e : g a b
  · by_cases w : g a c
    · exact ⟨b,c,hb,hc,bc,h.k4 y a b c (s _ ha) (s _ hb) (s _ hc) e w⟩
    · exact ⟨a,c,ha,hc,ac,w⟩
  · exact ⟨a,b,ha,hb,ab,e⟩

private theorem triple (h : Base g f) (s : sub B (g y))
    (size : 4 ≤ card B)
    (noCycle : card B = 4 → ∀ {a b c d}, B a → B b → B c → B d →
      a ≠ c → b ≠ d → g a b → g b c → g c d → g d a → False)
    (forbid : Graph n)
    (unique : ∀ a b c d, forbid a b → forbid c d → c = a ∨ c = b) :
    ∃ w a b, B w ∧ B a ∧ B b ∧ w ≠ a ∧ w ≠ b ∧ a ≠ b ∧
        ¬g w a ∧ ¬g w b ∧ (g a b → ¬forbid a b) := by
  classical
  apply Classical.byContradiction
  intro no
  have force (w a b : Fin n) (hw : B w) (ha : B a) (hb : B b)
      (wa : w ≠ a) (wb : w ≠ b) (ab : a ≠ b)
      (na : ¬g w a) (nb : ¬g w b) : g a b ∧ forbid a b := by
    have e : ¬ (g a b → ¬forbid a b) :=
      fun q => no ⟨w,a,b,hw,ha,hb,wa,wb,ab,na,nb,q⟩
    exact ⟨Classical.byContradiction (fun u => e (fun t => (u t).elim)),
      Classical.byContradiction (fun u => e (fun _ => u))⟩
  have close (w a b : Fin n) (hw : B w) (ha : B a) (hb : B b)
      (wa : w ≠ a) (wb : w ≠ b) (ab : a ≠ b) (na : ¬g w a) : g w b := by
    apply Classical.byContradiction
    intro nb
    obtain ⟨edge,first⟩ := force w a b hw ha hb wa wb ab na nb
    obtain ⟨d,hd,dw,da,db⟩ : ∃ d, B d ∧ d ≠ w ∧ d ≠ a ∧ d ≠ b := by
      apply Classical.byContradiction
      intro none
      have m := mono (A := B) (B := fun i => i=w ∨ i=a ∨ i=b) (by
        intro i hi
        by_cases q : i = w
        · exact .inl q
        by_cases r : i = a
        · exact .inr (.inl r)
        exact .inr (.inr (Classical.byContradiction (fun t => none ⟨i,hi,q,r,t⟩))))
      rw [card3 wa wb ab] at m
      omega
    have impossible : ¬forbid w d := fun q =>
      (unique _ _ _ _ first q).elim wa wb
    by_cases ad : g a d
    · have bd := h.k4 y a b d (s _ ha) (s _ hb) (s _ hd) edge ad
      exact impossible (force b w d hb hw hd wb.symm db.symm dw.symm
        (fun t => nb (h.sg _ _ t)) bd).2
    · exact impossible (force a w d ha hw hd wa.symm da.symm dw.symm
        (fun t => na (h.sg _ _ t)) ad).2
  obtain ⟨a,c,ha,hc,ac,nac⟩ := nonedge h s (by omega)
  let rest : SetV n := fun i => B i ∧ ¬(i=a ∨ i=c)
  have sizeRest : 2 ≤ card rest := by
    have e := diff_eq B (fun i => i=a ∨ i=c)
    have m := mono (A := fun i => B i ∧ (i=a ∨ i=c)) (B := fun i => i=a ∨ i=c)
      (fun _ z => z.2)
    rw [card2 ac] at m
    unfold rest
    omega
  obtain ⟨b,d,⟨hb,nb⟩,⟨hd,nd⟩,bd⟩ := of_two sizeRest
  have ab : a ≠ b := fun e => nb (.inl (Eq.symm e))
  have cb : c ≠ b := fun e => nb (.inr (Eq.symm e))
  have ad : a ≠ d := fun e => nd (.inl (Eq.symm e))
  have cd : c ≠ d := fun e => nd (.inr (Eq.symm e))
  have nca : ¬g c a := fun e => nac (h.sg _ _ e)
  have eab := close a c b ha hc hb ac ab cb nac
  have ecb := close c a b hc ha hb ac.symm cb ab nca
  have ead := close a c d ha hc hd ac ad cd nac
  have ecd := close c a d hc ha hd ac.symm cd ad nca
  have nbd := h.k4 y a b d (s _ ha) (s _ hb) (s _ hd) eab ead
  have exact4 : card B = 4 := by
    have m := mono (A := B) (B := fun i => i=a ∨ i=b ∨ i=c ∨ i=d) (by
      intro i hi
      by_cases ai : a = i
      · exact .inl ai.symm
      by_cases bi : b = i
      · exact .inr (.inl bi.symm)
      by_cases ci : c = i
      · exact .inr (.inr (.inl ci.symm))
      by_cases di : d = i
      · exact .inr (.inr (.inr di.symm))
      have eai := close a c i ha hc hi ac ai ci nac
      have ebi := close b d i hb hd hi bd bi di nbd
      exact (h.k4 y a b i (s _ ha) (s _ hb) (s _ hi) eab eai ebi).elim)
    rw [card4 ab ac ad cb.symm bd cd] at m
    omega
  exact noCycle exact4 ha hb hc hd ac bd eab (h.sg _ _ ecb) ecd (h.sg _ _ ead)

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

private theorem reserve_of (h : Base g f) {v : Fin n} (vy : f v y)
    (s : sub B (candidates g v y))
    (size : 5 + min 1 (co g v y - 2) ≤ co g v y + card B) :
    reserve g v y B := by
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
  exact ⟨s,by omega⟩

private theorem available {v : Fin n} : sub (candidates g v y) (g y) :=
  fun _ e => e.1

private theorem mark_free {a b : Fin n} (i : indep g B) : singleMark g B a b :=
  ⟨a,b,fun _ _ h1 h2 e => (i _ _ h1 h2 e).elim⟩

private theorem single_of_triple (h : Base g f) {a b w i j : Fin n}
    (ni : ¬g w i) (nj : ¬g w j) (ok : g i j → ¬pairEq a b i j) :
    singleMark g (fun z => z = w ∨ z = i ∨ z = j) a b := by
  refine ⟨i,j,?_⟩
  rintro u v (rfl | rfl | rfl) (rfl | rfl | rfl) e
  · exact (h.ig _ e).elim
  · exact (ni e).elim
  · exact (nj e).elim
  · exact (ni (h.sg _ _ e)).elim
  · exact (h.ig _ e).elim
  · exact ⟨.inl ⟨rfl,rfl⟩,ok e⟩
  · exact (nj (h.sg _ _ e)).elim
  · exact ⟨.inr ⟨rfl,rfl⟩, by
      rintro (q|q)
      · exact ok (h.sg _ _ e) (.inr ⟨q.2,q.1⟩)
      · exact ok (h.sg _ _ e) (.inl ⟨q.2,q.1⟩)⟩
  · exact (h.ig _ e).elim

end LeafProof
open LeafProof

theorem leaf {g f : Graph n} (h : Base g f)
    (m : Minimal f) :
    LeafInput g f := by
  intro v y vy a b
  have n1 := h.codeg _ _ vy
  have n2 := co_le h v y
  have size := cand_count h vy
  by_cases lo : co g v y ≤ 3
  · have ban : ∀ i j k l, pairEq a b i j → pairEq a b k l → k=i ∨ k=j := by
      rintro i j k l (⟨rfl,rfl⟩|⟨rfl,rfl⟩) (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
    have nc : card (candidates g v y) = 4 →
        ∀ {p q r s}, candidates g v y p → candidates g v y q →
          candidates g v y r → candidates g v y s → p ≠ r → q ≠ s →
          g p q → g q r → g r s → g s p → False := by
      intro eq
      exact noCycle h m vy (by omega) eq
    obtain ⟨w,i,j,hw,hi,hj,wi,wj,ij,ni,nj,ok⟩ :=
      triple h (available (v := v) (y := y)) (by omega) nc (pairEq a b) ban
    refine ⟨fun z => z=w ∨ z=i ∨ z=j, reserve_of h vy ?_ ?_,
      single_of_triple h ni nj ok⟩
    · rintro z (rfl|rfl|rfl) <;> assumption
    · rw [card3 wi wj ij]
      omega
  by_cases four : co g v y = 4
  · obtain ⟨i,j,hi,hj,ij,nij⟩ :=
      nonedge h (available (v := v) (y := y)) (by omega)
    refine ⟨fun z => z=i ∨ z=j, reserve_of h vy ?_ ?_, mark_free ?_⟩
    · rintro z (rfl|rfl) <;> assumption
    · rw [card2 ij]
      omega
    · rintro u w (rfl|rfl) (rfl|rfl) e
      · exact h.ig _ e
      · exact nij e
      · exact nij (h.sg _ _ e)
      · exact h.ig _ e
  by_cases five : co g v y = 5
  · obtain ⟨i,hi⟩ := of_pos (A := candidates g v y) (by omega)
    refine ⟨fun z => z=i, reserve_of h vy ?_ ?_, mark_free ?_⟩
    · rintro z rfl
      exact hi
    · rw [single]
      omega
    · rintro u w rfl rfl
      exact h.ig _
  · exact ⟨fun _ => False, reserve_of h vy (fun _ x => x.elim) (by omega),
      mark_free (fun _ _ x => x.elim)⟩
end Th14
