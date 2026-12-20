module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Block71
public import Core.PairCore
public import Core.Pick71
public import Core.Reserve71

@[expose] public section

namespace Th14.Stage71
theorem endsBound {n : Nat} (P : Marks n) : card (endpoint P) ≤ 2 * P.length := by
  induction P with
  | nil => simp [endpoint,marked,card]
  | cons e l ih =>
    have inc : sub (endpoint (e::l)) (fun x => (x=e.1 ∨ x=e.2) ∨ endpoint l x) := by
      rintro x ⟨y,xy|yx⟩
      · rcases List.mem_cons.mp xy with eq | he
        · exact .inl (.inl (congrArg Prod.fst eq))
        exact .inr ⟨y,Or.inl he⟩
      · rcases List.mem_cons.mp yx with eq | he
        · exact .inl (.inr (congrArg Prod.snd eq))
        exact .inr ⟨y,Or.inr he⟩
    have h := mono inc
    have := union_le (fun x => x=e.1 ∨ x=e.2) (endpoint l)
    have q := union_le (fun x => x=e.1) (fun x => x=e.2)
    rw [single,single] at q
    rw [List.length_cons]
    omega

private theorem allBlocks {n : Nat} {g : Graph n} {U A B : SetV n} {M N : Marks n}
    (sa : sub A U) (sb : sub B U) (a : Block g A M) (b : Block g B N) :
    AllIn g U (M++N) := by
  intro i j m
  rcases List.mem_append.mp m with h|h
  · obtain ⟨ai,aj,e⟩ := a.valid _ _ h
    exact ⟨sa _ ai,sa _ aj,e⟩
  · obtain ⟨bi,bj,e⟩ := b.valid _ _ h
    exact ⟨sb _ bi,sb _ bj,e⟩

private theorem endBlocks {n : Nat} {g : Graph n} {A B : SetV n} {M N : Marks n}
    (a : Block g A M) (b : Block g B N) : card (endpoint (M++N)) ≤ 8 := by
  have incl : sub (endpoint (M++N)) (fun i => A i ∨ B i) := by
    rintro i ⟨j,h|h⟩
    · rcases List.mem_append.mp h with m|m
      · exact .inl (a.valid _ _ m).1
      · exact .inr (b.valid _ _ m).1
    · rcases List.mem_append.mp h with m|m
      · exact .inl (a.valid _ _ m).2.1
      · exact .inr (b.valid _ _ m).2.1
  have act := Nat.le_trans (mono incl) (union_le A B)
  have le₁ := a.small
  have le₂ := b.small
  omega


def Blocks (n r k : Nat) : Prop := ∀ {g : Graph n} {U A B : SetV n} {M N : Marks n},
  Sym g → Irr g → K4Free g → r ≤ card U → sub A U → sub B U → Block g A M → Block g B N →
  (∀ i, A i → B i → False) → M.length + N.length ≤ 6 → wins g U (M++N) k

/-- At targets up to six, an unmarked adjacent pair sees too many marks. -/
theorem smallBlocks {n r k : Nat} (ram : Guarantee r k) (hk : k ≤ 6) : Blocks n r k := by
  intro g U A B M N sg ig kf size sa sb a b dis num
  apply Classical.byContradiction
  intro bad
  have valid := allBlocks sa sb a b
  have ends := endBlocks a b
  have lab := blockLabels sg ig a b dis
  obtain ⟨x,y,X,Y,c,d⟩ := extractPair sg ig kf valid ends lab ram size bad
  obtain ⟨p,q,pm,qm,px,qy,pq⟩ := blockShield (U:=U) sg ig kf a d.xy
  obtain ⟨u,s,rn,sn,rx,sy,rs⟩ := blockShield (U:=U) sg ig kf b d.xy
  have dx := d.dx
  have dy := d.dy
  have hx := degCap sg kf bad (shieldJoin pm rn)
  have hy := degCap sg kf bad (shieldJoin qm sn)
  omega

/-- A two-vertex descent. The budget counts invisible marks and
    both visible neighbourhood covers exactly once each. -/
theorem descend {n r s k : Nat} {g : Graph n} {U : SetV n} {P : Marks n}
    (sg : Sym g) (ig : Irr g) (kf : K4Free g) (valid : AllIn g U P)
    (ends : card (endpoint P) ≤ 8) (lab : Labels3 g P)
    (ram : Guarantee r (k+2)) (size : r ≤ card U)
    (lower : Blocks n s k) (budget : s + 2*k + P.length ≤ card U + 8) :
    wins g U P (k+2) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,y,X,Y,c,d⟩ := extractPair sg ig kf valid ends lab ram size bad
  obtain ⟨A,B,M,N,sx,sy,a,b,gain,cost⟩ :=
    pickTen sg ig d.poolX d.poolY d.low d.sum
  have dis (i) (ha : A i) (hb : B i) : False :=
    (d.left _ (sx _ ha)).2.2.2.1 (d.right _ (sy _ hb)).2.1
  obtain ⟨R,_,_,_,count,restore⟩ := reservePair (t:=k) sg ig valid d sx sy a b
  obtain ⟨T,st,avE,sz,_⟩ := mpTrim (extras g x y P) R
  have dx := degCap sg kf bad (hitsShield g U P x)
  have dy := degCap sg kf bad (hitsShield g U P y)
  have ex := extralen (U:=U) kf d.xy valid
  have le := liveLen (extras g x y P) R
  have ts : s ≤ card T := by omega
  have w := lower sg ig kf ts (fun _ z => z.2) (fun _ z => z.2)
    (shrinkBlock a T) (shrinkBlock b T) (fun i h k => dis i h.1 k.1)
    (by have u := liveLen M T; have v := liveLen N T; omega)
  obtain ⟨S,ss,fr,av,nS⟩ := w
  have pair := splitAv av
  exact bad (restore S (fun i h => st i (ss i h)) fr
    (avLive ss pair.1) (avLive ss pair.2)
    (fun i j e hi hj => avE i j e (ss i hi) (ss j hj)) nS)


theorem blockStep {n r s k : Nat} (ram : Guarantee r (k+2)) (lower : Blocks n s k)
    (budget : s + 2*k ≤ r+2) : Blocks n r (k+2) := by
  intro g U A B M N sg ig kf size sa sb a b dis num
  exact descend sg ig kf (allBlocks sa sb a b) (endBlocks a b)
    (blockLabels sg ig a b dis) ram size lower (by rw [List.length_append]; omega)

theorem markedStep {n r s k : Nat} (ram : Guarantee r (k+2)) (lower : Blocks n s k)
    (budget : s + 2*k ≤ r+5) : Marked n r (k+2) := by
  intro g U P ins size
  have v : AllIn g U P := by
    intro i j m
    have e := ins.valid i j m
    exact ⟨(ins.active i j e).1,(ins.active i j e).2,e⟩
  have len := ins.len
  exact descend ins.sg ins.ig ins.k4 v (by have := endsBound P; omega) (labels3 ins)
    ram size lower (by omega)

end Th14.Stage71
