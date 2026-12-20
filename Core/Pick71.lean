module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.PairTypes

@[expose] public section

/-!
Reservations used by the 71-vertex reduction.
A triangle-free triple carries at most two edges and a triangle-free
quadruple carries at most four. Of any five points, some four carry
at most three edges: otherwise the sum of the five edge counts would
be 20, whereas each edge occurs three times.

No exclusion of a four-cycle is used. At c = 3 a quadruple plus a
triple costs at most 4+2 marks; a triple plus an independent pair
costs at most two.
-/
namespace Th14.Stage71
namespace Select
variable {n c : Nat} {g : Graph n} {X Y : SetV n}
local notation "V" => Fin n

def Choice (g : Graph n) (X : SetV n) (r b : Nat) :=
  ∃ (T : SetV n) (P : Marks n), sub T X ∧ Block g T P ∧ card T = r ∧ P.length ≤ b

noncomputable def edge (g : Graph n) (a b : V) : Marks n := by
  classical
  exact if g a b then [(a,b)] else []

private theorem edgeMem {i j a b : V} :
    (i,j) ∈ edge g a b ↔ i = a ∧ j = b ∧ g a b := by
  classical
  unfold edge
  split <;> simp_all

private theorem edge_le (g : Graph n) (a b : V) : (edge g a b).length ≤ 1 := by
  classical
  unfold edge
  split <;> simp

private theorem edge_none {a b : V} (h : ¬ g a b) : (edge g a b).length = 0 := by
  classical
  simp [edge,h]

noncomputable def sum3 (g : Graph n) (a b d : V) : Nat :=
  (edge g a b).length + (edge g a d).length + (edge g b d).length

noncomputable def sum4 (g : Graph n) (a b d e : V) : Nat :=
  (edge g a b).length + (edge g a d).length + (edge g a e).length +
  (edge g b d).length + (edge g b e).length + (edge g d e).length

theorem triple (sg : Sym g) (p : Pool g X c) {a b d : V} (ha : X a)
    (hb : X b) (hd : X d) : sum3 g a b d ≤ 2 := by
  have ab := edge_le g a b
  have ad := edge_le g a d
  have bd := edge_le g b d
  unfold sum3
  by_cases u : g a b
  · by_cases v : g a d
    · have h := edge_none (fun w => p.tf a b d ha hb hd u w (sg _ _ v) : ¬g b d)
      omega
    · have h := edge_none v
      omega
  · have h := edge_none u
    omega

theorem quad (sg : Sym g) (p : Pool g X c) {a b d e : V} (ha : X a)
    (hb : X b) (hd : X d) (he : X e) : sum4 g a b d e ≤ 4 := by
  have h₁ := triple sg p ha hb hd
  have h₂ := triple sg p ha hb he
  have h₃ := triple sg p ha hd he
  have h₄ := triple sg p hb hd he
  unfold sum3 at *
  unfold sum4
  omega

theorem empty (g : Graph n) (X : SetV n) : Choice g X 0 0 := by
  refine ⟨fun _ => False,[],fun _ h => h.elim,
    ⟨?_,fun _ _ _ a => a.elim,?_,fun _ _ a => a.elim⟩,?_,by simp⟩
  · have eq : card (fun _ : Fin n => False) = 0 := by simp [card]
    omega
  · simp
  · simp [card]

theorem one (ig : Irr g) (size : 1 ≤ card X) : Choice g X 1 0 := by
  obtain ⟨a,ha⟩ := of_pos size
  refine ⟨fun i => i=a,[],?_,⟨?_,?_,?_,?_⟩,single _,by simp⟩
  · rintro i rfl
    exact ha
  · rw [single]
    decide
  · rintro i j k rfl rfl rfl e
    exact (ig _ e).elim
  · simp
  · rintro i j rfl rfl e
    exact (ig _ e).elim

theorem get2 (sg : Sym g) (ig : Irr g) (p : Pool g X c) {a b : V}
    (ha : X a) (hb : X b)
    (ab : a ≠ b)
    {k : Nat} (budget : (edge g a b).length ≤ k) : Choice g X 2 k := by
  let A : SetV n := fun i => i=a ∨ i=b
  let P := edge g a b
  have subA : sub A X := by
    rintro i (rfl|rfl)
    · exact ha
    · exact hb
  have len : card A = 2 := card2 ab
  refine ⟨A,P,subA,⟨by omega,?_,?_,?_⟩,len,?_⟩
  · exact fun _ _ _ hi hj hk => p.tf _ _ _ (subA _ hi) (subA _ hj) (subA _ hk)
  · intro i j h
    simp only [P,edgeMem] at h
    unfold A
    grind
  · intro i j hi hj e
    have ne : i ≠ j := by rintro rfl; exact ig _ e
    have e' := sg _ _ e
    simp only [marked,P,edgeMem]
    unfold A at hi hj
    grind
  · exact budget

theorem get3 (sg : Sym g) (ig : Irr g) (p : Pool g X c) {a b d : V}
    (ha : X a) (hb : X b) (hd : X d)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    {k : Nat} (budget : sum3 g a b d ≤ k) : Choice g X 3 k := by
  let A : SetV n := fun i => i=a ∨ i=b ∨ i=d
  let P := edge g a b ++ edge g a d ++ edge g b d
  have subA : sub A X := by
    rintro i (rfl|rfl|rfl)
    · exact ha
    · exact hb
    · exact hd
  have len : card A = 3 := card3 ab ad bd
  refine ⟨A,P,subA,⟨by omega,?_,?_,?_⟩,len,?_⟩
  · exact fun _ _ _ hi hj hk => p.tf _ _ _ (subA _ hi) (subA _ hj) (subA _ hk)
  · intro i j h
    simp only [P,List.mem_append,edgeMem] at h
    unfold A
    grind
  · intro i j hi hj e
    have ne : i ≠ j := by rintro rfl; exact ig _ e
    have e' := sg _ _ e
    simp only [marked,P,List.mem_append,edgeMem]
    unfold A at hi hj
    grind (branches := 128)
  · simpa only [P,List.length_append,sum3] using budget

theorem get4 (sg : Sym g) (ig : Irr g) (p : Pool g X c) {a b d e : V}
    (ha : X a) (hb : X b) (hd : X d) (he : X e)
    (ab : a ≠ b) (ad : a ≠ d) (ae : a ≠ e) (bd : b ≠ d) (be : b ≠ e) (de : d ≠ e)
    {k : Nat} (budget : sum4 g a b d e ≤ k) : Choice g X 4 k := by
  let A : SetV n := fun i => i=a ∨ i=b ∨ i=d ∨ i=e
  let P := edge g a b ++ edge g a d ++ edge g a e ++ edge g b d ++ edge g b e ++ edge g d e
  have subA : sub A X := by
    rintro i (rfl|rfl|rfl|rfl)
    · exact ha
    · exact hb
    · exact hd
    · exact he
  have len : card A = 4 := card4 ab ad ae bd be de
  refine ⟨A,P,subA,⟨by omega,?_,?_,?_⟩,len,?_⟩
  · exact fun _ _ _ hi hj hk => p.tf _ _ _ (subA _ hi) (subA _ hj) (subA _ hk)
  · intro i j h
    simp only [P,List.mem_append,edgeMem] at h
    unfold A
    grind
  · intro i j hi hj e
    have ne : i ≠ j := by rintro rfl; exact ig _ e
    have e' := sg _ _ e
    simp only [marked,P,List.mem_append,edgeMem]
    rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;> grind
  · simpa only [P,List.length_append,sum4] using budget

theorem pair (sg : Sym g) (ig : Irr g) (p : Pool g X c) (size : 2 ≤ card X) :
    Choice g X 2 1 := by
  obtain ⟨a,b,ha,hb,ab⟩ := of_two size
  exact get2 sg ig p ha hb ab (edge_le _ _ _)

theorem noedge (sg : Sym g) (ig : Irr g) (p : Pool g X c) (size : 3 ≤ card X) :
    Choice g X 2 0 := by
  obtain ⟨a,b,d,ha,hb,hd,ab,ad,bd⟩ := of_three size
  by_cases u : g a b
  · by_cases v : g a d
    · have h : ¬g b d := fun w => p.tf _ _ _ ha hb hd u w (sg _ _ v)
      exact get2 sg ig p hb hd bd (Nat.le_of_eq (edge_none h))
    · exact get2 sg ig p ha hd ad (Nat.le_of_eq (edge_none v))
  · exact get2 sg ig p ha hb ab (Nat.le_of_eq (edge_none u))

theorem any3 (sg : Sym g) (ig : Irr g) (p : Pool g X c) (size : 3 ≤ card X) :
    Choice g X 3 2 := by
  obtain ⟨a,b,d,ha,hb,hd,ab,ad,bd⟩ := of_three size
  exact get3 sg ig p ha hb hd ab ad bd (triple sg p ha hb hd)

theorem any4 (sg : Sym g) (ig : Irr g) (p : Pool g X c) (size : 4 ≤ card X) :
    Choice g X 4 4 := by
  obtain ⟨a,b,d,e,ha,hb,hd,he,ab,ad,ae,bd,be,de⟩ := of_four size
  exact get4 sg ig p ha hb hd he ab ad ae bd be de (quad sg p ha hb hd he)

private theorem fewOnFive (sg : Sym g) (p : Pool g X c) (size : 5 ≤ card X) :
    ∃ a b d e, X a ∧ X b ∧ X d ∧ X e ∧ a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e ∧ d ≠ e ∧
        sum4 g a b d e ≤ 3 := by
  obtain ⟨a,ha⟩ := of_pos (A:=X) (by omega)
  have eq := diff_eq X (fun i => i=a)
  have sm := mono (A:=fun i => X i ∧ i=a) (B:=fun i => i=a) (fun _ z => z.2)
  rw [single] at sm
  obtain ⟨b,d,e,f,⟨hb,ba⟩,⟨hd,da⟩,⟨he,ea⟩,⟨hf,fa⟩,bd,be,bf,de,df,ef⟩ :=
    of_four (A:=fun i => X i ∧ ¬i=a) (by omega)
  have ab := Ne.symm ba
  have ad := Ne.symm da
  have ae := Ne.symm ea
  have af := Ne.symm fa
  by_cases u0 : sum4 g b d e f ≤ 3
  · exact ⟨b,d,e,f,hb,hd,he,hf,bd,be,bf,de,df,ef,u0⟩
  by_cases u1 : sum4 g a d e f ≤ 3
  · exact ⟨a,d,e,f,ha,hd,he,hf,ad,ae,af,de,df,ef,u1⟩
  by_cases u2 : sum4 g a b e f ≤ 3
  · exact ⟨a,b,e,f,ha,hb,he,hf,ab,ae,af,be,bf,ef,u2⟩
  by_cases u3 : sum4 g a b d f ≤ 3
  · exact ⟨a,b,d,f,ha,hb,hd,hf,ab,ad,af,bd,bf,df,u3⟩
  by_cases u4 : sum4 g a b d e ≤ 3
  · exact ⟨a,b,d,e,ha,hb,hd,he,ab,ad,ae,bd,be,de,u4⟩
  have q0 := quad sg p hb hd he hf
  have q1 := quad sg p ha hd he hf
  have q2 := quad sg p ha hb he hf
  have q3 := quad sg p ha hb hd hf
  have q4 := quad sg p ha hb hd he
  unfold sum4 at *
  omega

theorem few4 (sg : Sym g) (ig : Irr g) (p : Pool g X c) (size : 5 ≤ card X) :
    Choice g X 4 3 := by
  obtain ⟨a,b,d,e,ha,hb,hd,he,ab,ad,ae,bd,be,de,q⟩ := fewOnFive sg p size
  exact get4 sg ig p ha hb hd he ab ad ae bd be de q

theorem few3 (sg : Sym g) (ig : Irr g) (p : Pool g X c) (size : 5 ≤ card X) :
    Choice g X 3 1 := by
  obtain ⟨a,b,d,e,ha,hb,hd,he,ab,ad,ae,bd,be,de,q⟩ := fewOnFive sg p size
  by_cases u0 : sum3 g b d e ≤ 1
  · exact get3 sg ig p hb hd he bd be de u0
  by_cases u1 : sum3 g a d e ≤ 1
  · exact get3 sg ig p ha hd he ad ae de u1
  by_cases u2 : sum3 g a b e ≤ 1
  · exact get3 sg ig p ha hb he ab ae be u2
  by_cases u3 : sum3 g a b d ≤ 1
  · exact get3 sg ig p ha hb hd ab ad bd u3
  unfold sum3 sum4 at *
  omega

private theorem lighten {r k t : Nat} (h : Choice g X r k) (le : k ≤ t) :
    Choice g X r t := by
  obtain ⟨A,M,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨A,M,h₁,h₂,h₃,Nat.le_trans h₄ le⟩

theorem small (sg : Sym g) (ig : Irr g) (p : Pool g X c) (r : Nat) (le : r ≤ 4)
    (size : r ≤ card X) : Choice g X r r := by
  by_cases a : r=0
  · subst r
    exact empty g X
  by_cases b : r=1
  · subst r
    exact lighten (one ig size) (by decide)
  by_cases d : r=2
  · subst r
    exact lighten (pair sg ig p size) (by decide)
  by_cases e : r=3
  · subst r
    exact lighten (any3 sg ig p size) (by decide)
  have f : r=4 := by omega
  subst r
  exact any4 sg ig p size

theorem join {r s b d t k : Nat} (x : Choice g X r b) (y : Choice g Y s d)
    (total : t ≤ c+r+s) (cost : b+d ≤ k) : Pick g X Y c t k := by
  obtain ⟨A,M,sx,ax,na,ma⟩ := x
  obtain ⟨B,N,sy,ay,nb,mb⟩ := y
  exact ⟨A,B,M,N,sx,sy,ax,ay,by omega,by omega⟩

end Select
open Select

theorem pickTen {n c : Nat} {g : Graph n} {X Y : SetV n}
    (sg : Sym g) (ig : Irr g) (px : Pool g X c) (py : Pool g Y c)
    (low : 2 ≤ c) (sum : 10 ≤ c + card X + card Y) : Pick g X Y c 10 6 := by
  have sx := px.size
  have sy := py.size
  by_cases u : c=2
  · exact join (few4 sg ig px (by omega)) (few4 sg ig py (by omega)) (by omega) (by decide)
  by_cases v : c=3
  · exact join (any4 sg ig px (by omega)) (any3 sg ig py (by omega)) (by omega) (by decide)
  by_cases w : c=4
  · exact join (any3 sg ig px (by omega)) (any3 sg ig py (by omega)) (by omega) (by decide)
  by_cases h : c=5
  · by_cases x : 3 ≤ card X
    · exact join (any3 sg ig px x) (pair sg ig py (by omega)) (by omega) (by decide)
    · exact join (pair sg ig px (by omega)) (any3 sg ig py (by omega)) (by omega) (by decide)
  let r := min (10-c) (card X)
  let s := 10-c-r
  have h₁ : r ≤ 4 := by unfold r; omega
  have h₂ : s ≤ 4 := by unfold s r; omega
  have h₃ : s ≤ card Y := by unfold s r; omega
  exact join (small sg ig px r h₁ (Nat.min_le_right _ _)) (small sg ig py s h₂ h₃)
    (by unfold s; omega) (by unfold s r; omega)

theorem pickEight {n c : Nat} {g : Graph n} {X Y : SetV n}
    (sg : Sym g) (ig : Irr g) (px : Pool g X c) (py : Pool g Y c)
    (low : 2 ≤ c) (sum : 10 ≤ c + card X + card Y)
    (p : Nat) (lo : 2 ≤ p) (hi : p ≤ 4) : Pick g X Y c (4+p) (p-2) := by
  have sx := px.size
  have sy := py.size
  by_cases u : c=2
  · by_cases i : p=2
    · exact join (noedge sg ig px (by omega)) (noedge sg ig py (by omega)) (by omega) (by omega)
    by_cases j : p=3
    · exact join (few3 sg ig px (by omega)) (noedge sg ig py (by omega)) (by omega) (by omega)
    exact join (few3 sg ig px (by omega)) (few3 sg ig py (by omega)) (by omega) (by omega)
  by_cases v : c=3 ∧ p=4
  · exact join (any3 sg ig px (by omega)) (noedge sg ig py (by omega)) (by omega) (by omega)
  by_cases w : c ≤ 4
  · exact join (noedge sg ig px (by omega)) (noedge sg ig py (by omega)) (by omega) (by omega)
  by_cases h : c=5 ∧ p=4
  · exact join (pair sg ig px (by omega)) (one ig (X:=Y) (by omega)) (by omega) (by omega)
  by_cases d : c ≤ 6
  · exact join (one ig (X:=X) (by omega)) (one ig (X:=Y) (by omega)) (by omega) (by omega)
  by_cases e : 8 ≤ c
  · exact join (empty g X) (empty g Y) (by omega) (by omega)
  by_cases x : 1 ≤ card X
  · exact join (one ig x) (empty g Y) (by omega) (by omega)
  exact join (empty g X) (one ig (X:=Y) (by omega)) (by omega) (by omega)

end Th14.Stage71
