module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.SupTypes

@[expose] public section

namespace Th14.Stage71.Construction
variable {n : Nat} {g f : Graph n} {v x y z : Fin n} {P Q R : SetV n}
local notation "V" => Fin n

def del (g : Graph n) (v x : V) (P : SetV n) : SetV n :=
  fun i => ext g v x i ∧ ¬P i

def cuts (A B C : SetV n) : SetV n := fun i => A i ∨ B i ∨ C i

noncomputable def bit (g : Graph n) (v x : V) := min 1 (co g v x - 2)

def Small (g : Graph n) (v x : V) (P : SetV n) (k : Nat) :=
  sub P (candidates g v x) ∧ card (del g v x P) + bit g v x + (13-k) ≤ card (g x)

def Plan (g : Graph n) (v x y z : V) :=
  ∃ P Q R, sub P (candidates g v x) ∧ sub Q (candidates g v y) ∧ sub R (candidates g v z) ∧
    card (cuts (del g v x P) (del g v y Q) (del g v z R)) +
    bit g v x + bit g v y + bit g v z + 19 ≤ card (g x) + card (g y) + card (g z) ∧ Prepared g P Q R

theorem Plan.swap (s : Plan g v x y z) : Plan g v y x z := by
  obtain ⟨P,Q,R,p,q,r,le,ok⟩ := s
  refine ⟨Q,P,R,q,p,r,?_,?_⟩
  · have eq : cuts (del g v y Q) (del g v x P) (del g v z R) =
        cuts (del g v x P) (del g v y Q) (del g v z R) := by
      funext i
      exact propext (by unfold cuts; grind)
    rw [eq]; omega
  · intro U
    obtain ⟨M,ok',cover⟩ := ok U
    exact ⟨M,ok',fun i j a b ij h => cover i j a b ij (by grind)⟩

theorem Plan.rot (s : Plan g v x y z) : Plan g v y z x := by
  obtain ⟨P,Q,R,p,q,r,le,ok⟩ := s
  refine ⟨Q,R,P,q,r,p,?_,?_⟩
  · have eq : cuts (del g v y Q) (del g v z R) (del g v x P) =
        cuts (del g v x P) (del g v y Q) (del g v z R) := by
      funext i
      exact propext (by unfold cuts; grind)
    rw [eq]; omega
  · intro U
    obtain ⟨M,ok',cover⟩ := ok U
    exact ⟨M,ok',fun i j a b ij h => cover i j a b ij (by grind)⟩

private theorem hit (A B : SetV n) {i : V} (ha : A i) (hb : B i) :
    card (fun x => A x ∨ B x) + 1 ≤ card A + card B := by
  rw [←union_eq A B]
  apply Nat.add_le_add_left
  rw [←single i]
  exact mono (by rintro _ rfl; exact ⟨ha,hb⟩)

private theorem add3 (A B C : SetV n) :
    card (cuts A B C) ≤ card A + card B + card C := by
  have h : card (cuts A B C) ≤ card A + card (fun i => B i ∨ C i) :=
    union_le A (fun i => B i ∨ C i)
  have := union_le B C
  omega

private theorem twice (A B C : SetV n) {i : V} (ha : A i) (hb : B i) :
    card (cuts A B C) + 1 ≤ card A + card B + card C := by
  have h : card (cuts A B C) + 1 ≤ card A + card (fun i => B i ∨ C i) :=
    hit A (fun i => B i ∨ C i) ha (Or.inl hb)
  have := union_le B C
  omega

private theorem thrice (A B C : SetV n) {i : V} (ha : A i) (hb : B i) (hc : C i) :
    card (cuts A B C) + 2 ≤ card A + card B + card C := by
  have h : card (cuts A B C) + 1 ≤ card A + card (fun i => B i ∨ C i) :=
    hit A (fun i => B i ∨ C i) ha (Or.inl hb)
  have := hit B C hb hc
  omega

theorem inexpensive (p : Small g v x P 6) (q : Small g v y Q 7)
    (r : Small g v z R 7) (ok : Prepared g P Q R) : Plan g v x y z := by
  refine ⟨P,Q,R,p.1,q.1,r.1,?_,ok⟩
  have := add3 (del g v x P) (del g v y Q) (del g v z R)
  have a := p.2
  have b := q.2
  have c := r.2
  omega

theorem saved (p : Small g v x P 7) (q : Small g v y Q 7)
    (r : Small g v z R 7) (ok : Prepared g P Q R)
    {w : V} (i : del g v x P w) (j : del g v y Q w) : Plan g v x y z := by
  refine ⟨P,Q,R,p.1,q.1,r.1,?_,ok⟩
  have := twice _ _ (del g v z R) i j
  have a := p.2
  have b := q.2
  have c := r.2
  omega

theorem savedTwo (p : Small g v x P 7) (q : Small g v y Q 7)
    (r : Small g v z R 8) (ok : Prepared g P Q R)
    {w : V} (i : del g v x P w) (j : del g v y Q w) (k : del g v z R w) :
    Plan g v x y z := by
  refine ⟨P,Q,R,p.1,q.1,r.1,?_,ok⟩
  have := thrice _ _ _ i j k
  have a := p.2
  have b := q.2
  have c := r.2
  omega

theorem narrows {k : Nat} (p : Small g v x P 6)
    (inc : sub Q P) (sz : card P + 6 ≤ card Q + k) (hk : k ≤ 13) : Small g v x Q k := by
  refine ⟨fun i qi => p.1 i (inc i qi),?_⟩
  have qsize {S : SetV n} (s : sub S P) :
      card (del g v x S) + card S = card (ext g v x) := by
    have eq := diff_eq (ext g v x) S
    have eq' : card (fun i => ext g v x i ∧ S i) = card S := by
      apply ceq
      intro i
      have es : S i → ext g v x i := by
        intro si
        obtain ⟨gx,ne,no,_⟩ := p.1 _ (s _ si)
        exact ⟨gx,ne,no⟩
      exact ⟨And.right, fun si => ⟨es si,si⟩⟩
    rw [eq'] at eq
    exact eq
  have big := qsize (S:=P) (fun _ z => z)
  have small := qsize inc
  have cap := p.2
  omega

theorem adj {k : Nat} (p : Small g v x P k) : sub P (g x) :=
  fun i pi => (p.1 i pi).1

theorem omission {k : Nat} (p : Small g v x P k)
    {w : V} (i : P w) (j : ¬Q w) : del g v x Q w :=
  ⟨⟨(p.1 w i).1,(p.1 w i).2.1,(p.1 w i).2.2.1⟩,j⟩

theorem flexible (a : Adapters g) (p : Small g v x P 6) (m : TwoMarks g P)
    (oy : LeafOptions g v y) (oz : LeafOptions g v z) : Plan g v x y z := by
  obtain ⟨Q,hq,s,t,mq⟩ := oy.1 v
  have q : Small g v y Q 7 := hq
  have one : OneMark g Q := ⟨s,t,fun i j qi qj e => (mq i j qi qj e).1⟩
  obtain ⟨u,fixU⟩ := a.1 x y z P Q (adj p) (adj q) m one
  obtain ⟨R,hr,mr⟩ := oz.1 u
  have r : Small g v z R 7 := hr
  exact inexpensive p q r (fixU R (adj r) mr)

end Th14.Stage71.Construction
