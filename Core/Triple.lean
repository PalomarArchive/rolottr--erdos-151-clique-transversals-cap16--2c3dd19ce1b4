module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.MarkDef

@[expose] public section

namespace Th14
variable {n : Nat}
private theorem closePair (a b c d : Fin n) :
    ∃ r s, ∀ i j k, i ≠ k → pairEq a b i j → pairEq c d j k → pairEq r s i k := by
  classical
  by_cases chain : ∃ i j k, i ≠ k ∧ pairEq a b i j ∧ pairEq c d j k
  · obtain ⟨u,v,w,uw,uv,vw⟩ := chain
    refine ⟨u,w,?_⟩
    unfold pairEq at *
    grind
  · exact ⟨a,b,fun i j k ne ab cd => False.elim (chain ⟨i,j,k,ne,ab,cd⟩)⟩

private noncomputable def tag (g : Graph n) (P : SetV n) (a b : Fin n) : Marks n := by
  classical
  exact if P a ∧ P b ∧ g a b then [(a,b)] else []

private theorem tagmem {g : Graph n} {P : SetV n} {a b i j : Fin n} :
    (i,j) ∈ tag g P a b ↔ i = a ∧ j = b ∧ P i ∧ P j ∧ g i j := by
  classical
  unfold tag
  split <;> simp_all <;> grind

private theorem taglen (g : Graph n) (P : SetV n) (a b : Fin n) :
    (tag g P a b).length ≤ 1 := by
  classical
  unfold tag
  split <;> simp

private theorem toPair {g : Graph n} {P : SetV n} {a b i j : Fin n}
    (h : marked (tag g P a b) i j) : pairEq a b i j := by
  exact h.elim (fun h => .inl ⟨(tagmem.mp h).1,(tagmem.mp h).2.1⟩)
    (fun h => .inr ⟨(tagmem.mp h).2.1,(tagmem.mp h).1⟩)

private theorem inTag {g : Graph n} {P : SetV n} {a b i j : Fin n}
    (sg : Sym g) (p : P i) (q : P j) (e : g i j) (h : pairEq a b i j) :
    marked (tag g P a b) i j := by
  exact h.elim (fun w => .inl (tagmem.mpr ⟨w.1,w.2,p,q,e⟩))
    (fun w => .inr (tagmem.mpr ⟨w.2,w.1,q,p,sg _ _ e⟩))

private theorem tagActive {g : Graph n} {P : SetV n} {a b i j : Fin n}
    (sg : Sym g) (h : marked (tag g P a b) i j) : P i ∧ P j ∧ g i j := by
  rcases h with h | h
  · exact (tagmem.mp h).2.2
  obtain ⟨_,_,p,q,r⟩ := tagmem.mp h
  exact ⟨q,p,sg _ _ r⟩

private theorem thin {g : Graph n} {P : SetV n} {a b i j k : Fin n}
    (p : marked (tag g P a b) i j) (q : marked (tag g P a b) j k) : i = k := by
  have a1 := toPair p
  have a2 := toPair q
  unfold pairEq at *
  grind

private theorem markedSym {P : Marks n} : Sym (marked P) := fun _ _ e => e.symm

private theorem noRainbow {A B C : Graph n}
    (ia : Sym A) (ib : Sym B) (ic : Sym C)
    (ta : ∀ i j k, A i j → A j k → i=k)
    (tb : ∀ i j k, B i j → B j k → i=k)
    (tc : ∀ i j k, C i j → C j k → i=k)
    (block : ∀ i j k, A i j → B j k → C k i → False)
    (x y z : Fin n) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (a : A x y ∨ B x y ∨ C x y) (b : A y z ∨ B y z ∨ C y z)
    (c : A z x ∨ B z x ∨ C z x) : False := by
  unfold Sym at *
  grind

private theorem splitMarks {P Q W : Marks n} (i j : Fin n) :
    marked (P ++ Q ++ W) i j ↔ marked P i j ∨ marked Q i j ∨ marked W i j := by
  simp only [marked, List.mem_append]
  grind


private theorem noClash {g : Graph n} (sg : Sym g) (ig : Irr g)
    {P Q W : SetV n} {a b c d e f r s : Fin n}
    (chain : ∀ i j k, i ≠ k → pairEq a b i j → pairEq c d j k → pairEq r s i k)
    (last : ∀ i j, W i → W j → g i j → ¬pairEq r s i j) :
    triFree (marked (tag g P a b ++ tag g Q c d ++ tag g W e f)) := by
  intro i j k x y z
  have adj {i j : Fin n} (h : marked (tag g P a b ++ tag g Q c d ++ tag g W e f) i j) :
      i ≠ j := by
    intro eq
    subst j
    rcases (splitMarks _ _).mp h with q|q|q <;> exact ig _ (tagActive sg q).2.2
  refine noRainbow (A:=marked (tag g P a b)) (B:=marked (tag g Q c d)) (C:=marked (tag g W e f))
    markedSym markedSym markedSym (fun _ _ _ => thin) (fun _ _ _ => thin)
    (fun _ _ _ => thin) ?_ i j k (adj x) (adj y) (adj z)
    ((splitMarks _ _).mp x) ((splitMarks _ _).mp y) ((splitMarks _ _).mp z)
  intro u v w uv vw wu
  obtain ⟨hu,hw,uw⟩ := tagActive sg (markedSym _ _ wu)
  have ne : u ≠ w := by rintro rfl; exact ig _ uw
  exact last u w hu hw uw (chain u v w ne (toPair uv) (toPair vw))

theorem prepare {g f : Graph n} (h : Base g f) (leaf : LeafInput g f)
    {r k : Nat} (res : Marked n r k) : TripleInput g f r k := by
  intro v x y z vx vy vz
  obtain ⟨P,p,a,b,first⟩ := leaf _ _ vx v v
  obtain ⟨Q,q,c,d,second⟩ := leaf _ _ vy v v
  obtain ⟨r,s,chain⟩ := closePair a b c d
  obtain ⟨W,w,e,t,last⟩ := leaf _ _ vz r s
  refine ⟨P,Q,W,p,q,w,?_⟩
  intro U nU
  let j : Graph n := fun i k => U i ∧ U k ∧ g i k
  let T := tag j P a b ++ tag j Q c d ++ tag j W e t
  have sj : Sym j := fun _ _ g' => ⟨g'.2.1,g'.1,h.sg _ _ g'.2.2⟩
  have ij : Irr j := fun i e => h.ig i e.2.2
  have inst : Instance j U T := by
    refine ⟨sj,ij,?_,fun _ _ e => ⟨e.1,e.2.1⟩,?_,?_,?_⟩
    · intro a b c d ab ac ad bc bd cd
      exact h.k4 _ _ _ _ ab.2.2 ac.2.2 ad.2.2 bc.2.2 bd.2.2 cd.2.2
    · intro i k hh
      unfold T at hh
      simp only [List.mem_append] at hh
      rcases hh with (t|t)|t <;> exact (tagmem.mp t).2.2.2.2
    · exact noClash sj ij chain (fun i k hi hk u => (last _ _ hi hk u.2.2).2)
    · simp only [T,List.length_append]
      have := taglen j P a b
      have := taglen j Q c d
      have := taglen j W e t
      omega
  obtain ⟨A,au,freeJ,avoid,size⟩ := res inst nU
  have fg : free g A := by
    constructor
    · intro i k hi hk loneIK
      refine freeJ.1 i k hi hk ⟨⟨au i hi,au k hk,loneIK.1⟩,?_⟩
      rintro ⟨l,il,kl⟩
      exact loneIK.2 ⟨l,il.2.2,kl.2.2⟩
    · intro i k l hi hk hl ik kl li
      exact freeJ.2 _ _ _ hi hk hl ⟨au i hi,au k hk,ik⟩
        ⟨au k hk,au l hl,kl⟩ ⟨au l hl,au i hi,li⟩
  have stop (i k : Fin n) (ai : A i) (ak : A k) :
      ¬ (marked (tag j P a b) i k ∨ marked (tag j Q c d) i k ∨ marked (tag j W e t) i k) := by
    intro m
    rcases (splitMarks i k).mpr m with ik|ki
    · exact avoid _ _ ik ai ak
    · exact avoid _ _ ki ak ai
  refine ⟨A,au,size,fg,?_,?_,?_⟩
  · intro i k hi hk ik
    exact stop _ _ hi.2 hk.2 (.inl (inTag sj hi.1 hk.1
      ⟨au _ hi.2,au _ hk.2,ik⟩ (first _ _ hi.1 hk.1 ik).1))
  · intro i k hi hk ik
    exact stop _ _ hi.2 hk.2 (.inr (.inl (inTag sj hi.1 hk.1
      ⟨au _ hi.2,au _ hk.2,ik⟩ (second _ _ hi.1 hk.1 ik).1)))
  · intro i k hi hk ik
    exact stop _ _ hi.2 hk.2 (.inr (.inr (inTag sj hi.1 hk.1
      ⟨au _ hi.2,au _ hk.2,ik⟩ (last _ _ hi.1 hk.1 ik).1)))
end Th14
