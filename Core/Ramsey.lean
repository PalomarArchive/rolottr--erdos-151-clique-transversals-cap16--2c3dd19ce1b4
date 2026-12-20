module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Extend

@[expose] public section

namespace Th14
variable {n r k : Nat}

/-- The lower guarantee H(n) ≥ k. For fixed r this states R(3,k) ≤ r. -/
def Guarantee (n k : Nat) := ∀ j : Graph n, Sym j → Irr j → triFree j →
    ∃ B, indep j B ∧ k ≤ card B

/-- Exact value in terms of consecutive guarantees. -/
def ExactH (n k : Nat) := Guarantee n k ∧ ¬ Guarantee n (k+1)

private theorem extractPoints {A : SetV n} (sz : r ≤ card A) :
    ∃ e : Fin r → Fin n, (∀ a b, e a = e b → a=b) ∧ ∀ i, A (e i) := by
  classical
  let l := (List.finRange n).filter (fun x => decide (A x))
  have le : r ≤ l.length := sz
  have nd : l.Nodup := (List.nodup_finRange n).filter _
  have lt (i : Fin r) : i.val < l.length := Nat.lt_of_lt_of_le i.isLt le
  let e (i : Fin r) := l[i.val]'(lt i)
  refine ⟨e,?_,?_⟩
  · intro a b eq
    exact Fin.ext ((List.Nodup.getElem_inj (xs:=l) (i:=a.val) (j:=b.val)
      (hi:=lt a) (hj:=lt b) nd).mp eq)
  · intro i
    have mem : e i ∈ l := List.getElem_mem _
    exact of_decide_eq_true (List.mem_filter.mp mem).2

theorem onSubset (ram : Guarantee r k) : Bound n r k := by
  classical
  intro j sj ij tj A sz
  obtain ⟨e,inj,ok⟩ := extractPoints sz
  let g : Graph r := fun x y => j (e x) (e y)
  obtain ⟨B,hb,kb⟩ := ram g (fun _ _ => sj _ _) (fun _ => ij _) (fun _ _ _ => tj _ _ _)
  let C : SetV n := fun i => ∃ a, B a ∧ e a = i
  refine ⟨C,?_,?_,?_⟩
  · rintro _ ⟨a,_,rfl⟩
    exact ok a
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb',rfl⟩
    exact hb a b ha hb'
  · let t := (List.finRange r).filter (fun a => decide (B a))
    let l := (List.finRange n).filter (fun i => @decide (C i) (Classical.propDecidable _))
    have nt : t.Nodup := (List.nodup_finRange r).filter _
    have nd : (t.map e).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {a b} ne eq => ne (inj a b eq)) nt
    have s : t.map e ⊆ l := by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      exact List.mem_filter.mpr ⟨by simp,@decide_eq_true (C (e a)) (Classical.propDecidable _)
        (show C (e a) from ⟨a,of_decide_eq_true (List.mem_filter.mp ha).2,rfl⟩)⟩
    have e' := nd.length_le_of_subset s
    rw [List.length_map] at e'
    exact Nat.le_trans kb e'

end Th14
