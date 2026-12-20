module

public import Core.Defs
public import Core.Range

@[expose] public section

namespace Comparison
open Th14 SimpleGraph
variable {n k : ℕ}

open Classical in
noncomputable def points (P : SetV n) : Finset (Fin n) :=
  ((List.finRange n).filter (fun x => decide (P x))).toFinset

@[simp] theorem mem_points {P : SetV n} {i : Fin n} : i ∈ points P ↔ P i := by
  classical
  simp [points]

theorem size (P : SetV n) : (points P).card = Th14.card P := by
  classical
  exact List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)

theorem restore (s : Finset (Fin n)) : Th14.card (fun x => x ∈ s) = s.card := by
  rw [← size]
  congr 1
  ext i
  exact mem_points

theorem kFour (G : SimpleGraph (Fin n)) (h : G.CliqueFree 4) : K4Free G.Adj := by
  intro a b c d ab ac ad bc bd cd
  let P : SetV n := fun i => i = a ∨ i = b ∨ i = c ∨ i = d
  apply h (points P)
  refine ⟨?_,(size P).trans (card4 ab.ne ac.ne ad.ne bc.ne bd.ne cd.ne)⟩
  intro x hx y hy ne
  have px : P x := mem_points.mp hx
  have py : P y := mem_points.mp hy
  rcases px with rfl|rfl|rfl|rfl <;> rcases py with rfl|rfl|rfl|rfl
  all_goals first | contradiction | assumption | (apply Adj.symm; assumption)

theorem triangle (G : SimpleGraph (Fin n)) : G.CliqueFree 3 ↔ triFree G.Adj := by
  constructor
  · intro h a b c ab bc ca
    let P : SetV n := fun i => i = a ∨ i = b ∨ i = c
    apply h (points P)
    refine ⟨?_,(size P).trans (card3 ab.ne ca.ne.symm bc.ne)⟩
    intro x hx y hy ne
    have px : P x := mem_points.mp hx
    have py : P y := mem_points.mp hy
    rcases px with rfl|rfl|rfl <;> rcases py with rfl|rfl|rfl
    all_goals first | contradiction | assumption | (apply Adj.symm; assumption)
  · intro h s cs
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := of_three (A:=fun x => x ∈ s)
      (by rw [restore,cs.card_eq])
    exact h a b c (cs.isClique ha hb ab) (cs.isClique hb hc bc) (cs.isClique hc ha ac.symm)

def Ramsey (n k : ℕ) := ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
  ∃ s, G.IsNIndepSet k s

theorem ramsey_iff : Ramsey n k ↔ Guarantee n k := by
  constructor
  · intro h g sg ig tg
    let G : SimpleGraph (Fin n) := ⟨g,⟨sg⟩,⟨ig⟩⟩
    obtain ⟨s,hs⟩ := h G ((triangle G).mpr tg)
    refine ⟨fun i => i ∈ s,?_,by rw [restore,hs.card_eq]⟩
    intro i j hi hj ij
    have e : G.Adj i j := ij
    exact hs.isIndepSet hi hj e.ne e
  · intro h G tf
    obtain ⟨B,hb,sz⟩ := h G.Adj (fun _ _ => Adj.symm) (fun _ => G.irrefl) ((triangle G).mp tf)
    obtain ⟨s,sub,eq⟩ := Finset.exists_subset_card_eq (s:=points B) (n:=k)
      (by rw [size]; exact sz)
    exact ⟨s,⟨fun {_} hi {_} hj _ => hb _ _ (mem_points.mp (sub hi)) (mem_points.mp (sub hj)),eq⟩⟩

theorem H_eq (n : ℕ) : Erdos151.H n = Th14.H n := by
  let S : Set ℕ := {k | Ramsey n k}
  have top : Th14.H n ∈ S := ramsey_iff.mpr (exactMinimum n).1
  have upper : ∀ k ∈ S, k ≤ Th14.H n := fun k h => (characterize n k).mp (ramsey_iff.mp h)
  change sSup S = _
  exact le_antisymm (csSup_le ⟨_,top⟩ (fun k => upper k)) (le_csSup ⟨_,fun {k} => upper k⟩ top)

theorem H_attained (n : ℕ) : Ramsey n (Erdos151.H n) ∧ Erdos151.H n ≤ n := by
  rw [H_eq]
  exact ⟨ramsey_iff.mpr (exactMinimum n).1,feasible (exactMinimum n).1⟩

theorem hits (G : SimpleGraph (Fin n)) (P : SetV n) :
    Transversal G.Adj P ↔ G.IsCliqueTransversal (points P) := by
  constructor
  · intro h s big
    obtain ⟨⟨cl,maximal⟩,sz⟩ := big
    have eq : Th14.card (fun i => i ∈ s) = s.card := restore s
    obtain ⟨x,hx,px⟩ := h (fun i => i ∈ s) (by omega)
      (fun i j hi hj ne => cl hi hj ne) (by
        intro D inc clique i di
        have cd : G.IsClique (points D : Set (Fin n)) :=
          fun {_} hx {_} hy ne => clique _ _ (mem_points.mp hx) (mem_points.mp hy) ne
        exact maximal cd (fun _ hi => mem_points.mpr (inc _ hi)) (mem_points.mpr di))
    exact ⟨x,hx,mem_points.mpr px⟩
  · intro h C sz cl maximal
    have big : G.IsBigMaximalClique (points C) := by
      refine ⟨⟨?_,?_⟩,by rw [size]; exact sz⟩
      · exact fun {_} hx {_} hy ne => cl _ _ (mem_points.mp hx) (mem_points.mp hy) ne
      · intro s cs inc i hi
        exact mem_points.mpr (maximal (fun x => x ∈ s) (fun _ cx => inc (mem_points.mpr cx))
          (fun _ _ hx hy ne => cs hx hy ne) i hi)
    obtain ⟨x,hx,px⟩ := h _ big
    exact ⟨x,mem_points.mp hx,mem_points.mp px⟩

theorem complement (G : SimpleGraph (Fin n)) (h : G.CliqueFree 4) (hk : k ≤ n) :
    HasFree G.Adj k ↔ G.cliqueTransversalNumber ≤ n-k := by
  rw [literal (fun _ _ => Adj.symm) (fun _ => G.irrefl) (kFour G h) k hk]
  let S : Set ℕ := {m | ∃ T : Finset (Fin n), G.IsCliqueTransversal T ∧ T.card = m}
  change _ ↔ sInf S ≤ n-k
  constructor
  · rintro ⟨T,ht,sz⟩
    exact le_trans (Nat.sInf_le (s:=S) (m:=Th14.card T) ⟨points T,(hits G T).mp ht,size T⟩) sz
  · intro le
    have someT : S.Nonempty := by
      refine ⟨_,Finset.univ,?_,rfl⟩
      intro s hs
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < s.card from Nat.lt_of_lt_of_le (by decide : 0 < 2) hs.2)
      exact ⟨x,hx,Finset.mem_univ _⟩
    obtain ⟨T,ht,eq⟩ := Nat.sInf_mem someT
    have et : points (fun i => i ∈ T) = T := by ext; simp
    refine ⟨fun i => i ∈ T,(hits G _).mpr (by rwa [et]),?_⟩
    rw [restore,eq]
    exact le

end Comparison
