module

public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Conditional clique-transversal bounds for Erdős problem 151

[Erdős problem 151](https://www.erdosproblems.com/151) asks whether every graph on
`n` vertices admits a clique transversal of size at most `n - H n`. We restrict to
graphs without a four-clique. For orders at least 85 we cap the saving at 15,
and for orders at least 97 we cap it at 16. The two guarantees use extra
Ramsey bounds to remove the minimum. The last theorem recovers the conjectured
inequality only under the stated ceiling on `H n`. We do not prove that ceiling
for any order in the indicated ranges. All numerical Ramsey bounds are hypotheses.

The definitions of the transversal number and `H` come from Formal Conjectures
(commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`, copyright 2025–2026
The Formal Conjectures Authors, Apache-2.0). See NOTICE for the order-71
library of Carlos Ibáñez Sánchez on which the proofs build.
-/

@[expose] public section

namespace SimpleGraph
variable {V : Type*}

/-- `s` is a maximal clique of `G` with at least two vertices. -/
def IsBigMaximalClique (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- `T` meets every maximal clique of `G` with at least two vertices. -/
def IsCliqueTransversal (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, G.IsBigMaximalClique s → ∃ v ∈ s, v ∈ T

/-- The clique transversal number $\tau(G)$: the minimal number of vertices that meet every
maximal clique of `G` with at least two vertices, so isolated vertices are not counted. -/
noncomputable def cliqueTransversalNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k}

end SimpleGraph

namespace Erdos151

open SimpleGraph

/-- $H(n)$: the largest `k` such that every triangle-free graph on `n` vertices contains an
independent set on `k` vertices. -/
noncomputable def H (n : ℕ) : ℕ :=
  sSup {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}

end Erdos151

namespace Comparison

/-- The Ramsey upper bound R(3,k) ≤ n. Every triangle-free graph on n vertices
has an independent set of size k. -/
def Ramsey (n k : ℕ) := ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
  ∃ s, G.IsNIndepSet k s

end Comparison

namespace Erdos151
open Comparison SimpleGraph
variable {n : ℕ}

theorem fifteen (r5 : Ramsey 14 5) (r7 : Ramsey 23 7)
    (r9 : Ramsey 36 9) (r11 : Ramsey 50 11)
    (hn : 85 ≤ n) (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - min (Erdos151.H n) 15 := by
  sorry

theorem sixteen (r6 : Ramsey 18 6) (r8 : Ramsey 28 8)
    (r10 : Ramsey 42 10) (r12 : Ramsey 59 12)
    (hn : 97 ≤ n) (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - min (Erdos151.H n) 16 := by
  sorry

theorem guaranteeFifteen (r5 : Ramsey 14 5) (r7 : Ramsey 23 7)
    (r9 : Ramsey 36 9) (r11 : Ramsey 50 11) (r15 : Ramsey 87 15)
    (hn : 87 ≤ n) (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - 15 := by
  sorry

theorem guaranteeSixteen (r6 : Ramsey 18 6) (r8 : Ramsey 28 8)
    (r10 : Ramsey 42 10) (r12 : Ramsey 59 12) (r16 : Ramsey 98 16)
    (hn : 98 ≤ n) (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - 16 := by
  sorry

theorem transfer (r5 : Ramsey 14 5) (r6 : Ramsey 18 6)
    (r7 : Ramsey 23 7) (r8 : Ramsey 28 8)
    (r9 : Ramsey 36 9) (r10 : Ramsey 42 10)
    (r11 : Ramsey 50 11) (r12 : Ramsey 59 12)
    (scope : (85 ≤ n ∧ Erdos151.H n ≤ 15) ∨ (97 ≤ n ∧ Erdos151.H n ≤ 16))
    (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  sorry

end Erdos151
