module

public import Core.UpstreamCheck

/-! The five conditional bounds follow from the corresponding theorems in
`Core.UpstreamCheck`, with definitions imported through `Core.Compare`. -/

@[expose] public section

namespace Erdos151
open Comparison SimpleGraph
variable {n : ℕ}

theorem fifteen (r5 : Ramsey 14 5) (r7 : Ramsey 23 7)
    (r9 : Ramsey 36 9) (r11 : Ramsey 50 11)
    (hn : 85 ≤ n) (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - min (Erdos151.H n) 15 :=
  OrderBounds.fifteen r5 r7 r9 r11 hn G hg

theorem sixteen (r6 : Ramsey 18 6) (r8 : Ramsey 28 8)
    (r10 : Ramsey 42 10) (r12 : Ramsey 59 12)
    (hn : 97 ≤ n) (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - min (Erdos151.H n) 16 :=
  OrderBounds.sixteen r6 r8 r10 r12 hn G hg

theorem guaranteeFifteen (r5 : Ramsey 14 5) (r7 : Ramsey 23 7)
    (r9 : Ramsey 36 9) (r11 : Ramsey 50 11) (r15 : Ramsey 87 15)
    (hn : 87 ≤ n) (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - 15 :=
  OrderBounds.guaranteeFifteen r5 r7 r9 r11 r15 hn G hg

theorem guaranteeSixteen (r6 : Ramsey 18 6) (r8 : Ramsey 28 8)
    (r10 : Ramsey 42 10) (r12 : Ramsey 59 12) (r16 : Ramsey 98 16)
    (hn : 98 ≤ n) (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - 16 :=
  OrderBounds.guaranteeSixteen r6 r8 r10 r12 r16 hn G hg

theorem transfer (r5 : Ramsey 14 5) (r6 : Ramsey 18 6)
    (r7 : Ramsey 23 7) (r8 : Ramsey 28 8)
    (r9 : Ramsey 36 9) (r10 : Ramsey 42 10)
    (r11 : Ramsey 50 11) (r12 : Ramsey 59 12)
    (scope : (85 ≤ n ∧ Erdos151.H n ≤ 15) ∨ (97 ≤ n ∧ Erdos151.H n ≤ 16))
    (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n :=
  OrderBounds.transfer r5 r6 r7 r8 r9 r10 r11 r12 scope G hg

end Erdos151
