module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Conclusion
public import Core.Criteria
public import Core.MarkLabels

@[expose] public section

namespace Th14.Stage71
variable {n : Nat}
def nb (g : Graph n) (U : SetV n) (x : Fin n) : SetV n := fun i => U i ∧ g x i
def commonU (g : Graph n) (U : SetV n) (x y : Fin n) : SetV n := fun i => U i ∧ g x i ∧ g y i
structure Pool (g : Graph n) (X : SetV n) (c : Nat) : Prop where
  tf : ∀ a b d, X a → X b → X d → g a b → g b d → g d a → False
  size : 7 ≤ card X + c
structure PairData (g : Graph n) (U : SetV n) (P : Marks n) (x y : Fin n)
    (X Y : SetV n) (c : Nat) : Prop where
  ux : U x
  uy : U y
  ex : ¬ endpoint P x
  ey : ¬ endpoint P y
  xy : g x y
  dx : 8 ≤ card (nb g U x)
  dy : 8 ≤ card (nb g U y)
  code : c = card (commonU g U x y)
  low : 2 ≤ c
  left : ∀ i, X i → U i ∧ g x i ∧ i ≠ y ∧ ¬ g y i ∧ ¬ lone g x i
  right : ∀ i, Y i → U i ∧ g y i ∧ i ≠ x ∧ ¬ g x i ∧ ¬ lone g y i
  poolX : Pool g X c
  poolY : Pool g Y c
  sum : 10 ≤ c + card X + card Y

structure Block (g : Graph n) (A : SetV n) (P : Marks n) : Prop where
  small : card A ≤ 4
  tf : ∀ i j k, A i → A j → A k → g i j → g j k → g k i → False
  valid : ∀ i j, (i,j) ∈ P → A i ∧ A j ∧ g i j
  full : ∀ i j, A i → A j → g i j → marked P i j

def Pick (g : Graph n) (X Y : SetV n) (c gain cost : Nat) :=
  ∃ (A B : SetV n) (M N : Marks n), sub A X ∧ sub B Y ∧ Block g A M ∧ Block g B N ∧
    gain ≤ c + card A + card B ∧ M.length + N.length ≤ cost
end Th14.Stage71
