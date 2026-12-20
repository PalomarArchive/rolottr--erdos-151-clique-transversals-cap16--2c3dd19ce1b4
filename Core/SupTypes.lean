module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Stage71

@[expose] public section

namespace Th14.Stage71
variable {n : Nat}
local notation "V" => Fin n

def TwoMarks (g : Graph n) (P : SetV n) : Prop :=
  ∃ a b c d, ∀ i j, P i → P j → g i j → pairEq a b i j ∨ pairEq c d i j

def OneMark (g : Graph n) (P : SetV n) : Prop :=
  ∃ a b, ∀ i j, P i → P j → g i j → pairEq a b i j

def Away (g : Graph n) (P : SetV n) (u : V) : Prop :=
  ∃ a b, ∀ i j, P i → P j → g i j → pairEq a b i j ∧ i ≠ u ∧ j ≠ u

def Beyond (g : Graph n) (P R : SetV n) : Prop :=
  ∃ a b, ∀ i j, P i → P j → g i j → pairEq a b i j ∧ ¬R i ∧ ¬R j

def Path4 (g : Graph n) (P : SetV n) : Prop :=
  ∃ a b c d, P = (fun i => i = a ∨ i = b ∨ i = c ∨ i = d) ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    g a b ∧ g b c ∧ g c d ∧ ¬g a c ∧ ¬g a d ∧ ¬g b d

def boosted (g : Graph n) (v y : V) (P : SetV n) : Prop :=
  sub P (candidates g v y) ∧
  card (fun i => ext g v y i ∧ ¬ P i) + min 1 (co g v y - 2) + 7 ≤ card (g y)

def LeafOptions (g : Graph n) (v y : V) : Prop :=
  (∀ u, ∃ P, reserve g v y P ∧ Away g P u) ∧
  ∃ P, boosted g v y P ∧ (TwoMarks g P ∨ Path4 g P)

def Prepared (g : Graph n) (P Q R : SetV n) : Prop :=
  ∀ U : SetV n, ∃ M : Marks n, suitable g U M ∧
    ∀ i j, U i → U j → g i j →
      ((P i ∧ P j) ∨ (Q i ∧ Q j) ∨ (R i ∧ R j)) → marked M i j

def Adapters (g : Graph n) : Prop :=
  (∀ x y z P Q, sub P (g x) → sub Q (g y) → TwoMarks g P → OneMark g Q → ∃ u, ∀ R, sub R (g z) → Away g R u → Prepared g P Q R) ∧
  (∀ x y P Q R, sub P (g x) → sub Q (g y) → TwoMarks g P → TwoMarks g Q → indep g R → Prepared g P Q R) ∧
  (∀ P Q R, Path4 g P → Beyond g Q P → Beyond g R P → Prepared g P Q R)

end Th14.Stage71
