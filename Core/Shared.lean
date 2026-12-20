module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.NewEnd

@[expose] public section

namespace Th14
abbrev Graph (n : Nat) := Fin n → Fin n → Prop
abbrev SetV (n : Nat) := Fin n → Prop
abbrev Marks (n : Nat) := List (Fin n × Fin n)
variable {n : Nat}
def candidates (g : Graph n) (v y : Fin n) : SetV n :=
  fun i => g y i ∧ i ≠ v ∧ ¬ g v i ∧ ¬ lone g y i
def ext (g : Graph n) (v y : Fin n) : SetV n :=
  fun i => g y i ∧ i ≠ v ∧ ¬ g v i
def reserve (g : Graph n) (v y : Fin n) (P : SetV n) : Prop :=
  sub P (candidates g v y) ∧
  card (fun i => ext g v y i ∧ ¬P i) + min 1 (co g v y - 2) + 6 ≤ card (g y)
def pairEq (a b x y : Fin n) := (x = a ∧ y = b) ∨ (x = b ∧ y = a)
def singleMark (g : Graph n) (P : SetV n) (a b : Fin n) :=
  ∃ x y, ∀ i j, P i → P j → g i j → pairEq x y i j ∧ ¬pairEq a b i j
def LeafInput (g f : Graph n) :=
  ∀ v y, f v y → ∀ a b, ∃ P, reserve g v y P ∧ singleMark g P a b
def TripleInput (g f : Graph n) (r k : Nat) :=
  ∀ v x y z, f v x → f v y → f v z →
  ∃ P Q R, reserve g v x P ∧ reserve g v y Q ∧ reserve g v z R ∧
    ∀ U, r ≤ card U → ∃ A, sub A U ∧ k ≤ card A ∧ free g A ∧
      indep g (fun i => P i ∧ A i) ∧ indep g (fun i => Q i ∧ A i) ∧
      indep g (fun i => R i ∧ A i)
end Th14
