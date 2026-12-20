module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Shared

@[expose] public section

namespace Th14
variable {n : Nat}
structure Ring4 (f : Graph n) (v a b c d : Fin n) : Prop where
  va : f v a
  vb : f v b
  vc : f v c
  vd : f v d
  ab : f a b
  bc : f b c
  cd : f c d
  da : f d a
  ac : a ≠ c
  bd : b ≠ d

def spokes (L : Graph n) (v a b c d : Fin n) := L v a ∧ L v b ∧ L v c ∧ L v d

def alternating (L : Graph n) (v a b c d : Fin n) := ∃ k : Graph n, Sym k ∧
  (∀ x y z, L x y → L y z → L z x →
    ¬ (k x y ∧ k y z ∧ k z x) ∧ ¬ (¬k x y ∧ ¬k y z ∧ ¬k z x)) ∧
  ((k v a ∧ ¬k v b ∧ k v c ∧ ¬k v d) ∨ (¬k v a ∧ k v b ∧ ¬k v c ∧ k v d))

def AltMin (L : Graph n) (v a b c d : Fin n) :=
  ¬alternating L v a b c d ∧ ∀ j : Graph n, Sym j →
    (∀ x y, j x y → L x y) → (∃ x y, L x y ∧ ¬ j x y) →
    spokes j v a b c d → alternating j v a b c d

noncomputable def flagN (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0
noncomputable def cycleCount (L : Graph n) (a b c d : Fin n) :=
  flagN (L a b) + flagN (L b c) + flagN (L c d) + flagN (L d a)
end Th14
