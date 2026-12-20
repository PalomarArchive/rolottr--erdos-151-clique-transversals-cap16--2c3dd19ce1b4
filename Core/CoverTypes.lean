module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.PairTypes

@[expose] public section

namespace Th14.Stage71
variable {n : Nat}
/-- A set of k points whose removal lets the neighborhood avoid the marks. -/
def shield (P : Marks n) (R : SetV n) (k : Nat) :=
  ∃ D : SetV n, card D ≤ k ∧ avoids P (fun i => R i ∧ ¬D i)
end Th14.Stage71
