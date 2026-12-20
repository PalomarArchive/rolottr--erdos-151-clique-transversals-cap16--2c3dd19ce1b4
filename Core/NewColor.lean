module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.NewCounting

@[expose] public section

namespace Th14
variable {numV : Nat}
def Colorable (f : (Fin numV → Fin numV → Prop)) := ∃ c : (Fin numV → Fin numV → Prop), Sym c ∧ ∀ x y z, f x y → f y z → f z x →
  ¬ (c x y ∧ c y z ∧ c z x) ∧ ¬ (¬c x y ∧ ¬c y z ∧ ¬c z x)
def Minimal (f : (Fin numV → Fin numV → Prop)) := ¬ Colorable f ∧ ∀ j : (Fin numV → Fin numV → Prop), Sym j →
  (∀ x y, j x y → f x y) → (∃ x y, f x y ∧ ¬ j x y) → Colorable j

def Links := ∀ (E c : (Fin numV → Fin numV → Prop)) (s : (Fin numV → Prop)), Sym E → Irr E → Sym c → card s ≤ 7 →
  (∀ x y z, s x → s y → s z → E x y → E y z → E z x → False) →
  ∃ d : (Fin numV → Prop), ∀ x y, s x → s y → E x y →
    ¬ (d x ∧ d y ∧ c x y) ∧ ¬ (¬d x ∧ ¬d y ∧ ¬c x y)
end Th14
