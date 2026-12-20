module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Std

@[expose] public section

namespace Th14
variable {numV : Nat}
noncomputable def card (P : (Fin numV → Prop)) : Nat := by
  classical
  exact ((List.finRange numV).filter (fun x => decide (P x))).length

def sub (A B : (Fin numV → Prop)) := ∀ x, A x → B x
def Sym (g : (Fin numV → Fin numV → Prop)) := ∀ x y, g x y → g y x
def Irr (g : (Fin numV → Fin numV → Prop)) := ∀ x, ¬ g x x
def K4Free (g : (Fin numV → Fin numV → Prop)) := ∀ a b c d, g a b → g a c → g a d → g b c → g b d → g c d → False
def indep (g : (Fin numV → Fin numV → Prop)) (A : (Fin numV → Prop)) := ∀ x y, A x → A y → ¬g x y
def lone (g : (Fin numV → Fin numV → Prop)) (x y : (Fin numV)) := g x y ∧ ¬∃ z, g x z ∧ g y z
def free (g : (Fin numV → Fin numV → Prop)) (A : (Fin numV → Prop)) := indep (lone g) A ∧
  ∀ x y z, A x → A y → A z → g x y → g y z → g z x → False
def core (f : (Fin numV → Fin numV → Prop)) (x : (Fin numV)) := ∃ y, f x y
def both (g : (Fin numV → Fin numV → Prop)) (x y : (Fin numV)) : (Fin numV → Prop) := fun z => g x z ∧ g y z
noncomputable def co (g : (Fin numV → Fin numV → Prop)) (x y : (Fin numV)) := card (both g x y)
structure Base (g f : (Fin numV → Fin numV → Prop)) : Prop where
  sg : Sym g
  ig : Irr g
  k4 : K4Free g
  sf : Sym f
  incl : ∀ a b, f a b → g a b
  nonempty : ∃ a b, f a b
  mindeg : ∀ a, core f a → 8 ≤ card (f a)
  codeg : ∀ a b, f a b → 2 ≤ co f a b
def Star (g f : (Fin numV → Fin numV → Prop)) := ∀ a b, f a b →
  ∀ x y z, both f a b x → both f a b y → both f a b z →
    x ≠ y → x ≠ z → y ≠ z →
    co f a b + min 1 (co g a x - 2) + min 1 (co g a y - 2) +
      min 1 (co g a z - 2) ≤ 6
end Th14
