module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Shared

@[expose] public section

namespace Th14
variable {n : Nat}
def marked (P : Marks n) : Graph n :=
  fun x y => (x,y) ∈ P ∨ (y,x) ∈ P
def endpoint (P : Marks n) (x : Fin n) := ∃ y, marked P x y
def ord (f : Graph n) (P : Marks n) (x : Fin n) := core f x ∧ ¬endpoint P x
def seeing (g : Graph n) (P : Marks n) (x : Fin n) :=
  ∃ a b, (a,b) ∈ P ∧ g x a ∧ g x b
noncomputable def hits (g : Graph n) (P : Marks n) (x : Fin n) : Nat := by
  classical
  exact (P.filter (fun i => decide (g x i.1 ∧ g x i.2))).length
def avoids (P : Marks n) (A : SetV n) := ∀ a b, (a,b) ∈ P → A a → A b → False
noncomputable def live (P : Marks n) (R : SetV n) : Marks n := by
  classical
  exact P.filter fun i => decide (R i.1 ∧ R i.2)
def triFree (g : Graph n) := ∀ a b c, g a b → g b c → g c a → False
def adm (g c : Graph n) (U : SetV n) := Sym c ∧
  ∀ x y z, U x → U y → U z → g x y → g y z → g z x →
  ¬ (c x y ∧ c y z ∧ c z x) ∧ ¬ (¬c x y ∧ ¬c y z ∧ ¬c z x)
def red (c : Graph n) (P : Marks n) := ∀ a b, (a,b) ∈ P → c a b
structure Instance (g : Graph n) (U : SetV n) (P : Marks n) : Prop where
  sg : Sym g
  ig : Irr g
  k4 : K4Free g
  active : ∀ a b, g a b → U a ∧ U b
  valid : ∀ a b, (a,b) ∈ P → g a b
  tf : triFree (marked P)
  len : P.length ≤ 3
def wins (g : Graph n) (R : SetV n) (P : Marks n) (k : Nat) :=
  ∃ A, sub A R ∧ free g A ∧ avoids P A ∧ k ≤ card A
def CritA (g : Graph n) (U : SetV n) (P : Marks n) :=
  ∀ R, sub R U → 28 ≤ card R → (live P R).length ≤ 2 → wins g R P 8
def CritB (g : Graph n) (U : SetV n) (P : Marks n) :=
  ∀ R, sub R U → 26 ≤ card R → avoids P R → ∀ z, R z →
    card (lone g z) ≤ 2 → wins g R P 8
def Labels3 (g : Graph n) (P : Marks n) :=
  ∃ c, adm g c (endpoint P) ∧ red c P
def Labels2 (g : Graph n) (P : Marks n) :=
  ∃ c, adm g c (fun x => endpoint P x ∨ seeing g P x) ∧ red c P
def Marked (n r k : Nat) := ∀ {g : Graph n} {U P}, Instance g U P → r ≤ card U → wins g U P k
end Th14
