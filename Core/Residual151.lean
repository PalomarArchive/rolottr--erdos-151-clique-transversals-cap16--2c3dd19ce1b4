module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Std

@[expose] public section

/- Two conditional steps of Excepcion53.md, using a labelled residual R = Fin 27.
   True means red. The ambient lone-edge relation is L. The Ramsey fact and
   the one-vertex extension lemma are hypotheses, not postulated axioms. -/
namespace Casibus.Erdos151.Residual

abbrev R := Fin 27
abbrev Graph := R → R → Prop

def Symm (E : Graph) := ∀ x y, E x y → E y x
def NoTri (E : Graph) := ∀ x y z, E x y → E y z → E z x → False
def NonMono (c : Graph) (x y z : R) :=
  ¬ (c x y ∧ c y z ∧ c z x) ∧ ¬ (¬c x y ∧ ¬c y z ∧ ¬c z x)
def Good (E c : Graph) (s : R → Prop) :=
  Symm c ∧ ∀ x y z, s x → s y → s z → E x y → E y z → E z x → NonMono c x y z
def Extends (c c' : Graph) (s : R → Prop) :=
  ∀ x y, s x → s y → (c' x y ↔ c x y)
def Step (E : Graph) := ∀ (c : Graph) (s : R → Prop) (v : R),
  Good E c s → ∃ c', Good E c' (fun x => s x ∨ x = v) ∧ Extends c c' s

theorem extendMany (E : Graph) (step : Step E) (l : List R)
    (c : Graph) (s : R → Prop) (h : Good E c s) :
    ∃ c', Good E c' (fun x => s x ∨ x ∈ l) ∧ Extends c c' s := by
  induction l generalizing s c with
  | nil =>
    refine ⟨c, ?_, fun _ _ _ _ => Iff.rfl⟩
    simpa using h
  | cons a t ih =>
    obtain ⟨d,hd,he⟩ := step c s a h
    obtain ⟨f,hf,hg⟩ := ih d _ hd
    refine ⟨f, ?_, fun x y hx hy =>
      (hg x y (Or.inl hx) (Or.inl hy)).trans (he x y hx hy)⟩
    simpa [or_assoc] using hf

def Ramsey23 := ∀ (J : Graph), Symm J → (∀ x, ¬J x x) → NoTri J →
  ∀ ban : Fin 4 → R, ∃ f : Fin 7 → R,
    (∀ i j, f i = f j → i = j) ∧ (∀ i j, f i ≠ ban j) ∧ (∀ i j, ¬J (f i) (f j))

def Free8 (E L : Graph) (f : Fin 8 → R) :=
  (∀ i j, f i = f j → i = j) ∧
  (∀ i j, ¬ L (f i) (f j)) ∧
  (∀ i j k, E (f i) (f j) → E (f j) (f k) → E (f k) (f i) → False)

theorem residual (E L : Graph) (r : R)
    (se : Symm E) (sl : Symm L) (irr : ∀ x, ¬E x x)
    (le : ∀ x y, L x y → E x y)
    (lone : ∀ x y z, L x y → E y z → E z x → False)
    (link : ∀ x y z, E r x → E r y → E r z → E x y → E y z → E z x → False)
    (step : Step E) (ram : Ramsey23)
    (small : ∀ f, ¬ Free8 E L f) :
    ¬ ∃ b : Fin 3 → R, ∀ x, L r x → ∃ i, b i = x := by
  classical
  rintro ⟨b,hb⟩
  let s := fun x => x = r ∨ E r x
  let c : Graph := fun x y => x ≠ r ∧ y ≠ r
  have hc : Good E c s := by
    refine ⟨fun _ _ h => ⟨h.2,h.1⟩, ?_⟩
    intro x y z hx hy hz ex ey ez
    constructor
    · rintro ⟨h1,h2,h3⟩
      exact link x y z (hx.resolve_left h1.1) (hy.resolve_left h2.1)
        (hz.resolve_left h3.1) ex ey ez
    · rintro ⟨h1,h2,h3⟩
      have nxy : x ≠ y := by rintro rfl; exact irr x ex
      have nyz : y ≠ z := by rintro rfl; exact irr y ey
      have nzx : z ≠ x := by rintro rfl; exact irr z ez
      unfold c at h1 h2 h3
      grind
  obtain ⟨d,hd,he⟩ := extendMany E step (List.finRange 27) c s hc
  have col : ∀ x y z, E x y → E y z → E z x → NonMono d x y z := by
    intro x y z
    exact hd.2 x y z (by simp) (by simp) (by simp)
  let J : Graph := fun x y => L x y ∨ E x y ∧ d x y
  have je : ∀ x y, J x y → E x y := fun x y h => h.elim (le x y) And.left
  have sj : Symm J := fun x y h =>
    h.elim (fun a => Or.inl (sl x y a)) (fun a => Or.inr ⟨se x y a.1,hd.1 x y a.2⟩)
  have jt : NoTri J := by
    intro x y z a b' c'
    have h1 := je x y a
    have h2 := je y z b'
    have h3 := je z x c'
    exact (col x y z h1 h2 h3).1
      ⟨(a.resolve_left (fun h => lone x y z h h2 h3)).2,
       (b'.resolve_left (fun h => lone y z x h h3 h1)).2,
       (c'.resolve_left (fun h => lone z x y h h1 h2)).2⟩
  let ban : Fin 4 → R := Fin.cases r b
  obtain ⟨f,fi,avoid,ind⟩ := ram J sj (fun x h => irr x (je x x h)) jt ban
  have fr : ∀ i, f i ≠ r := fun i => avoid i 0
  have jr : ∀ i, ¬J r (f i) := by
    intro i h
    rcases h with l | ⟨e,red⟩
    · obtain ⟨j,hj⟩ := hb _ l
      exact avoid i j.succ hj.symm
    · exact ((he r _ (Or.inl rfl) (Or.inr e)).mp red).1 rfl
  let g : Fin 8 → R := Fin.cases r f
  have gi : ∀ i j, g i = g j → i = j := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp
    · exact fun h => False.elim (fr _ h.symm)
    · exact fun h => False.elim (fr _ h)
    · exact fun h => congrArg Fin.succ (fi _ _ h)
  have gj : ∀ i j, ¬J (g i) (g j) := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun h => irr r (je r r h)
    · exact jr _
    · exact fun h => jr _ (sj _ _ h)
    · exact ind _ _
  apply small g
  refine ⟨gi, fun i j h => gj i j (Or.inl h), ?_⟩
  intro i j k e1 e2 e3
  exact (col _ _ _ e1 e2 e3).2 ⟨fun h => gj i j (Or.inr ⟨e1,h⟩),
    fun h => gj j k (Or.inr ⟨e2,h⟩), fun h => gj k i (Or.inr ⟨e3,h⟩)⟩

theorem exchange {V : Type} (core other neighbors I I' : V → Prop)
    (diff : ∀ x, ¬core x → (I x ↔ I' x))
    (h : ∀ x, core x → other x ∨ neighbors x ∧ ¬I x)
    (h' : ∀ x, core x → other x ∨ neighbors x ∧ ¬I' x) :
    ∀ x, (other x ∨ neighbors x ∧ ¬(I x ∨ I' x)) ↔
         (other x ∨ neighbors x ∧ ¬I x) := by
  intro x
  by_cases hx : core x
  · have := h x hx
    have := h' x hx
    grind
  · simp [diff x hx]

end Casibus.Erdos151.Residual
