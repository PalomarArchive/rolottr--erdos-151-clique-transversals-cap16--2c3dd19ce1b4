module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.MarkDef

@[expose] public section

namespace Th14
variable {n : Nat}

def Bound (n r k : Nat) := ∀ (j : Graph n), Sym j → Irr j → triFree j →
  ∀ A : SetV n, r ≤ card A → ∃ B : SetV n, sub B A ∧ indep j B ∧ k ≤ card B

private theorem addPoint {g c : Graph n} {s U : SetV n} (sg : Sym g) (ig : Irr g)
    (k4 : K4Free g) (cap : ∀ a, U a → ¬s a → card (fun x => U x ∧ g a x) ≤ 7)
    (links : Links (numV:=n)) (ok : adm g c s) (su : sub s U) (v : Fin n) (uv : U v) :
    ∃ d : Graph n, adm g d (fun x => s x ∨ x=v) ∧
      ∀ x y, s x → s y → (d x y ↔ c x y) := by
  classical
  by_cases hv : s v
  · refine ⟨c, ⟨ok.1, ?_⟩, fun _ _ _ _ => Iff.rfl⟩
    intro x y z hx hy hz
    exact ok.2 x y z (hx.elim id fun e => e.symm ▸ hv)
      (hy.elim id fun e => e.symm ▸ hv) (hz.elim id fun e => e.symm ▸ hv)
  let t : SetV n := fun x => s x ∧ g v x
  have sm : card t ≤ 7 := Nat.le_trans
    (mono (A:=t) (B:=fun x => U x ∧ g v x) (fun x h => ⟨su x h.1,h.2⟩)) (cap v uv hv)
  obtain ⟨d,hd⟩ := links g c t sg ig ok.1 sm
    (fun x y z hx hy hz a b cc => k4 v x y z hx.2 hy.2 hz.2 a (sg _ _ cc) b)
  let e : Graph n := fun x y => if x = v then d y else if y = v then d x else c x y
  have nev : ∀ x, s x → x ≠ v := by
    intro x hx h
    exact hv (h ▸ hx)
  have old : ∀ x y, s x → s y → (e x y ↔ c x y) := by
    intro x y hx hy
    simp [e, nev x hx, nev y hy]
  have se : Sym e := by
    intro x y
    by_cases h : x = v <;> by_cases k : y = v <;> simp [e,h,k]
    exact ok.1 x y
  refine ⟨e, ⟨se, ?_⟩,old⟩
  have atV (x y : Fin n) (hx : s x) (hy : s y) (ax : g v x) (ay : g y v) (xy : g x y) :
      ¬ (e v x ∧ e x y ∧ e y v) ∧ ¬ (¬e v x ∧ ¬e x y ∧ ¬e y v) := by
    have H := hd x y ⟨hx,ax⟩ ⟨hy,sg _ _ ay⟩ xy
    rw [old x y hx hy]
    simp only [e,ite_eq_left, ite_eq_right (nev y hy)]
    grind
  intro x y z a b cc xy yz zx
  rcases a with hx | rfl
  · rcases b with hy | rfl
    · rcases cc with hz | rfl
      · rw [old _ _ hx hy,old _ _ hy hz,old _ _ hz hx]
        exact ok.2 x y z hx hy hz xy yz zx
      · have := atV x y hx hy zx yz xy
        grind
    · rcases cc with hz | rfl
      · have := atV z x hz hx yz xy zx
        grind
      · exact False.elim (ig _ yz)
  · rcases b with hy | rfl
    · rcases cc with hz | rfl
      · exact atV y z hy hz xy zx yz
      · exact False.elim (ig _ zx)
    · exact False.elim (ig _ xy)

theorem iterate {g : Graph n} {U : SetV n} (sg : Sym g) (ig : Irr g)
    (k4 : K4Free g) (s : SetV n) (cap : ∀ a, U a → ¬s a → card (fun x => U x ∧ g a x) ≤ 7)
    (links : Links (numV:=n)) (l : List (Fin n)) (inU : ∀ x ∈ l, U x)
    (su : sub s U) (c : Graph n) (ok : adm g c s) :
    ∃ d : Graph n, adm g d (fun x => s x ∨ x ∈ l) ∧
      ∀ x y, s x → s y → (d x y ↔ c x y) := by
  induction l generalizing s c with
  | nil => exact ⟨c, by simpa using ok,fun _ _ _ _ => Iff.rfl⟩
  | cons a t ih =>
    obtain ⟨d,hd,ed⟩ := addPoint sg ig k4 cap links ok su a (inU a (by simp))
    obtain ⟨f,hf,ef⟩ := ih (fun x => s x ∨ x=a) (fun x hx nx => cap x hx (fun y => nx (.inl y)))
      (fun x h => inU x (List.mem_cons_of_mem _ h)) (by rintro x (h|rfl); exact su _ h; exact inU _ (by simp)) d hd
    exact ⟨f,by simpa [or_assoc] using hf,fun x y hx hy =>
      (ef x y (Or.inl hx) (Or.inl hy)).trans (ed x y hx hy)⟩

def Univ : SetV n := fun _ => True

theorem universeN : card (Univ (n:=n)) = n := by
  classical
  unfold card
  rw [List.filter_eq_self.mpr (by intro x _; apply decide_eq_true; trivial)]
  simp

theorem project {g c : Graph n} {U : SetV n} (sg : Sym g) (ig : Irr g)
    (ok : adm g c U) :
    ∃ j : Graph n, Sym j ∧ Irr j ∧ triFree j ∧
      (∀ A : SetV n, sub A U → indep j A → free g A) ∧
      (∀ x y, j x y → U y ∧ g x y ∧ (lone g x y ∨ c x y)) ∧
      ∀ x y, U x → U y → g x y → c x y → j x y := by
  let j : Graph n := fun x y => U x ∧ U y ∧ g x y ∧ (lone g x y ∨ c x y)
  have red (x y z : Fin n) (xy : j x y) (yz : j y z) (zx : j z x) : c x y :=
    xy.2.2.2.resolve_left (fun h => h.2 ⟨z,sg _ _ zx.2.2.1,yz.2.2.1⟩)
  refine ⟨j,?_,fun x h => ig _ h.2.2.1,?_,?_,fun _ _ h => h.2, fun _ _ ux uy e r => ⟨ux,uy,e,.inr r⟩⟩
  · intro x y h
    refine ⟨h.2.1,h.1,sg x y h.2.2.1,?_⟩
    rcases h.2.2.2 with l|r
    · exact Or.inl ⟨sg x y l.1, by rintro ⟨z,a,b⟩; exact l.2 ⟨z,b,a⟩⟩
    · exact Or.inr (ok.1 x y r)
  · intro x y z xy yz zx
    exact (ok.2 x y z xy.1 yz.1 zx.1 xy.2.2.1 yz.2.2.1 zx.2.2.1).1
      ⟨red x y z xy yz zx,red y z x yz zx xy,red z x y zx xy yz⟩
  · intro A subA ii
    have blue (x y : Fin n) (hx : A x) (hy : A y) (e : g x y) : ¬ c x y :=
      fun h => ii x y hx hy ⟨subA _ hx,subA _ hy,e,Or.inr h⟩
    refine ⟨fun x y hx hy h => ii _ _ hx hy ⟨subA _ hx,subA _ hy,h.1,Or.inl h⟩,?_⟩
    intro x y z hx hy hz xy yz zx
    exact (ok.2 x y z (subA _ hx) (subA _ hy) (subA _ hz) xy yz zx).2
      ⟨blue x y hx hy xy,blue y z hy hz yz,blue z x hz hx zx⟩

theorem rooted {g : Graph n} {U : SetV n} (sg : Sym g) (ig : Irr g) (k4 : K4Free g)
    (links : Links (numV:=n)) (cap : ∀ a, card (fun x => U x ∧ g a x) ≤ 7)
    (r : Fin n) (ru : U r) :
    ∃ j : Graph n, Sym j ∧ Irr j ∧ triFree j ∧
      (∀ A : SetV n, sub A U → indep j A → free g A) ∧ ∀ x, j r x → lone g r x := by
  classical
  let c : Graph n := fun x y => x ≠ r ∧ y ≠ r
  let s : SetV n := fun x => U x ∧ (x = r ∨ g r x)
  have ok : adm g c s := by
    refine ⟨fun _ _ h => h.symm,?_⟩
    intro x y z hx hy hz xy yz zx
    constructor
    · rintro ⟨a,b,_⟩
      exact k4 r x y z (hx.2.resolve_left a.1) (hy.2.resolve_left a.2)
        (hz.2.resolve_left b.2) xy (sg _ _ zx) yz
    · have hxy : x ≠ y := by rintro rfl; exact ig _ xy
      have hyz : y ≠ z := by rintro rfl; exact ig _ yz
      have hzx : z ≠ x := by rintro rfl; exact ig _ zx
      unfold c
      grind
  let l := (List.finRange n).filter (fun x => decide (U x))
  have mem (x : Fin n) : x ∈ l ↔ U x := by simp [l]
  obtain ⟨d,hd,keep⟩ := iterate sg ig k4 s (fun a _ _ => cap a) links l (fun x => (mem x).mp)
    (fun _ h => h.1) c ok
  have good : adm g d U := ⟨hd.1,fun x y z hx hy hz => hd.2 x y z
    (Or.inr ((mem x).mpr hx)) (Or.inr ((mem y).mpr hy)) (Or.inr ((mem z).mpr hz))⟩
  obtain ⟨j,sj,ij,tj,pr,edge,_⟩ := project sg ig good
  refine ⟨j,sj,ij,tj,pr,?_⟩
  intro x h
  obtain ⟨ux,rx,lx⟩ := edge r x h
  exact lx.resolve_right (fun rd => ((keep r x ⟨ru,Or.inl rfl⟩ ⟨ux,Or.inr rx⟩).mp rd).1 rfl)
end Th14
