module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Descent

@[expose] public section

namespace Th14
namespace Stage71
variable {n : Nat}
local notation "Vert" => Fin n
local notation "Edge" => Fin n → Fin n → Prop

def suitable (g : Graph n) (U : SetV n) (P : Marks n) : Prop :=
  P.length ≤ 5 ∧ card (endpoint P) ≤ 8 ∧
  (∀ a b, (a,b) ∈ P → U a ∧ U b ∧ g a b) ∧
  ∃ c, adm g c (endpoint P) ∧ red c P


def Selectable (n r k : Nat) := ∀ (g : Graph n) (U : SetV n) (P : Marks n),
  Sym g → Irr g → K4Free g → r ≤ card U → suitable g U P →
  ∃ T, sub T U ∧ k ≤ card T ∧ free g T ∧ avoids P T

def leaves (x y z : Fin n) : SetV n := fun i => i=x ∨ i=y ∨ i=z

noncomputable def total (g : Graph n) (J : SetV n) (a x y z : Fin n) :=
  card J + min 1 (co g a x - 2) + min 1 (co g a y - 2) + min 1 (co g a z - 2)


def Supply (n r k : Nat) := ∀ (g f : Graph n), r + 4*k ≤ n + 10 → (∀ a, card (g a) ≤ k+3) → Base g f → Minimal f →
  ∀ (a : Fin n) (J : SetV n), sub J (f a) → indep g J →
  ∀ x y z, J x → J y → J z → x ≠ y → x ≠ z → y ≠ z → 7 ≤ total g J a x y z →
  ∃ (U : SetV n) (P : Marks n), r ≤ card U ∧ suitable g U P ∧
    (∀ i, U i → ¬(i=a ∨ leaves x y z i ∨ (g a i ∧ ¬J i))) ∧
    (∀ b, leaves x y z b → ∀ i, U i → ¬lone g b i) ∧
    (∀ b, leaves x y z b → ∀ i j, U i → U j → g b i → g b j → g i j → marked P i j)

def Strong (g f : Graph n) := ∀ (a : Fin n) (J : SetV n), sub J (f a) → indep g J →
  ∀ x y z, J x → J y → J z → x ≠ y → x ≠ z → y ≠ z → total g J a x y z ≤ 6


private theorem assembly_adjoin {g : Edge} {A T : SetV n}
    (sg : Sym g) (ht : free g T) (hi : indep g A)
    (edges : ∀ a, A a → ∀ u, T u → ¬ lone g a u)
    (links : ∀ a, A a → ∀ u v, T u → T v → g a u → g a v → ¬ g u v) :
    free g (fun i => A i ∨ T i) := by
  have extra (a u v : Vert) (ha : A a) (hu : A u ∨ T u) (hv : A v ∨ T v)
      (au : g a u) (uv : g u v) (va : g v a) : False := by
    have hu' := hu.resolve_left (fun h => hi a u ha h au)
    have hv' := hv.resolve_left (fun h => hi v a h ha va)
    exact links a ha u v hu' hv' au (sg _ _ va) uv
  constructor
  · intro a u ha hu e
    rcases ha with ha | ha <;> rcases hu with hu | hu
    · exact hi _ _ ha hu e.1
    · exact edges _ ha _ hu e
    · exact edges _ hu _ ha ⟨sg _ _ e.1, fun ⟨z, uz, az⟩ => e.2 ⟨z, az, uz⟩⟩
    · exact ht.1 _ _ ha hu e
  · intro a u v ha hu hv au uv va
    by_cases h : A a
    · exact extra a u v h hu hv au uv va
    by_cases j : A u
    · exact extra u v a j hv ha uv va au
    by_cases k : A v
    · exact extra v a u k ha hu va au uv
    exact ht.2 a u v (ha.resolve_left h) (hu.resolve_left j) (hv.resolve_left k) au uv va



theorem derive {g f : Graph n} {r k : Nat} (tenStep : Selectable n r k) (supply : Supply n r k) (hn : r + 4*k ≤ n + 10) (deg : ∀ a, card (g a) ≤ k+3)
    (h : Base g f) (m : Minimal f) (bad : ¬ HasFree g (k+4)) : Strong g f := by
  intro a J subJ hi x y z hx hy hz xy xz yz
  apply Classical.byContradiction
  intro big
  obtain ⟨U,P,room,ok,hoff,clean,marks⟩ :=
    supply g f hn deg h m a J subJ hi x y z hx hy hz xy xz yz (by omega)
  obtain ⟨T,avail,ten,safe,avoid⟩ := tenStep g U P h.sg h.ig h.k4 room ok
  let L := leaves x y z
  have size : card L = 3 := card3 xy xz yz
  have common : sub L J := by
    rintro i (rfl|rfl|rfl)
    · exact hx
    · exact hy
    · exact hz
  have off (i : Fin n) (ti : T i) := hoff i (avail i ti)
  let B : SetV n := fun i => L i ∨ T i
  have ft : free g B := by
    apply assembly_adjoin h.sg safe (A:=L)
    · exact fun i j li lj => hi _ _ (common i li) (common j lj)
    · exact fun b lb i ti => clean b lb i (avail i ti)
    · intro b lb i j ti tj bi bj ij
      rcases marks b lb i j (avail i ti) (avail j tj) bi bj ij with mem|mem
      · exact avoid i j mem ti tj
      · exact avoid j i mem tj ti
  have bothOf (i : Fin n) (bi : B i) (ai : g a i) : J i := by
    rcases bi with li | ti
    · exact common i li
    · exact Classical.byContradiction fun no => off i ti (Or.inr (Or.inr ⟨ai,no⟩))
  have allFree : free g (fun i => i = a ∨ B i) := by
    apply assembly_adjoin h.sg ft (A:=fun i => i = a)
    · rintro i j rfl rfl
      exact h.ig _
    · rintro i rfl j bj e
      have ax := subJ _ (bothOf j bj e.1)
      have pos : 0 < card (both f i j) := by
        change 0 < co f i j
        have hh := h.codeg _ _ ax
        omega
      obtain ⟨u,au,ju⟩ := of_pos pos
      exact e.2 ⟨u,h.incl _ _ au,h.incl _ _ ju⟩
    · rintro i rfl j k bj bk aj ak
      exact hi _ _ (bothOf _ bj aj) (bothOf _ bk ak)
  have notB : ¬ B a := by
    rintro (la|ta)
    · exact h.ig a (h.incl _ _ (subJ _ (common a la)))
    · exact off a ta (Or.inl rfl)
  have disjoint : card B = card L + card T := by
    have iszero : card (fun i => L i ∧ T i) = 0 := by
      unfold card
      rw [List.filter_eq_nil_iff.mpr (by
        intro i _
        intro e
        have hit := @of_decide_eq_true _ (Classical.propDecidable _) e
        exact off i hit.2 (Or.inr (Or.inl hit.1)))]
      rfl
    have count := union_eq L T
    rw [iszero, Nat.add_zero] at count
    exact count
  apply bad
  refine ⟨_, allFree, ?_⟩
  rw [insert_eq a B notB, disjoint, size]
  omega


theorem weak {g f : Graph n} (h : Base g f) (strong : Strong g f) : Star g f := by
  intro a b ab x y z hx hy hz xy xz yz
  exact strong a (both f a b) (fun _ q => q.1)
    (fun i j ii jj ij => h.k4 a b i j (h.incl _ _ ab) (h.incl _ _ ii.1) (h.incl _ _ jj.1)
      (h.incl _ _ ii.2) (h.incl _ _ jj.2) ij) x y z hx hy hz xy xz yz

theorem noFour {g f : Graph n} (h : Base g f) (strong : Strong g f)
    (reg : ∀ a b, f a b → co f a b = 3)
    {a : Fin n} {J : SetV n} (subJ : sub J (f a)) (hi : indep g J)
    (large : 4 ≤ card J) : False := by
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := of_three (A:=J) (by omega)
  have saving (u : Fin n) (hu : J u) : min 1 (co g a u - 2) = 1 := by
    have low := co_le h a u
    rw [reg _ _ (subJ u hu)] at low
    omega
  have t := strong a J subJ hi x y z hx hy hz xy xz yz
  unfold total at t
  rw [saving _ hx, saving _ hy, saving _ hz] at t
  omega

private theorem splitAtVertex (W : SetV n) (g : Graph n) (x : Fin n) :
    card W ≤ card (fun i => W i ∧ ¬(i = x ∨ g x i)) +
      card (fun i => W i ∧ g x i) + 1 := by
  have split := diff_eq W (fun i => i = x ∨ g x i)
  have incl := mono (A := fun i => W i ∧ (i = x ∨ g x i))
    (B := fun i => i = x ∨ (W i ∧ g x i)) (by
      rintro i ⟨wi, h | h⟩
      · exact Or.inl h
      · exact Or.inr ⟨wi, h⟩)
  have count := union_le (fun i => i = x) (fun i => W i ∧ g x i)
  rw [single] at count
  omega


private theorem independentThree {g f : Graph n} {a : Fin n} {W : SetV n}
    (h : Base g f) (subW : sub W (g a)) (size : 6 ≤ card W) :
    ∃ J : SetV n, sub J W ∧ indep g J ∧ 3 ≤ card J := by
  obtain ⟨x,hx⟩ := of_pos (A:=W) (by omega)
  let A : SetV n := fun i => W i ∧ g x i
  by_cases large : 3 ≤ card A
  · exact ⟨A, fun _ z => z.1, fun y z hy hz yz =>
      h.k4 a x y z (subW _ hx) (subW _ hy.1) (subW _ hz.1) hy.2 hz.2 yz, large⟩
  let B : SetV n := fun i => W i ∧ ¬(i = x ∨ g x i)
  have rest : card W ≤ card B + card A + 1 := splitAtVertex W g x
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr⟩ := of_three (A:=B) (by omega)
  have pair : ∃ y z, B y ∧ B z ∧ y ≠ z ∧ ¬g y z := by
    by_cases e : g p q
    · by_cases j : g p r
      · exact ⟨q,r,hq,hr,qr,h.k4 a p q r (subW _ hp.1) (subW _ hq.1) (subW _ hr.1) e j⟩
      · exact ⟨p,r,hp,hr,pr,j⟩
    · exact ⟨p,q,hp,hq,pq,e⟩
  obtain ⟨y,z,⟨hy,ny⟩,⟨hz,nz⟩,yz,nonedge⟩ := pair
  have xy : x ≠ y := fun e => ny (.inl e.symm)
  have xz : x ≠ z := fun e => nz (.inl e.symm)
  refine ⟨fun i => i = x ∨ i = y ∨ i = z, ?_, ?_, Nat.le_of_eq (card3 xy xz yz).symm⟩
  · rintro i (rfl|rfl|rfl) <;> assumption
  · intro i j hi hj e
    have e' := h.sg _ _ e
    have irr := h.ig
    unfold Irr at irr
    grind


private noncomputable def degL (f : Graph n) (L : List (Fin n)) (x : Fin n) : Nat := by
  classical
  exact (L.filter (fun y => decide (f x y))).length

private theorem shift {f : Graph n} (sf : Sym f) (x : Fin n) (L T : List (Fin n)) :
    (T.map (degL f (x::L))).sum = (T.map (degL f L)).sum + degL f T x := by
  classical
  induction T with
  | nil => simp [degL]
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    have hxy : f y x ↔ f x y := ⟨sf _ _, sf _ _⟩
    by_cases hf : f x y <;> simp [degL, hxy, hf] <;> omega

private theorem evenSum {f : Graph n} (sf : Sym f) (irr : Irr f) (L : List (Fin n)) :
    ∃ k, (L.map (degL f L)).sum = 2 * k := by
  induction L with
  | nil => exact ⟨0,rfl⟩
  | cons x L ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k + degL f L x, ?_⟩
    rw [List.map_cons, List.sum_cons, shift sf, hk]
    have eq : degL f (x::L) x = degL f L x := by simp [degL,irr x]
    rw [eq]
    omega


private theorem cubicParity {g f : Graph n} (h : Base g f)
    (reg : ∀ a b, f a b → co f a b = 3) (a : Fin n) :
    ∃ k, 3 * card (f a) = 2 * k := by
  classical
  let L := (List.finRange n).filter (fun x => decide (f a x))
  have len : L.length = card (f a) := rfl
  have d : ∀ x ∈ L, degL f L x = 3 := by
    intro x hx
    have ax : f a x := by simpa [L] using hx
    rw [← reg _ _ ax]
    unfold degL co card both
    simp [L,List.filter_filter,Bool.and_comm]
  have aux (T : List (Fin n)) (incl : T ⊆ L) : (T.map (degL f L)).sum = 3 * T.length := by
    induction T with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, d x (incl (by simp)),
        ih (fun _ hy => incl (by simp [hy]))]
      omega
  obtain ⟨m,hm⟩ := evenSum h.sf (fun x fx => h.ig x (h.incl x x fx)) L
  rw [aux L (fun _ z => z), len] at hm
  exact ⟨m,hm⟩

theorem allEight {n : Nat} {g f : Graph n} (h : Base g f) (strong : Strong g f)
    (reg : ∀ a b, f a b → co f a b = 3) :
    ∀ a, core f a → card (f a) = 8 := by
  intro a ha
  have low := h.mindeg a ha
  obtain ⟨k,hk⟩ := cubicParity h reg a
  apply Classical.byContradiction
  intro ne
  have ten : 10 ≤ card (f a) := by omega
  obtain ⟨x,hx⟩ := ha
  let A : SetV n := fun i => f a i ∧ g x i
  by_cases large : 4 ≤ card A
  · exact noFour h strong reg (a:=a) (J:=A) (fun _ z => z.1)
      (fun y z hy hz yz => h.k4 a x y z (h.incl _ _ hx) (h.incl _ _ hy.1)
        (h.incl _ _ hz.1) hy.2 hz.2 yz) large
  let W : SetV n := fun i => f a i ∧ ¬(i = x ∨ g x i)
  have rest : card (f a) ≤ card W + card A + 1 := splitAtVertex (f a) g x
  obtain ⟨J,subJ,ind,size⟩ := independentThree h (a:=a) (W:=W)
    (fun _ wi => h.incl _ _ wi.1) (by omega)
  apply noFour h strong reg (a:=a) (J:=fun i => i = x ∨ J i)
  · rintro i (rfl|ji)
    · exact hx
    · exact (subJ _ ji).1
  · rintro i j (rfl|ji) (rfl|jj) e
    · exact h.ig _ e
    · exact (subJ _ jj).2 (Or.inr e)
    · exact (subJ _ ji).2 (Or.inr (h.sg _ _ e))
    · exact ind _ _ ji jj e
  · rw [insert_eq x J (fun jx => (subJ _ jx).2 (Or.inl rfl))]
    omega


theorem forcing {r k : Nat} (ten : Selectable n r k) (res : Supply n r k) (hn : r + 4*k ≤ n + 10) (g : Graph n) (sg : Sym g)
    (ig : Irr g) (k4 : K4Free g) (nc : ¬Colorable g) : HasFree g (k+4) := by
  apply Classical.byContradiction
  intro bad
  have deg : ∀ a, card (g a) ≤ k+3 := by
    intro a
    have ok : free g (g a) := by
      refine ⟨fun x y hx hy le => le.2 ⟨a,sg _ _ hx,sg _ _ hy⟩,?_⟩
      intro x y z hx hy hz xy yz zx
      exact k4 a x y z hx hy hz xy (sg _ _ zx) yz
    have b : ¬ k+4 ≤ card (g a) := fun c => bad ⟨g a,ok,c⟩
    omega
  obtain ⟨f,h,m⟩ := getCore sg ig k4 nc allLinks
  have strong := derive ten res hn deg h m bad
  have reg := regular h (weak h strong) m
  exact excludeRegular h m reg (allEight h strong reg)

end Stage71
end Th14
