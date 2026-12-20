module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.MarkDef

@[expose] public section

namespace Th14
namespace Labels
variable {n : Nat}

/- Edges of a five-cycle are red. All distinct nonconsecutive
   pairs are blue. Neither color contains a triangle. -/
def red (x y : Fin 5) : Prop := x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
  (x.val = 4 ∧ y.val = 0) ∨ (x.val = 0 ∧ y.val = 4)

instance (x y : Fin 5) : Decidable (red x y) := by unfold red; infer_instance

theorem flip : ∀ x y, red x y → red y x := by decide +kernel

theorem cycle : ∀ x y z : Fin 5, x ≠ y → y ≠ z → z ≠ x →
    ¬ (red x y ∧ red y z ∧ red z x) ∧ ¬ (¬red x y ∧ ¬red y z ∧ ¬red z x) := by
  decide +kernel

variable {g : Graph n}

def Proper (g : Graph n) (S : Fin n → Prop) (L : Fin n → Fin 5) :=
  ∀ x y, S x → S y → g x y → L x ≠ L y

def Four (a b c d x : Fin n) := x = a ∨ x = b ∨ x = c ∨ x = d

def PairMap (g : Graph n) (a b c d : Fin n) :=
  ∃ L : Fin n → Fin 5, Proper g (Four a b c d) L ∧
    (∀ x, L x = 0 ∨ L x = 1 ∨ L x = 4) ∧ red (L a) (L b) ∧ red (L c) (L d)

theorem pairsOriented {a b c d : Fin n} (sg : Sym g) (ig : Irr g)
    (ab : g a b) (cd : g c d) (ac : ¬g a c) : PairMap g a b c d := by
  let L : Fin n → Fin 5 := fun x => if x = a ∨ x = c then 0 else if x = b then 1 else 4
  have ba : b ≠ a := by rintro rfl; exact ig _ ab
  have dc : d ≠ c := by rintro rfl; exact ig _ cd
  have bc : b ≠ c := by rintro rfl; exact ac ab
  have da : d ≠ a := by rintro rfl; exact ac (sg _ _ cd)
  have ca : ¬g c a := fun h => ac (sg _ _ h)
  refine ⟨L,?_,?_,?_,?_⟩
  · intro x y hx hy e
    unfold Four at hx hy
    unfold L
    unfold Irr at ig; grind
  · intro x
    unfold L
    grind
  · have e : red 0 1 := by decide
    simpa [L,ba,bc] using e
  · by_cases eq : d = b
    · have e : red 0 1 := by decide
      simpa [L,da,dc,eq,ba,bc] using e
    · have e : red 0 4 := by decide
      simpa [L,da,dc,eq] using e

theorem pairs {a b c d : Fin n} (sg : Sym g) (ig : Irr g) (kf : K4Free g)
    (ab : g a b) (cd : g c d) : PairMap g a b c d := by
  by_cases ac : g a c
  · by_cases ad : g a d
    · by_cases bc : g b c
      · have bd := kf a b c d ab ac ad bc
        obtain ⟨L,h,p,u,v⟩ := pairsOriented sg ig (sg _ _ ab) (sg _ _ cd)
          (fun e => bd e cd)
        refine ⟨L, ?_, p,flip _ _ u,flip _ _ v⟩
        intro x y hx hy
        exact h x y (by unfold Four at *; grind) (by unfold Four at *; grind)
      · obtain ⟨L,h,p,u,v⟩ := pairsOriented sg ig (sg _ _ ab) cd bc
        refine ⟨L, ?_, p,flip _ _ u,v⟩
        intro x y hx hy
        exact h x y (by unfold Four at *; grind) (by unfold Four at *; grind)
    · obtain ⟨L,h,p,u,v⟩ := pairsOriented sg ig ab (sg _ _ cd) ad
      refine ⟨L, ?_, p,u,flip _ _ v⟩
      intro x y hx hy
      exact h x y (by unfold Four at *; grind) (by unfold Four at *; grind)
  · exact pairsOriented sg ig ab cd ac

def expanded (g : Graph n) (a b c d x : Fin n) :=
  Four a b c d x ∨ (g x a ∧ g x b) ∨ (g x c ∧ g x d)

theorem twoLabels {a b c d : Fin n} (sg : Sym g) (ig : Irr g) (kf : K4Free g)
    (ab : g a b) (cd : g c d) :
    ∃ L : Fin n → Fin 5, Proper g (expanded g a b c d) L ∧
      red (L a) (L b) ∧ red (L c) (L d) := by
  classical
  obtain ⟨L,h,p,u,v⟩ := pairs sg ig kf ab cd
  let T := Four a b c d
  let f : Fin n → Fin 5 := fun x => if T x then L x else if g x a ∧ g x b then 2 else 3
  have kept : ∀ x, T x → f x = L x := fun x e => by simp [f,e]
  have fa := kept a (by simp [T,Four])
  have fb := kept b (by simp [T,Four])
  have fc := kept c (by simp [T,Four])
  have fd := kept d (by simp [T,Four])
  refine ⟨f,?_,by rw [fa,fb]; exact u,by rw [fc,fd]; exact v⟩
  intro x y hx hy xy
  have no1 : ¬(g x a ∧ g x b ∧ g y a ∧ g y b) :=
    fun ⟨xa,xb,ya,yb⟩ => kf x y a b xy xa xb ya yb ab
  have no2 : ¬(g x c ∧ g x d ∧ g y c ∧ g y d) :=
    fun ⟨xc,xd,yc,yd⟩ => kf x y c d xy xc xd yc yd cd
  have px := p x
  have py := p y
  have distinct : T x → T y → L x ≠ L y := fun xx yy => h x y xx yy xy
  unfold expanded at hx hy
  unfold f T at *
  grind

def pull (L : Fin n → Fin 5) : Graph n := fun x y => red (L x) (L y)
theorem color {L : Fin n → Fin 5} {S : SetV n} (p : Proper g S L) :
    adm g (pull L) S := by
  refine ⟨fun _ _ h => flip _ _ h,?_⟩
  intro x y z hx hy hz xy yz zx
  exact cycle _ _ _ (p x y hx hy xy) (p y z hy hz yz) (p z x hz hx zx)

theorem initial {a b c d : Fin n} {P : Marks n}
    (sg : Sym g) (ig : Irr g) (k4 : K4Free g) (ab : g a b) (cd : g c d)
    (enum : ∀ x y, (x,y) ∈ P → (x = a ∧ y = b) ∨ (x = c ∧ y = d)) :
    Labels2 g P := by
  obtain ⟨L,h,u,v⟩ := twoLabels sg ig k4 ab cd
  have inc : ∀ x, endpoint P x ∨ seeing g P x → expanded g a b c d x := by
    intro x h'
    rcases h' with ⟨y,e⟩ | ⟨z,w,m,xz,xw⟩
    · left
      unfold Four
      rcases e with m | m
      · have := enum _ _ m
        grind
      · have := enum _ _ m
        grind
    · right
      have := enum _ _ m
      grind
  refine ⟨pull L,color (fun x y hx hy => h _ _ (inc x hx) (inc y hy)),?_⟩
  intro x y m
  rcases enum _ _ m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact u
  · exact v

end Labels

theorem labels2 {n : Nat} {g : Graph n} {P : Marks n}
    (sg : Sym g) (ig : Irr g) (k4 : K4Free g)
    (valid : ∀ a b, (a,b) ∈ P → g a b) (len : P.length ≤ 2) : Labels2 g P := by
  match P with
  | [] =>
    refine ⟨fun _ _ => False, ⟨fun _ _ h => h, ?_⟩, ?_⟩
    · intro x y z hx
      simp [endpoint, marked, seeing] at hx
    · simp [red]
  | [(a,b)] =>
    have ab := valid a b (by simp)
    exact Labels.initial sg ig k4 ab ab (by simp)
  | [(a,b),(c,d)] =>
    exact Labels.initial sg ig k4 (valid a b (by simp)) (valid c d (by simp))
      (by simp)
  | _ :: _ :: _ :: _ => simp at len


namespace Labels
variable {n : Nat} {g : Graph n} {a b c d e f : Fin n}

def Six (a b c d e f x : Fin n) := Four a b c d x ∨ x = e ∨ x = f
def Trip (g : Graph n) (a b c d e f : Fin n) :=
  ∃ L : Fin n → Fin 5, Proper g (Six a b c d e f) L ∧
    red (L a) (L b) ∧ red (L c) (L d) ∧ red (L e) (L f)

theorem Trip.rev (h : Trip g a b c d e f) : Trip g b a c d e f := by
  obtain ⟨L,h,u,v,w⟩ := h
  refine ⟨L,?_,flip _ _ u,v,w⟩
  have sub : ∀ t, Six b a c d e f t → Six a b c d e f t := by
    unfold Six Four
    grind
  exact fun x y hx hy => h x y (sub _ hx) (sub _ hy)

theorem Trip.swap (h : Trip g a b c d e f) : Trip g c d a b e f := by
  obtain ⟨L,h,u,v,w⟩ := h
  refine ⟨L,?_,v,u,w⟩
  have sub : ∀ t, Six c d a b e f t → Six a b c d e f t := by
    unfold Six Four
    grind
  exact fun x y hx hy => h x y (sub _ hx) (sub _ hy)

theorem Trip.rot (h : Trip g a b c d e f) : Trip g c d e f a b := by
  obtain ⟨L,h,u,v,w⟩ := h
  refine ⟨L,?_,v,w,u⟩
  have sub : ∀ t, Six c d e f a b t → Six a b c d e f t := by
    unfold Six Four
    grind
  exact fun x y hx hy => h x y (sub _ hx) (sub _ hy)

theorem Trip.rev3 (h : Trip g a b c d e f) : Trip g a b c d f e :=
  h.rot.rot.rev.rot

/-- The first two marks may share endpoints. Only the last one needs
    to be disjoint from both. -/
theorem separate (sg : Sym g) (ig : Irr g) (k4 : K4Free g)
    (ab : g a b) (cd : g c d) (ef : g e f)
    (he : ¬Four a b c d e) (hf : ¬Four a b c d f) :
    Trip g a b c d e f := by
  obtain ⟨L,h,p,u,v⟩ := pairs sg ig k4 ab cd
  let M := fun x => if x = e then (2 : Fin 5) else if x = f then 3 else L x
  have ef' : e ≠ f := by rintro rfl; exact ig _ ef
  have kept : ∀ x, Four a b c d x → M x = L x := by
    intro x hx
    unfold M
    grind
  refine ⟨M,?_,?_,?_,?_⟩
  · intro x y hx hy xy
    have px := p x
    have py := p y
    have old := fun h1 h2 => h x y h1 h2 xy
    unfold Six at hx hy
    unfold Irr at ig
    unfold M
    grind
  · rw [kept a (by simp [Four]),kept b (by simp [Four])]
    exact u
  · rw [kept c (by simp [Four]),kept d (by simp [Four])]
    exact v
  · have t : red 2 3 := by decide
    simpa [M,ef'.symm] using t

theorem starChoice (sg : Sym g) (ig : Irr g)
    (ab : g a b) (ac : g a c) (ad : g a d) (bc : ¬g b c) :
    Trip g a b a c a d := by
  let L : Fin n → Fin 5 := fun x => if x = a then 0 else if x = b ∨ x = c then 1 else 4
  have ba : b ≠ a := by rintro rfl; exact ig _ ab
  have ca : c ≠ a := by rintro rfl; exact ig _ ac
  have da : d ≠ a := by rintro rfl; exact ig _ ad
  have cb : ¬g c b := fun h => bc (sg _ _ h)
  have r1 : red 0 1 := by decide
  refine ⟨L,?_,?_,?_,?_⟩
  · intro x y hx hy xy
    unfold Six Four at hx hy
    unfold Irr at ig
    unfold L
    grind
  · simpa [L,ba] using r1
  · simpa [L,ca] using r1
  · have r4 : red 0 4 := by decide
    have rd : L d = 1 ∨ L d = 4 := by unfold L; grind
    rcases rd with h|h
    · simpa [h, show L a = 0 by simp [L]] using r1
    · simpa [h, show L a = 0 by simp [L]] using r4

theorem star (sg : Sym g) (ig : Irr g) (k4 : K4Free g)
    (ab : g a b) (ac : g a c) (ad : g a d) : Trip g a b a c a d := by
  by_cases bc : g b c
  · by_cases bd : g b d
    · have cd : ¬g c d := k4 a b c d ab ac ad bc bd
      exact (starChoice sg ig ac ad ab cd).rot.rot
    · exact (starChoice sg ig ab ad ac bd).swap.rot
  · exact starChoice sg ig ab ac ad bc

theorem path (ig : Irr g)
    (ab : g a b) (ac : g a c) (bd : g b d)
    (bc : b ≠ c) (da : d ≠ a) (dc : d ≠ c) : Trip g a b a c b d := by
  let L : Fin n → Fin 5 := fun x => if x = c then 0 else if x = a then 1 else
    if x = b then 2 else 3
  have ba : b ≠ a := by rintro rfl; exact ig _ ab
  have ac' : a ≠ c := by rintro rfl; exact ig _ ac
  have db : d ≠ b := by rintro rfl; exact ig _ bd
  refine ⟨L,?_,?_,?_,?_⟩
  · intro x y hx hy xy
    unfold Six Four at hx hy
    unfold Irr at ig
    unfold L
    grind
  · simpa [L,ac',bc,ba] using (show red 1 2 by decide)
  · simpa [L,ac'] using (show red 1 0 by decide)
  · simpa [L,bc,ba,dc,da,db] using (show red 2 3 by decide)

/- It is convenient to use the symmetric closure of the list of marks.
   The case splits below allow every repetition and every orientation. -/
structure Context (g M : Graph n) : Prop where
  sg : Sym g
  ig : Irr g
  k4 : K4Free g
  sm : Sym M
  sub : ∀ x y, M x y → g x y
  tf : triFree M

variable {M : Graph n} (ctx : Context g M)
include ctx

theorem fork (ab : M a b) (ac : M a c) (bd : M b d) : Trip g a b a c b d := by
  by_cases bc : b = c
  · subst c
    have ba := ctx.sub _ _ (ctx.sm _ _ ab)
    exact (star ctx.sg ctx.ig ctx.k4 ba ba (ctx.sub _ _ bd)).rev.swap.rev
  by_cases da : d = a
  · subst d
    exact (star ctx.sg ctx.ig ctx.k4 (ctx.sub _ _ ab)
      (ctx.sub _ _ ac) (ctx.sub _ _ ab)).rev3
  have dc : d ≠ c := by
    rintro rfl
    exact ctx.tf a b d ab bd (ctx.sm _ _ ac)
  exact path ctx.ig (ctx.sub _ _ ab) (ctx.sub _ _ ac) (ctx.sub _ _ bd) bc da dc

theorem meeting (ab : M a b) (ac : M a c) (de : M d e)
    (touch : Four a b a c d) : Trip g a b a c d e := by
  have basic : d = a ∨ d = b ∨ d = c := by unfold Four at touch; grind
  rcases basic with rfl | rfl | rfl
  · exact star ctx.sg ctx.ig ctx.k4 (ctx.sub _ _ ab) (ctx.sub _ _ ac) (ctx.sub _ _ de)
  · exact fork ctx ab ac de
  · exact (fork ctx ac ab de).swap

theorem adjacent (ab : M a b) (ac : M a c) (de : M d e) :
    Trip g a b a c d e := by
  by_cases h : Four a b a c d
  · exact meeting ctx ab ac de h
  by_cases j : Four a b a c e
  · exact (meeting ctx ab ac (ctx.sm _ _ de) j).rev3
  exact separate ctx.sg ctx.ig ctx.k4 (ctx.sub _ _ ab)
    (ctx.sub _ _ ac) (ctx.sub _ _ de) h j

theorem attached (ab : M a b) (cd : M c d) (ef : M e f)
    (touch : Four a b c d e) : Trip g a b c d e f := by
  rcases touch with rfl | rfl | rfl | rfl
  · exact (adjacent ctx ab ef cd).swap.rot
  · exact (adjacent ctx (ctx.sm _ _ ab) ef cd).swap.rot.rev
  · exact (adjacent ctx cd ef ab).rot.rot
  · exact (adjacent ctx (ctx.sm _ _ cd) ef ab).rot.rot.swap.rev.swap

theorem allTrip (ab : M a b) (cd : M c d) (ef : M e f) :
    Trip g a b c d e f := by
  by_cases h : Four a b c d e
  · exact attached ctx ab cd ef h
  by_cases j : Four a b c d f
  · exact (attached ctx ab cd (ctx.sm _ _ ef) j).rev3
  exact separate ctx.sg ctx.ig ctx.k4 (ctx.sub _ _ ab)
    (ctx.sub _ _ cd) (ctx.sub _ _ ef) h j

end Labels

theorem labels3 {n : Nat} {g : Graph n} {U P} (ins : Instance g U P) :
    Labels3 g P := by
  have len := ins.len
  by_cases two : P.length ≤ 2
  · obtain ⟨c,⟨s,h⟩,r⟩ := labels2 ins.sg ins.ig ins.k4 ins.valid two
    exact ⟨c,⟨s,fun x y z hx hy hz => h _ _ _ (.inl hx) (.inl hy) (.inl hz)⟩,r⟩
  have enum : ∃ a b c d e f, P = [(a,b),(c,d),(e,f)] := by
    match P with
    | [(a,b),(c,d),(e,f)] => exact ⟨a,b,c,d,e,f,rfl⟩
    | [] => simp at two
    | [_] => simp at two
    | [_,_] => simp at two
    | _ :: _ :: _ :: _ :: _ => simp at len
  obtain ⟨a,b,c,d,e,f,rfl⟩ := enum
  let M := marked [(a,b),(c,d),(e,f)]
  have ctx : Labels.Context g M := by
    refine ⟨ins.sg,ins.ig,ins.k4,?_,?_,ins.tf⟩
    · exact fun _ _ h => Or.symm h
    · intro x y h
      rcases h with m | m
      · exact ins.valid x y m
      · exact ins.sg _ _ (ins.valid _ _ m)
  obtain ⟨L,prop,h1,h2,h3⟩ := Labels.allTrip ctx
    (show M a b from .inl (by simp))
    (show M c d from .inl (by simp))
    (show M e f from .inl (by simp))
  have inc : ∀ x, endpoint [(a,b),(c,d),(e,f)] x → Labels.Six a b c d e f x := by
    rintro x ⟨y,h⟩
    simp [marked] at h
    unfold Labels.Six Labels.Four
    grind
  refine ⟨Labels.pull L,Labels.color (fun x y hx hy => prop x y (inc x hx) (inc y hy)),?_⟩
  intro x y h
  simp at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h1
  · exact h2
  · exact h3

end Th14
