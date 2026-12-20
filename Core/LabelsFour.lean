module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Stage71

@[expose] public section

/-!
For four marked edges we use the pentagon colouring on the marked endpoints.
Each branch below gives an explicit pentagon labelling or six edges of a K₄.
First handle distinct points, then reduce coincidences to smaller patterns.
-/
namespace Th14.Stage71
namespace LF
variable {n : Nat} {g M : Graph n}
local notation "V" => Fin n
local notation "C" => Fin 5

structure Palette (g : Graph n) where
  S : SetV n
  L : Fin n → Fin 5
  good : Labels.Proper g S L

def placed (p : Palette g) (x y : V) := p.S x ∧ p.S y ∧ Labels.red (p.L x) (p.L y)

theorem placed.rev {p : Palette g} {x y : V} (h : placed p x y) : placed p y x :=
  ⟨h.2.1,h.1,Labels.flip _ _ h.2.2⟩

def paintable (g : Graph n) (a b c d e f h i : V) :=
  ∃ p : Palette g, placed p a b ∧ placed p c d ∧ placed p e f ∧ placed p h i

def comp (g : Graph n) (a b : V × C) := a.1 ≠ b.1 ∧ (g a.1 b.1 → a.2 ≠ b.2)

private theorem compare {U : List (V × C)} (h : U.Pairwise (comp g))
    (p q : V × C) (hp : p ∈ U) (hq : q ∈ U) :
    p=q ∨ comp g p q ∨ comp g q p := by
  induction U with
  | nil => simp at hp
  | cons a t ih =>
    obtain ⟨aok,rest⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hp with rfl|hp'
    · rcases List.mem_cons.mp hq with rfl|hq
      · exact .inl rfl
      · exact .inr (.inl (aok _ hq))
    · rcases List.mem_cons.mp hq with rfl|hq
      · exact .inr (.inr (aok _ hp'))
      · exact ih rest hp' hq

private theorem realize (sg : Sym g) (ig : Irr g) (U : List (V × C))
    (ok : U.Pairwise (comp g)) :
    ∃ p : Palette g, ∀ x j, (x,j) ∈ U → p.S x ∧ p.L x = j := by
  classical
  let S : SetV n := fun x => ∃ j, (x,j) ∈ U
  let L : V → C := fun x => if h : S x then Classical.choose h else 0
  have good (x : V) (hx : S x) : (x,L x) ∈ U := by
    unfold L
    rw [dite_eq_left hx]
    exact Classical.choose_spec hx
  have pr : Labels.Proper g S L := by
    intro x y hx hy xy
    rcases compare ok _ _ (good x hx) (good y hy) with eq|a|b
    · have e : x = y := congrArg Prod.fst eq
      subst y
      exact (ig _ xy).elim
    · exact a.2 xy
    · exact Ne.symm (b.2 (sg _ _ xy))
  refine ⟨⟨S,L,pr⟩,?_⟩
  intro x j mem
  have inS : S x := ⟨j,mem⟩
  refine ⟨inS,?_⟩
  rcases compare ok _ _ (good x inS) mem with eq|a|b
  · exact congrArg Prod.snd eq
  · exact (a.1 rfl).elim
  · exact (b.1 rfl).elim

private theorem pair {p : Palette g} {x y : V} {i j : C}
    (h : p.S x ∧ p.L x = i) (k : p.S y ∧ p.L y = j)
    (r : Labels.red i j) : placed p x y :=
  ⟨h.1,k.1,by rw [h.2,k.2]; exact r⟩

private theorem no {p : Prop} {i : C} (h : ¬p) : p → i ≠ i := fun e => (h e).elim
private theorem n01 {p : Prop} : p → (0 : C) ≠ 1 := fun _ => by decide
private theorem r01 : Labels.red 0 1 := by decide
private theorem n02 {p : Prop} : p → (0 : C) ≠ 2 := fun _ => by decide
private theorem n03 {p : Prop} : p → (0 : C) ≠ 3 := fun _ => by decide
private theorem n04 {p : Prop} : p → (0 : C) ≠ 4 := fun _ => by decide
private theorem r04 : Labels.red 0 4 := by decide
private theorem n10 {p : Prop} : p → (1 : C) ≠ 0 := fun _ => by decide
private theorem r10 : Labels.red 1 0 := by decide
private theorem n12 {p : Prop} : p → (1 : C) ≠ 2 := fun _ => by decide
private theorem r12 : Labels.red 1 2 := by decide
private theorem n13 {p : Prop} : p → (1 : C) ≠ 3 := fun _ => by decide
private theorem n14 {p : Prop} : p → (1 : C) ≠ 4 := fun _ => by decide
private theorem n20 {p : Prop} : p → (2 : C) ≠ 0 := fun _ => by decide
private theorem n21 {p : Prop} : p → (2 : C) ≠ 1 := fun _ => by decide
private theorem r21 : Labels.red 2 1 := by decide
private theorem n23 {p : Prop} : p → (2 : C) ≠ 3 := fun _ => by decide
private theorem r23 : Labels.red 2 3 := by decide
private theorem n24 {p : Prop} : p → (2 : C) ≠ 4 := fun _ => by decide
private theorem n30 {p : Prop} : p → (3 : C) ≠ 0 := fun _ => by decide
private theorem n31 {p : Prop} : p → (3 : C) ≠ 1 := fun _ => by decide
private theorem n32 {p : Prop} : p → (3 : C) ≠ 2 := fun _ => by decide
private theorem r32 : Labels.red 3 2 := by decide
private theorem n34 {p : Prop} : p → (3 : C) ≠ 4 := fun _ => by decide
private theorem r34 : Labels.red 3 4 := by decide
private theorem n40 {p : Prop} : p → (4 : C) ≠ 0 := fun _ => by decide
private theorem r40 : Labels.red 4 0 := by decide
private theorem n41 {p : Prop} : p → (4 : C) ≠ 1 := fun _ => by decide
private theorem n42 {p : Prop} : p → (4 : C) ≠ 2 := fun _ => by decide
private theorem n43 {p : Prop} : p → (4 : C) ≠ 3 := fun _ => by decide
private theorem r43 : Labels.red 4 3 := by decide

private theorem paintStar4 (sg : Sym g) (ig : Irr g)
    (x0 x1 x2 x3 x4 : V)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d04 : x0 ≠ x4)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d14 : x1 ≠ x4)
    (d23 : x2 ≠ x3)
    (d24 : x2 ≠ x4)
    (d34 : x3 ≠ x4)
    (c0 c1 c2 c3 c4 : C)
    (r01 : Labels.red c0 c1)
    (r02 : Labels.red c0 c2)
    (r03 : Labels.red c0 c3)
    (r04 : Labels.red c0 c4)
    (h01 : g x0 x1 → c0 ≠ c1)
    (h02 : g x0 x2 → c0 ≠ c2)
    (h03 : g x0 x3 → c0 ≠ c3)
    (h04 : g x0 x4 → c0 ≠ c4)
    (h12 : g x1 x2 → c1 ≠ c2)
    (h13 : g x1 x3 → c1 ≠ c3)
    (h14 : g x1 x4 → c1 ≠ c4)
    (h23 : g x2 x3 → c2 ≠ c3)
    (h24 : g x2 x4 → c2 ≠ c4)
    (h34 : g x3 x4 → c3 ≠ c4)
    : paintable g x0 x1 x0 x2 x0 x3 x0 x4 := by
  obtain ⟨p,h⟩ := realize sg ig [(x0,c0),(x1,c1),(x2,c2),(x3,c3),(x4,c4)] (by
    simp [List.pairwise_cons]
    exact ⟨⟨⟨d01,h01⟩,⟨d02,h02⟩,⟨d03,h03⟩,⟨d04,h04⟩⟩,⟨⟨d12,h12⟩,⟨d13,h13⟩,⟨d14,h14⟩⟩,⟨⟨d23,h23⟩,⟨d24,h24⟩⟩,⟨d34,h34⟩⟩)
  have t0 := h x0 c0 (by simp)
  have t1 := h x1 c1 (by simp)
  have t2 := h x2 c2 (by simp)
  have t3 := h x3 c3 (by simp)
  have t4 := h x4 c4 (by simp)
  exact ⟨p,pair t0 t1 r01,pair t0 t2 r02,pair t0 t3 r03,pair t0 t4 r04⟩

private theorem solveStar4 (ctx : Labels.Context g M)
    (x0 x1 x2 x3 x4 : V)
    (m01 : M x0 x1)
    (m02 : M x0 x2)
    (m03 : M x0 x3)
    (m04 : M x0 x4)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d04 : x0 ≠ x4)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d14 : x1 ≠ x4)
    (d23 : x2 ≠ x3)
    (d24 : x2 ≠ x4)
    (d34 : x3 ≠ x4)
    : paintable g x0 x1 x0 x2 x0 x3 x0 x4 := by
  have h01 := ctx.sub _ _ m01
  have h02 := ctx.sub _ _ m02
  have h03 := ctx.sub _ _ m03
  have h04 := ctx.sub _ _ m04
  have f := paintStar4 ctx.sg ctx.ig x0 x1 x2 x3 x4
    d01 d02 d03 d04 d12 d13 d14 d23 d24 d34
  by_cases h12 : g x1 x2
  · by_cases h13 : g x1 x3
    · by_cases h23 : g x2 x3
      · exact (ctx.k4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23).elim
      · by_cases h14 : g x1 x4
        · by_cases h24 : g x2 x4
          · exact (ctx.k4 x0 x1 x2 x4 h01 h02 h04 h12 h14 h24).elim
          · by_cases h34 : g x3 x4
            · exact (ctx.k4 x0 x1 x3 x4 h01 h03 h04 h13 h14 h34).elim
            · exact f 0 1 4 4 4 r01 r04 r04 r04
                n01 n04 n04 n04 n14 n14 n14 (no h23) (no h24) (no h34)
        · exact f 0 1 4 4 1 r01 r04 r04 r01
            n01 n04 n04 n01 n14 n14 (no h14) (no h23) n41 n41
    · by_cases h24 : g x2 x4
      · by_cases h14 : g x1 x4
        · exact (ctx.k4 x0 x1 x2 x4 h01 h02 h04 h12 h14 h24).elim
        · by_cases h23 : g x2 x3
          · by_cases h34 : g x3 x4
            · exact (ctx.k4 x0 x2 x3 x4 h02 h03 h04 h23 h24 h34).elim
            · exact f 0 1 4 1 1 r01 r04 r01 r01
                n01 n04 n01 n01 n14 (no h13) (no h14) n41 n41 (no h34)
          · exact f 0 1 4 4 1 r01 r04 r04 r01
              n01 n04 n04 n01 n14 n14 (no h14) (no h23) n41 n41
      · exact f 0 1 4 1 4 r01 r04 r01 r04
          n01 n04 n01 n04 n14 (no h13) n14 n41 (no h24) n14
  · by_cases h34 : g x3 x4
    · by_cases h13 : g x1 x3
      · by_cases h14 : g x1 x4
        · exact (ctx.k4 x0 x1 x3 x4 h01 h03 h04 h13 h14 h34).elim
        · by_cases h23 : g x2 x3
          · by_cases h24 : g x2 x4
            · exact (ctx.k4 x0 x2 x3 x4 h02 h03 h04 h23 h24 h34).elim
            · exact f 0 1 1 4 1 r01 r01 r04 r01
                n01 n01 n04 n01 (no h12) n14 (no h14) n14 (no h24) n41
          · exact f 0 1 4 4 1 r01 r04 r04 r01
              n01 n04 n04 n01 n14 n14 (no h14) (no h23) n41 n41
      · by_cases h23 : g x2 x3
        · by_cases h24 : g x2 x4
          · exact (ctx.k4 x0 x2 x3 x4 h02 h03 h04 h23 h24 h34).elim
          · exact f 0 1 4 1 4 r01 r04 r01 r04
              n01 n04 n01 n04 n14 (no h13) n14 n41 (no h24) n14
        · exact f 0 1 1 1 4 r01 r01 r01 r04
            n01 n01 n01 n04 (no h12) (no h13) n14 (no h23) n14 n14
    · exact f 0 1 1 4 4 r01 r01 r04 r04
        n01 n01 n04 n04 (no h12) n14 n14 n14 n14 (no h34)

private theorem paintFork (sg : Sym g) (ig : Irr g)
    (x0 x1 x2 x3 x4 : V)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d04 : x0 ≠ x4)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d14 : x1 ≠ x4)
    (d23 : x2 ≠ x3)
    (d24 : x2 ≠ x4)
    (d34 : x3 ≠ x4)
    (c0 c1 c2 c3 c4 : C)
    (r01 : Labels.red c0 c1)
    (r02 : Labels.red c0 c2)
    (r03 : Labels.red c0 c3)
    (r14 : Labels.red c1 c4)
    (h01 : g x0 x1 → c0 ≠ c1)
    (h02 : g x0 x2 → c0 ≠ c2)
    (h03 : g x0 x3 → c0 ≠ c3)
    (h04 : g x0 x4 → c0 ≠ c4)
    (h12 : g x1 x2 → c1 ≠ c2)
    (h13 : g x1 x3 → c1 ≠ c3)
    (h14 : g x1 x4 → c1 ≠ c4)
    (h23 : g x2 x3 → c2 ≠ c3)
    (h24 : g x2 x4 → c2 ≠ c4)
    (h34 : g x3 x4 → c3 ≠ c4)
    : paintable g x0 x1 x0 x2 x0 x3 x1 x4 := by
  obtain ⟨p,h⟩ := realize sg ig [(x0,c0),(x1,c1),(x2,c2),(x3,c3),(x4,c4)] (by
    simp [List.pairwise_cons]
    exact ⟨⟨⟨d01,h01⟩,⟨d02,h02⟩,⟨d03,h03⟩,⟨d04,h04⟩⟩,⟨⟨d12,h12⟩,⟨d13,h13⟩,⟨d14,h14⟩⟩,⟨⟨d23,h23⟩,⟨d24,h24⟩⟩,⟨d34,h34⟩⟩)
  have t0 := h x0 c0 (by simp)
  have t1 := h x1 c1 (by simp)
  have t2 := h x2 c2 (by simp)
  have t3 := h x3 c3 (by simp)
  have t4 := h x4 c4 (by simp)
  exact ⟨p,pair t0 t1 r01,pair t0 t2 r02,pair t0 t3 r03,pair t1 t4 r14⟩

private theorem solveFork (ctx : Labels.Context g M)
    (x0 x1 x2 x3 x4 : V)
    (m01 : M x0 x1)
    (m02 : M x0 x2)
    (m03 : M x0 x3)
    (m14 : M x1 x4)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d04 : x0 ≠ x4)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d14 : x1 ≠ x4)
    (d23 : x2 ≠ x3)
    (d24 : x2 ≠ x4)
    (d34 : x3 ≠ x4)
    : paintable g x0 x1 x0 x2 x0 x3 x1 x4 := by
  have h01 := ctx.sub _ _ m01
  have h02 := ctx.sub _ _ m02
  have h03 := ctx.sub _ _ m03
  have h14 := ctx.sub _ _ m14
  have f := paintFork ctx.sg ctx.ig x0 x1 x2 x3 x4
    d01 d02 d03 d04 d12 d13 d14 d23 d24 d34
  by_cases h12 : g x1 x2
  · by_cases h13 : g x1 x3
    · by_cases h23 : g x2 x3
      · exact (ctx.k4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23).elim
      · exact f 0 1 4 4 2 r01 r04 r04 r12
          n01 n04 n04 n02 n14 n14 n12 (no h23) n42 n42
    · exact f 0 1 4 1 2 r01 r04 r01 r12
        n01 n04 n01 n02 n14 (no h13) n12 n41 n42 n12
  · exact f 0 1 1 4 2 r01 r01 r04 r12
      n01 n01 n04 n02 (no h12) n14 n12 n14 n12 n42

private theorem paintStarEdge (sg : Sym g) (ig : Irr g)
    (x0 x1 x2 x3 x4 x5 : V)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d04 : x0 ≠ x4)
    (d05 : x0 ≠ x5)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d14 : x1 ≠ x4)
    (d15 : x1 ≠ x5)
    (d23 : x2 ≠ x3)
    (d24 : x2 ≠ x4)
    (d25 : x2 ≠ x5)
    (d34 : x3 ≠ x4)
    (d35 : x3 ≠ x5)
    (d45 : x4 ≠ x5)
    (c0 c1 c2 c3 c4 c5 : C)
    (r01 : Labels.red c0 c1)
    (r02 : Labels.red c0 c2)
    (r03 : Labels.red c0 c3)
    (r45 : Labels.red c4 c5)
    (h01 : g x0 x1 → c0 ≠ c1)
    (h02 : g x0 x2 → c0 ≠ c2)
    (h03 : g x0 x3 → c0 ≠ c3)
    (h04 : g x0 x4 → c0 ≠ c4)
    (h05 : g x0 x5 → c0 ≠ c5)
    (h12 : g x1 x2 → c1 ≠ c2)
    (h13 : g x1 x3 → c1 ≠ c3)
    (h14 : g x1 x4 → c1 ≠ c4)
    (h15 : g x1 x5 → c1 ≠ c5)
    (h23 : g x2 x3 → c2 ≠ c3)
    (h24 : g x2 x4 → c2 ≠ c4)
    (h25 : g x2 x5 → c2 ≠ c5)
    (h34 : g x3 x4 → c3 ≠ c4)
    (h35 : g x3 x5 → c3 ≠ c5)
    (h45 : g x4 x5 → c4 ≠ c5)
    : paintable g x0 x1 x0 x2 x0 x3 x4 x5 := by
  obtain ⟨p,h⟩ := realize sg ig [(x0,c0),(x1,c1),(x2,c2),(x3,c3),(x4,c4),(x5,c5)] (by
    simp [List.pairwise_cons]
    exact ⟨⟨⟨d01,h01⟩,⟨d02,h02⟩,⟨d03,h03⟩,⟨d04,h04⟩,⟨d05,h05⟩⟩,⟨⟨d12,h12⟩,⟨d13,h13⟩,⟨d14,h14⟩,⟨d15,h15⟩⟩,⟨⟨d23,h23⟩,⟨d24,h24⟩,⟨d25,h25⟩⟩,⟨⟨d34,h34⟩,⟨d35,h35⟩⟩,⟨d45,h45⟩⟩)
  have t0 := h x0 c0 (by simp)
  have t1 := h x1 c1 (by simp)
  have t2 := h x2 c2 (by simp)
  have t3 := h x3 c3 (by simp)
  have t4 := h x4 c4 (by simp)
  have t5 := h x5 c5 (by simp)
  exact ⟨p,pair t0 t1 r01,pair t0 t2 r02,pair t0 t3 r03,pair t4 t5 r45⟩

private theorem solveStarEdge (ctx : Labels.Context g M)
    (x0 x1 x2 x3 x4 x5 : V)
    (m01 : M x0 x1)
    (m02 : M x0 x2)
    (m03 : M x0 x3)
    (m45 : M x4 x5)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d04 : x0 ≠ x4)
    (d05 : x0 ≠ x5)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d14 : x1 ≠ x4)
    (d15 : x1 ≠ x5)
    (d23 : x2 ≠ x3)
    (d24 : x2 ≠ x4)
    (d25 : x2 ≠ x5)
    (d34 : x3 ≠ x4)
    (d35 : x3 ≠ x5)
    (d45 : x4 ≠ x5)
    : paintable g x0 x1 x0 x2 x0 x3 x4 x5 := by
  have h01 := ctx.sub _ _ m01
  have h02 := ctx.sub _ _ m02
  have h03 := ctx.sub _ _ m03
  have h45 := ctx.sub _ _ m45
  have f := paintStarEdge ctx.sg ctx.ig x0 x1 x2 x3 x4 x5
    d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45
  by_cases h12 : g x1 x2
  · by_cases h13 : g x1 x3
    · by_cases h23 : g x2 x3
      · exact (ctx.k4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23).elim
      · exact f 0 1 4 4 3 2 r01 r04 r04 r32
          n01 n04 n04 n03 n02 n14 n14 n13 n12 (no h23) n43 n42 n43 n42 n32
    · exact f 0 1 4 1 3 2 r01 r04 r01 r32
        n01 n04 n01 n03 n02 n14 (no h13) n13 n12 n41 n43 n42 n13 n12 n32
  · exact f 0 1 1 4 3 2 r01 r01 r04 r32
      n01 n01 n04 n03 n02 (no h12) n14 n13 n12 n14 n13 n12 n43 n42 n32

private theorem paintSquare (sg : Sym g) (ig : Irr g)
    (x0 x1 x2 x3 : V)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d23 : x2 ≠ x3)
    (c0 c1 c2 c3 : C)
    (r01 : Labels.red c0 c1)
    (r03 : Labels.red c0 c3)
    (r12 : Labels.red c1 c2)
    (r23 : Labels.red c2 c3)
    (h01 : g x0 x1 → c0 ≠ c1)
    (h02 : g x0 x2 → c0 ≠ c2)
    (h03 : g x0 x3 → c0 ≠ c3)
    (h12 : g x1 x2 → c1 ≠ c2)
    (h13 : g x1 x3 → c1 ≠ c3)
    (h23 : g x2 x3 → c2 ≠ c3)
    : paintable g x0 x1 x0 x3 x1 x2 x2 x3 := by
  obtain ⟨p,h⟩ := realize sg ig [(x0,c0),(x1,c1),(x2,c2),(x3,c3)] (by
    simp [List.pairwise_cons]
    exact ⟨⟨⟨d01,h01⟩,⟨d02,h02⟩,⟨d03,h03⟩⟩,⟨⟨d12,h12⟩,⟨d13,h13⟩⟩,⟨d23,h23⟩⟩)
  have t0 := h x0 c0 (by simp)
  have t1 := h x1 c1 (by simp)
  have t2 := h x2 c2 (by simp)
  have t3 := h x3 c3 (by simp)
  exact ⟨p,pair t0 t1 r01,pair t0 t3 r03,pair t1 t2 r12,pair t2 t3 r23⟩

private theorem solveSquare (ctx : Labels.Context g M)
    (x0 x1 x2 x3 : V)
    (m01 : M x0 x1)
    (m03 : M x0 x3)
    (m12 : M x1 x2)
    (m23 : M x2 x3)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d23 : x2 ≠ x3)
    : paintable g x0 x1 x0 x3 x1 x2 x2 x3 := by
  have h01 := ctx.sub _ _ m01
  have h03 := ctx.sub _ _ m03
  have h12 := ctx.sub _ _ m12
  have h23 := ctx.sub _ _ m23
  have f := paintSquare ctx.sg ctx.ig x0 x1 x2 x3
    d01 d02 d03 d12 d13 d23
  by_cases h02 : g x0 x2
  · by_cases h13 : g x1 x3
    · exact (ctx.k4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23).elim
    · exact f 0 1 2 1 r01 r01 r12 r21
        n01 n02 n01 n12 (no h13) n21
  · exact f 0 1 0 4 r01 r04 r10 r04
      n01 (no h02) n04 n10 n14 n04

private theorem paintPath (sg : Sym g) (ig : Irr g)
    (x0 x1 x2 x3 x4 : V)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d04 : x0 ≠ x4)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d14 : x1 ≠ x4)
    (d23 : x2 ≠ x3)
    (d24 : x2 ≠ x4)
    (d34 : x3 ≠ x4)
    (c0 c1 c2 c3 c4 : C)
    (r01 : Labels.red c0 c1)
    (r12 : Labels.red c1 c2)
    (r23 : Labels.red c2 c3)
    (r34 : Labels.red c3 c4)
    (h01 : g x0 x1 → c0 ≠ c1)
    (h02 : g x0 x2 → c0 ≠ c2)
    (h03 : g x0 x3 → c0 ≠ c3)
    (h04 : g x0 x4 → c0 ≠ c4)
    (h12 : g x1 x2 → c1 ≠ c2)
    (h13 : g x1 x3 → c1 ≠ c3)
    (h14 : g x1 x4 → c1 ≠ c4)
    (h23 : g x2 x3 → c2 ≠ c3)
    (h24 : g x2 x4 → c2 ≠ c4)
    (h34 : g x3 x4 → c3 ≠ c4)
    : paintable g x0 x1 x1 x2 x2 x3 x3 x4 := by
  obtain ⟨p,h⟩ := realize sg ig [(x0,c0),(x1,c1),(x2,c2),(x3,c3),(x4,c4)] (by
    simp [List.pairwise_cons]
    exact ⟨⟨⟨d01,h01⟩,⟨d02,h02⟩,⟨d03,h03⟩,⟨d04,h04⟩⟩,⟨⟨d12,h12⟩,⟨d13,h13⟩,⟨d14,h14⟩⟩,⟨⟨d23,h23⟩,⟨d24,h24⟩⟩,⟨d34,h34⟩⟩)
  have t0 := h x0 c0 (by simp)
  have t1 := h x1 c1 (by simp)
  have t2 := h x2 c2 (by simp)
  have t3 := h x3 c3 (by simp)
  have t4 := h x4 c4 (by simp)
  exact ⟨p,pair t0 t1 r01,pair t1 t2 r12,pair t2 t3 r23,pair t3 t4 r34⟩

private theorem solvePath (ctx : Labels.Context g M)
    (x0 x1 x2 x3 x4 : V)
    (m01 : M x0 x1)
    (m12 : M x1 x2)
    (m23 : M x2 x3)
    (m34 : M x3 x4)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d04 : x0 ≠ x4)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d14 : x1 ≠ x4)
    (d23 : x2 ≠ x3)
    (d24 : x2 ≠ x4)
    (d34 : x3 ≠ x4)
    : paintable g x0 x1 x1 x2 x2 x3 x3 x4 := by
  have h01 := ctx.sub _ _ m01
  have h12 := ctx.sub _ _ m12
  have h23 := ctx.sub _ _ m23
  have h34 := ctx.sub _ _ m34
  have f := paintPath ctx.sg ctx.ig x0 x1 x2 x3 x4
    d01 d02 d03 d04 d12 d13 d14 d23 d24 d34
  exact f 0 1 2 3 4 r01 r12 r23 r34
    n01 n02 n03 n04 n12 n13 n14 n23 n24 n34

private theorem paintPathEdge (sg : Sym g) (ig : Irr g)
    (x0 x1 x2 x3 x4 x5 : V)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d04 : x0 ≠ x4)
    (d05 : x0 ≠ x5)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d14 : x1 ≠ x4)
    (d15 : x1 ≠ x5)
    (d23 : x2 ≠ x3)
    (d24 : x2 ≠ x4)
    (d25 : x2 ≠ x5)
    (d34 : x3 ≠ x4)
    (d35 : x3 ≠ x5)
    (d45 : x4 ≠ x5)
    (c0 c1 c2 c3 c4 c5 : C)
    (r01 : Labels.red c0 c1)
    (r12 : Labels.red c1 c2)
    (r23 : Labels.red c2 c3)
    (r45 : Labels.red c4 c5)
    (h01 : g x0 x1 → c0 ≠ c1)
    (h02 : g x0 x2 → c0 ≠ c2)
    (h03 : g x0 x3 → c0 ≠ c3)
    (h04 : g x0 x4 → c0 ≠ c4)
    (h05 : g x0 x5 → c0 ≠ c5)
    (h12 : g x1 x2 → c1 ≠ c2)
    (h13 : g x1 x3 → c1 ≠ c3)
    (h14 : g x1 x4 → c1 ≠ c4)
    (h15 : g x1 x5 → c1 ≠ c5)
    (h23 : g x2 x3 → c2 ≠ c3)
    (h24 : g x2 x4 → c2 ≠ c4)
    (h25 : g x2 x5 → c2 ≠ c5)
    (h34 : g x3 x4 → c3 ≠ c4)
    (h35 : g x3 x5 → c3 ≠ c5)
    (h45 : g x4 x5 → c4 ≠ c5)
    : paintable g x0 x1 x1 x2 x2 x3 x4 x5 := by
  obtain ⟨p,h⟩ := realize sg ig [(x0,c0),(x1,c1),(x2,c2),(x3,c3),(x4,c4),(x5,c5)] (by
    simp [List.pairwise_cons]
    exact ⟨⟨⟨d01,h01⟩,⟨d02,h02⟩,⟨d03,h03⟩,⟨d04,h04⟩,⟨d05,h05⟩⟩,⟨⟨d12,h12⟩,⟨d13,h13⟩,⟨d14,h14⟩,⟨d15,h15⟩⟩,⟨⟨d23,h23⟩,⟨d24,h24⟩,⟨d25,h25⟩⟩,⟨⟨d34,h34⟩,⟨d35,h35⟩⟩,⟨d45,h45⟩⟩)
  have t0 := h x0 c0 (by simp)
  have t1 := h x1 c1 (by simp)
  have t2 := h x2 c2 (by simp)
  have t3 := h x3 c3 (by simp)
  have t4 := h x4 c4 (by simp)
  have t5 := h x5 c5 (by simp)
  exact ⟨p,pair t0 t1 r01,pair t1 t2 r12,pair t2 t3 r23,pair t4 t5 r45⟩

private theorem solvePathEdge (ctx : Labels.Context g M)
    (x0 x1 x2 x3 x4 x5 : V)
    (m01 : M x0 x1)
    (m12 : M x1 x2)
    (m23 : M x2 x3)
    (m45 : M x4 x5)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d04 : x0 ≠ x4)
    (d05 : x0 ≠ x5)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d14 : x1 ≠ x4)
    (d15 : x1 ≠ x5)
    (d23 : x2 ≠ x3)
    (d24 : x2 ≠ x4)
    (d25 : x2 ≠ x5)
    (d34 : x3 ≠ x4)
    (d35 : x3 ≠ x5)
    (d45 : x4 ≠ x5)
    : paintable g x0 x1 x1 x2 x2 x3 x4 x5 := by
  have h01 := ctx.sub _ _ m01
  have h12 := ctx.sub _ _ m12
  have h23 := ctx.sub _ _ m23
  have h45 := ctx.sub _ _ m45
  have f := paintPathEdge ctx.sg ctx.ig x0 x1 x2 x3 x4 x5
    d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45
  by_cases h02 : g x0 x2
  · by_cases h13 : g x1 x3
    · by_cases h04 : g x0 x4
      · by_cases h34 : g x3 x4
        · by_cases h05 : g x0 x5
          · by_cases h35 : g x3 x5
            · by_cases h14 : g x1 x4
              · by_cases h24 : g x2 x4
                · exact (ctx.k4 x0 x1 x2 x4 h01 h02 h04 h12 h14 h24).elim
                · by_cases h15 : g x1 x5
                  · exact (ctx.k4 x0 x1 x4 x5 h01 h04 h05 h14 h15 h45).elim
                  · exact f 0 1 2 3 2 1 r01 r12 r23 r21
                      n01 n02 n03 n02 n01 n12 n13 n12 (no h15) n23 (no h24) n21 n32 n31 n21
              · by_cases h25 : g x2 x5
                · by_cases h24 : g x2 x4
                  · exact (ctx.k4 x0 x2 x4 x5 h02 h04 h05 h24 h25 h45).elim
                  · by_cases h15 : g x1 x5
                    · exact (ctx.k4 x0 x1 x2 x5 h01 h02 h05 h12 h15 h25).elim
                    · exact f 0 1 2 3 2 1 r01 r12 r23 r21
                        n01 n02 n03 n02 n01 n12 n13 n12 (no h15) n23 (no h24) n21 n32 n31 n21
                · exact f 0 1 2 3 1 2 r01 r12 r23 r12
                    n01 n02 n03 n01 n02 n12 n13 (no h14) n12 n23 n21 (no h25) n31 n32 n12
            · exact f 0 1 2 3 4 3 r01 r12 r23 r43
                n01 n02 n03 n04 n03 n12 n13 n14 n13 n23 n24 n23 n34 (no h35) n43
          · exact f 0 1 2 3 4 0 r01 r12 r23 r40
              n01 n02 n03 n04 (no h05) n12 n13 n14 n10 n23 n24 n20 n34 n30 n40
        · exact f 0 1 2 3 3 4 r01 r12 r23 r34
            n01 n02 n03 n03 n04 n12 n13 n13 n14 n23 n23 n24 (no h34) n34 n34
      · exact f 0 1 2 3 0 4 r01 r12 r23 r04
          n01 n02 n03 (no h04) n04 n12 n13 n10 n14 n23 n20 n24 n30 n34 n04
    · exact f 0 1 2 1 4 3 r01 r12 r21 r43
        n01 n02 n01 n04 n03 n12 (no h13) n14 n13 n21 n24 n23 n14 n13 n43
  · exact f 0 1 0 4 3 2 r01 r10 r04 r32
      n01 (no h02) n04 n03 n02 n10 n14 n13 n12 n04 n03 n02 n43 n42 n32

private theorem paintWedges (sg : Sym g) (ig : Irr g)
    (x0 x1 x2 x3 x4 x5 : V)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d04 : x0 ≠ x4)
    (d05 : x0 ≠ x5)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d14 : x1 ≠ x4)
    (d15 : x1 ≠ x5)
    (d23 : x2 ≠ x3)
    (d24 : x2 ≠ x4)
    (d25 : x2 ≠ x5)
    (d34 : x3 ≠ x4)
    (d35 : x3 ≠ x5)
    (d45 : x4 ≠ x5)
    (c0 c1 c2 c3 c4 c5 : C)
    (r01 : Labels.red c0 c1)
    (r12 : Labels.red c1 c2)
    (r34 : Labels.red c3 c4)
    (r45 : Labels.red c4 c5)
    (h01 : g x0 x1 → c0 ≠ c1)
    (h02 : g x0 x2 → c0 ≠ c2)
    (h03 : g x0 x3 → c0 ≠ c3)
    (h04 : g x0 x4 → c0 ≠ c4)
    (h05 : g x0 x5 → c0 ≠ c5)
    (h12 : g x1 x2 → c1 ≠ c2)
    (h13 : g x1 x3 → c1 ≠ c3)
    (h14 : g x1 x4 → c1 ≠ c4)
    (h15 : g x1 x5 → c1 ≠ c5)
    (h23 : g x2 x3 → c2 ≠ c3)
    (h24 : g x2 x4 → c2 ≠ c4)
    (h25 : g x2 x5 → c2 ≠ c5)
    (h34 : g x3 x4 → c3 ≠ c4)
    (h35 : g x3 x5 → c3 ≠ c5)
    (h45 : g x4 x5 → c4 ≠ c5)
    : paintable g x0 x1 x1 x2 x3 x4 x4 x5 := by
  obtain ⟨p,h⟩ := realize sg ig [(x0,c0),(x1,c1),(x2,c2),(x3,c3),(x4,c4),(x5,c5)] (by
    simp [List.pairwise_cons]
    exact ⟨⟨⟨d01,h01⟩,⟨d02,h02⟩,⟨d03,h03⟩,⟨d04,h04⟩,⟨d05,h05⟩⟩,⟨⟨d12,h12⟩,⟨d13,h13⟩,⟨d14,h14⟩,⟨d15,h15⟩⟩,⟨⟨d23,h23⟩,⟨d24,h24⟩,⟨d25,h25⟩⟩,⟨⟨d34,h34⟩,⟨d35,h35⟩⟩,⟨d45,h45⟩⟩)
  have t0 := h x0 c0 (by simp)
  have t1 := h x1 c1 (by simp)
  have t2 := h x2 c2 (by simp)
  have t3 := h x3 c3 (by simp)
  have t4 := h x4 c4 (by simp)
  have t5 := h x5 c5 (by simp)
  exact ⟨p,pair t0 t1 r01,pair t1 t2 r12,pair t3 t4 r34,pair t4 t5 r45⟩

private theorem solveWedges (ctx : Labels.Context g M)
    (x0 x1 x2 x3 x4 x5 : V)
    (m01 : M x0 x1)
    (m12 : M x1 x2)
    (m34 : M x3 x4)
    (m45 : M x4 x5)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d04 : x0 ≠ x4)
    (d05 : x0 ≠ x5)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d14 : x1 ≠ x4)
    (d15 : x1 ≠ x5)
    (d23 : x2 ≠ x3)
    (d24 : x2 ≠ x4)
    (d25 : x2 ≠ x5)
    (d34 : x3 ≠ x4)
    (d35 : x3 ≠ x5)
    (d45 : x4 ≠ x5)
    : paintable g x0 x1 x1 x2 x3 x4 x4 x5 := by
  have h01 := ctx.sub _ _ m01
  have h12 := ctx.sub _ _ m12
  have h34 := ctx.sub _ _ m34
  have h45 := ctx.sub _ _ m45
  have f := paintWedges ctx.sg ctx.ig x0 x1 x2 x3 x4 x5
    d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45
  by_cases h02 : g x0 x2
  · by_cases h05 : g x0 x5
    · by_cases h25 : g x2 x5
      · by_cases h15 : g x1 x5
        · exact (ctx.k4 x0 x1 x2 x5 h01 h02 h05 h12 h15 h25).elim
        · by_cases h04 : g x0 x4
          · by_cases h24 : g x2 x4
            · exact (ctx.k4 x0 x2 x4 x5 h02 h04 h05 h24 h25 h45).elim
            · exact f 0 1 2 3 2 1 r01 r12 r32 r21
                n01 n02 n03 n02 n01 n12 n13 n12 (no h15) n23 (no h24) n21 n32 n31 n21
          · exact f 0 1 2 4 0 1 r01 r12 r40 r01
              n01 n02 n04 (no h04) n01 n12 n14 n10 (no h15) n24 n20 n21 n40 n41 n01
      · exact f 0 1 2 4 3 2 r01 r12 r43 r32
          n01 n02 n04 n03 n02 n12 n14 n13 n12 n24 n23 (no h25) n43 n42 n32
    · exact f 0 1 2 3 4 0 r01 r12 r34 r40
        n01 n02 n03 n04 (no h05) n12 n13 n14 n10 n23 n24 n20 n34 n30 n40
  · exact f 0 1 0 4 3 2 r01 r10 r43 r32
      n01 (no h02) n04 n03 n02 n10 n14 n13 n12 n04 n03 n02 n43 n42 n32

private theorem paintWedgeEdges (sg : Sym g) (ig : Irr g)
    (x0 x1 x2 x3 x4 x5 x6 : V)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d04 : x0 ≠ x4)
    (d05 : x0 ≠ x5)
    (d06 : x0 ≠ x6)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d14 : x1 ≠ x4)
    (d15 : x1 ≠ x5)
    (d16 : x1 ≠ x6)
    (d23 : x2 ≠ x3)
    (d24 : x2 ≠ x4)
    (d25 : x2 ≠ x5)
    (d26 : x2 ≠ x6)
    (d34 : x3 ≠ x4)
    (d35 : x3 ≠ x5)
    (d36 : x3 ≠ x6)
    (d45 : x4 ≠ x5)
    (d46 : x4 ≠ x6)
    (d56 : x5 ≠ x6)
    (c0 c1 c2 c3 c4 c5 c6 : C)
    (r01 : Labels.red c0 c1)
    (r12 : Labels.red c1 c2)
    (r34 : Labels.red c3 c4)
    (r56 : Labels.red c5 c6)
    (h01 : g x0 x1 → c0 ≠ c1)
    (h02 : g x0 x2 → c0 ≠ c2)
    (h03 : g x0 x3 → c0 ≠ c3)
    (h04 : g x0 x4 → c0 ≠ c4)
    (h05 : g x0 x5 → c0 ≠ c5)
    (h06 : g x0 x6 → c0 ≠ c6)
    (h12 : g x1 x2 → c1 ≠ c2)
    (h13 : g x1 x3 → c1 ≠ c3)
    (h14 : g x1 x4 → c1 ≠ c4)
    (h15 : g x1 x5 → c1 ≠ c5)
    (h16 : g x1 x6 → c1 ≠ c6)
    (h23 : g x2 x3 → c2 ≠ c3)
    (h24 : g x2 x4 → c2 ≠ c4)
    (h25 : g x2 x5 → c2 ≠ c5)
    (h26 : g x2 x6 → c2 ≠ c6)
    (h34 : g x3 x4 → c3 ≠ c4)
    (h35 : g x3 x5 → c3 ≠ c5)
    (h36 : g x3 x6 → c3 ≠ c6)
    (h45 : g x4 x5 → c4 ≠ c5)
    (h46 : g x4 x6 → c4 ≠ c6)
    (h56 : g x5 x6 → c5 ≠ c6)
    : paintable g x0 x1 x1 x2 x3 x4 x5 x6 := by
  obtain ⟨p,h⟩ := realize sg ig [(x0,c0),(x1,c1),(x2,c2),(x3,c3),(x4,c4),(x5,c5),(x6,c6)] (by
    simp [List.pairwise_cons]
    exact ⟨⟨⟨d01,h01⟩,⟨d02,h02⟩,⟨d03,h03⟩,⟨d04,h04⟩,⟨d05,h05⟩,⟨d06,h06⟩⟩,⟨⟨d12,h12⟩,⟨d13,h13⟩,⟨d14,h14⟩,⟨d15,h15⟩,⟨d16,h16⟩⟩,⟨⟨d23,h23⟩,⟨d24,h24⟩,⟨d25,h25⟩,⟨d26,h26⟩⟩,⟨⟨d34,h34⟩,⟨d35,h35⟩,⟨d36,h36⟩⟩,⟨⟨d45,h45⟩,⟨d46,h46⟩⟩,⟨d56,h56⟩⟩)
  have t0 := h x0 c0 (by simp)
  have t1 := h x1 c1 (by simp)
  have t2 := h x2 c2 (by simp)
  have t3 := h x3 c3 (by simp)
  have t4 := h x4 c4 (by simp)
  have t5 := h x5 c5 (by simp)
  have t6 := h x6 c6 (by simp)
  exact ⟨p,pair t0 t1 r01,pair t1 t2 r12,pair t3 t4 r34,pair t5 t6 r56⟩

private theorem solveWedgeEdges (ctx : Labels.Context g M)
    (x0 x1 x2 x3 x4 x5 x6 : V)
    (m01 : M x0 x1)
    (m12 : M x1 x2)
    (m34 : M x3 x4)
    (m56 : M x5 x6)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d04 : x0 ≠ x4)
    (d05 : x0 ≠ x5)
    (d06 : x0 ≠ x6)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d14 : x1 ≠ x4)
    (d15 : x1 ≠ x5)
    (d16 : x1 ≠ x6)
    (d23 : x2 ≠ x3)
    (d24 : x2 ≠ x4)
    (d25 : x2 ≠ x5)
    (d26 : x2 ≠ x6)
    (d34 : x3 ≠ x4)
    (d35 : x3 ≠ x5)
    (d36 : x3 ≠ x6)
    (d45 : x4 ≠ x5)
    (d46 : x4 ≠ x6)
    (d56 : x5 ≠ x6)
    : paintable g x0 x1 x1 x2 x3 x4 x5 x6 := by
  have h01 := ctx.sub _ _ m01
  have h12 := ctx.sub _ _ m12
  have h34 := ctx.sub _ _ m34
  have h56 := ctx.sub _ _ m56
  have f := paintWedgeEdges ctx.sg ctx.ig x0 x1 x2 x3 x4 x5 x6
    d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56
  by_cases h02 : g x0 x2
  · by_cases h05 : g x0 x5
    · by_cases h25 : g x2 x5
      · by_cases h06 : g x0 x6
        · by_cases h26 : g x2 x6
          · exact (ctx.k4 x0 x2 x5 x6 h02 h05 h06 h25 h26 h56).elim
          · by_cases h15 : g x1 x5
            · exact (ctx.k4 x0 x1 x2 x5 h01 h02 h05 h12 h15 h25).elim
            · exact f 0 1 2 4 3 1 2 r01 r12 r43 r12
                n01 n02 n04 n03 n01 n02 n12 n14 n13 (no h15) n12 n24 n23 n21 (no h26) n43 n41 n42 n31 n32
                n12
        · by_cases h15 : g x1 x5
          · exact (ctx.k4 x0 x1 x2 x5 h01 h02 h05 h12 h15 h25).elim
          · exact f 0 1 2 4 3 1 0 r01 r12 r43 r10
              n01 n02 n04 n03 n01 (no h06) n12 n14 n13 (no h15) n10 n24 n23 n21 n20 n43 n41 n40 n31 n30
              n10
      · by_cases h03 : g x0 x3
        · by_cases h04 : g x0 x4
          · by_cases h06 : g x0 x6
            · by_cases h36 : g x3 x6
              · by_cases h46 : g x4 x6
                · exact (ctx.k4 x0 x3 x4 x6 h03 h04 h06 h34 h36 h46).elim
                · exact f 0 1 2 4 3 2 3 r01 r12 r43 r23
                    n01 n02 n04 n03 n02 n03 n12 n14 n13 n12 n13 n24 n23 (no h25) n23 n43 n42 n43 n32 (no h46)
                    n23
              · exact f 0 1 2 3 4 2 3 r01 r12 r34 r23
                  n01 n02 n03 n04 n02 n03 n12 n13 n14 n12 n13 n23 n24 (no h25) n23 n34 n32 (no h36) n42 n43
                  n23
            · by_cases h23 : g x2 x3
              · by_cases h24 : g x2 x4
                · exact (ctx.k4 x0 x2 x3 x4 h02 h03 h04 h23 h24 h34).elim
                · exact f 0 1 2 3 2 4 0 r01 r12 r32 r40
                    n01 n02 n03 n02 n04 (no h06) n12 n13 n12 n14 n10 n23 (no h24) n24 n20 n32 n34 n30 n24 n20
                    n40
              · exact f 0 1 2 2 3 4 0 r01 r12 r23 r40
                  n01 n02 n02 n03 n04 (no h06) n12 n12 n13 n14 n10 (no h23) n23 n24 n20 n23 n24 n20 n34 n30
                  n40
          · exact f 0 1 2 4 0 2 3 r01 r12 r40 r23
              n01 n02 n04 (no h04) n02 n03 n12 n14 n10 n12 n13 n24 n20 (no h25) n23 n40 n42 n43 n02 n03
              n23
        · exact f 0 1 2 0 4 2 3 r01 r12 r04 r23
            n01 n02 (no h03) n04 n02 n03 n12 n10 n14 n12 n13 n20 n24 (no h25) n23 n04 n02 n03 n42 n43
            n23
    · by_cases h23 : g x2 x3
      · by_cases h24 : g x2 x4
        · by_cases h03 : g x0 x3
          · by_cases h04 : g x0 x4
            · exact (ctx.k4 x0 x2 x3 x4 h02 h03 h04 h23 h24 h34).elim
            · by_cases h13 : g x1 x3
              · exact (ctx.k4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23).elim
              · exact f 0 1 2 1 0 4 3 r01 r12 r10 r43
                  n01 n02 n01 (no h04) n04 n03 n12 (no h13) n10 n14 n13 n21 n20 n24 n23 n10 n14 n13 n04 n03
                  n43
          · by_cases h26 : g x2 x6
            · by_cases h46 : g x4 x6
              · by_cases h36 : g x3 x6
                · exact (ctx.k4 x2 x3 x4 x6 h23 h24 h26 h34 h36 h46).elim
                · exact f 0 1 2 4 3 0 4 r01 r12 r43 r04
                    n01 n02 n04 n03 (no h05) n04 n12 n14 n13 n10 n14 n24 n23 n20 n24 n43 n40 (no h36) n30 n34
                    n04
              · exact f 0 1 2 3 4 0 4 r01 r12 r34 r04
                  n01 n02 n03 n04 (no h05) n04 n12 n13 n14 n10 n14 n23 n24 n20 n24 n34 n30 n34 n40 (no h46)
                  n04
            · exact f 0 1 2 0 4 3 2 r01 r12 r04 r32
                n01 n02 (no h03) n04 n03 n02 n12 n10 n14 n13 n12 n20 n24 n23 (no h26) n04 n03 n02 n43 n42
                n32
        · exact f 0 1 2 3 2 0 4 r01 r12 r32 r04
            n01 n02 n03 n02 (no h05) n04 n12 n13 n12 n10 n14 n23 (no h24) n20 n24 n32 n30 n34 n20 n24
            n04
      · exact f 0 1 2 2 3 0 4 r01 r12 r23 r04
          n01 n02 n02 n03 (no h05) n04 n12 n12 n13 n10 n14 (no h23) n23 n20 n24 n23 n20 n24 n30 n34
          n04
  · by_cases h35 : g x3 x5
    · by_cases h45 : g x4 x5
      · by_cases h36 : g x3 x6
        · by_cases h46 : g x4 x6
          · exact (ctx.k4 x3 x4 x5 x6 h34 h35 h36 h45 h46 h56).elim
          · exact f 0 1 0 4 3 2 3 r01 r10 r43 r23
              n01 (no h02) n04 n03 n02 n03 n10 n14 n13 n12 n13 n04 n03 n02 n03 n43 n42 n43 n32 (no h46)
              n23
        · exact f 0 1 0 3 4 2 3 r01 r10 r34 r23
            n01 (no h02) n03 n04 n02 n03 n10 n13 n14 n12 n13 n03 n04 n02 n03 n34 n32 (no h36) n42 n43
            n23
      · exact f 0 1 0 4 3 3 2 r01 r10 r43 r32
          n01 (no h02) n04 n03 n03 n02 n10 n14 n13 n13 n12 n04 n03 n03 n02 n43 n43 n42 (no h45) n32
          n32
    · exact f 0 1 0 3 4 3 2 r01 r10 r34 r32
        n01 (no h02) n03 n04 n03 n02 n10 n13 n14 n13 n12 n03 n04 n03 n02 n34 (no h35) n32 n43 n42
        n32

private theorem paintMatching (sg : Sym g) (ig : Irr g)
    (x0 x1 x2 x3 x4 x5 x6 x7 : V)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d04 : x0 ≠ x4)
    (d05 : x0 ≠ x5)
    (d06 : x0 ≠ x6)
    (d07 : x0 ≠ x7)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d14 : x1 ≠ x4)
    (d15 : x1 ≠ x5)
    (d16 : x1 ≠ x6)
    (d17 : x1 ≠ x7)
    (d23 : x2 ≠ x3)
    (d24 : x2 ≠ x4)
    (d25 : x2 ≠ x5)
    (d26 : x2 ≠ x6)
    (d27 : x2 ≠ x7)
    (d34 : x3 ≠ x4)
    (d35 : x3 ≠ x5)
    (d36 : x3 ≠ x6)
    (d37 : x3 ≠ x7)
    (d45 : x4 ≠ x5)
    (d46 : x4 ≠ x6)
    (d47 : x4 ≠ x7)
    (d56 : x5 ≠ x6)
    (d57 : x5 ≠ x7)
    (d67 : x6 ≠ x7)
    (c0 c1 c2 c3 c4 c5 c6 c7 : C)
    (r01 : Labels.red c0 c1)
    (r23 : Labels.red c2 c3)
    (r45 : Labels.red c4 c5)
    (r67 : Labels.red c6 c7)
    (h01 : g x0 x1 → c0 ≠ c1)
    (h02 : g x0 x2 → c0 ≠ c2)
    (h03 : g x0 x3 → c0 ≠ c3)
    (h04 : g x0 x4 → c0 ≠ c4)
    (h05 : g x0 x5 → c0 ≠ c5)
    (h06 : g x0 x6 → c0 ≠ c6)
    (h07 : g x0 x7 → c0 ≠ c7)
    (h12 : g x1 x2 → c1 ≠ c2)
    (h13 : g x1 x3 → c1 ≠ c3)
    (h14 : g x1 x4 → c1 ≠ c4)
    (h15 : g x1 x5 → c1 ≠ c5)
    (h16 : g x1 x6 → c1 ≠ c6)
    (h17 : g x1 x7 → c1 ≠ c7)
    (h23 : g x2 x3 → c2 ≠ c3)
    (h24 : g x2 x4 → c2 ≠ c4)
    (h25 : g x2 x5 → c2 ≠ c5)
    (h26 : g x2 x6 → c2 ≠ c6)
    (h27 : g x2 x7 → c2 ≠ c7)
    (h34 : g x3 x4 → c3 ≠ c4)
    (h35 : g x3 x5 → c3 ≠ c5)
    (h36 : g x3 x6 → c3 ≠ c6)
    (h37 : g x3 x7 → c3 ≠ c7)
    (h45 : g x4 x5 → c4 ≠ c5)
    (h46 : g x4 x6 → c4 ≠ c6)
    (h47 : g x4 x7 → c4 ≠ c7)
    (h56 : g x5 x6 → c5 ≠ c6)
    (h57 : g x5 x7 → c5 ≠ c7)
    (h67 : g x6 x7 → c6 ≠ c7)
    : paintable g x0 x1 x2 x3 x4 x5 x6 x7 := by
  obtain ⟨p,h⟩ := realize sg ig [(x0,c0),(x1,c1),(x2,c2),(x3,c3),(x4,c4),(x5,c5),(x6,c6),(x7,c7)] (by
    simp [List.pairwise_cons]
    exact ⟨⟨⟨d01,h01⟩,⟨d02,h02⟩,⟨d03,h03⟩,⟨d04,h04⟩,⟨d05,h05⟩,⟨d06,h06⟩,⟨d07,h07⟩⟩,⟨⟨d12,h12⟩,⟨d13,h13⟩,⟨d14,h14⟩,⟨d15,h15⟩,⟨d16,h16⟩,⟨d17,h17⟩⟩,⟨⟨d23,h23⟩,⟨d24,h24⟩,⟨d25,h25⟩,⟨d26,h26⟩,⟨d27,h27⟩⟩,⟨⟨d34,h34⟩,⟨d35,h35⟩,⟨d36,h36⟩,⟨d37,h37⟩⟩,⟨⟨d45,h45⟩,⟨d46,h46⟩,⟨d47,h47⟩⟩,⟨⟨d56,h56⟩,⟨d57,h57⟩⟩,⟨d67,h67⟩⟩)
  have t0 := h x0 c0 (by simp)
  have t1 := h x1 c1 (by simp)
  have t2 := h x2 c2 (by simp)
  have t3 := h x3 c3 (by simp)
  have t4 := h x4 c4 (by simp)
  have t5 := h x5 c5 (by simp)
  have t6 := h x6 c6 (by simp)
  have t7 := h x7 c7 (by simp)
  exact ⟨p,pair t0 t1 r01,pair t2 t3 r23,pair t4 t5 r45,pair t6 t7 r67⟩

private theorem solveMatching (ctx : Labels.Context g M)
    (x0 x1 x2 x3 x4 x5 x6 x7 : V)
    (m01 : M x0 x1)
    (m23 : M x2 x3)
    (m45 : M x4 x5)
    (m67 : M x6 x7)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d04 : x0 ≠ x4)
    (d05 : x0 ≠ x5)
    (d06 : x0 ≠ x6)
    (d07 : x0 ≠ x7)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d14 : x1 ≠ x4)
    (d15 : x1 ≠ x5)
    (d16 : x1 ≠ x6)
    (d17 : x1 ≠ x7)
    (d23 : x2 ≠ x3)
    (d24 : x2 ≠ x4)
    (d25 : x2 ≠ x5)
    (d26 : x2 ≠ x6)
    (d27 : x2 ≠ x7)
    (d34 : x3 ≠ x4)
    (d35 : x3 ≠ x5)
    (d36 : x3 ≠ x6)
    (d37 : x3 ≠ x7)
    (d45 : x4 ≠ x5)
    (d46 : x4 ≠ x6)
    (d47 : x4 ≠ x7)
    (d56 : x5 ≠ x6)
    (d57 : x5 ≠ x7)
    (d67 : x6 ≠ x7)
    : paintable g x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h01 := ctx.sub _ _ m01
  have h23 := ctx.sub _ _ m23
  have h45 := ctx.sub _ _ m45
  have h67 := ctx.sub _ _ m67
  have f := paintMatching ctx.sg ctx.ig x0 x1 x2 x3 x4 x5 x6 x7
    d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36
    d37 d45 d46 d47 d56 d57 d67
  by_cases h02 : g x0 x2
  · by_cases h03 : g x0 x3
    · by_cases h12 : g x1 x2
      · by_cases h13 : g x1 x3
        · exact (ctx.k4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23).elim
        · by_cases h04 : g x0 x4
          · by_cases h24 : g x2 x4
            · by_cases h05 : g x0 x5
              · by_cases h25 : g x2 x5
                · exact (ctx.k4 x0 x2 x4 x5 h02 h04 h05 h24 h25 h45).elim
                · by_cases h34 : g x3 x4
                  · exact (ctx.k4 x0 x2 x3 x4 h02 h03 h04 h23 h24 h34).elim
                  · by_cases h14 : g x1 x4
                    · exact (ctx.k4 x0 x1 x2 x4 h01 h02 h04 h12 h14 h24).elim
                    · exact f 0 1 2 1 1 2 4 3 r01 r21 r12 r43
                        n01 n02 n01 n01 n02 n04 n03 n12 (no h13) (no h14) n12 n14 n13 n21 n21 (no h25) n24 n23
                        (no h34) n12 n14 n13 n12 n14 n13 n24 n23 n43
              · by_cases h14 : g x1 x4
                · exact (ctx.k4 x0 x1 x2 x4 h01 h02 h04 h12 h14 h24).elim
                · by_cases h34 : g x3 x4
                  · exact (ctx.k4 x0 x2 x3 x4 h02 h03 h04 h23 h24 h34).elim
                  · exact f 0 1 2 1 1 0 4 3 r01 r21 r10 r43
                      n01 n02 n01 n01 (no h05) n04 n03 n12 (no h13) (no h14) n10 n14 n13 n21 n21 n20 n24 n23
                      (no h34) n10 n14 n13 n10 n14 n13 n04 n03 n43
            · by_cases h06 : g x0 x6
              · by_cases h07 : g x0 x7
                · by_cases h05 : g x0 x5
                  · by_cases h56 : g x5 x6
                    · by_cases h57 : g x5 x7
                      · exact (ctx.k4 x0 x5 x6 x7 h05 h06 h07 h56 h57 h67).elim
                      · exact f 0 1 2 1 2 3 4 3 r01 r21 r23 r43
                          n01 n02 n01 n02 n03 n04 n03 n12 (no h13) n12 n13 n14 n13 n21 (no h24) n23 n24 n23 n12 n13
                          n14 n13 n23 n24 n23 n34 (no h57) n43
                    · exact f 0 1 2 1 2 3 3 4 r01 r21 r23 r34
                        n01 n02 n01 n02 n03 n03 n04 n12 (no h13) n12 n13 n13 n14 n21 (no h24) n23 n23 n24 n12 n13
                        n13 n14 n23 n23 n24 (no h56) n34 n34
                  · by_cases h26 : g x2 x6
                    · by_cases h27 : g x2 x7
                      · exact (ctx.k4 x0 x2 x6 x7 h02 h06 h07 h26 h27 h67).elim
                      · exact f 0 1 2 1 4 0 3 2 r01 r21 r40 r32
                          n01 n02 n01 n04 (no h05) n03 n02 n12 (no h13) n14 n10 n13 n12 n21 n24 n20 n23 (no h27)
                          n14 n10 n13 n12 n40 n43 n42 n03 n02 n32
                    · exact f 0 1 2 1 4 0 2 3 r01 r21 r40 r23
                        n01 n02 n01 n04 (no h05) n02 n03 n12 (no h13) n14 n10 n12 n13 n21 n24 n20 (no h26) n23
                        n14 n10 n12 n13 n40 n42 n43 n02 n03 n23
                · exact f 0 1 2 1 2 3 4 0 r01 r21 r23 r40
                    n01 n02 n01 n02 n03 n04 (no h07) n12 (no h13) n12 n13 n14 n10 n21 (no h24) n23 n24 n20
                    n12 n13 n14 n10 n23 n24 n20 n34 n30 n40
              · exact f 0 1 2 1 2 3 0 4 r01 r21 r23 r04
                  n01 n02 n01 n02 n03 (no h06) n04 n12 (no h13) n12 n13 n10 n14 n21 (no h24) n23 n20 n24
                  n12 n13 n10 n14 n23 n20 n24 n30 n34 n04
          · by_cases h27 : g x2 x7
            · by_cases h26 : g x2 x6
              · by_cases h06 : g x0 x6
                · by_cases h07 : g x0 x7
                  · exact (ctx.k4 x0 x2 x6 x7 h02 h06 h07 h26 h27 h67).elim
                  · by_cases h16 : g x1 x6
                    · exact (ctx.k4 x0 x1 x2 x6 h01 h02 h06 h12 h16 h26).elim
                    · by_cases h36 : g x3 x6
                      · exact (ctx.k4 x0 x2 x3 x6 h02 h03 h06 h23 h26 h36).elim
                      · exact f 0 1 2 1 4 3 1 0 r01 r21 r43 r10
                          n01 n02 n01 n04 n03 n01 (no h07) n12 (no h13) n14 n13 (no h16) n10 n21 n24 n23 n21 n20
                          n14 n13 (no h36) n10 n43 n41 n40 n31 n30 n10
                · by_cases h25 : g x2 x5
                  · by_cases h57 : g x5 x7
                    · by_cases h56 : g x5 x6
                      · exact (ctx.k4 x2 x5 x6 x7 h25 h26 h27 h56 h57 h67).elim
                      · exact f 0 1 2 1 0 4 4 3 r01 r21 r04 r43
                          n01 n02 n01 (no h04) n04 n04 n03 n12 (no h13) n10 n14 n14 n13 n21 n20 n24 n24 n23 n10 n14
                          n14 n13 n04 n04 n03 (no h56) n43 n43
                    · exact f 0 1 2 1 3 4 0 4 r01 r21 r34 r04
                        n01 n02 n01 n03 n04 (no h06) n04 n12 (no h13) n13 n14 n10 n14 n21 n23 n24 n20 n24 n13 n14
                        n10 n14 n34 n30 n34 n40 (no h57) n04
                  · exact f 0 1 2 1 3 2 0 4 r01 r21 r32 r04
                      n01 n02 n01 n03 n02 (no h06) n04 n12 (no h13) n13 n12 n10 n14 n21 n23 (no h25) n20 n24
                      n13 n12 n10 n14 n32 n30 n34 n20 n24 n04
              · exact f 0 1 2 1 0 4 2 3 r01 r21 r04 r23
                  n01 n02 n01 (no h04) n04 n02 n03 n12 (no h13) n10 n14 n12 n13 n21 n20 n24 (no h26) n23
                  n10 n14 n12 n13 n04 n02 n03 n42 n43 n23
            · exact f 0 1 2 1 0 4 3 2 r01 r21 r04 r32
                n01 n02 n01 (no h04) n04 n03 n02 n12 (no h13) n10 n14 n13 n12 n21 n20 n24 n23 (no h27)
                n10 n14 n13 n12 n04 n03 n02 n43 n42 n32
      · by_cases h06 : g x0 x6
        · by_cases h36 : g x3 x6
          · by_cases h26 : g x2 x6
            · exact (ctx.k4 x0 x2 x3 x6 h02 h03 h06 h23 h26 h36).elim
            · by_cases h07 : g x0 x7
              · by_cases h37 : g x3 x7
                · exact (ctx.k4 x0 x3 x6 x7 h03 h06 h07 h36 h37 h67).elim
                · by_cases h04 : g x0 x4
                  · by_cases h05 : g x0 x5
                    · by_cases h46 : g x4 x6
                      · by_cases h56 : g x5 x6
                        · exact (ctx.k4 x0 x4 x5 x6 h04 h05 h06 h45 h46 h56).elim
                        · exact f 0 1 1 2 4 3 3 2 r01 r12 r43 r32
                            n01 n01 n02 n04 n03 n03 n02 (no h12) n12 n14 n13 n13 n12 n12 n14 n13 n13 n12 n24 n23 n23
                            (no h37) n43 n43 n42 (no h56) n32 n32
                      · exact f 0 1 1 2 3 4 3 2 r01 r12 r34 r32
                          n01 n01 n02 n03 n04 n03 n02 (no h12) n12 n13 n14 n13 n12 n12 n13 n14 n13 n12 n23 n24 n23
                          (no h37) n34 (no h46) n32 n43 n42 n32
                    · exact f 0 1 1 2 4 0 3 2 r01 r12 r40 r32
                        n01 n01 n02 n04 (no h05) n03 n02 (no h12) n12 n14 n10 n13 n12 n12 n14 n10 n13 n12 n24 n20
                        n23 (no h37) n40 n43 n42 n03 n02 n32
                  · exact f 0 1 1 2 0 4 3 2 r01 r12 r04 r32
                      n01 n01 n02 (no h04) n04 n03 n02 (no h12) n12 n10 n14 n13 n12 n12 n10 n14 n13 n12 n20 n24
                      n23 (no h37) n04 n03 n02 n43 n42 n32
              · by_cases h34 : g x3 x4
                · by_cases h35 : g x3 x5
                  · by_cases h04 : g x0 x4
                    · by_cases h05 : g x0 x5
                      · exact (ctx.k4 x0 x3 x4 x5 h03 h04 h05 h34 h35 h45).elim
                      · by_cases h46 : g x4 x6
                        · exact (ctx.k4 x0 x3 x4 x6 h03 h04 h06 h34 h36 h46).elim
                        · exact f 0 1 1 2 4 3 4 0 r01 r12 r43 r40
                            n01 n01 n02 n04 n03 n04 (no h07) (no h12) n12 n14 n13 n14 n10 n12 n14 n13 n14 n10 n24 n23
                            n24 n20 n43 (no h46) n40 n34 n30 n40
                    · by_cases h56 : g x5 x6
                      · by_cases h05 : g x0 x5
                        · exact (ctx.k4 x0 x3 x5 x6 h03 h05 h06 h35 h36 h56).elim
                        · by_cases h46 : g x4 x6
                          · exact (ctx.k4 x3 x4 x5 x6 h34 h35 h36 h45 h46 h56).elim
                          · exact f 0 1 1 2 4 3 4 0 r01 r12 r43 r40
                              n01 n01 n02 n04 n03 n04 (no h07) (no h12) n12 n14 n13 n14 n10 n12 n14 n13 n14 n10 n24 n23
                              n24 n20 n43 (no h46) n40 n34 n30 n40
                      · exact f 0 1 1 2 3 4 4 0 r01 r12 r34 r40
                          n01 n01 n02 n03 n04 n04 (no h07) (no h12) n12 n13 n14 n14 n10 n12 n13 n14 n14 n10 n23 n24
                          n24 n20 n34 n34 n30 (no h56) n40 n40
                  · exact f 0 1 1 2 3 2 4 0 r01 r12 r32 r40
                      n01 n01 n02 n03 n02 n04 (no h07) (no h12) n12 n13 n12 n14 n10 n12 n13 n12 n14 n10 n23
                      (no h35) n24 n20 n32 n34 n30 n24 n20 n40
                · exact f 0 1 4 3 3 2 4 0 r01 r43 r32 r40
                    n01 n04 n03 n03 n02 n04 (no h07) n14 n13 n13 n12 n14 n10 n43 n43 n42 (no h26) n40
                    (no h34) n32 n34 n30 n32 n34 n30 n24 n20 n40
          · by_cases h04 : g x0 x4
            · by_cases h05 : g x0 x5
              · by_cases h07 : g x0 x7
                · by_cases h47 : g x4 x7
                  · by_cases h57 : g x5 x7
                    · exact (ctx.k4 x0 x4 x5 x7 h04 h05 h07 h45 h47 h57).elim
                    · exact f 0 1 1 2 4 3 2 3 r01 r12 r43 r23
                        n01 n01 n02 n04 n03 n02 n03 (no h12) n12 n14 n13 n12 n13 n12 n14 n13 n12 n13 n24 n23
                        (no h36) n23 n43 n42 n43 n32 (no h57) n23
                  · exact f 0 1 1 2 3 4 2 3 r01 r12 r34 r23
                      n01 n01 n02 n03 n04 n02 n03 (no h12) n12 n13 n14 n12 n13 n12 n13 n14 n12 n13 n23 n24
                      (no h36) n23 n34 n32 (no h47) n42 n43 n23
                · by_cases h34 : g x3 x4
                  · by_cases h35 : g x3 x5
                    · exact (ctx.k4 x0 x3 x4 x5 h03 h04 h05 h34 h35 h45).elim
                    · exact f 0 1 1 2 3 2 4 0 r01 r12 r32 r40
                        n01 n01 n02 n03 n02 n04 (no h07) (no h12) n12 n13 n12 n14 n10 n12 n13 n12 n14 n10 n23
                        (no h35) n24 n20 n32 n34 n30 n24 n20 n40
                  · exact f 0 1 1 2 2 3 4 0 r01 r12 r23 r40
                      n01 n01 n02 n02 n03 n04 (no h07) (no h12) n12 n12 n13 n14 n10 n12 n12 n13 n14 n10
                      (no h34) n23 n24 n20 n23 n24 n20 n34 n30 n40
              · exact f 0 1 1 2 4 0 2 3 r01 r12 r40 r23
                  n01 n01 n02 n04 (no h05) n02 n03 (no h12) n12 n14 n10 n12 n13 n12 n14 n10 n12 n13 n24 n20
                  (no h36) n23 n40 n42 n43 n02 n03 n23
            · exact f 0 1 1 2 0 4 2 3 r01 r12 r04 r23
                n01 n01 n02 (no h04) n04 n02 n03 (no h12) n12 n10 n14 n12 n13 n12 n10 n14 n12 n13 n20 n24
                (no h36) n23 n04 n02 n03 n42 n43 n23
        · by_cases h35 : g x3 x5
          · by_cases h34 : g x3 x4
            · by_cases h04 : g x0 x4
              · by_cases h05 : g x0 x5
                · exact (ctx.k4 x0 x3 x4 x5 h03 h04 h05 h34 h35 h45).elim
                · by_cases h24 : g x2 x4
                  · exact (ctx.k4 x0 x2 x3 x4 h02 h03 h04 h23 h24 h34).elim
                  · by_cases h37 : g x3 x7
                    · by_cases h47 : g x4 x7
                      · by_cases h57 : g x5 x7
                        · exact (ctx.k4 x3 x4 x5 x7 h34 h35 h37 h45 h47 h57).elim
                        · exact f 0 1 1 2 3 4 0 4 r01 r12 r34 r04
                            n01 n01 n02 n03 n04 (no h06) n04 (no h12) n12 n13 n14 n10 n14 n12 n13 n14 n10 n14 n23 n24
                            n20 n24 n34 n30 n34 n40 (no h57) n04
                      · exact f 0 1 1 2 4 3 0 4 r01 r12 r43 r04
                          n01 n01 n02 n04 n03 (no h06) n04 (no h12) n12 n14 n13 n10 n14 n12 n14 n13 n10 n14 n24 n23
                          n20 n24 n43 n40 (no h47) n30 n34 n04
                    · exact f 0 1 1 2 4 0 3 2 r01 r12 r40 r32
                        n01 n01 n02 n04 (no h05) n03 n02 (no h12) n12 n14 n10 n13 n12 n12 n14 n10 n13 n12 n24 n20
                        n23 (no h37) n40 n43 n42 n03 n02 n32
              · by_cases h37 : g x3 x7
                · by_cases h57 : g x5 x7
                  · by_cases h47 : g x4 x7
                    · exact (ctx.k4 x3 x4 x5 x7 h34 h35 h37 h45 h47 h57).elim
                    · exact f 0 1 1 2 4 3 0 4 r01 r12 r43 r04
                        n01 n01 n02 n04 n03 (no h06) n04 (no h12) n12 n14 n13 n10 n14 n12 n14 n13 n10 n14 n24 n23
                        n20 n24 n43 n40 (no h47) n30 n34 n04
                  · exact f 0 1 1 2 3 4 0 4 r01 r12 r34 r04
                      n01 n01 n02 n03 n04 (no h06) n04 (no h12) n12 n13 n14 n10 n14 n12 n13 n14 n10 n14 n23 n24
                      n20 n24 n34 n30 n34 n40 (no h57) n04
                · exact f 0 1 1 2 0 4 3 2 r01 r12 r04 r32
                    n01 n01 n02 (no h04) n04 n03 n02 (no h12) n12 n10 n14 n13 n12 n12 n10 n14 n13 n12 n20 n24
                    n23 (no h37) n04 n03 n02 n43 n42 n32
            · exact f 0 1 1 2 2 3 0 4 r01 r12 r23 r04
                n01 n01 n02 n02 n03 (no h06) n04 (no h12) n12 n12 n13 n10 n14 n12 n12 n13 n10 n14
                (no h34) n23 n20 n24 n23 n20 n24 n30 n34 n04
          · exact f 0 1 1 2 3 2 0 4 r01 r12 r32 r04
              n01 n01 n02 n03 n02 (no h06) n04 (no h12) n12 n13 n12 n10 n14 n12 n13 n12 n10 n14 n23
              (no h35) n20 n24 n32 n30 n34 n20 n24 n04
    · by_cases h12 : g x1 x2
      · by_cases h26 : g x2 x6
        · by_cases h16 : g x1 x6
          · by_cases h06 : g x0 x6
            · exact (ctx.k4 x0 x1 x2 x6 h01 h02 h06 h12 h16 h26).elim
            · by_cases h27 : g x2 x7
              · by_cases h17 : g x1 x7
                · exact (ctx.k4 x1 x2 x6 x7 h12 h16 h17 h26 h27 h67).elim
                · by_cases h24 : g x2 x4
                  · by_cases h25 : g x2 x5
                    · by_cases h46 : g x4 x6
                      · by_cases h56 : g x5 x6
                        · exact (ctx.k4 x2 x4 x5 x6 h24 h25 h26 h45 h46 h56).elim
                        · exact f 0 1 4 0 3 2 2 1 r01 r40 r32 r21
                            n01 n04 (no h03) n03 n02 n02 n01 n14 n10 n13 n12 n12 (no h17) n40 n43 n42 n42 n41 n03 n02
                            n02 n01 n32 n32 n31 (no h56) n21 n21
                      · exact f 0 1 4 0 2 3 2 1 r01 r40 r23 r21
                          n01 n04 (no h03) n02 n03 n02 n01 n14 n10 n12 n13 n12 (no h17) n40 n42 n43 n42 n41 n02 n03
                          n02 n01 n23 (no h46) n21 n32 n31 n21
                    · exact f 0 1 3 4 2 3 0 1 r01 r34 r23 r01
                        n01 n03 n04 n02 n03 (no h06) n01 n13 n14 n12 n13 n10 (no h17) n34 n32 (no h25) n30 n31
                        n42 n43 n40 n41 n23 n20 n21 n30 n31 n01
                  · exact f 0 1 3 4 3 2 0 1 r01 r34 r32 r01
                      n01 n03 n04 n03 n02 (no h06) n01 n13 n14 n13 n12 n10 (no h17) n34 (no h24) n32 n30 n31
                      n43 n42 n40 n41 n32 n30 n31 n20 n21 n01
              · by_cases h14 : g x1 x4
                · by_cases h15 : g x1 x5
                  · by_cases h24 : g x2 x4
                    · by_cases h25 : g x2 x5
                      · exact (ctx.k4 x1 x2 x4 x5 h12 h14 h15 h24 h25 h45).elim
                      · by_cases h46 : g x4 x6
                        · exact (ctx.k4 x1 x2 x4 x6 h12 h14 h16 h24 h26 h46).elim
                        · exact f 0 1 4 0 3 4 3 2 r01 r40 r34 r32
                            n01 n04 (no h03) n03 n04 n03 n02 n14 n10 n13 n14 n13 n12 n40 n43 (no h25) n43 n42 n03 n04
                            n03 n02 n34 (no h46) n32 n43 n42 n32
                    · by_cases h56 : g x5 x6
                      · by_cases h25 : g x2 x5
                        · exact (ctx.k4 x1 x2 x5 x6 h12 h15 h16 h25 h26 h56).elim
                        · by_cases h46 : g x4 x6
                          · exact (ctx.k4 x1 x4 x5 x6 h14 h15 h16 h45 h46 h56).elim
                          · exact f 0 1 4 0 3 4 3 2 r01 r40 r34 r32
                              n01 n04 (no h03) n03 n04 n03 n02 n14 n10 n13 n14 n13 n12 n40 n43 (no h25) n43 n42 n03 n04
                              n03 n02 n34 (no h46) n32 n43 n42 n32
                      · exact f 0 1 4 0 4 3 3 2 r01 r40 r43 r32
                          n01 n04 (no h03) n04 n03 n03 n02 n14 n10 n14 n13 n13 n12 n40 (no h24) n43 n43 n42 n04 n03
                          n03 n02 n43 n43 n42 (no h56) n32 n32
                  · exact f 0 1 4 3 2 1 0 4 r01 r43 r21 r04
                      n01 n04 n03 n02 n01 (no h06) n04 n14 n13 n12 (no h15) n10 n14 n43 n42 n41 n40 (no h27)
                      n32 n31 n30 n34 n21 n20 n24 n10 n14 n04
                · exact f 0 1 4 3 1 2 0 4 r01 r43 r12 r04
                    n01 n04 n03 n01 n02 (no h06) n04 n14 n13 (no h14) n12 n10 n14 n43 n41 n42 n40 (no h27)
                    n31 n32 n30 n34 n12 n10 n14 n20 n24 n04
          · by_cases h24 : g x2 x4
            · by_cases h25 : g x2 x5
              · by_cases h27 : g x2 x7
                · by_cases h47 : g x4 x7
                  · by_cases h57 : g x5 x7
                    · exact (ctx.k4 x2 x4 x5 x7 h24 h25 h27 h45 h47 h57).elim
                    · exact f 0 1 4 0 3 2 1 2 r01 r40 r32 r12
                        n01 n04 (no h03) n03 n02 n01 n02 n14 n10 n13 n12 (no h16) n12 n40 n43 n42 n41 n42 n03 n02
                        n01 n02 n32 n31 n32 n21 (no h57) n12
                  · exact f 0 1 4 0 2 3 1 2 r01 r40 r23 r12
                      n01 n04 (no h03) n02 n03 n01 n02 n14 n10 n12 n13 (no h16) n12 n40 n42 n43 n41 n42 n02 n03
                      n01 n02 n23 n21 (no h47) n31 n32 n12
                · by_cases h14 : g x1 x4
                  · by_cases h15 : g x1 x5
                    · exact (ctx.k4 x1 x2 x4 x5 h12 h14 h15 h24 h25 h45).elim
                    · exact f 0 1 4 0 2 1 3 4 r01 r40 r21 r34
                        n01 n04 (no h03) n02 n01 n03 n04 n14 n10 n12 (no h15) n13 n14 n40 n42 n41 n43 (no h27)
                        n02 n01 n03 n04 n21 n23 n24 n13 n14 n34
                  · exact f 0 1 4 0 1 2 3 4 r01 r40 r12 r34
                      n01 n04 (no h03) n01 n02 n03 n04 n14 n10 (no h14) n12 n13 n14 n40 n41 n42 n43 (no h27)
                      n01 n02 n03 n04 n12 n13 n14 n23 n24 n34
              · exact f 0 1 4 0 3 4 1 2 r01 r40 r34 r12
                  n01 n04 (no h03) n03 n04 n01 n02 n14 n10 n13 n14 (no h16) n12 n40 n43 (no h25) n41 n42
                  n03 n04 n01 n02 n34 n31 n32 n41 n42 n12
            · exact f 0 1 4 0 4 3 1 2 r01 r40 r43 r12
                n01 n04 (no h03) n04 n03 n01 n02 n14 n10 n14 n13 (no h16) n12 n40 (no h24) n43 n41 n42
                n04 n03 n01 n02 n43 n41 n42 n31 n32 n12
        · by_cases h14 : g x1 x4
          · by_cases h15 : g x1 x5
            · by_cases h24 : g x2 x4
              · by_cases h25 : g x2 x5
                · exact (ctx.k4 x1 x2 x4 x5 h12 h14 h15 h24 h25 h45).elim
                · by_cases h04 : g x0 x4
                  · exact (ctx.k4 x0 x1 x2 x4 h01 h02 h04 h12 h14 h24).elim
                  · by_cases h17 : g x1 x7
                    · by_cases h47 : g x4 x7
                      · by_cases h57 : g x5 x7
                        · exact (ctx.k4 x1 x4 x5 x7 h14 h15 h17 h45 h47 h57).elim
                        · exact f 0 1 4 0 2 3 4 3 r01 r40 r23 r43
                            n01 n04 (no h03) n02 n03 n04 n03 n14 n10 n12 n13 n14 n13 n40 n42 n43 (no h26) n43 n02 n03
                            n04 n03 n23 n24 n23 n34 (no h57) n43
                      · exact f 0 1 4 0 3 4 2 3 r01 r40 r34 r23
                          n01 n04 (no h03) n03 n04 n02 n03 n14 n10 n13 n14 n12 n13 n40 n43 (no h25) n42 n43 n03 n04
                          n02 n03 n34 n32 (no h47) n42 n43 n23
                    · exact f 0 1 2 3 0 4 2 1 r01 r23 r04 r21
                        n01 n02 n03 (no h04) n04 n02 n01 n12 n13 n10 n14 n12 (no h17) n23 n20 n24 (no h26) n21
                        n30 n34 n32 n31 n04 n02 n01 n42 n41 n21
              · by_cases h17 : g x1 x7
                · by_cases h57 : g x5 x7
                  · by_cases h47 : g x4 x7
                    · exact (ctx.k4 x1 x4 x5 x7 h14 h15 h17 h45 h47 h57).elim
                    · exact f 0 1 4 0 3 2 4 3 r01 r40 r32 r43
                        n01 n04 (no h03) n03 n02 n04 n03 n14 n10 n13 n12 n14 n13 n40 n43 n42 (no h26) n43 n03 n02
                        n04 n03 n32 n34 (no h47) n24 n23 n43
                  · exact f 0 1 4 0 4 3 2 3 r01 r40 r43 r23
                      n01 n04 (no h03) n04 n03 n02 n03 n14 n10 n14 n13 n12 n13 n40 (no h24) n43 n42 n43 n04 n03
                      n02 n03 n43 n42 n43 n32 (no h57) n23
                · exact f 0 1 4 0 4 3 2 1 r01 r40 r43 r21
                    n01 n04 (no h03) n04 n03 n02 n01 n14 n10 n14 n13 n12 (no h17) n40 (no h24) n43 n42 n41
                    n04 n03 n02 n01 n43 n42 n41 n32 n31 n21
            · exact f 0 1 4 0 2 1 4 3 r01 r40 r21 r43
                n01 n04 (no h03) n02 n01 n04 n03 n14 n10 n12 (no h15) n14 n13 n40 n42 n41 (no h26) n43
                n02 n01 n04 n03 n21 n24 n23 n14 n13 n43
          · exact f 0 1 4 0 1 2 4 3 r01 r40 r12 r43
              n01 n04 (no h03) n01 n02 n04 n03 n14 n10 (no h14) n12 n14 n13 n40 n41 n42 (no h26) n43
              n01 n02 n04 n03 n12 n14 n13 n24 n23 n43
      · by_cases h46 : g x4 x6
        · by_cases h47 : g x4 x7
          · by_cases h56 : g x5 x6
            · by_cases h57 : g x5 x7
              · exact (ctx.k4 x4 x5 x6 x7 h45 h46 h47 h56 h57 h67).elim
              · exact f 0 1 1 0 4 3 2 3 r01 r10 r43 r23
                  n01 n01 (no h03) n04 n03 n02 n03 (no h12) n10 n14 n13 n12 n13 n10 n14 n13 n12 n13 n04 n03
                  n02 n03 n43 n42 n43 n32 (no h57) n23
            · exact f 0 1 1 0 4 3 3 2 r01 r10 r43 r32
                n01 n01 (no h03) n04 n03 n03 n02 (no h12) n10 n14 n13 n13 n12 n10 n14 n13 n13 n12 n04 n03
                n03 n02 n43 n43 n42 (no h56) n32 n32
          · exact f 0 1 1 0 3 4 2 3 r01 r10 r34 r23
              n01 n01 (no h03) n03 n04 n02 n03 (no h12) n10 n13 n14 n12 n13 n10 n13 n14 n12 n13 n03 n04
              n02 n03 n34 n32 (no h47) n42 n43 n23
        · exact f 0 1 1 0 3 4 3 2 r01 r10 r34 r32
            n01 n01 (no h03) n03 n04 n03 n02 (no h12) n10 n13 n14 n13 n12 n10 n13 n14 n13 n12 n03 n04
            n03 n02 n34 (no h46) n32 n43 n42 n32
  · by_cases h46 : g x4 x6
    · by_cases h47 : g x4 x7
      · by_cases h56 : g x5 x6
        · by_cases h57 : g x5 x7
          · exact (ctx.k4 x4 x5 x6 x7 h45 h46 h47 h56 h57 h67).elim
          · by_cases h36 : g x3 x6
            · by_cases h34 : g x3 x4
              · by_cases h37 : g x3 x7
                · exact (ctx.k4 x3 x4 x6 x7 h34 h36 h37 h46 h47 h67).elim
                · by_cases h35 : g x3 x5
                  · exact (ctx.k4 x3 x4 x5 x6 h34 h35 h36 h45 h46 h56).elim
                  · by_cases h24 : g x2 x4
                    · by_cases h26 : g x2 x6
                      · exact (ctx.k4 x2 x3 x4 x6 h23 h24 h26 h34 h36 h46).elim
                      · exact f 0 1 2 3 4 3 2 3 r01 r23 r43 r23
                          n01 n02 n03 n04 n03 n02 n03 n12 n13 n14 n13 n12 n13 n23 n24 n23 (no h26) n23 n34 (no h35)
                          n32 (no h37) n43 n42 n43 n32 (no h57) n23
                    · exact f 0 1 4 3 4 3 2 3 r01 r43 r43 r23
                        n01 n04 n03 n04 n03 n02 n03 n14 n13 n14 n13 n12 n13 n43 (no h24) n43 n42 n43 n34 (no h35)
                        n32 (no h37) n43 n42 n43 n32 (no h57) n23
              · exact f 0 1 0 4 4 3 2 3 r01 r04 r43 r23
                  n01 (no h02) n04 n04 n03 n02 n03 n10 n14 n14 n13 n12 n13 n04 n04 n03 n02 n03 (no h34) n43
                  n42 n43 n43 n42 n43 n32 (no h57) n23
            · exact f 0 1 0 4 2 3 4 3 r01 r04 r23 r43
                n01 (no h02) n04 n02 n03 n04 n03 n10 n14 n12 n13 n14 n13 n04 n02 n03 n04 n03 n42 n43
                (no h36) n43 n23 n24 n23 n34 (no h57) n43
        · by_cases h34 : g x3 x4
          · by_cases h37 : g x3 x7
            · by_cases h36 : g x3 x6
              · exact (ctx.k4 x3 x4 x6 x7 h34 h36 h37 h46 h47 h67).elim
              · by_cases h14 : g x1 x4
                · by_cases h17 : g x1 x7
                  · by_cases h13 : g x1 x3
                    · exact (ctx.k4 x1 x3 x4 x7 h13 h14 h17 h34 h37 h47).elim
                    · exact f 0 1 0 1 4 3 3 2 r01 r01 r43 r32
                        n01 (no h02) n01 n04 n03 n03 n02 n10 (no h13) n14 n13 n13 n12 n01 n04 n03 n03 n02 n14 n13
                        n13 n12 n43 n43 n42 (no h56) n32 n32
                  · exact f 0 1 0 4 3 2 2 1 r01 r04 r32 r21
                      n01 (no h02) n04 n03 n02 n02 n01 n10 n14 n13 n12 n12 (no h17) n04 n03 n02 n02 n01 n43 n42
                      n42 n41 n32 n32 n31 (no h56) n21 n21
                · exact f 0 1 0 4 1 2 2 3 r01 r04 r12 r23
                    n01 (no h02) n04 n01 n02 n02 n03 n10 n14 (no h14) n12 n12 n13 n04 n01 n02 n02 n03 n41 n42
                    n42 n43 n12 n12 n13 (no h56) n23 n23
            · exact f 0 1 0 4 2 3 3 4 r01 r04 r23 r34
                n01 (no h02) n04 n02 n03 n03 n04 n10 n14 n12 n13 n13 n14 n04 n02 n03 n03 n04 n42 n43 n43
                (no h37) n23 n23 n24 (no h56) n34 n34
          · exact f 0 1 0 4 4 3 3 2 r01 r04 r43 r32
              n01 (no h02) n04 n04 n03 n03 n02 n10 n14 n14 n13 n13 n12 n04 n04 n03 n03 n02 (no h34) n43
              n43 n42 n43 n43 n42 (no h56) n32 n32
      · by_cases h56 : g x5 x6
        · by_cases h36 : g x3 x6
          · by_cases h35 : g x3 x5
            · by_cases h34 : g x3 x4
              · exact (ctx.k4 x3 x4 x5 x6 h34 h35 h36 h45 h46 h56).elim
              · by_cases h16 : g x1 x6
                · by_cases h15 : g x1 x5
                  · by_cases h13 : g x1 x3
                    · exact (ctx.k4 x1 x3 x5 x6 h13 h15 h16 h35 h36 h56).elim
                    · exact f 0 1 0 1 3 4 2 3 r01 r01 r34 r23
                        n01 (no h02) n01 n03 n04 n02 n03 n10 (no h13) n13 n14 n12 n13 n01 n03 n04 n02 n03 n13 n14
                        n12 n13 n34 n32 (no h47) n42 n43 n23
                  · exact f 0 1 0 4 2 1 3 2 r01 r04 r21 r32
                      n01 (no h02) n04 n02 n01 n03 n02 n10 n14 n12 (no h15) n13 n12 n04 n02 n01 n03 n02 n42 n41
                      n43 n42 n21 n23 (no h47) n13 n12 n32
                · exact f 0 1 0 4 2 3 1 2 r01 r04 r23 r12
                    n01 (no h02) n04 n02 n03 n01 n02 n10 n14 n12 n13 (no h16) n12 n04 n02 n03 n01 n02 n42 n43
                    n41 n42 n23 n21 (no h47) n31 n32 n12
            · exact f 0 1 0 4 3 4 2 3 r01 r04 r34 r23
                n01 (no h02) n04 n03 n04 n02 n03 n10 n14 n13 n14 n12 n13 n04 n03 n04 n02 n03 n43 (no h35)
                n42 n43 n34 n32 (no h47) n42 n43 n23
          · exact f 0 1 0 4 3 2 4 3 r01 r04 r32 r43
              n01 (no h02) n04 n03 n02 n04 n03 n10 n14 n13 n12 n14 n13 n04 n03 n02 n04 n03 n43 n42
              (no h36) n43 n32 n34 (no h47) n24 n23 n43
        · exact f 0 1 0 4 2 3 3 2 r01 r04 r23 r32
            n01 (no h02) n04 n02 n03 n03 n02 n10 n14 n12 n13 n13 n12 n04 n02 n03 n03 n02 n42 n43 n43
            n42 n23 n23 (no h47) (no h56) n32 n32
    · by_cases h57 : g x5 x7
      · by_cases h35 : g x3 x5
        · by_cases h37 : g x3 x7
          · by_cases h13 : g x1 x3
            · by_cases h15 : g x1 x5
              · by_cases h17 : g x1 x7
                · exact (ctx.k4 x1 x3 x5 x7 h13 h15 h17 h35 h37 h57).elim
                · exact f 0 1 0 4 2 3 2 1 r01 r04 r23 r21
                    n01 (no h02) n04 n02 n03 n02 n01 n10 n14 n12 n13 n12 (no h17) n04 n02 n03 n02 n01 n42 n43
                    n42 n41 n23 (no h46) n21 n32 n31 n21
              · exact f 0 1 0 4 2 1 2 3 r01 r04 r21 r23
                  n01 (no h02) n04 n02 n01 n02 n03 n10 n14 n12 (no h15) n12 n13 n04 n02 n01 n02 n03 n42 n41
                  n42 n43 n21 (no h46) n23 n12 n13 n23
            · exact f 0 1 0 1 3 4 3 2 r01 r01 r34 r32
                n01 (no h02) n01 n03 n04 n03 n02 n10 (no h13) n13 n14 n13 n12 n01 n03 n04 n03 n02 n13 n14
                n13 n12 n34 (no h46) n32 n43 n42 n32
          · exact f 0 1 0 4 3 2 3 4 r01 r04 r32 r34
              n01 (no h02) n04 n03 n02 n03 n04 n10 n14 n13 n12 n13 n14 n04 n03 n02 n03 n04 n43 n42 n43
              (no h37) n32 (no h46) n34 n23 n24 n34
        · exact f 0 1 0 4 3 4 3 2 r01 r04 r34 r32
            n01 (no h02) n04 n03 n04 n03 n02 n10 n14 n13 n14 n13 n12 n04 n03 n04 n03 n02 n43 (no h35)
            n43 n42 n34 (no h46) n32 n43 n42 n32
      · exact f 0 1 0 4 3 2 3 2 r01 r04 r32 r32
          n01 (no h02) n04 n03 n02 n03 n02 n10 n14 n13 n12 n13 n12 n04 n03 n02 n03 n02 n43 n42 n43
          n42 n32 (no h46) n32 n23 (no h57) n32

private theorem three (ctx : Labels.Context g M) {a b c d e f : V}
    (ab : M a b) (cd : M c d) (ef : M e f) :
    ∃ p : Palette g, placed p a b ∧ placed p c d ∧ placed p e f := by
  obtain ⟨L,h,t,u,v⟩ := Labels.allTrip ctx ab cd ef
  refine ⟨⟨Labels.Six a b c d e f,L,h⟩,⟨?_,?_,t⟩,⟨?_,?_,u⟩,⟨?_,?_,v⟩⟩
  all_goals simp [Labels.Six, Labels.Four]

private theorem allSquare (ctx : Labels.Context g M)
    (x0 x1 x2 x3 : V)
    (m01 : M x0 x1)
    (m03 : M x0 x3)
    (m12 : M x1 x2)
    (m23 : M x2 x3)
    : paintable g x0 x1 x0 x3 x1 x2 x2 x3 := by
  have d01 : x0 ≠ x1 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m01)
  by_cases d02 : x0 = x2
  · subst x2
    obtain ⟨p,t0,t1,_⟩ := three ctx m01 m03 m01
    exact ⟨p,t0,t1,t0.rev,t1⟩
  have d03 : x0 ≠ x3 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m03)
  have d12 : x1 ≠ x2 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m12)
  by_cases d13 : x1 = x3
  · subst x3
    obtain ⟨p,t0,t1,_⟩ := three ctx m01 m12 m01
    exact ⟨p,t0,t0,t1,t1.rev⟩
  have d23 : x2 ≠ x3 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m23)
  exact solveSquare ctx x0 x1 x2 x3 m01 m03 m12 m23
    d01 d02 d03 d12 d13 d23

private theorem allStar4 (ctx : Labels.Context g M)
    (x0 x1 x2 x3 x4 : V)
    (m01 : M x0 x1)
    (m02 : M x0 x2)
    (m03 : M x0 x3)
    (m04 : M x0 x4)
    : paintable g x0 x1 x0 x2 x0 x3 x0 x4 := by
  have d01 : x0 ≠ x1 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m01)
  have d02 : x0 ≠ x2 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m02)
  have d03 : x0 ≠ x3 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m03)
  have d04 : x0 ≠ x4 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m04)
  by_cases d12 : x1 = x2
  · subst x2
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m03 m04
    exact ⟨p,t0,t0,t1,t2⟩
  by_cases d13 : x1 = x3
  · subst x3
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m02 m04
    exact ⟨p,t0,t1,t0,t2⟩
  by_cases d14 : x1 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m02 m03
    exact ⟨p,t0,t1,t2,t0⟩
  by_cases d23 : x2 = x3
  · subst x3
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m02 m04
    exact ⟨p,t0,t1,t1,t2⟩
  by_cases d24 : x2 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m02 m03
    exact ⟨p,t0,t1,t2,t1⟩
  by_cases d34 : x3 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m02 m03
    exact ⟨p,t0,t1,t2,t2⟩
  exact solveStar4 ctx x0 x1 x2 x3 x4 m01 m02 m03 m04
    d01 d02 d03 d04 d12 d13 d14 d23 d24 d34

private theorem allFork (ctx : Labels.Context g M)
    (x0 x1 x2 x3 x4 : V)
    (m01 : M x0 x1)
    (m02 : M x0 x2)
    (m03 : M x0 x3)
    (m14 : M x1 x4)
    : paintable g x0 x1 x0 x2 x0 x3 x1 x4 := by
  have d01 : x0 ≠ x1 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m01)
  have d02 : x0 ≠ x2 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m02)
  have d03 : x0 ≠ x3 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m03)
  by_cases d04 : x0 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m02 m03
    exact ⟨p,t0,t1,t2,t0.rev⟩
  by_cases d12 : x1 = x2
  · subst x2
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m03 m14
    exact ⟨p,t0,t0,t1,t2⟩
  by_cases d13 : x1 = x3
  · subst x3
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m02 m14
    exact ⟨p,t0,t1,t0,t2⟩
  have d14 : x1 ≠ x4 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m14)
  by_cases d23 : x2 = x3
  · subst x3
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m02 m14
    exact ⟨p,t0,t1,t1,t2⟩
  by_cases d24 : x2 = x4
  · subst x4
    exact (ctx.tf _ _ _ m01 m14 (ctx.sm _ _ m02)).elim
  by_cases d34 : x3 = x4
  · subst x4
    exact (ctx.tf _ _ _ m01 m14 (ctx.sm _ _ m03)).elim
  exact solveFork ctx x0 x1 x2 x3 x4 m01 m02 m03 m14
    d01 d02 d03 d04 d12 d13 d14 d23 d24 d34

private theorem allPath (ctx : Labels.Context g M)
    (x0 x1 x2 x3 x4 : V)
    (m01 : M x0 x1)
    (m12 : M x1 x2)
    (m23 : M x2 x3)
    (m34 : M x3 x4)
    : paintable g x0 x1 x1 x2 x2 x3 x3 x4 := by
  have d01 : x0 ≠ x1 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m01)
  by_cases d02 : x0 = x2
  · subst x2
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m23 m34
    exact ⟨p,t0,t0.rev,t1,t2⟩
  by_cases d03 : x0 = x3
  · subst x3
    exact (ctx.tf _ _ _ m01 m12 m23).elim
  by_cases d04 : x0 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allSquare ctx x0 x1 x2 x3 m01 (ctx.sm _ _ m34) m12 m23
    exact ⟨p,t0,t2,t3,t1.rev⟩
  have d12 : x1 ≠ x2 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m12)
  by_cases d13 : x1 = x3
  · subst x3
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m12 m34
    exact ⟨p,t0,t1,t1.rev,t2⟩
  by_cases d14 : x1 = x4
  · subst x4
    exact (ctx.tf _ _ _ m12 m23 m34).elim
  have d23 : x2 ≠ x3 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m23)
  by_cases d24 : x2 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m12 m23
    exact ⟨p,t0,t1,t2,t2.rev⟩
  have d34 : x3 ≠ x4 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m34)
  exact solvePath ctx x0 x1 x2 x3 x4 m01 m12 m23 m34
    d01 d02 d03 d04 d12 d13 d14 d23 d24 d34

private theorem allStarEdge (ctx : Labels.Context g M)
    (x0 x1 x2 x3 x4 x5 : V)
    (m01 : M x0 x1)
    (m02 : M x0 x2)
    (m03 : M x0 x3)
    (m45 : M x4 x5)
    : paintable g x0 x1 x0 x2 x0 x3 x4 x5 := by
  have d01 : x0 ≠ x1 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m01)
  have d02 : x0 ≠ x2 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m02)
  have d03 : x0 ≠ x3 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m03)
  by_cases d04 : x0 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allStar4 ctx x0 x1 x2 x3 x5 m01 m02 m03 m45
    exact ⟨p,t0,t1,t2,t3⟩
  by_cases d05 : x0 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allStar4 ctx x0 x1 x2 x3 x4 m01 m02 m03 (ctx.sm _ _ m45)
    exact ⟨p,t0,t1,t2,t3.rev⟩
  by_cases d12 : x1 = x2
  · subst x2
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m03 m45
    exact ⟨p,t0,t0,t1,t2⟩
  by_cases d13 : x1 = x3
  · subst x3
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m02 m45
    exact ⟨p,t0,t1,t0,t2⟩
  by_cases d14 : x1 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allFork ctx x0 x1 x2 x3 x5 m01 m02 m03 m45
    exact ⟨p,t0,t1,t2,t3⟩
  by_cases d15 : x1 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allFork ctx x0 x1 x2 x3 x4 m01 m02 m03 (ctx.sm _ _ m45)
    exact ⟨p,t0,t1,t2,t3.rev⟩
  by_cases d23 : x2 = x3
  · subst x3
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m02 m45
    exact ⟨p,t0,t1,t1,t2⟩
  by_cases d24 : x2 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allFork ctx x0 x2 x1 x3 x5 m02 m01 m03 m45
    exact ⟨p,t1,t0,t2,t3⟩
  by_cases d25 : x2 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allFork ctx x0 x2 x1 x3 x4 m02 m01 m03 (ctx.sm _ _ m45)
    exact ⟨p,t1,t0,t2,t3.rev⟩
  by_cases d34 : x3 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allFork ctx x0 x3 x1 x2 x5 m03 m01 m02 m45
    exact ⟨p,t1,t2,t0,t3⟩
  by_cases d35 : x3 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allFork ctx x0 x3 x1 x2 x4 m03 m01 m02 (ctx.sm _ _ m45)
    exact ⟨p,t1,t2,t0,t3.rev⟩
  have d45 : x4 ≠ x5 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m45)
  exact solveStarEdge ctx x0 x1 x2 x3 x4 x5 m01 m02 m03 m45
    d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45

private theorem allPathEdge (ctx : Labels.Context g M)
    (x0 x1 x2 x3 x4 x5 : V)
    (m01 : M x0 x1)
    (m12 : M x1 x2)
    (m23 : M x2 x3)
    (m45 : M x4 x5)
    : paintable g x0 x1 x1 x2 x2 x3 x4 x5 := by
  have d01 : x0 ≠ x1 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m01)
  by_cases d02 : x0 = x2
  · subst x2
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m23 m45
    exact ⟨p,t0,t0.rev,t1,t2⟩
  by_cases d03 : x0 = x3
  · subst x3
    exact (ctx.tf _ _ _ m01 m12 m23).elim
  by_cases d04 : x0 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allPath ctx x3 x2 x1 x0 x5 (ctx.sm _ _ m23) (ctx.sm _ _ m12) (ctx.sm _ _ m01) m45
    exact ⟨p,t2.rev,t1.rev,t0.rev,t3⟩
  by_cases d05 : x0 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allPath ctx x3 x2 x1 x0 x4 (ctx.sm _ _ m23) (ctx.sm _ _ m12) (ctx.sm _ _ m01) (ctx.sm _ _ m45)
    exact ⟨p,t2.rev,t1.rev,t0.rev,t3.rev⟩
  have d12 : x1 ≠ x2 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m12)
  by_cases d13 : x1 = x3
  · subst x3
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m12 m45
    exact ⟨p,t0,t1,t1.rev,t2⟩
  by_cases d14 : x1 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allFork ctx x1 x2 x0 x5 x3 m12 (ctx.sm _ _ m01) m45 m23
    exact ⟨p,t1.rev,t0,t3,t2⟩
  by_cases d15 : x1 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allFork ctx x1 x2 x0 x4 x3 m12 (ctx.sm _ _ m01) (ctx.sm _ _ m45) m23
    exact ⟨p,t1.rev,t0,t3,t2.rev⟩
  have d23 : x2 ≠ x3 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m23)
  by_cases d24 : x2 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allFork ctx x2 x1 x3 x5 x0 (ctx.sm _ _ m12) m23 m45 (ctx.sm _ _ m01)
    exact ⟨p,t3.rev,t0.rev,t1,t2⟩
  by_cases d25 : x2 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allFork ctx x2 x1 x3 x4 x0 (ctx.sm _ _ m12) m23 (ctx.sm _ _ m45) (ctx.sm _ _ m01)
    exact ⟨p,t3.rev,t0.rev,t1,t2.rev⟩
  by_cases d34 : x3 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allPath ctx x0 x1 x2 x3 x5 m01 m12 m23 m45
    exact ⟨p,t0,t1,t2,t3⟩
  by_cases d35 : x3 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allPath ctx x0 x1 x2 x3 x4 m01 m12 m23 (ctx.sm _ _ m45)
    exact ⟨p,t0,t1,t2,t3.rev⟩
  have d45 : x4 ≠ x5 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m45)
  exact solvePathEdge ctx x0 x1 x2 x3 x4 x5 m01 m12 m23 m45
    d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45

private theorem allWedges (ctx : Labels.Context g M)
    (x0 x1 x2 x3 x4 x5 : V)
    (m01 : M x0 x1)
    (m12 : M x1 x2)
    (m34 : M x3 x4)
    (m45 : M x4 x5)
    : paintable g x0 x1 x1 x2 x3 x4 x4 x5 := by
  have d01 : x0 ≠ x1 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m01)
  by_cases d02 : x0 = x2
  · subst x2
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m34 m45
    exact ⟨p,t0,t0.rev,t1,t2⟩
  by_cases d03 : x0 = x3
  · subst x3
    obtain ⟨p,t0,t1,t2,t3⟩ := allPath ctx x2 x1 x0 x4 x5 (ctx.sm _ _ m12) (ctx.sm _ _ m01) m34 m45
    exact ⟨p,t1.rev,t0.rev,t2,t3⟩
  by_cases d04 : x0 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allFork ctx x0 x1 x3 x5 x2 m01 (ctx.sm _ _ m34) m45 m12
    exact ⟨p,t0,t3,t1.rev,t2⟩
  by_cases d05 : x0 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allPath ctx x2 x1 x0 x4 x3 (ctx.sm _ _ m12) (ctx.sm _ _ m01) (ctx.sm _ _ m45) (ctx.sm _ _ m34)
    exact ⟨p,t1.rev,t0.rev,t3.rev,t2.rev⟩
  have d12 : x1 ≠ x2 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m12)
  by_cases d13 : x1 = x3
  · subst x3
    obtain ⟨p,t0,t1,t2,t3⟩ := allFork ctx x1 x4 x0 x2 x5 m34 (ctx.sm _ _ m01) m12 m45
    exact ⟨p,t1.rev,t2,t0,t3⟩
  by_cases d14 : x1 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allStar4 ctx x1 x0 x2 x3 x5 (ctx.sm _ _ m01) m12 (ctx.sm _ _ m34) m45
    exact ⟨p,t0.rev,t1,t2.rev,t3⟩
  by_cases d15 : x1 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allFork ctx x1 x4 x0 x2 x3 (ctx.sm _ _ m45) (ctx.sm _ _ m01) m12 (ctx.sm _ _ m34)
    exact ⟨p,t1.rev,t2,t3.rev,t0.rev⟩
  by_cases d23 : x2 = x3
  · subst x3
    obtain ⟨p,t0,t1,t2,t3⟩ := allPath ctx x0 x1 x2 x4 x5 m01 m12 m34 m45
    exact ⟨p,t0,t1,t2,t3⟩
  by_cases d24 : x2 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allFork ctx x2 x1 x3 x5 x0 (ctx.sm _ _ m12) (ctx.sm _ _ m34) m45 (ctx.sm _ _ m01)
    exact ⟨p,t3.rev,t0.rev,t1.rev,t2⟩
  by_cases d25 : x2 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allPath ctx x0 x1 x2 x4 x3 m01 m12 (ctx.sm _ _ m45) (ctx.sm _ _ m34)
    exact ⟨p,t0,t1,t3.rev,t2.rev⟩
  have d34 : x3 ≠ x4 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m34)
  by_cases d35 : x3 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m12 m34
    exact ⟨p,t0,t1,t2,t2.rev⟩
  have d45 : x4 ≠ x5 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m45)
  exact solveWedges ctx x0 x1 x2 x3 x4 x5 m01 m12 m34 m45
    d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45

private theorem allWedgeEdges (ctx : Labels.Context g M)
    (x0 x1 x2 x3 x4 x5 x6 : V)
    (m01 : M x0 x1)
    (m12 : M x1 x2)
    (m34 : M x3 x4)
    (m56 : M x5 x6)
    : paintable g x0 x1 x1 x2 x3 x4 x5 x6 := by
  have d01 : x0 ≠ x1 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m01)
  by_cases d02 : x0 = x2
  · subst x2
    obtain ⟨p,t0,t1,t2⟩ := three ctx m01 m34 m56
    exact ⟨p,t0,t0.rev,t1,t2⟩
  by_cases d03 : x0 = x3
  · subst x3
    obtain ⟨p,t0,t1,t2,t3⟩ := allPathEdge ctx x2 x1 x0 x4 x5 x6 (ctx.sm _ _ m12) (ctx.sm _ _ m01) m34 m56
    exact ⟨p,t1.rev,t0.rev,t2,t3⟩
  by_cases d04 : x0 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allPathEdge ctx x2 x1 x0 x3 x5 x6 (ctx.sm _ _ m12) (ctx.sm _ _ m01) (ctx.sm _ _ m34) m56
    exact ⟨p,t1.rev,t0.rev,t2.rev,t3⟩
  by_cases d05 : x0 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allPathEdge ctx x2 x1 x0 x6 x3 x4 (ctx.sm _ _ m12) (ctx.sm _ _ m01) m56 m34
    exact ⟨p,t1.rev,t0.rev,t3,t2⟩
  by_cases d06 : x0 = x6
  · subst x6
    obtain ⟨p,t0,t1,t2,t3⟩ := allPathEdge ctx x2 x1 x0 x5 x3 x4 (ctx.sm _ _ m12) (ctx.sm _ _ m01) (ctx.sm _ _ m56) m34
    exact ⟨p,t1.rev,t0.rev,t3,t2.rev⟩
  have d12 : x1 ≠ x2 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m12)
  by_cases d13 : x1 = x3
  · subst x3
    obtain ⟨p,t0,t1,t2,t3⟩ := allStarEdge ctx x1 x0 x2 x4 x5 x6 (ctx.sm _ _ m01) m12 m34 m56
    exact ⟨p,t0.rev,t1,t2,t3⟩
  by_cases d14 : x1 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allStarEdge ctx x1 x0 x2 x3 x5 x6 (ctx.sm _ _ m01) m12 (ctx.sm _ _ m34) m56
    exact ⟨p,t0.rev,t1,t2.rev,t3⟩
  by_cases d15 : x1 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allStarEdge ctx x1 x0 x2 x6 x3 x4 (ctx.sm _ _ m01) m12 m56 m34
    exact ⟨p,t0.rev,t1,t3,t2⟩
  by_cases d16 : x1 = x6
  · subst x6
    obtain ⟨p,t0,t1,t2,t3⟩ := allStarEdge ctx x1 x0 x2 x5 x3 x4 (ctx.sm _ _ m01) m12 (ctx.sm _ _ m56) m34
    exact ⟨p,t0.rev,t1,t3,t2.rev⟩
  by_cases d23 : x2 = x3
  · subst x3
    obtain ⟨p,t0,t1,t2,t3⟩ := allPathEdge ctx x0 x1 x2 x4 x5 x6 m01 m12 m34 m56
    exact ⟨p,t0,t1,t2,t3⟩
  by_cases d24 : x2 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allPathEdge ctx x0 x1 x2 x3 x5 x6 m01 m12 (ctx.sm _ _ m34) m56
    exact ⟨p,t0,t1,t2.rev,t3⟩
  by_cases d25 : x2 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allPathEdge ctx x0 x1 x2 x6 x3 x4 m01 m12 m56 m34
    exact ⟨p,t0,t1,t3,t2⟩
  by_cases d26 : x2 = x6
  · subst x6
    obtain ⟨p,t0,t1,t2,t3⟩ := allPathEdge ctx x0 x1 x2 x5 x3 x4 m01 m12 (ctx.sm _ _ m56) m34
    exact ⟨p,t0,t1,t3,t2.rev⟩
  have d34 : x3 ≠ x4 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m34)
  by_cases d35 : x3 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedges ctx x0 x1 x2 x4 x3 x6 m01 m12 (ctx.sm _ _ m34) m56
    exact ⟨p,t0,t1,t2.rev,t3⟩
  by_cases d36 : x3 = x6
  · subst x6
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedges ctx x0 x1 x2 x4 x3 x5 m01 m12 (ctx.sm _ _ m34) (ctx.sm _ _ m56)
    exact ⟨p,t0,t1,t2.rev,t3.rev⟩
  by_cases d45 : x4 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedges ctx x0 x1 x2 x3 x4 x6 m01 m12 m34 m56
    exact ⟨p,t0,t1,t2,t3⟩
  by_cases d46 : x4 = x6
  · subst x6
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedges ctx x0 x1 x2 x3 x4 x5 m01 m12 m34 (ctx.sm _ _ m56)
    exact ⟨p,t0,t1,t2,t3.rev⟩
  have d56 : x5 ≠ x6 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m56)
  exact solveWedgeEdges ctx x0 x1 x2 x3 x4 x5 x6 m01 m12 m34 m56
    d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56

private theorem allMatching (ctx : Labels.Context g M)
    (x0 x1 x2 x3 x4 x5 x6 x7 : V)
    (m01 : M x0 x1)
    (m23 : M x2 x3)
    (m45 : M x4 x5)
    (m67 : M x6 x7)
    : paintable g x0 x1 x2 x3 x4 x5 x6 x7 := by
  have d01 : x0 ≠ x1 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m01)
  by_cases d02 : x0 = x2
  · subst x2
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x1 x0 x3 x4 x5 x6 x7 (ctx.sm _ _ m01) m23 m45 m67
    exact ⟨p,t0.rev,t1,t2,t3⟩
  by_cases d03 : x0 = x3
  · subst x3
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x1 x0 x2 x4 x5 x6 x7 (ctx.sm _ _ m01) (ctx.sm _ _ m23) m45 m67
    exact ⟨p,t0.rev,t1.rev,t2,t3⟩
  by_cases d04 : x0 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x1 x0 x5 x2 x3 x6 x7 (ctx.sm _ _ m01) m45 m23 m67
    exact ⟨p,t0.rev,t2,t1,t3⟩
  by_cases d05 : x0 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x1 x0 x4 x2 x3 x6 x7 (ctx.sm _ _ m01) (ctx.sm _ _ m45) m23 m67
    exact ⟨p,t0.rev,t2,t1.rev,t3⟩
  by_cases d06 : x0 = x6
  · subst x6
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x1 x0 x7 x2 x3 x4 x5 (ctx.sm _ _ m01) m67 m23 m45
    exact ⟨p,t0.rev,t2,t3,t1⟩
  by_cases d07 : x0 = x7
  · subst x7
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x1 x0 x6 x2 x3 x4 x5 (ctx.sm _ _ m01) (ctx.sm _ _ m67) m23 m45
    exact ⟨p,t0.rev,t2,t3,t1.rev⟩
  by_cases d12 : x1 = x2
  · subst x2
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x0 x1 x3 x4 x5 x6 x7 m01 m23 m45 m67
    exact ⟨p,t0,t1,t2,t3⟩
  by_cases d13 : x1 = x3
  · subst x3
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x0 x1 x2 x4 x5 x6 x7 m01 (ctx.sm _ _ m23) m45 m67
    exact ⟨p,t0,t1.rev,t2,t3⟩
  by_cases d14 : x1 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x0 x1 x5 x2 x3 x6 x7 m01 m45 m23 m67
    exact ⟨p,t0,t2,t1,t3⟩
  by_cases d15 : x1 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x0 x1 x4 x2 x3 x6 x7 m01 (ctx.sm _ _ m45) m23 m67
    exact ⟨p,t0,t2,t1.rev,t3⟩
  by_cases d16 : x1 = x6
  · subst x6
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x0 x1 x7 x2 x3 x4 x5 m01 m67 m23 m45
    exact ⟨p,t0,t2,t3,t1⟩
  by_cases d17 : x1 = x7
  · subst x7
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x0 x1 x6 x2 x3 x4 x5 m01 (ctx.sm _ _ m67) m23 m45
    exact ⟨p,t0,t2,t3,t1.rev⟩
  have d23 : x2 ≠ x3 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m23)
  by_cases d24 : x2 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x3 x2 x5 x0 x1 x6 x7 (ctx.sm _ _ m23) m45 m01 m67
    exact ⟨p,t2,t0.rev,t1,t3⟩
  by_cases d25 : x2 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x3 x2 x4 x0 x1 x6 x7 (ctx.sm _ _ m23) (ctx.sm _ _ m45) m01 m67
    exact ⟨p,t2,t0.rev,t1.rev,t3⟩
  by_cases d26 : x2 = x6
  · subst x6
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x3 x2 x7 x0 x1 x4 x5 (ctx.sm _ _ m23) m67 m01 m45
    exact ⟨p,t2,t0.rev,t3,t1⟩
  by_cases d27 : x2 = x7
  · subst x7
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x3 x2 x6 x0 x1 x4 x5 (ctx.sm _ _ m23) (ctx.sm _ _ m67) m01 m45
    exact ⟨p,t2,t0.rev,t3,t1.rev⟩
  by_cases d34 : x3 = x4
  · subst x4
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x2 x3 x5 x0 x1 x6 x7 m23 m45 m01 m67
    exact ⟨p,t2,t0,t1,t3⟩
  by_cases d35 : x3 = x5
  · subst x5
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x2 x3 x4 x0 x1 x6 x7 m23 (ctx.sm _ _ m45) m01 m67
    exact ⟨p,t2,t0,t1.rev,t3⟩
  by_cases d36 : x3 = x6
  · subst x6
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x2 x3 x7 x0 x1 x4 x5 m23 m67 m01 m45
    exact ⟨p,t2,t0,t3,t1⟩
  by_cases d37 : x3 = x7
  · subst x7
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x2 x3 x6 x0 x1 x4 x5 m23 (ctx.sm _ _ m67) m01 m45
    exact ⟨p,t2,t0,t3,t1.rev⟩
  have d45 : x4 ≠ x5 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m45)
  by_cases d46 : x4 = x6
  · subst x6
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x5 x4 x7 x0 x1 x2 x3 (ctx.sm _ _ m45) m67 m01 m23
    exact ⟨p,t2,t3,t0.rev,t1⟩
  by_cases d47 : x4 = x7
  · subst x7
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x5 x4 x6 x0 x1 x2 x3 (ctx.sm _ _ m45) (ctx.sm _ _ m67) m01 m23
    exact ⟨p,t2,t3,t0.rev,t1.rev⟩
  by_cases d56 : x5 = x6
  · subst x6
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x4 x5 x7 x0 x1 x2 x3 m45 m67 m01 m23
    exact ⟨p,t2,t3,t0,t1⟩
  by_cases d57 : x5 = x7
  · subst x7
    obtain ⟨p,t0,t1,t2,t3⟩ := allWedgeEdges ctx x4 x5 x6 x0 x1 x2 x3 m45 (ctx.sm _ _ m67) m01 m23
    exact ⟨p,t2,t3,t0,t1.rev⟩
  have d67 : x6 ≠ x7 := by
    rintro rfl
    exact ctx.ig _ (ctx.sub _ _ m67)
  exact solveMatching ctx x0 x1 x2 x3 x4 x5 x6 x7 m01 m23 m45 m67
    d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36
    d37 d45 d46 d47 d56 d57 d67

private theorem realizeMarks {P : Marks n} (p : Palette g)
    (ok : ∀ a b, (a,b) ∈ P → placed p a b) :
    ∃ c, adm g c (endpoint P) ∧ red c P := by
  have inside {i : V} (h : endpoint P i) : p.S i := by
    obtain ⟨j,hj⟩ := h
    rcases hj with m|m
    · exact (ok _ _ m).1
    · exact (ok _ _ m).2.1
  refine ⟨Labels.pull p.L, Labels.color (fun x y hx hy => p.good x y (inside hx) (inside hy)),?_⟩
  exact fun a b m => (ok a b m).2.2

theorem solve (ctx : Labels.Context g M) {P : Marks n}
    (given : ∀ a b, (a,b) ∈ P → M a b) (len : P.length ≤ 4) :
    ∃ c, adm g c (endpoint P) ∧ red c P := by
  by_cases two : P.length ≤ 2
  · obtain ⟨c,⟨s,h⟩,r⟩ := labels2 ctx.sg ctx.ig ctx.k4
      (fun a b m => ctx.sub _ _ (given a b m)) two
    exact ⟨c,⟨s,fun x y z hx hy hz => h _ _ _ (.inl hx) (.inl hy) (.inl hz)⟩,r⟩
  match P with
  | [(a,b),(c,d),(e,f)] =>
    obtain ⟨p,u,v,w⟩ := three ctx
      (given a b (by simp)) (given c d (by simp)) (given e f (by simp))
    apply realizeMarks p
    intro x y m
    simp at m
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact u
    · exact v
    · exact w
  | [(a,b),(c,d),(e,f),(h,i)] =>
    obtain ⟨p,u,v,w,t⟩ := allMatching ctx a b c d e f h i
      (given a b (by simp)) (given c d (by simp))
      (given e f (by simp)) (given h i (by simp))
    apply realizeMarks p
    intro x y m
    simp at m
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact u
    · exact v
    · exact w
    · exact t
  | [] => simp at two
  | [_] => simp at two
  | [_,_] => simp at two
  | _::_::_::_::_::_ => simp at len

end LF

theorem labelsFour {n : Nat} {g : Graph n} {P : Marks n} (sg : Sym g)
    (ig : Irr g) (kf : K4Free g) (valid : ∀ a b, (a,b) ∈ P → g a b)
    (tf : triFree (marked P)) (len : P.length ≤ 4) :
    ∃ c, adm g c (endpoint P) ∧ red c P := by
  have ctx : Labels.Context g (marked P) := by
    refine ⟨sg,ig,kf,fun _ _ h => Or.symm h,?_,tf⟩
    intro a b h
    rcases h with m|m
    · exact valid _ _ m
    · exact sg _ _ (valid _ _ m)
  exact LF.solve ctx (fun _ _ m => .inl m) len

end Th14.Stage71
