module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.NewCharge
public import Core.NewColor

@[expose] public section

namespace Th14
variable {numV : Nat}

/- A fraction-free elimination proof. An integer linear map with trivial kernel
   on a list of independent coordinates has at least as many equations. -/

def Supported {α : Type} (e : List α) (w : α → Int) :=
  ∀ i, i ∉ e → w i = 0

def LinearZ {α β : Type} (L : (α → Int) → β → Int) :=
  ∀ (w v : α → Int) (a b : Int) (t : β),
    L (fun i => a * w i - b * v i) t = a * L w t - b * L v t

theorem countRank {α β : Type} [DecidableEq α] (e : List α) (rows : List β)
    (nd : e.Nodup) (L : (α → Int) → β → Int) (lin : LinearZ L)
    (ker : ∀ w, Supported e w → (∀ t ∈ rows, L w t = 0) → ∀ i, w i = 0) :
    e.length ≤ rows.length := by
  induction rows generalizing e L with
  | nil =>
    cases e with
    | nil => exact Nat.le_refl _
    | cons i is =>
      let w := fun j => if i = j then (1 : Int) else 0
      have hw : Supported (i :: is) w := by
        intro j hj
        have h : i ≠ j := by rintro rfl; simp at hj
        simp [w,h]
      have := ker w hw (by simp) i
      simp [w] at this
  | cons t ts ih =>
    by_cases nz : ∃ v, Supported e v ∧ L v t ≠ 0
    · obtain ⟨v,hv,ht⟩ := nz
      have pivot : ∃ i, v i ≠ 0 := by
        apply Classical.byContradiction
        intro hn
        have eq : (fun i => (0 : Int) * v i - 0 * v i) = v := by
          funext i
          have z : v i = 0 := Classical.byContradiction fun h => hn ⟨i,h⟩
          simp [z]
        have := lin v v 0 0 t
        rw [eq] at this
        exact ht (by simpa using this)
      obtain ⟨i,hi⟩ := pivot
      have mem : i ∈ e := Classical.byContradiction (fun h => hi (hv _ h))
      let lift := fun (w : α → Int) (j : α) => L v t * w j - L w t * v j
      let smaller := fun w => L (lift w)
      have linear : LinearZ smaller := by
        intro w z a b u
        have eq : lift (fun j => a * w j - b * z j) =
            fun j => a * lift w j - b * lift z j := by
          funext j
          simp only [lift,lin w z a b]
          grind
        unfold smaller
        rw [eq, lin]
      have zero : ∀ w, Supported (e.erase i) w → (∀ u ∈ ts, smaller w u = 0) →
          ∀ j, w j = 0 := by
        intro w hw hws
        have hs : Supported e (lift w) := by
          intro j hj
          have hj' : j ∉ e.erase i := fun h => hj (List.mem_of_mem_erase h)
          simp [lift,hw j hj',hv j hj]
        have z : ∀ j, lift w j = 0 := by
          apply ker _ hs
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · show L (fun j => L v _ * w j - L w _ * v j) _ = 0
            rw [lin]
            grind
          exact hws _ hu
        have wt : L w t = 0 := by
          have wi := hw i nd.not_mem_erase
          have zi := z i
          simp only [lift,wi,Int.mul_zero,Int.zero_sub,Int.neg_eq_zero] at zi
          exact (Int.mul_eq_zero.mp zi).resolve_right hi
        intro j
        have zj := z j
        simp only [lift,wt,Int.zero_mul,Int.sub_zero] at zj
        exact (Int.mul_eq_zero.mp zj).resolve_left ht
      have limit := ih (e.erase i) (nd.erase i) smaller linear zero
      rw [List.length_erase_of_mem mem] at limit
      simp only [List.length_cons]
      omega
    · have zero : ∀ w, Supported e w → (∀ u ∈ ts, L w u = 0) → ∀ j, w j = 0 := by
        intro w hw hws
        apply ker _ hw
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact Classical.byContradiction fun hn => nz ⟨w,hw,hn⟩
        exact hws _ hu
      exact Nat.le.step (ih e nd L lin zero)


def pairs : List ((Fin numV) × (Fin numV)) :=
  (List.finRange numV).flatMap fun x => (List.finRange numV).map fun y => (x,y)

def triples : List ((Fin numV) × (Fin numV) × (Fin numV)) :=
  (List.finRange numV).flatMap fun x =>
    (List.finRange numV).flatMap fun y => (List.finRange numV).map fun z => (x,y,z)

def tri (f : (Fin numV → Fin numV → Prop)) (x y z : (Fin numV)) := f x y ∧ f y z ∧ f z x

noncomputable def edges (f : (Fin numV → Fin numV → Prop)) : List ((Fin numV) × (Fin numV)) := by
  classical
  exact pairs.filter fun p => decide (f p.1 p.2 ∧ p.1 < p.2)

noncomputable def triangles (f : (Fin numV → Fin numV → Prop)) : List ((Fin numV) × (Fin numV) × (Fin numV)) := by
  classical
  exact triples.filter fun p =>
    decide (tri f p.1 p.2.1 p.2.2 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2)

theorem edge_mem {f : (Fin numV → Fin numV → Prop)} {x y : (Fin numV)} :
    (x,y) ∈ edges f ↔ f x y ∧ x < y := by
  classical
  simp [edges,pairs]

theorem tri_mem {f : (Fin numV → Fin numV → Prop)} {x y z : (Fin numV)} :
    (x,y,z) ∈ triangles f ↔ tri f x y z ∧ x < y ∧ y < z := by
  classical
  simp [triangles,triples]

theorem edge_nd (f : (Fin numV → Fin numV → Prop)) : (edges f).Nodup := by
  unfold edges
  apply List.filter_sublist.nodup
  unfold pairs List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange _).imp (fun ne eq => ne (congrArg Prod.snd eq))
  · apply (List.nodup_finRange _).imp
    intro x y ne a ha b hb eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact ne (congrArg Prod.fst eq)

def wt (w : ((Fin numV) × (Fin numV)) → Int) (x y : (Fin numV)) := if x < y then w (x,y) else w (y,x)

theorem wt_sym (w : ((Fin numV) × (Fin numV)) → Int) (x y : (Fin numV)) : wt w x y = wt w y x := by
  unfold wt
  by_cases eq : x = y
  · rw [eq]
  split <;> split <;> first | rfl | (omega)

def sums (w : ((Fin numV) × (Fin numV)) → Int) (r : ((Fin numV) × (Fin numV) × (Fin numV))) : Int :=
  wt w r.1 r.2.1 + wt w r.2.1 r.2.2 + wt w r.2.2 r.1

theorem lin_sums : LinearZ (sums (numV:=numV)) := by
  intro w v a b r
  have comp (x y : (Fin numV)) :
      wt (fun i => a * w i - b * v i) x y = a * wt w x y - b * wt v x y := by
    unfold wt
    split <;> rfl
  simp only [sums,comp]
  grind

private theorem all_orders {f : (Fin numV → Fin numV → Prop)} (sf : Sym f) (irr : Irr f) (w : ((Fin numV) × (Fin numV)) → Int)
    (ker : ∀ t ∈ triangles f, sums w t = 0)
    {x y z : (Fin numV)} (xy : f x y) (yz : f y z) (zx : f z x) :
    wt w x y + wt w y z + wt w z x = 0 := by
  have sorted (a b c : (Fin numV)) (ab : f a b) (bc : f b c) (ca : f c a)
      (lt : a < b) (lt' : b < c) :
      wt w a b + wt w b c + wt w c a = 0 :=
    ker (a,b,c) (tri_mem.mpr ⟨⟨ab,bc,ca⟩,lt,lt'⟩)
  have nx : x ≠ y := by rintro rfl; exact irr x xy
  have ny : y ≠ z := by rintro rfl; exact irr y yz
  have nz : z ≠ x := by rintro rfl; exact irr z zx
  have orders : x < y ∧ y < z ∨ y < z ∧ z < x ∨ z < x ∧ x < y ∨
      y < x ∧ x < z ∨ x < z ∧ z < y ∨ z < y ∧ y < x := by omega
  rcases orders with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · exact sorted _ _ _ xy yz zx l r
  · have := sorted _ _ _ yz zx xy l r
    omega
  · have := sorted _ _ _ zx xy yz l r
    omega
  · have := sorted _ _ _ (sf _ _ xy) (sf _ _ zx) (sf _ _ yz) l r
    rw [wt_sym w y x,wt_sym w x z,wt_sym w z y] at this
    omega
  · have := sorted _ _ _ (sf _ _ zx) (sf _ _ yz) (sf _ _ xy) l r
    rw [wt_sym w y x,wt_sym w x z,wt_sym w z y] at this
    omega
  · have := sorted _ _ _ (sf _ _ yz) (sf _ _ xy) (sf _ _ zx) l r
    rw [wt_sym w y x,wt_sym w x z,wt_sym w z y] at this
    omega


/-- Color all nonzero weights by sign, and use minimality for zero weights. -/
private theorem edges_le_triangles {f : (Fin numV → Fin numV → Prop)} (sf : Sym f) (irr : Irr f) (m : Minimal f) :
    (edges f).length ≤ (triangles f).length := by
  apply countRank _ _ (edge_nd f) sums lin_sums
  intro w supp ker e
  apply Classical.byContradiction
  intro ne
  have em : e ∈ edges f := Classical.byContradiction (fun h => ne (supp _ h))
  obtain ⟨a,b⟩ := e
  obtain ⟨ab,lt⟩ := edge_mem.mp em
  let j := fun x y => f x y ∧ wt w x y = 0
  have sj : Sym j := by
    intro x y h
    exact ⟨sf x y h.1,by rw [wt_sym]; exact h.2⟩
  have prop : ∃ x y, f x y ∧ ¬j x y := by
    refine ⟨a,b,ab,fun h => ne ?_⟩
    simpa [wt,lt] using h.2
  obtain ⟨c,sc,ok⟩ := m.2 j sj (fun _ _ h => h.1) prop
  let d := fun x y => 0 < wt w x y ∨ (wt w x y = 0 ∧ c x y)
  have sd : Sym d := by
    intro x y h
    unfold d
    rw [wt_sym]
    exact h.imp_right fun h => ⟨h.1,sc x y h.2⟩
  apply m.1
  refine ⟨d,sd,?_⟩
  intro x y z xy yz zx
  have sum := all_orders sf irr w ker xy yz zx
  have zero (u v r : (Fin numV)) (uv : d u v) (vr : d v r) (ru : d r u)
      (s : wt w u v + wt w v r + wt w r u = 0) : wt w u v = 0 ∧ c u v := by
    unfold d at uv vr ru
    rcases uv with hp | h
    · rcases vr with hp' | ⟨hz',_⟩ <;> rcases ru with hp'' | ⟨hz'',_⟩ <;> omega
    exact h
  have neg (u v r : (Fin numV)) (uv : ¬d u v) (vr : ¬d v r) (ru : ¬d r u)
      (s : wt w u v + wt w v r + wt w r u = 0) : wt w u v = 0 ∧ ¬c u v := by
    have hu : ¬ 0 < wt w u v := fun h => uv (.inl h)
    have hv : ¬ 0 < wt w v r := fun h => vr (.inl h)
    have hr : ¬ 0 < wt w r u := fun h => ru (.inl h)
    exact ⟨by omega,fun h => uv (.inr ⟨by omega,h⟩)⟩
  constructor
  · rintro ⟨h1,h2,h3⟩
    obtain ⟨p1,q1⟩ := zero x y z h1 h2 h3 sum
    obtain ⟨p2,q2⟩ := zero y z x h2 h3 h1 (by omega)
    obtain ⟨p3,q3⟩ := zero z x y h3 h1 h2 (by omega)
    exact (ok x y z ⟨xy,p1⟩ ⟨yz,p2⟩ ⟨zx,p3⟩).1 ⟨q1,q2,q3⟩
  · rintro ⟨h1,h2,h3⟩
    obtain ⟨p1,q1⟩ := neg x y z h1 h2 h3 sum
    obtain ⟨p2,q2⟩ := neg y z x h2 h3 h1 (by omega)
    obtain ⟨p3,q3⟩ := neg z x y h3 h1 h2 (by omega)
    exact (ok x y z ⟨xy,p1⟩ ⟨yz,p2⟩ ⟨zx,p3⟩).2 ⟨q1,q2,q3⟩


private noncomputable def flag (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

private theorem as_sum (p : (Fin numV → Prop)) : card p = sumV (fun i => flag (p i)) := by
  classical
  unfold card sumV flag
  induction List.finRange numV with
  | nil => simp
  | cons x xs ih => by_cases h : p x <;> simp [h,ih,Nat.add_comm]

private theorem as_sum_dec (p : (Fin numV → Prop)) (d : DecidablePred p) :
    ((List.finRange numV).filter (fun x => @decide (p x) (d x))).length =
      sumV (fun i => flag (p i)) := by
  classical
  rw [← as_sum]
  unfold card
  apply congrArg List.length
  apply congrArg (fun p => (List.finRange numV).filter p)
  funext i
  by_cases h : p i <;> simp [h]

private noncomputable def sumT (a : (Fin numV) → (Fin numV) → (Fin numV) → Nat) :=
  sumV fun x => sumV fun y => sumV (a x y)

private noncomputable def ef (f : (Fin numV → Fin numV → Prop)) (x y : (Fin numV)) := flag (f x y ∧ x < y)
private noncomputable def tf (f : (Fin numV → Fin numV → Prop)) (x y z : (Fin numV)) := flag (tri f x y z ∧ x < y ∧ y < z)

private theorem edges_length (f : (Fin numV → Fin numV → Prop)) : (edges f).length = sumE (ef f) := by
  classical
  simp only [edges,pairs,List.filter_flatMap,List.filter_map,List.length_flatMap,List.length_map,
    Function.comp_def]
  apply congrArg sumV
  funext x
  exact as_sum_dec (fun y => f x y ∧ x < y) (fun y => inferInstanceAs (Decidable (f x y ∧ x < y)))

private theorem triangles_length (f : (Fin numV → Fin numV → Prop)) : (triangles f).length = sumT (tf f) := by
  classical
  simp only [triangles,triples,List.filter_flatMap,List.filter_map,List.length_flatMap,
    List.length_map,Function.comp_def]
  apply congrArg sumV
  funext x
  apply congrArg sumV
  funext y
  exact as_sum_dec (fun z => tri f x y z ∧ x < y ∧ y < z)
    (fun z => inferInstanceAs (Decidable (tri f x y z ∧ x < y ∧ y < z)))

private theorem plusV (a b : (Fin numV) → Nat) :
    sumV (fun i => a i + b i) = sumV a + sumV b := by
  unfold sumV
  induction List.finRange numV with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem zeroV : sumV (fun _ : (Fin numV) => 0) = 0 := by
  unfold sumV
  induction List.finRange numV with
  | nil => simp
  | cons _ _ ih => simp [ih]

private theorem flipV (a : (Fin numV) → (Fin numV) → Nat) :
    sumV (fun i => sumV (a i)) = sumV (fun j => sumV fun i => a i j) := by
  suffices ∀ l : List (Fin numV), (l.map (fun i => sumV (a i))).sum =
      sumV (fun j => (l.map fun i => a i j).sum) from this _
  intro l
  induction l with
  | nil => simp [zeroV]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, plusV, ih]

theorem twice_edges {f : (Fin numV → Fin numV → Prop)} (sf : Sym f) (irr : Irr f) :
    sumE (edgeWt f (fun _ _ => 1)) = 2 * (edges f).length := by
  classical
  have eq : edgeWt f (fun _ _ => 1) = fun x y => ef f x y + ef f y x := by
    funext x y
    have rev : f y x ↔ f x y := ⟨sf _ _, sf _ _⟩
    by_cases xy : f x y
    · have ne : x ≠ y := by rintro rfl; exact irr x xy
      have order : x < y ∧ ¬y < x ∨ y < x ∧ ¬x < y := by omega
      rcases order with ⟨l,r⟩ | ⟨l,r⟩ <;> simp [edgeWt,ef,flag,rev,xy,l,r]
    simp [edgeWt,ef,flag,rev,xy]
  rw [eq,edges_length]
  unfold sumE
  simp only [plusV]
  rw [← flipV (ef f)]
  omega

private theorem sum_tri {f : (Fin numV → Fin numV → Prop)} (sf : Sym f) :
    sumE (edgeWt f (co f)) = sumT (fun x y z => flag (tri f x y z)) := by
  classical
  unfold sumE sumT
  apply congrArg sumV
  funext x
  apply congrArg sumV
  funext y
  by_cases xy : f x y
  · simp only [edgeWt,ite_eq_left xy,co,as_sum]
    apply congrArg sumV
    funext z
    apply congrArg flag
    exact propext ⟨fun h => ⟨xy,h.2,sf _ _ h.1⟩,fun h => ⟨sf _ _ h.2.2,h.2.1⟩⟩
  simp [edgeWt,tri,xy,flag,zeroV]


private theorem orbit_tri {f : (Fin numV → Fin numV → Prop)} (sf : Sym f) (irr : Irr f) (x y z : (Fin numV)) :
    flag (tri f x y z) = tf f x y z + tf f x z y + tf f y x z +
        tf f y z x + tf f z x y + tf f z y x := by
  classical
  have p1 : tri f x z y ↔ tri f x y z := by unfold tri; grind [Sym]
  have p2 : tri f y x z ↔ tri f x y z := by unfold tri; grind [Sym]
  have p3 : tri f y z x ↔ tri f x y z := by unfold tri; grind [Sym]
  have p4 : tri f z x y ↔ tri f x y z := by unfold tri; grind [Sym]
  have p5 : tri f z y x ↔ tri f x y z := by unfold tri; grind [Sym]
  by_cases h : tri f x y z
  · have nx : x ≠ y := by rintro rfl; exact irr x h.1
    have ny : y ≠ z := by rintro rfl; exact irr y h.2.1
    have nz : z ≠ x := by rintro rfl; exact irr z h.2.2
    simp only [tf,flag,p1,p2,p3,p4,p5,h,true_and,ite_true]
    
    repeat' first | omega | split
  simp [tf,flag,p1,p2,p3,p4,p5,h]

private theorem front (a : (Fin numV) → (Fin numV) → (Fin numV) → Nat) :
    sumT (fun i j k => a j i k) = sumT a := by
  exact (flipV (fun i j => sumV (a i j))).symm

private theorem back (a : (Fin numV) → (Fin numV) → (Fin numV) → Nat) :
    sumT (fun i j k => a i k j) = sumT a := by
  unfold sumT
  apply congrArg sumV
  funext i
  exact (flipV (a i)).symm

private theorem plusT (a b : (Fin numV) → (Fin numV) → (Fin numV) → Nat) :
    sumT (fun x y z => a x y z + b x y z) = sumT a + sumT b := by
  unfold sumT
  simp only [plusV]

theorem six_triangles {f : (Fin numV → Fin numV → Prop)} (sf : Sym f) (irr : Irr f) :
    sumE (edgeWt f (co f)) = 6 * (triangles f).length := by
  rw [sum_tri sf,triangles_length]
  have eq := orbit_tri sf irr
  simp only [eq,plusT]
  let a := tf f
  have p1 := back a
  have p2 := front a
  have p3 : sumT (fun x y z => a y z x) = sumT a :=
    (front (fun x y z => a x z y)).trans p1
  have p4 : sumT (fun x y z => a z x y) = sumT a :=
    (back (fun x y z => a y x z)).trans p2
  have p5 : sumT (fun x y z => a z y x) = sumT a :=
    (back (fun x y z => a y z x)).trans p3
  simp only [a] at p1 p2 p3 p4 p5
  rw [p1,p2,p3,p4,p5]
  omega

/-- The triangle-edge rank bound for an inclusion-minimal Ramsey graph. -/
theorem massOfMinimal {f : (Fin numV → Fin numV → Prop)} (sf : Sym f) (irr : Irr f) (m : Minimal f) : Mass f := by
  unfold Mass
  rw [twice_edges sf irr, six_triangles sf irr]
  have := edges_le_triangles sf irr m
  omega


end Th14
