module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.SupTypes

@[expose] public section

namespace Th14.Stage71
namespace Adapt
variable {n : Nat}
local notation "V" => Fin n
variable {g : Graph n} {P Q R : SetV n}

def part (g : Graph n) (P : SetV n) (x y : Fin n) : Prop := P x ∧ P y ∧ g x y
def collect (g : Graph n) (P Q R : SetV n) (x y : Fin n) : Prop :=
  part g P x y ∨ part g Q x y ∨ part g R x y

theorem colSym (sg : Sym g) : Sym (collect g P Q R) := by
  intro i j h
  rcases h with ⟨p,q,e⟩ | ⟨p,q,e⟩ | ⟨p,q,e⟩
  · exact Or.inl ⟨q,p,sg _ _ e⟩
  · exact Or.inr (Or.inl ⟨q,p,sg _ _ e⟩)
  · exact Or.inr (Or.inr ⟨q,p,sg _ _ e⟩)

theorem colG {x y : V} (h : collect g P Q R x y) : g x y :=
  h.elim (fun h => h.2.2) (fun h => h.elim (fun h => h.2.2) (fun h => h.2.2))

theorem endsBound (P : Marks n) : card (endpoint P) ≤ 2 * P.length := by
  induction P with
  | nil => simp [endpoint,marked,card]
  | cons e l ih =>
    have inc : sub (endpoint (e::l)) (fun x => (x=e.1 ∨ x=e.2) ∨ endpoint l x) := by
      rintro x ⟨y,xy|yx⟩
      · rcases List.mem_cons.mp xy with eq | he
        · exact .inl (.inl (congrArg Prod.fst eq))
        exact .inr ⟨y,Or.inl he⟩
      · rcases List.mem_cons.mp yx with eq | he
        · exact .inl (.inr (congrArg Prod.snd eq))
        exact .inr ⟨y,Or.inr he⟩
    have h := mono inc
    have := union_le (fun x => x=e.1 ∨ x=e.2) (endpoint l)
    have q := union_le (fun x => x=e.1) (fun x => x=e.2)
    rw [single,single] at q
    rw [List.length_cons]
    omega

theorem pairCover {a b i j : V} {M : Marks n} (mem : (a,b) ∈ M)
    (e : pairEq a b i j) : marked M i j := by
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl mem
  · exact .inr mem

theorem realize (sg : Sym g) {M : Marks n}
    (cov : ∀ i j, collect g P Q R i j → marked M i j) (U : SetV n) :
    ∃ L : Marks n, L.length ≤ M.length ∧
      (∀ i j, (i,j) ∈ L → U i ∧ U j ∧ collect g P Q R i j) ∧
      (∀ i j, U i → U j → g i j →
        ((P i ∧ P j) ∨ (Q i ∧ Q j) ∨ (R i ∧ R j)) → marked L i j) := by
  classical
  let L := M.filter fun e => decide (U e.1 ∧ U e.2 ∧ collect g P Q R e.1 e.2)
  have mem (i j : V) :
      (i,j) ∈ L ↔ (i,j) ∈ M ∧ U i ∧ U j ∧ collect g P Q R i j := by simp [L]
  refine ⟨L,List.length_filter_le _ _,fun i j e => ((mem _ _).mp e).2,?_⟩
  intro i j ui uj ij h
  have hc : collect g P Q R i j := by
    rcases h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · exact .inl ⟨a,b,ij⟩
    · exact .inr (.inl ⟨a,b,ij⟩)
    · exact .inr (.inr ⟨a,b,ij⟩)
  rcases cov _ _ hc with m|m
  · exact .inl ((mem _ _).mpr ⟨m, ui, uj, hc⟩)
  · exact .inr ((mem _ _).mpr ⟨m, uj, ui, colSym sg _ _ hc⟩)

def FourRule (g : Graph n) := ∀ M : Marks n, (∀ a b, (a,b) ∈ M → g a b) →
  triFree (marked M) → M.length ≤ 4 → Labels3 g M

theorem fourFinish (sg : Sym g) (four : FourRule g)
    {M : Marks n} (len : M.length ≤ 4)
    (cov : ∀ i j, collect g P Q R i j → marked M i j)
    (tf : triFree (collect g P Q R)) : Prepared g P Q R := by
  intro U
  obtain ⟨L,l,m,c⟩ := realize sg cov U
  have inc : ∀ i j, marked L i j → collect g P Q R i j := by
    rintro i j (e|e)
    · exact (m i j e).2.2
    · exact colSym sg _ _ (m j i e).2.2
  have valid : ∀ a b, (a,b) ∈ L → g a b := fun i j e => colG (m i j e).2.2
  have tri : triFree (marked L) :=
    fun i j k ij jk ki => tf i j k (inc _ _ ij) (inc _ _ jk) (inc _ _ ki)
  have := endsBound L
  refine ⟨L, ⟨by omega, by omega, ?_, four L valid tri (by omega)⟩, c⟩
  exact fun i j e => ⟨(m i j e).1, (m i j e).2.1, valid _ _ e⟩

private theorem close2 (sg : Sym g) (kf : K4Free g) {a : V} (p : sub P (g a)) :
    ∀ x y z, part g P x y → part g P y z → g z x → False := by
  rintro x y z ⟨px,py,xy⟩ ⟨_,pz,yz⟩ zx
  exact kf a x y z (p _ px) (p _ py) (p _ pz) xy (sg _ _ zx) yz

private theorem noTriangle {A B C : Graph n}
    (sg : Sym g) (sa : Sym A) (sb : Sym B) (sc : Sym C)
    (ta : ∀ x y z, A x y → A y z → g z x → False)
    (tb : ∀ x y z, B x y → B y z → g z x → False)
    (tc : ∀ x y z, C x y → C y z → g z x → False)
    (block : ∀ x y z, A x y → B y z → C z x → False)
    {i j k : V} (ij : g i j) (jk : g j k) (ki : g k i)
    (p : A i j ∨ B i j ∨ C i j) (q : A j k ∨ B j k ∨ C j k)
    (r : A k i ∨ B k i ∨ C k i) : False := by
  unfold Sym at *
  grind (branches := 40)

private theorem partSym (sg : Sym g) : Sym (part g P) :=
  fun _ _ h => ⟨h.2.1,h.1,sg _ _ h.2.2⟩

theorem pair211 (sg : Sym g) (kf : K4Free g) (four : FourRule g)
    {x y : V} (z : V) (p : sub P (g x)) (q : sub Q (g y))
    (p2 : TwoMarks g P) (q1 : OneMark g Q) :
    ∃ u, ∀ R, sub R (g z) → Away g R u → Prepared g P Q R := by
  classical
  obtain ⟨a,b,c,d,pa⟩ := p2
  obtain ⟨e,f,qa⟩ := q1
  let u := if P e then f else e
  refine ⟨u, ?_⟩
  rintro R r ⟨m,n',ra⟩
  refine fourFinish sg four (M:=[(a,b),(c,d),(e,f),(m,n')]) (by simp) ?_ ?_
  · rintro i j (⟨pi,pj,ij⟩|⟨qi,qj,ij⟩|⟨ri,rj,ij⟩)
    · rcases pa _ _ pi pj ij with v|v
      · exact pairCover (by simp) v
      · exact pairCover (by simp) v
    · exact pairCover (by simp) (qa _ _ qi qj ij)
    · exact pairCover (by simp) (ra _ _ ri rj ij).1
  · intro i j k ij jk ki
    refine noTriangle (A:=part g P) (B:=part g Q) (C:=part g R) sg
      (partSym sg) (partSym sg) (partSym sg) (close2 sg kf p)
      (close2 sg kf q) (close2 sg kf r) ?_ (colG ij) (colG jk) (colG ki) ij jk ki
    rintro i j k ⟨pi,pj,ij⟩ ⟨qj,qk,jk⟩ ⟨rk,ri,ki⟩
    have nk : ¬P k := fun pk => close2 sg kf p i j k ⟨pi,pj,ij⟩ ⟨pj,pk,jk⟩ ki
    have ne := (ra _ _ rk ri ki).2.1
    have eq := qa _ _ qj qk jk
    unfold pairEq at eq
    unfold u at ne
    grind (branches := 40)

theorem pair220 (sg : Sym g) (kf : K4Free g) (four : FourRule g)
    {x y : V} (p : sub P (g x)) (q : sub Q (g y))
    (p2 : TwoMarks g P) (q2 : TwoMarks g Q) (r0 : indep g R) : Prepared g P Q R := by
  obtain ⟨a,b,c,d,pa⟩ := p2
  obtain ⟨e,f,m,n',qa⟩ := q2
  refine fourFinish sg four (M:=[(a,b),(c,d),(e,f),(m,n')]) (by simp) ?_ ?_
  · rintro i j (⟨pi,pj,ij⟩|⟨qi,qj,ij⟩|⟨ri,rj,ij⟩)
    · rcases pa _ _ pi pj ij with v|v
      · exact pairCover (by simp) v
      · exact pairCover (by simp) v
    · rcases qa _ _ qi qj ij with v|v
      · exact pairCover (by simp) v
      · exact pairCover (by simp) v
    · exact (r0 _ _ ri rj ij).elim
  · intro i j k ij jk ki
    have none : ∀ x y, part g R x y → False := fun x y h => r0 _ _ h.1 h.2.1 h.2.2
    exact noTriangle (A:=part g P) (B:=part g Q) (C:=part g R) sg
      (partSym sg) (partSym sg) (partSym sg) (close2 sg kf p)
      (close2 sg kf q) (fun i j _ h => (none i j h).elim) (fun _ _ _ _ _ h => none _ _ h)
      (colG ij) (colG jk) (colG ki) ij jk ki

end Adapt
end Th14.Stage71

