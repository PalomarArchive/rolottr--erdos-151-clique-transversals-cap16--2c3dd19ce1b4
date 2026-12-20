module

public import Core.Descent

@[expose] public section

/- The core extraction and rank arguments are adaptations of the order-71
   proof (see NOTICE). Here the size is a parameter. -/
namespace Th14
open Stage71
variable {n r k : Nat}

theorem forceStar (supply : Marked n r k) (hn : r + 4*k ≤ n + 9)
    (g : Graph n) (sg : Sym g) (ig : Irr g) (k4 : K4Free g) (nc : ¬Colorable g) :
    HasFree g (k+4) := by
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
  have t := prepare h (leaf h m) supply
  have reg := regular h (assemble hn deg h t bad) m
  exact excludeRegular h m reg (allEight hn deg h t bad reg)

theorem starRange (supply : Marked n r k) (hn : r + 4*k ≤ n + 9)
    (g : Graph n) (sg : Sym g) (ig : Irr g) (k4 : K4Free g) :
    HasFree g (min (H n) (k+4)) := by
  by_cases col : Colorable g
  · obtain ⟨c,sc,ok⟩ := col
    have hc : adm g c Univ := ⟨sc,fun x y z _ _ _ => ok x y z⟩
    obtain ⟨j,sj,ij,tj,pr,_,_⟩ := project sg ig hc
    obtain ⟨A,ia,na⟩ := (exactMinimum n).1 j sj ij tj
    exact ⟨A,pr A (fun _ _ => trivial) ia,by omega⟩
  · obtain ⟨A,ha,sz⟩ := forceStar supply hn g sg ig k4 col
    exact ⟨A,ha,by omega⟩

theorem blockNine (r5 : Guarantee 14 5) (r7 : Guarantee 23 7)
    (r9 : Guarantee 36 9) : Blocks n 36 9 := by
  have b5 : Blocks n 14 5 := smallBlocks r5 (by decide)
  have b7 : Blocks n 23 7 := blockStep (k:=5) r7 b5 (by decide)
  intro g U A B M N
  exact blockStep (k:=7) r9 b7 (by decide)

theorem markedEleven (r5 : Guarantee 14 5) (r7 : Guarantee 23 7)
    (r9 : Guarantee 36 9) (r11 : Guarantee 50 11) : Marked n 50 11 :=
  markedStep (k:=9) r11 (blockNine r5 r7 r9) (by decide)

theorem freeFifteen (r5 : Guarantee 14 5) (r7 : Guarantee 23 7)
    (r9 : Guarantee 36 9) (r11 : Guarantee 50 11) (hn : 85 ≤ n)
    (g : Graph n) (sg : Sym g) (ig : Irr g) (k4 : K4Free g) :
    HasFree g (min (H n) 15) :=
  starRange (markedEleven r5 r7 r9 r11) (by omega) g sg ig k4

end Th14
