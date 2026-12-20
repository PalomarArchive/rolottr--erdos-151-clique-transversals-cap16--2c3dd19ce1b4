module

public import Core.Range
public import Core.Supply71

@[expose] public section

namespace Th14.Stage71
variable {n r s k : Nat}

/-- A reusable marked Ramsey descent for up to five locally colourable marks. -/
theorem fiveStep (ram : Guarantee r (k+2)) (lower : Blocks n s k)
    (budget : s + 2*k ≤ r+3) : Selectable n r (k+2) := by
  intro g U P sg ig kf size good
  obtain ⟨len,ends,valid,lab⟩ := good
  obtain ⟨T,st,fr,av,sz⟩ := descend sg ig kf valid ends lab ram size lower (by omega)
  exact ⟨T,st,sz,fr,av⟩

theorem boostRange (sel : Selectable n r k) (hn : r + 4*k ≤ n + 10)
    (g : Graph n) (sg : Sym g) (ig : Irr g) (k4 : K4Free g) :
    HasFree g (min (H n) (k+4)) := by
  by_cases col : Colorable g
  · obtain ⟨c,sc,ok⟩ := col
    have hc : adm g c Univ := ⟨sc,fun x y z _ _ _ => ok x y z⟩
    obtain ⟨j,sj,ij,tj,pr,_,_⟩ := project sg ig hc
    obtain ⟨A,ia,na⟩ := (exactMinimum n).1 j sj ij tj
    exact ⟨A,pr A (fun _ _ => trivial) ia,by omega⟩
  · obtain ⟨A,ha,sz⟩ := forcing sel (supplyParam n r k) hn g sg ig k4 col
    exact ⟨A,ha,by omega⟩

theorem selectTwelve (r6 : Guarantee 18 6) (r8 : Guarantee 28 8)
    (r10 : Guarantee 42 10) (r12 : Guarantee 59 12) : Selectable n 59 12 := by
  have b6 : Blocks n 18 6 := smallBlocks r6 (by decide)
  have b8 : Blocks n 28 8 := blockStep (k:=6) r8 b6 (by decide)
  have b10 : Blocks n 42 10 :=
    blockStep (k:=8) r10 b8 (by decide)
  exact fiveStep (k:=10) r12 b10 (by decide)

theorem sixteen97 (r6 : Guarantee 18 6) (r8 : Guarantee 28 8)
    (r10 : Guarantee 42 10) (r12 : Guarantee 59 12) (hn : 97 ≤ n)
    (g : Graph n) (sg : Sym g) (ig : Irr g) (k4 : K4Free g) :
    HasFree g (min (H n) 16) :=
  boostRange (selectTwelve r6 r8 r10 r12) (by omega) g sg ig k4

end Th14.Stage71
