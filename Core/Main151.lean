module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.Ramsey
public import Core.Statement
public import Core.Assembly
public import Core.Leaf
public import Core.Triple
public import Core.AltExtract
public import Core.AltRank
public import Core.AltSquare
public import Core.AltEight
public import Core.AltCut
public import Core.AltGap

@[expose] public section

namespace Th14
variable {n : Nat}

/-- A direct contradiction to the last putative minimal obstruction. -/
theorem excludeRegular {g f : Graph n} (h : Base g f) (m : Minimal f)
    (reg : ∀ i j, f i j → co f i j = 3)
    (eight : ∀ a, core f a → card (f a) = 8) : False := by
  obtain ⟨v,a,b,c,d,va,vb,vc,vd,ab,bc,cd,da,ac,bd⟩ := cubicSquare h reg eight
  have sq : Ring4 f v a b c d := ⟨va,vb,vc,vd,ab,bc,cd,da,ac,bd⟩
  obtain ⟨L,sl,inc,sp,am⟩ := AltExtract.extractAlt h.sf m.1 sq
  have le := altRank h m sq sl inc sp am
  have gt := Alt.gap_large h reg sq sl inc sp (mixedCut h reg eight sl inc)
  exact (Nat.not_lt_of_le le) gt

end Th14
