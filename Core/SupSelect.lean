module

-- Adapted from the Apache-2.0 order-71 library. See NOTICE.
public import Core.SupChain

@[expose] public section

namespace Th14.Stage71.Construction
variable {n : Nat} {g : Graph n} {v x y z : Fin n} {p q r : Chain g}
local notation "V" => Fin n

theorem interior (sg : Sym g) (ig : Irr g) (a : Adapters g)
    (px : Small g v x p.vertices 6) (qy : Small g v y q.vertices 6)
    (oz : LeafOptions g v z) (bad : ¬Plan g v x y z) :
    ∀ w, p.middle w → ¬ q.vertices w := by
  intro w pw qw
  obtain ⟨P,hp,op,mp⟩ := p.skipMiddle sg ig px pw
  obtain ⟨Q,hq,oq,mq⟩ := q.skip sg ig qy qw
  obtain ⟨u,fixU⟩ := a.1 y x z Q P (adj hq) (adj hp) mq mp
  obtain ⟨R,hr,mr⟩ := oz.1 u
  have t : Small g v z R 7 := hr
  have ok := fixU R (adj t) mr
  exact bad (saved hq hp t ok (omission qy qw oq) (omission px (p.middleIn pw) op)).swap

theorem triple (sg : Sym g) (ig : Irr g) (a : Adapters g)
    (px : Small g v x p.vertices 6) (qy : Small g v y q.vertices 6)
    (rz : Small g v z r.vertices 6) (bad : ¬Plan g v x y z) :
    ∀ w, p.vertices w → q.vertices w → r.vertices w → False := by
  intro w pw qw rw'
  obtain ⟨P,hp,op,mp⟩ := p.skip sg ig px pw
  obtain ⟨Q,hq,oq,mq⟩ := q.skip sg ig qy qw
  obtain ⟨R,hr,or',mr⟩ := r.shrink sg ig rz w
  have ok := a.2.1 x y P Q R (adj hp) (adj hq) mp mq mr
  exact bad (savedTwo hp hq hr ok (omission px pw op) (omission qy qw oq) (omission rz rw' or'))

theorem primary (sg : Sym g) (ig : Irr g) (a : Adapters g)
    (px : Small g v x p.vertices 6) (qy : Small g v y q.vertices 6)
    (rz : Small g v z r.vertices 6) (qout : q.clear p.vertices) (rout : r.clear p.vertices) :
    Plan g v x y z := by
  obtain ⟨Q,hq,mq⟩ := q.away sg ig qy qout
  obtain ⟨R,hr,mr⟩ := r.away sg ig rz rout
  exact inexpensive px hq hr (a.2.2 _ _ _ p.path4 mq mr)

/-- If a common endpoint exists, both paths have an endpoint outside the third.
    This only requires that no interior vertex is shared and no vertex is in all three. -/
theorem clearThird (pq : ∀ w, p.middle w → ¬ q.vertices w)
    (pr : ∀ w, p.middle w → ¬ r.vertices w)
    (nt : ∀ w, p.vertices w → q.vertices w → r.vertices w → False)
    {w : V} (pw : p.vertices w) (qw : q.vertices w) : p.clear r.vertices := by
  refine ⟨?_,pr⟩
  have no : ¬r.vertices w := nt w pw qw
  rcases p.notMiddle pw (fun hw => pq _ hw qw) with e|e
  · exact Or.inl (e ▸ no)
  · exact Or.inr (e ▸ no)

theorem rigid (sg : Sym g) (ig : Irr g) (a : Adapters g)
    (px : Small g v x p.vertices 6) (qy : Small g v y q.vertices 6)
    (rz : Small g v z r.vertices 6) (ox : LeafOptions g v x)
    (oy : LeafOptions g v y) (oz : LeafOptions g v z) : Plan g v x y z := by
  apply Classical.byContradiction
  intro bad
  have pq := interior sg ig a px qy oz bad
  have qp := interior sg ig a qy px oz (fun s => bad s.swap)
  have pr := interior sg ig a px rz oy (fun s => bad s.swap.rot)
  have rp := interior sg ig a rz px oy (fun s => bad s.rot)
  have qr := interior sg ig a qy rz ox (fun s => bad s.rot.rot)
  have rq := interior sg ig a rz qy ox (fun s => bad s.swap.rot.rot)
  have nt := triple sg ig a px qy rz bad
  by_cases q0 : p.vertices q.a
  · have hc := clearThird pq pr nt q0 q.hasA
    have hc' := clearThird qp qr (fun w h k l => nt w k h l) q.hasA q0
    exact bad (primary sg ig a rz px qy hc hc').rot
  by_cases r0 : p.vertices r.a
  · have hc := clearThird pr pq (fun w h k l => nt w h l k) r0 r.hasA
    have hc' := clearThird rp rq (fun w h k l => nt w k l h) r.hasA r0
    exact bad (primary sg ig a qy rz px hc' hc).rot.rot
  exact bad (primary sg ig a px qy rz ⟨Or.inl q0,qp⟩ ⟨Or.inl r0,rp⟩)

theorem combine (sg : Sym g) (ig : Irr g) (a : Adapters g)
    (ox : LeafOptions g v x) (oy : LeafOptions g v y) (oz : LeafOptions g v z) :
    Plan g v x y z := by
  obtain ⟨P,px,hp|hp⟩ := ox.2
  · exact flexible a px hp oy oz
  obtain ⟨Q,qy,hq|hq⟩ := oy.2
  · exact (flexible a qy hq oz ox).rot.rot
  obtain ⟨R,rz,hr|hr⟩ := oz.2
  · exact (flexible a rz hr ox oy).rot
  obtain ⟨p,rfl⟩ := Chain.wrap hp
  obtain ⟨q,rfl⟩ := Chain.wrap hq
  obtain ⟨r,rfl⟩ := Chain.wrap hr
  exact rigid sg ig a (p:=p) (q:=q) (r:=r) px qy rz ox oy oz

end Th14.Stage71.Construction
