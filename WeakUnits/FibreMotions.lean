module
public import WeakUnits.ArrowFamilies

@[expose] public section

/-! # A path relative to both faces lies in the required hom

Viewed in the ambient suspended diagram a path could in principle
move the outer endpoints. Constancy at even one of its inner faces
forces both outer endpoints to remain fixed.
-/
namespace WeakUnits.Theta.Positive.Twin
open Site Strings Collapse.Wreath Outer Outer.Action Boundary
noncomputable section

variable {C : Cat} {X : Pre (wreath C)} {a b : (ob X).obj 0}
    {x y : C.Obj} {s : Bool → C.hom x y} {r : C.hom y x}

theorem in_hom {p : ((hom X a b).obj x).obj 0} {q : ((hom X a b).obj y).obj 0} :
    Motion (hom X a b) s r p q ↔ Motion (under X) s r p.val q.val := by
  constructor
  · rintro ⟨u,l,t,m⟩
    exact ⟨u.val,congrArg Subtype.val l,congrArg Subtype.val t,fun j => congrArg Subtype.val (m j)⟩
  rintro ⟨u,l,t,m⟩
  let v := ((hom X a b).obj x).constant p 1
  have eq : ((under X).act (s false)).app u = v.val := m false
  have src : (srcMap X y).app u = (ob X).constant a 1 :=
    (src_res (K := X.level 1) (s false) u).symm.trans
      ((congrArg (srcMap X x).app eq).trans v.property.1)
  have dst : (dstMap X y).app u = (ob X).constant b 1 :=
    (dst_res (K := X.level 1) (s false) u).symm.trans
      ((congrArg (dstMap X x).app eq).trans v.property.2)
  exact ⟨⟨u,src,dst⟩,Subtype.ext l,Subtype.ext t,fun j => Subtype.ext (m j)⟩

end
end WeakUnits.Theta.Positive.Twin
