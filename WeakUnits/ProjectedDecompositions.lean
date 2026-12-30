module
public import WeakUnits.ProjectedShapes

@[expose] public section

/-! # All factorizations through a reduced label on the raised site -/
namespace WeakUnits.Theta
open Site Collapse
noncomputable section
namespace Dimension

/-- A factorization of an arbitrary section. Only the second leg must be reduced. -/
structure Decomposition {n : Nat} (X : SetPre (theta n)) {x} (a : X.obj x) where
  shape : (theta n).Obj
  map : (theta n).hom x shape
  label : X.obj shape
  nd : Nondegenerate (Support.thetaSystem n) X label
  comp : X.res map label = a

namespace Projected
variable {n : Nat} {X : SetPre (theta n)} {x : (theta (n+1)).Obj}
local notation "R" => Reduction.top n
local notation "J" => Reduction.inclusion n
variable {a : X.obj ((Reduction.top n).r.obj x)}

abbrev lower (X : SetPre (theta n)) (x : (theta (n+1)).Obj) (a : X.obj ((R).r.obj x)) :=
  Decomposition X a
abbrev upper (X : SetPre (theta n)) (x : (theta (n+1)).Obj) (a : X.obj ((R).r.obj x)) :=
  Decomposition (X.pull (R).r) (x := x) a

def lift (p : lower X x a) : upper X x a where
  shape := (R).i.obj p.shape
  map := (R).toHigher p.map
  label := (Reduction.restricted J X).to.app p.label
  nd := (label p.label).mpr p.nd
  comp := (read p.map p.label).trans p.comp

theorem lift_injective : Function.Injective (lift (X := X) (x := x) (a := a)) := by
  rintro ⟨y,f,b,u,v⟩ ⟨z,g,c,t,w⟩ h
  obtain rfl : y = z := Ambient.injective n (congrArg Decomposition.shape h)
  have m := Decomposition.mk.inj h
  obtain rfl : f = g := ((R).lower f).symm.trans
    ((congrArg (R).toLower (eq_of_heq m.2.1)).trans ((R).lower g))
  let e := Reduction.restricted J X
  obtain rfl : b = c := (e.left b).symm.trans ((congrArg e.inv.app (eq_of_heq m.2.2)).trans (e.left c))
  rfl

theorem lift_surjective : Function.Surjective (lift (X := X) (x := x) (a := a)) := by
  rintro ⟨y,f,b,h,v⟩
  obtain ⟨z,rfl⟩ := lower_shape b h
  let e := Reduction.restricted J X
  obtain ⟨c,rfl⟩ : ∃ c : X.obj z, e.to.app c = b := ⟨e.inv.app b,e.right b⟩
  obtain ⟨g,rfl⟩ : ∃ g : (theta n).hom ((R).r.obj x) z, (R).toHigher (x := x) g = f :=
    ⟨(R).toLower f,(R).higher f⟩
  exact ⟨⟨z,g,c,(label c).mp h,(read g c).symm.trans v⟩,rfl⟩

end Projected
end Dimension
end
end WeakUnits.Theta
