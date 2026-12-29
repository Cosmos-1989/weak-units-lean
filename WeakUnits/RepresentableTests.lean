module
public import WeakUnits.YonedaDescription

@[expose] public section

/-! # Shapes are full and faithful and their nerves represent evaluation -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

namespace Description
variable (D : Description V n)

def represented (x : (theta n).Obj) : SetIso (yo x) (D.tests.nerve (D.shape x)) :=
  (D.display x).trans (D.comparison _).symm

theorem represented_on (f : (theta n).hom x y) :
    (D.represented y).to.app f = D.on f :=
  congrArg D.factor ((D.display y).to.yoneda f).symm

theorem on_faithful {u v : (theta n).hom x y} (h : D.on u = D.on v) : u = v := by
  let e := D.represented y
  exact (e.left u).symm.trans ((congrArg e.inv.app
    ((D.represented_on u).trans (h.trans (D.represented_on v).symm))).trans (e.left v))

theorem on_full (a : V.Hom (D.shape x) (D.shape y)) : ∃ u, D.on u = a :=
  ⟨(D.represented y).inv.app a,
    (D.represented_on _).symm.trans ((D.represented y).right a)⟩

/-- The theta category in degree zero is the point. -/
def discrete : Description sets 0 where
  view X := { obj := fun _ => X, res := fun _ => id, ident := fun _ => rfl,
              comp := fun _ _ _ => rfl }
  map f := ⟨f,fun _ _ => rfl⟩
  ident _ := rfl
  comp _ _ _ := rfl
  faithful := by
    intro X Y f g h
    have e := congrArg (@NatMap.app _ _ _) h
    exact congrFun e (theta 0).pt
  full := by
    intro X Y p
    exact ⟨fun a => p.app (x := (theta 0).pt) a,NatMap.ext fun _ => rfl⟩
  strict X := (PresentationByCategory.zero _).strict
  presents := by
    intro K _
    refine ⟨K.obj (theta 0).pt,⟨⟨⟨fun a => a,?_⟩,⟨fun a => a,?_⟩,fun _ => rfl,fun _ => rfl⟩⟩⟩
    · intro x y f a
      exact K.ident a
    · intro x y f a
      exact (K.ident a).symm

end Description
end
end WeakUnits.StrictTower
