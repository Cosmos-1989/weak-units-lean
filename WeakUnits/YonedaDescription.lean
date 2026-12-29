module
public import WeakUnits.RepresentingShapes

@[expose] public section

/-! # The canonical dense nerve of a description -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

namespace Description
variable (D : Description V n)

def comparison (X : V.Obj) : SetIso (D.tests.nerve X) (D.view X) where
  to := ⟨fun a => D.read a,fun f a => D.read_pre f a⟩
  inv := ⟨fun a => D.factor a,fun f a => D.read_inj (by
    change D.read (D.factor _) = D.read (V.mul (D.on f) (D.factor a))
    rw [D.read_factor, D.read_pre, D.read_factor])⟩
  left a := D.factor_read a
  right a := D.read_factor a

def translate (q : NatMap (D.tests.nerve X) (D.tests.nerve Y)) : NatMap (D.view X) (D.view Y) :=
  ((D.comparison X).inv.seq q).seq (D.comparison Y).to

theorem translate_map (f : V.Hom X Y) : D.translate (D.tests.map f) = D.map f := by
  apply NatMap.ext
  intro x a
  change D.read (V.mul (D.factor a) f) = _
  rw [D.read_post, D.read_factor]

theorem translate_injective {p q : NatMap (D.tests.nerve X) (D.tests.nerve Y)}
    (h : D.translate p = D.translate q) : p = q := by
  apply NatMap.ext
  intro x a
  have e := congrArg (fun r : NatMap (D.view X) (D.view Y) => r.app (D.read a)) h
  change D.read (p.app (D.factor (D.read a))) = D.read (q.app (D.factor (D.read a))) at e
  exact (congrArg p.app (D.factor_read a)).symm.trans
    ((D.read_inj e).trans (congrArg q.app (D.factor_read a)))

theorem dense : D.tests.Dense where
  faithful := fun {X Y f g} h => D.faithful
    ((D.translate_map f).symm.trans ((congrArg D.translate h).trans (D.translate_map g)))
  full := by
    intro X Y p
    obtain ⟨f,h⟩ := D.full (D.translate p)
    exact ⟨f,D.translate_injective ((D.translate_map f).trans h)⟩
  strict X x := (D.strict X x).transfer (D.comparison X).symm
  presents K h := by
    obtain ⟨X,⟨e⟩⟩ := D.presents K h
    exact ⟨X,⟨e.trans (D.comparison X).symm⟩⟩

end Description
end
end WeakUnits.StrictTower
