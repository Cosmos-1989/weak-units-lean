module
public import WeakUnits.RepresentableTests
public import WeakUnits.DimensionPreserving
public import WeakUnits.Total

@[expose] public section

/-! # Strict functors between shapes and preservation of the total composite -/
namespace WeakUnits.StrictTower.Description
open Theta Theta.Site Theta.Collapse
noncomputable section
variable {V : Cartesian} {n : Nat} (D : Description V n) {A B : V.Obj} {x y z : (theta n).Obj}

abbrev Principal (A : V.Obj) := V.Hom (D.shape (topGlobe n).obj) A

/-- The canonical strict functor picking out the composite of the whole shape. -/
def principal (x : (theta n).Obj) : D.Principal (D.shape x) :=
  D.on ((topGlobe n).arrow x)

/-- The full embedding gives a canonical decoding on every hom set. -/
def decode (f : V.Hom (D.shape x) (D.shape y)) : (theta n).hom x y :=
  (D.represented y).inv.app f

theorem on_decode (f : V.Hom (D.shape x) (D.shape y)) : D.on (D.decode f) = f :=
  (D.represented_on _).symm.trans ((D.represented y).right f)

theorem decode_on (f : (theta n).hom x y) : D.decode (D.on f) = f :=
  D.on_faithful (D.on_decode _)

theorem on_mul (f : (theta n).hom x y) (g : (theta n).hom y z) :
    D.on ((theta n).mul f g) = V.mul (D.on f) (D.on g) := D.tests.comp f g

theorem on_id (x : (theta n).Obj) : D.on ((theta n).unit x) = V.one (D.shape x) :=
  D.tests.ident x

theorem decode_mul (f : V.Hom (D.shape x) (D.shape y)) (g : V.Hom (D.shape y) (D.shape z)) :
    D.decode (V.mul f g) = (theta n).mul (D.decode f) (D.decode g) := by
  apply D.on_faithful
  rw [D.on_decode,D.on_mul,D.on_decode,D.on_decode]

theorem decode_id (x : (theta n).Obj) : D.decode (V.one (D.shape x)) = (theta n).unit x := by
  apply D.on_faithful
  rw [D.on_decode,D.on_id]

theorem active_iff_total (f : (theta n).hom x y) :
    (Support.thetaSystem n).active f ↔
      (theta n).mul ((topGlobe n).arrow x) f = (topGlobe n).arrow y := by
  let S := Support.thetaSystem n
  refine ⟨top_comp n,fun e => ?_⟩
  apply (S.active_iff f).mpr
  have h := (S.pre_active ((topGlobe n).active x) f).1
  rw [← h,e]
  exact (S.active_iff _).mp ((topGlobe n).active y)

theorem active_iff_principal (f : (theta n).hom x y) :
    (Support.thetaSystem n).active f ↔
      V.mul (D.principal x) (D.on f) = D.principal y := by
  unfold principal
  rw [← D.on_mul,active_iff_total]
  exact ⟨congrArg D.on,D.on_faithful⟩

theorem decoded_active (f : V.Hom (D.shape x) (D.shape y)) :
    (Support.thetaSystem n).active (D.decode f) ↔
      V.mul (D.principal x) f = D.principal y := by
  rw [D.active_iff_principal,D.on_decode]

end
end WeakUnits.StrictTower.Description
