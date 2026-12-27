module
public import Geometry.GroupEquivalence

@[expose] public section

/-! # The induced homeomorphism of path-component spaces -/

namespace WeakUnits.Geometry.Based
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {N : Type*}

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}
variable {Z : Type*} [TopologicalSpace Z]

open ZerothHomotopy

def components (f : C(X,Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f x))
    (fun _ _ p => ZerothHomotopy.sound (p.map f.continuous))

@[simp] theorem components_mk (f : C(X,Y)) (x : X) :
    components f (.mk x) = .mk (f x) := rfl

theorem continuous_components (f : C(X,Y)) : Continuous (components f) :=
  ZerothHomotopy.isQuotientMap_mk.continuous_iff.mpr
    (ZerothHomotopy.isQuotientMap_mk.continuous.comp f.continuous)

theorem back (f : C(X,Y)) (g : C(Y,X)) (h : (g.comp f).Homotopic (ContinuousMap.id X)) :
    Function.LeftInverse (components g) (components f) := by
  obtain ⟨H⟩ := h
  intro a
  obtain ⟨x,rfl⟩ := mk_surjective a
  exact ZerothHomotopy.sound (track H x)

/-- This also covers empty spaces and requires no local connectivity. -/
def componentIso (E : ContinuousMap.HomotopyEquiv X Y) :
    ZerothHomotopy X ≃ₜ ZerothHomotopy Y where
  toFun := components E.toFun
  invFun := components E.invFun
  left_inv := back _ _ E.left_inv
  right_inv := back _ _ E.right_inv
  continuous_toFun := continuous_components _
  continuous_invFun := continuous_components _

end
end WeakUnits.Geometry.Based
