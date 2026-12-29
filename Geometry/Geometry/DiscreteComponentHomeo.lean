module
public import Geometry.ComponentAction

@[expose] public section

/-! # A discrete homotopy model determines the quotient topology of components -/
namespace WeakUnits.Geometry.Based
open scoped Topology Topology.Homotopy unitInterval
noncomputable section

namespace Discrete
variable {A D : Type*} [TopologicalSpace A] [TopologicalSpace D] [DiscreteTopology D]
  (E : ContinuousMap.HomotopyEquiv D A)

theorem unique {x y : D} (h : Joined x y) : x = y := by
  obtain ⟨l⟩ := h
  simpa only [l.source,l.target] using l.continuous.isConst_of_preconnectedSpace 0 1

theorem section_eq (x : D) : E.invFun (E.toFun x) = x := by
  obtain ⟨H⟩ := E.left_inv
  exact unique ⟨track H x⟩

def classes : ZerothHomotopy A ≃ₜ D where
  toFun := ZerothHomotopy.lift E.invFun
    (fun _ _ l => unique ⟨l.map E.invFun.continuous⟩)
  invFun d := .mk (E.toFun d)
  left_inv a := by
    obtain ⟨z,rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨H⟩ := E.right_inv
    exact ZerothHomotopy.sound (track H z)
  right_inv := section_eq E
  continuous_toFun := ZerothHomotopy.isQuotientMap_mk.continuous_iff.mpr E.invFun.continuous
  continuous_invFun := continuous_of_discreteTopology

theorem component (x : A) : pathComponent x = E.invFun ⁻¹' {E.invFun x} := by
  ext y
  rw [mem_pathComponent_iff]
  refine ⟨fun p => unique (p.symm.map E.invFun.continuous),fun e => ?_⟩
  exact Quotient.exact ((classes E).injective (show classes E (.mk x) = classes E (.mk y)
    from Eq.symm e))

end Discrete
end
end WeakUnits.Geometry.Based
