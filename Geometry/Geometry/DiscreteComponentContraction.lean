module
public import Geometry.DiscreteComponentHomeo
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

/-! # A homotopy equivalence from a discrete space has contractible components -/
namespace WeakUnits.Geometry.Based
open scoped Topology Topology.Homotopy unitInterval
noncomputable section

namespace Discrete
variable {A D : Type*} [TopologicalSpace A] [TopologicalSpace D] [DiscreteTopology D]
  (E : ContinuousMap.HomotopyEquiv D A)

include E in
theorem contractible (x : A) : ContractibleSpace (pathComponent x) := by
  rw [component E]
  obtain ⟨H⟩ := E.right_inv
  have h (u : I) (z : A) : E.invFun (H (u,z)) = E.invFun z := by
    exact (E.invFun.continuous.comp (track H z).continuous).isConst_of_preconnectedSpace u 1 |>.trans
      (congrArg E.invFun (track H z).target)
  let c : E.invFun ⁻¹' {E.invFun x} := ⟨_,section_eq E (E.invFun x)⟩
  let b : ContinuousMap.Homotopy (ContinuousMap.const _ c)
      (ContinuousMap.id (E.invFun ⁻¹' {E.invFun x})) := {
    toFun := fun a => ⟨H (a.1,a.2.val),(h a.1 a.2.val).trans a.2.property⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext ((H.map_zero_left z.val).trans
      (congrArg E.toFun z.property))
    map_one_left := fun z => Subtype.ext (H.map_one_left z.val) }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨c,⟨b.symm⟩⟩

end Discrete
end
end WeakUnits.Geometry.Based
