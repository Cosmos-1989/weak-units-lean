module
public import Geometry.LowerKanSegal

@[expose] public section

/-! # Full faithfulness of right extension and the recovered lower diagram -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {F G : Full C} {T U : Full D} {K L : SSet.{0}}
  {i : Theta.Fun D C}
variable {n : ℕ}

theorem invertible_counit (h : Theta.FullyFaithful i) (T : Full D) :
    IsIso (counit i T) := by
  let : (functor i).Full :=
    ⟨fun {_ _} f => h.full f⟩
  let : (functor i).Faithful := ⟨fun {_ _} => h.faithful⟩
  exact ((res i).isPointwiseRightKanExtensionRanCounit T).isIso_hom

def recovered (h : Theta.FullyFaithful i) (T : Full D) :
    res i ⋙ (ran i).obj T ≅ T :=
  letI := invertible_counit h T
  asIso (counit i T)

def fullyFaithful (h : Theta.FullyFaithful i) : (ran i).FullyFaithful := by
  let adj := (res i).ranAdjunction SSet.{0}
  letI : IsIso adj.counit := by
    have (T : Full D) : IsIso (adj.counit.app T) := invertible_counit h T
    exact NatIso.isIso_of_isIso_app _
  exact adj.fullyFaithfulROfIsIsoCounit

theorem restricted_unit (h : Theta.FullyFaithful i) (F : Full C) :
    (res i).whiskerLeft (unit i F) = (recovered h (res i ⋙ F)).inv := by
  apply (cancel_mono (recovered h (res i ⋙ F)).hom).mp
  rw [Iso.inv_hom_id]
  exact Functor.ranCounit_app_whiskerLeft_ranAdjunction_unit_app _ _

theorem right_identifies (h : Theta.FullyFaithful i) (T : Full D) :
    IsIso (unit i ((ran i).obj T)) := by
  let adj := (res i).ranAdjunction SSet.{0}
  let := (fullyFaithful h).full
  let := (fullyFaithful h).faithful
  change IsIso (adj.unit.app ((ran i).obj T))
  infer_instance

end
end WeakUnits.Geometry.Sites.Skeleton
