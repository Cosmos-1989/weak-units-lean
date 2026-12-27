module
public import WeakUnits.BinaryCollapses

@[expose] public section

/-! # The two inputs and composite under either vertical degeneracy -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Binary
open Pasting.Arc (atEnd Joins Rel)
open Collapse.Wreath

variable {i : Fin 2} {C : IndexShape} {X : Pre (theta 2)} {Y : Pre (siteCat 2)}
    {m : Nat} {a b : (siteCat 2).Obj}

abbrev verticalPort (j : Fin 2) := (port (1 : Fin 2) j).val
abbrev verticalTotal := product (1 : Fin 2)
abbrev straight : (siteCat 2).hom (peak 2) (place globe) := (siteCat 2).unit (peak 2)

abbrev mid (j : Fin 2) : (theta 1).hom (shape 1 0) (topGlobe 1).obj :=
  includeArrow base (triangle 0 j.val 1 (Nat.zero_le _) (Nat.le_of_lt_succ j.isLt)
    (Nat.le_refl _))

theorem port_up (j : Fin 2) : (verticalPort j).val = up (input 1 0 j) :=
  single _

theorem total_up : verticalTotal.val = up ((topGlobe 1).arrow (shape 1 0)) := by
  refine Hom.ext (arrow_ext rfl rfl) ?_
  intro a b _ _
  rfl

theorem keep_total (j) : (merge j).Kept verticalTotal straight := by
  change mul verticalTotal.val (up (mid j)) = Theta.unit _
  erw [total_up,up_mul]
  exact (congrArg up (show (theta 1).mul ((topGlobe 1).arrow (shape 1 0)) (mid j) =
    (theta 1).unit _ from horizontal_ext (arrow_ext rfl rfl))).trans (up_unit _)

theorem keep_port {j k : Fin 2} (p : k ≠ j) : (merge j).Kept (verticalPort k) straight := by
  change mul (verticalPort k).val (up (mid j)) = Theta.unit _
  erw [port_up,up_mul]
  suffices t : (theta 1).mul (input 1 0 k) (mid j) = (theta 1).unit _ from
    (congrArg up t).trans (up_unit _)
  rcases (show j = 0 ∧ k = 1 ∨ j = 1 ∧ k = 0 from by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals exact horizontal_ext (arrow_ext rfl rfl)

theorem drop_port (j : Fin 2) : (merge j).Dropped (verticalPort j) := by
  refine ⟨up (vertex (topGlobe 1).obj j.val (Nat.le_of_lt_succ j.isLt)),?_⟩
  change mul (verticalPort j).val (up (mid j)) =
    mul (up ((theta 1).last (topGlobe 1).obj)) (up _)
  erw [port_up,up_mul,up_mul]
  apply congrArg up
  rcases (show j = 0 ∨ j = 1 from by omega) with rfl|rfl
  all_goals exact horizontal_ext (arrow_ext rfl rfl)

end Binary

end
end WeakUnits.Theta.Positive.PureSite
