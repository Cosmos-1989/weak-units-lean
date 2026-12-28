module
public import Geometry.CylinderLocalization

@[expose] public section

/-! # Corollary 15.2 through the actual marked realization and the same grid -/

namespace WeakUnits.Geometry.Localization.ByCylinders
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses)
open Rezk.Kan hiding pre post
open Cells.Native
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Multi.Global
open Sites.Presented (allTheta thetaInclusion)
open Multi.Global (allComplete gridInclusion)
open Sites.MarkedCompletion.GlobularCylinder
open Joyal.Marked (IsLocalization)
variable {n : ℕ} {Y : SSet.{1}}

abbrev toTamsamani := grid.follow (Multi.D 4)
abbrev ofTamsamani := (Multi.Global.forward 4).follow fromGrid

/-- Each map into the common model is the factorization of the specified
presheaf construction through the full subcategory. -/
theorem common {u : original (allComplete 4) ⟶ Y}
    (h : IsLocalization (marked (allComplete 4)) u) :
    ∃ (c : original (CellModel.source 4) ⟶ gridTarget u)
      (t : original (Multi.tamsamani 4) ⟶ gridTarget u),
      c ≫ forgetProperty u (gridCondition 4) = originalMap gridAmbient ≫ u ∧
      t ≫ forgetProperty u (gridCondition 4) = originalMap (tamsamaniGrid 4) ≫ u ∧
      OverTarget toTamsamani ofTamsamani c t := by
  obtain ⟨c,⟨a,v⟩,_⟩ := over_grid.localizes h
  obtain ⟨t,⟨b,w⟩,_⟩ := (proposition_15_1_target 4).localizes h
  refine ⟨c,t,v,w,a,b,?_,?_⟩
  · exact common_triangle (A := grid) (I := gridInclusion 4)
      (Multi.Global.proposition_15_1 4) h v w
  exact common_triangle (A := Multi.Global.forward 4) (I := gridInclusion 4)
    grid_comparison h w v

theorem compare_tamsamani : Comparison toTamsamani ofTamsamani :=
  compared (Strings.both ((grid_inverse.comp (Multi.Global.reverse 4)).localize_both
    CellModel.cell_laws (Multi.tamsamani_laws 4) CellModel.cell_ids (Multi.tamsamani_ids 4)))

theorem corollary_15_2 :
    Independent toTamsamani ofTamsamani ∧ Categories.Pair toTamsamani ofTamsamani :=
  ⟨compare_tamsamani.in_models, compare_tamsamani.diagrams.localized.ordinary⟩

end
end WeakUnits.Geometry.Localization.ByCylinders
