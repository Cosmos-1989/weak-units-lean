module
public import Geometry.StrictTwoEndpointTest

@[expose] public section

/-! # A DK test on just the components of maps to the source and target realizations -/
namespace WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels pointwise SinglePath Fibrant)
open Sites.Presented (topTheta completeTheta presheaves basic_iff fibrantDiagrams)
open scoped WeakUnits.Geometry.Sites.Presented
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells.DefinitionSeven (source toCellular fromCellular choose)
open scoped WeakUnits.Geometry.Localization.Wreath
open Joyal.Marked (IsLocalization)
open Theta (theta)
variable {n : ℕ}
open Sites.Presented (TwoTests)
open Sites (pre)
variable {X Y : Shape} {U V : source.Obj}

theorem on_eligible (f : X ⟶ Y) (a : Eligible X) (b : Eligible Y) :
    pointwise _ f ↔ (representative.map f).property.DwyerKan := by
  let Q := fibrantDiagrams (theta 4)
  have := Sites.Recognition.three Q
  have x := (basic_iff _).mpr ((unit_iff X).mpr a)
  have y := (basic_iff _).mpr ((unit_iff Y).mpr b)
  rw [← tested_dk]
  refine ⟨P.inverts_pointwise _,fun h => (basic_iff _).mp
    (Q.tested.of_postcomp f (P.unit.app Y) y ?_)⟩
  change Q.tested ((𝟭 Shape).map f ≫ P.unit.app Y)
  rw [P.unit.naturality]
  exact Q.tested.comp_mem _ _ x ((basic_iff _).mpr ((P.detect _).mp h))

abbrev R (U : source.Obj) : Shape := realize.obj U
abbrev arrow (f : source.Hom U V) : R U ⟶ R V := realize.map f

theorem detects_realization (f : source.Hom U V) :
    pointwise _ (arrow f) ↔ f.property.DwyerKan :=
  (Wreath.detects_presentation 4 (Cells.DefinitionSeven.realize.map f)).trans
    (Cells.DefinitionSeven.detects.1 f)

theorem dk_endpoints (f : source.Hom U V) :
    f.property.DwyerKan ↔
      Function.Surjective (SSet.mapπ₀ (pre (arrow f) (R U))) ∧
      Function.Injective (SSet.mapπ₀ (pre (arrow f) (R V))) := by
  have u : P.models (R U) := (send.obj U).property
  have v : P.models (R V) := (send.obj V).property
  have h (T : Shape) : P.tested (𝟙 T) :=
    (P.test_iff _).mpr (by rw [P.realize.map_id]; infer_instance)
  have s : SinglePath (arrow f ≫ 𝟙 _) (𝟙 _ ≫ arrow f) := by
    apply SinglePath.of_component (P.agrees.fibrant v)
    rw [Category.id_comp,Category.comp_id]
  rw [← detects_realization,← P.on_models _ u v]
  exact (P.diagonal_criterion (arrow f) _ _ _ (h _) (h _) u v s).1

end
end WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
