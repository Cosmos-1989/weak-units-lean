module
public import WeakUnits.StrictRoofTheorem
public import Geometry.SourceIsomorphismSpans

@[expose] public section

/-! # Strict representatives of arbitrary morphism classes in a chosen localization -/
namespace WeakUnits.Geometry.Localization.RecursiveSource
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open Theta.Direct (spaces space_laws space_ids)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels pointwise SinglePath)
open Sites.Presented (thetaInclusion truncateTheta weakTheta thetaImage allTheta)
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells.DefinitionSeven (source toCellular fromCellular choose)
open scoped WeakUnits.Geometry.Localization.Wreath
open Wreath (present extract presentation)
open Joyal.Marked (IsLocalization)
open Joyal.Image (Linked)
open Sites.Presented (completeTheta)
open Ordinary (CommonObject)
open Sites.Presented (topTheta)
open Theta.Indexed (CoversAll)
open Ordinary (UnitArrow)
variable {A B C : source.Obj}
open Cells.DefinitionSeven (Roof dk_of_cover)
variable {X : SSet.{1}} {i : original source ⟶ X}

/-- Apply the canonical comparison, retaining the endpoints on the nose. -/
def evaluate (m : IsLocalization (marked source) i) (r : Roof A B) :
    (chosenHo i).obj ⟨A⟩ ⟶ (chosenHo i).obj ⟨B⟩ :=
  (chosenWords m).map (X := (includeWords source).obj ⟨A⟩)
    (Y := (includeWords source).obj ⟨B⟩) r.value

theorem evaluate_comm (m : IsLocalization (marked source) i) (r : Roof A B) :
    (chosenHo i).map (X := ⟨r.src⟩) (Y := ⟨A⟩) r.left ≫ evaluate m r =
      (chosenHo i).map (X := ⟨r.src⟩) (Y := ⟨B⟩) r.right := by
  let u := (includeWords source).map (X := ⟨r.src⟩) (Y := ⟨A⟩) r.left
  let v : (⟨A⟩ : Words source) ⟶ ⟨B⟩ := r.value
  exact ((chosenWords m).map_comp u v).symm.trans
    (congrArg ((chosenWords m).map (X := (includeWords source).obj ⟨r.src⟩)
      (Y := (includeWords source).obj ⟨B⟩)) r.comm)

theorem evaluate_surjective (m : IsLocalization (marked source) i) (A B : source.Obj) :
    Function.Surjective (evaluate (A := A) (B := B) m) := by
  let _ := chosen_equivalence m
  intro x
  obtain ⟨r,h⟩ := Roof.surjective A B (Targets.word m x)
  exact ⟨r,(congrArg ((chosenWords m).map (X := (includeWords source).obj ⟨A⟩)
    (Y := (includeWords source).obj ⟨B⟩)) h).trans
      ((chosenWords m).map_preimage (X := (includeWords source).obj ⟨A⟩)
        (Y := (includeWords source).obj ⟨B⟩) x)⟩

theorem evaluate_equal (m : IsLocalization (marked source) i) (r s : Roof A B) :
    evaluate m r = evaluate m s ↔ r.PathTest s (Roof.label B) := by
  let _ := chosen_equivalence m
  rw [← Roof.path_test]
  let k := (chosenWords m).map (X := (includeWords source).obj ⟨A⟩)
    (Y := (includeWords source).obj ⟨B⟩)
  exact ⟨fun h => (chosenWords m).map_injective (X := (includeWords source).obj ⟨A⟩)
    (Y := (includeWords source).obj ⟨B⟩) h,congrArg k⟩

end
end WeakUnits.Geometry.Localization.RecursiveSource
