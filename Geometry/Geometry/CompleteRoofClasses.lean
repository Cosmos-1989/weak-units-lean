module
public import Geometry.FullImageOfRoofs

@[expose] public section

/-! # Fullness and the pure path test in arbitrary localizations of all complete models -/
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
variable {Y : SSet.{1}} {j : original (allTheta 4) ⟶ Y}

def realizeRoof (n : IsLocalization (marked (allTheta 4)) j) (r : Roof A B) :
    (after j).obj ⟨A⟩ ⟶ (after j).obj ⟨B⟩ :=
  (toComplete n).map (X := ⟨A⟩) (Y := ⟨B⟩) r.value

theorem realize_comm (n : IsLocalization (marked (allTheta 4)) j) (r : Roof A B) :
    (after j).map (X := ⟨r.src⟩) (Y := ⟨A⟩) r.left ≫ realizeRoof n r =
      (after j).map (X := ⟨r.src⟩) (Y := ⟨B⟩) r.right := by
  let u := (includeWords source).map (X := ⟨r.src⟩) (Y := ⟨A⟩) r.left
  let v : (⟨A⟩ : Words source) ⟶ ⟨B⟩ := r.value
  exact ((toComplete n).map_comp u v).symm.trans
    (congrArg ((toComplete n).map (X := ⟨r.src⟩) (Y := ⟨B⟩)) r.comm)

theorem realize_equal (n : IsLocalization (marked (allTheta 4)) j) (r s : Roof A B) :
    realizeRoof n r = realizeRoof n s ↔ r.PathTest s (Roof.label B) := by
  have := (fully_faithful_on_words n).2
  rw [← Roof.path_test]
  let g : source.loc.Hom A B → ((after j).obj ⟨A⟩ ⟶ (after j).obj ⟨B⟩) :=
    (toComplete n).map (X := ⟨A⟩) (Y := ⟨B⟩)
  have k : Function.Injective g := (toComplete n).map_injective (X := ⟨A⟩) (Y := ⟨B⟩)
  exact k.eq_iff

private theorem full_roofs {V : Type*} [Category V] (F : Words source ⥤ V) [F.Full]
    (A B : source.Obj) :
    Function.Surjective (fun r : Roof A B => F.map (X := ⟨A⟩) (Y := ⟨B⟩) r.value) := by
  intro z
  obtain ⟨x,e⟩ := F.map_surjective (X := ⟨A⟩) (Y := ⟨B⟩) z
  obtain ⟨r,h⟩ := Roof.surjective A B x
  exact ⟨r,(congrArg (F.map (X := ⟨A⟩) (Y := ⟨B⟩)) h).trans e⟩

theorem realize_surjective (n : IsLocalization (marked (allTheta 4)) j) (A B : source.Obj) :
    Function.Surjective (realizeRoof (A := A) (B := B) n) := by
  have := (fully_faithful_on_words n).1
  exact full_roofs (toComplete n) A B

end
end WeakUnits.Geometry.Localization.RecursiveSource
