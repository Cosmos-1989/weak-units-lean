module
public import Geometry.PresheafRealizationImage
public import Geometry.CompleteSmallFamilies

@[expose] public section

/-! # A single objectwise weak map from a possibly nonfibrant presheaf to a strict realization -/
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
open Sites.MarkedCompletion.Families (pointwise_comp)
variable (X : Sites.Full (theta 4))

abbrev object (X : Sites.Full (theta 4)) := realize.obj (representative.obj X)

def Represents (X : Sites.Full (theta 4)) : Prop :=
  ∃ (U : source.Obj) (f : X ⟶ (realize.obj U : Sites.Full (theta 4))), pointwise _ f

theorem realizes {U : source.Obj} (f : X ⟶ (realize.obj U : Sites.Full (theta 4)))
    (w : pointwise _ f) : Eligible X :=
  ⟨_,f,w,(criterion _).mpr (send.obj U).property⟩

theorem chosen :
    ∃ f : X ⟶ (object X : Sites.Full (theta 4)), Eligible X ↔ pointwise _ f := by
  obtain ⟨p,q,h,_⟩ := natural_models
  let a := (topTheta 4).unit.app X
  let T := (topTheta 4).localize.obj X
  exact ⟨a ≫ q T,fun g => pointwise_comp ((unit_iff X).mpr g) (h T).2.1,
    realizes X (U := representative.obj X) _⟩

theorem theorem_1_1 : Represents X ↔ Eligible X := by
  refine ⟨?_,fun h => ?_⟩
  · rintro ⟨U,f,w⟩
    exact realizes X f w
  obtain ⟨f,e⟩ := chosen X
  exact ⟨representative.obj X,f,e.mp h⟩

theorem all_models :
    Represents X ↔ ∀ (Y : Sites.Full (theta 4)) (f : X ⟶ Y), pointwise _ f →
      Fibrant Y → Sites.RezkTests.Model Y ∧ Sites.Skeleton.freeTest Y :=
  (theorem_1_1 X).trans (by_any X)

end
end WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
