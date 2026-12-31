module
public import Geometry.RawDiagramPaths

@[expose] public section

/-! # Comparing an arbitrary input with a prescribed strict diagram in the model category -/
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
open Sites.Presented (Projects)
open Wreath.Resolution (Lifts theta_families family_iff)
open Ordinary (Change)
open Sites.Diagrams (WeakSpan WeakLeg Linked to_changes from_changes)
variable {J : Type} [Category.{0} J]
abbrev localized (A : J ⥤ Shape) : J ⥤ Base (thetaModels 4) :=
  (A ⋙ includeRaw) ⋙ Categories.functor P.localize.toFun

abbrev realizedModels (B : J ⥤ Base source) : J ⥤ Base (thetaModels 4) :=
  B ⋙ Categories.functor send.toFun

theorem to_localized (B : J ⥤ Base source) :
    WeakLeg (realizedModels B) (localized (B ⋙ display)) := by
  let t : realizedModels B ⟶ localized (B ⋙ display) :=
    { app := fun j => ObjectProperty.homMk (P.unit.app ((B ⋙ display).obj j))
      naturality := fun _ _ f => ObjectProperty.hom_ext _ (P.unit.naturality ((B ⋙ display).map f)) }
  exact ⟨t, fun j => P.unit_weak (send.obj (B.obj j).val).property⟩

theorem Joined.models {A : J ⥤ Shape} {B : J ⥤ Base source}
    (h : Joined A (B ⋙ display)) :
    Linked (localized A) (realizedModels B) :=
  .trans _ _ _ (Linked.post h P.localize) (.symm _ _ (.rel _ _ (to_localized B)))

theorem Joined.common {B C : J ⥤ Base source}
    (h : Joined (B ⋙ display) (C ⋙ display)) :
    WeakSpan ![B,C] :=
  (Sites.Diagrams.span_iff_target Cells.DefinitionSeven.refinement inverse_models).mpr
    (.trans _ _ _ (.rel _ _ (to_localized B)) h.models)

end
end WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
