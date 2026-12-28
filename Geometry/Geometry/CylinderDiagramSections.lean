module
public import Geometry.CylinderDiagramPaths

@[expose] public section

/-! # Representatives of diagrams unique up to one strict natural span -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

open Cells Cells.Native
open Categories (Base weak)
open Ordinary (Relative RelFun SingleRefinement DiagramInverses)
variable {C D : Relative.{1,0}}

open WeakUnits.Geometry.Localization.ByCylinders
open scoped WeakUnits.Geometry.Localization.Intrinsic
variable {A : Fin 2 → J ⥤ Base cellSource}

theorem diagram_representative
    {F : RelFun cellSource D} {G : RelFun D cellSource} (e : DiagramInverses F G)
    (X : J ⥤ Base D) :
    Linked X ((X ⋙ Categories.functor G.toFun) ⋙ Categories.functor F.toFun) ∧
    ∀ B : J ⥤ Base cellSource, Linked X (B ⋙ Categories.functor F.toFun) ↔
      StrictSpan ![B,X ⋙ Categories.functor G.toFun] := by
  obtain ⟨a,b⟩ := chosen_representative CellModel.single_refinement e X
  exact ⟨a,fun B => (b B).trans strict_iff.symm⟩

abbrev selected (X : J ⥤ Base (thetaModels 4)) :=
  X ⋙ Categories.functor WeakUnits.Geometry.Localization.ByCylinders.choose.toFun

theorem selected_diagram (X : J ⥤ Base (thetaModels 4)) :
    Linked X (cylinders (selected X)) ∧ ∀ B : J ⥤ Base cellSource,
      Linked X (cylinders B) ↔ StrictSpan ![B,selected X] :=
  diagram_representative theta_inverse X

theorem selected_grid (X : J ⥤ Base (Multi.complete 4)) :
    Linked X (onGrid (X ⋙ Categories.functor fromGrid.toFun)) ∧ ∀ B : J ⥤ Base cellSource,
      Linked X (onGrid B) ↔ StrictSpan ![B,X ⋙ Categories.functor fromGrid.toFun] :=
  diagram_representative grid_inverse X

theorem selected_sets (X : J ⥤ Base (Multi.tamsamani 4)) :
    Linked X (onSets (X ⋙ Categories.functor ofTamsamani.toFun)) ∧ ∀ B : J ⥤ Base cellSource,
      Linked X (onSets B) ↔ StrictSpan ![B,X ⋙ Categories.functor ofTamsamani.toFun] :=
  diagram_representative (F := toTamsamani) (G := ofTamsamani)
    (grid_inverse.comp (Multi.Global.reverse 4)) X

theorem section_span (B : J ⥤ Base cellSource) :
    StrictSpan ![B,selected (cylinders B)] :=
  ((selected_diagram (cylinders B)).2 B).mp (.refl _)

open WeakUnits.Geometry.Localization (original marked)
theorem section_localized (B : J ⥤ Base cellSource)
    {X : SSet.{1}} {i : original cellSource ⟶ X}
    (v : Joyal.Marked.IsLocalization (marked cellSource) i) :
    SimplicialHo.Related (diagramMap B ≫ i)
      (diagramMap (selected (cylinders B)) ≫ i) :=
  (section_span B).localized v

end
end WeakUnits.Geometry.Sites.Diagrams
