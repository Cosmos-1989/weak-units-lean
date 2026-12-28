module
public import Geometry.StrictSpanTheorem

@[expose] public section

/-! # Comparison of the entire diagrams under ordinary and higher localization -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

open Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Labelled Sides)
open Cells Cells.Native

open Cells.Algebraic (source recDiagram)
open Categories (Base)

variable {Y : J ⥤ Pure}

open Ordinary (Relative RelFun)
open Rewriting.Construction.Tower.Replacement (withHoms)

open Categories (weak)
open WeakUnits.Geometry.Localization (original marked exact_cells)
open WeakUnits.Geometry.Localization.ByCylinders (value realize detect)
open scoped WeakUnits.Geometry.Localization.Intrinsic
open SimplicialHo (Related)
variable {A : Fin 2 → J ⥤ Base cellSource}

theorem StrictSpan.inverted {D : Type*} [Category* D] (h : StrictSpan A)
    {F : Base cellSource ⥤ D} (v : (weak cellSource).IsInvertedBy F) :
    Nonempty (A 0 ⋙ F ≅ A 1 ⋙ F) :=
  (strict_iff.mp h).inverted v

theorem StrictSpan.related (h : StrictSpan A) {X : SSet.{1}} [X.Quasicategory]
    {i : original cellSource ⟶ X} (v : Joyal.Marked.Inverts (marked cellSource) i) :
    Related (diagramMap (A 0) ≫ i) (diagramMap (A 1) ≫ i) :=
  (strict_iff.mp h).related v

theorem StrictSpan.localized (h : StrictSpan A) {X : SSet.{1}} {i : original cellSource ⟶ X}
    (v : Joyal.Marked.IsLocalization (marked cellSource) i) :
    Related (diagramMap (A 0) ≫ i) (diagramMap (A 1) ≫ i) :=
  let _ := v.target
  h.related v.arrows

theorem StrictSpan.ordinary (h : StrictSpan A) :
    Nonempty (A 0 ⋙ Categories.includeWords cellSource ≅ A 1 ⋙ Categories.includeWords cellSource) :=
  h.inverted (fun {_ _} f w => ((exact_cells 4).words f).mp w)

end
end WeakUnits.Geometry.Sites.Diagrams
