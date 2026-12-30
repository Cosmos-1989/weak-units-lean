module
public import Geometry.SelectedComparisonMap

@[expose] public section

/-! # Recovering the original labelled span with the prescribed cells -/
namespace WeakUnits.Geometry.Sites.Skeleton.Selection.Recursive
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open StrictTower.Globes.Boundary (Realized)
open Rewriting.Construction (Representative)
open Cells Cells.Native
open Enrichment.Reconstruction.Selection (strict input rebuilt stages leg Represents Realizes)
open Enrichment.Reconstruction (into out built)
open MarkedCompletion
open GlobularCylinder (weakUnits marked)
noncomputable section
variable {X : Full (theta 4)} (c : Complete X) (t : Truncated X)
open RecognitionTest (ExactCells)

abbrev triangleLabel (j : Transform (original c t) (read X)) :=
  ((source c t).val.label .unit).seq (Positive.arrow (site 4) j) =
    (V c t).nativeLabel .unit

theorem initial_map :
    ∃ j : Transform (original c t) (read X), Realization.Pointwise j ∧ triangleLabel c t j ∧
      (V c t).nativeSpan.Factors (fun _ => j) := by
  obtain ⟨_,j,w,e,h⟩ := (V c t).strict_comparison (segal c).complete
  exact ⟨j .unit,w .unit,h .unit,e⟩

abbrev Matching (f : Enriched.target (data c t) ⟶ X) :=
  FullCylinder.Extends (weakUnits (assembled c t)) (prescribed c t) f

theorem selected_map :
    ∃ f : Enriched.target (data c t) ⟶ X, Matching c t f ∧ pointwise _ f := by
  obtain ⟨j,w,h,_⟩ := initial_map c t
  exact ⟨realized c t j,exact_labels c t h,pointwise_realized c t w⟩

theorem valid :
    ((weakUnits (assembled c t)).valid (read X)).has (prescribed c t).plain := by
  obtain ⟨f,h,_⟩ := selected_map c t
  exact (FullCylinder.extension _ c _).mp ⟨f,h⟩

theorem every_map {f : Enriched.target (data c t) ⟶ X} (h : Matching c t f) :
    pointwise _ f ∧ ExactCells (assembled c t).val (Enriched.transported (data c t) f) ∧
      ∃ g : X ⟶ Enriched.target (data c t), pointwise _ g ∧ Inverse f g := by
  obtain ⟨u,l,w⟩ := selected_map c t
  have p := (FullCylinder.extension_test _ c _ (valid c t) h).mpr
    ((FullCylinder.extension_test _ c _ (valid c t) l).mp w)
  exact ⟨p,(Enriched.exact_iff c t f).mpr p,inverse (MarkedCompletion.fixed _) c.1 f p⟩

end
end WeakUnits.Geometry.Sites.Skeleton.Selection.Recursive
