module
public import Geometry.SelectedStageComparison

@[expose] public section

/-! # Theorem 1.1 with the original span and a contractible space of realizations of its positive labels -/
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

abbrev restrictionMap := FullCylinder.project (weakUnits (assembled c t)) X
abbrev labelPoint := vertex ((weakUnits (assembled c t)).valid (read X)).toSimp
  ⟨(prescribed c t).plain,valid c t⟩
abbrev solutions := Geometry.realize (restrictionMap c t) ⁻¹' {labelPoint c t}

structure PrescribedRealization : Prop where
  represents : (V c t).Represents (segal c).complete
  selected : ∃ A : Realized (V c t).D.nerve, Selected (V c t) A
  realization : Realizes (segal c) (top t)
  span : ∃ j : Transform (original c t) (read X), Realization.Pointwise j ∧
    (V c t).nativeSpan.Factors (fun _ => j) ∧ triangleLabel c t j ∧
    Matching c t (realized c t j) ∧ toCylinder c t ≫ realized c t j = fromBase c t j ∧
    ∃ f g, Comparison c t (fromBase c t j) f g ∧
      component (fromCylinder c t ≫ f) = component (realized c t j)
  fibre : ContractibleSpace ↥(solutions c t)
  all : ∀ f : Enriched.target (data c t) ⟶ X, Matching c t f →
    pointwise _ f ∧ ExactCells (assembled c t).val (Enriched.transported (data c t) f) ∧
      ∃ g, pointwise _ g ∧ Inverse f g
  fixed : ∀ f g : Enriched.target (data c t) ⟶ X, Matching c t f → Matching c t g →
    component f = component g ∧
      ContractibleSpace (Geometry.space (FullCylinder.paths (weakUnits (assembled c t)) f g))

theorem prescribed_realization : PrescribedRealization c t := by
  obtain ⟨a,_,d,b,_⟩ := theorem_1_1 c t
  obtain ⟨j,w,h,e⟩ := initial_map c t
  exact ⟨a,d,b,⟨j,w,e,h,exact_labels c t h,commutes c t j,compare_stages c t w⟩,
    FullCylinder.contractible _ c _ (valid c t),fun _ => every_map c t,
    fun _ _ => FullCylinder.fixed_paths _ c _⟩

end
end WeakUnits.Geometry.Sites.Skeleton.Selection.Recursive
