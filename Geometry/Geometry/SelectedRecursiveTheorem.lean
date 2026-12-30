module
public import Geometry.SelectedRecursiveRealization
public import Geometry.CompleteSmallFamilies

@[expose] public section

/-! # Theorem 1.1 on the same strict cell sets for both models of realization -/
namespace WeakUnits.Geometry.Sites.Skeleton.Selection.Recursive
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open StrictTower.Globes.Boundary (Realized)
open Rewriting.Construction (Representative)
open Cells.Native
open Enrichment.Reconstruction.Selection (strict input rebuilt stages leg Represents Realizes)
open MarkedCompletion
noncomputable section
variable {X : Full (theta 4)} (c : Complete X) (t : Truncated X)
def toCylinder : base c t ⟶ Enriched.target (data c t) :=
  transform (Enrichment.Reconstruction.into (strict (segal c) (top t))).send ≫
    (iso (GlobularCylinder.weakUnits (rebuilt (segal c) (top t)))).inv

theorem factor : toCylinder c t ≫ fromCylinder c t = toResult c t := by
  unfold toCylinder fromCylinder GlobularCylinder.Recursive.leg
  erw [Category.assoc,Iso.inv_hom_id_assoc]
  rfl

theorem comparison :
    ∃ j f g, Comparison c t j f g ∧ pointwise _ (fromCylinder c t ≫ f) ∧
      component (toCylinder c t ≫ fromCylinder c t ≫ f) = component j := by
  obtain ⟨j,f,g,h⟩ := compare c t
  refine ⟨j,f,g,h,Families.pointwise_comp (via_cylinder c t).1 h.forward,?_⟩
  rw [← Category.assoc,factor]
  exact h.triangle

theorem theorem_1_1 :
    let V := Representative.build (segal c).fibrant (top t)
    V.Represents (segal c).complete ∧ V.labels.Covers ∧
      (∃ A : Realized V.D.nerve, Selected V A) ∧ Realizes (segal c) (top t) ∧
      spaces 4 (result c t) ∧ pointwise _ (fromCylinder c t) ∧
      (∃ b : result c t ⟶ Enriched.target (data c t), Inverse (fromCylinder c t) b) ∧
      ∃ j f g, Comparison c t j f g ∧ pointwise _ (fromCylinder c t ≫ f) ∧
        component (toCylinder c t ≫ fromCylinder c t ≫ f) = component j := by
  obtain ⟨a,b,d⟩ := Enrichment.Reconstruction.Selection.theorem_1_1 (segal c) (top t)
  exact ⟨a,b,(Selection.theorem_1_1 (segal c) (top t)).2.2.1,d,
    values c t,(via_cylinder c t).1,(via_cylinder c t).2,comparison c t⟩

end
end WeakUnits.Geometry.Sites.Skeleton.Selection.Recursive
