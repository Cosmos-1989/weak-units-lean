module
public import Geometry.EnrichedCylinderLabels

@[expose] public section

/-! # The path and strict span conclusions for the original completed diagrams -/
namespace WeakUnits.Geometry.Sites.Diagrams.Free.Enriched
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Categories (Base weak)
open Ordinary (RelFun Relative)
open RecursiveEnrichment (Enriched)
open Enrichment.Reconstruction (reverse built onFunctor)
noncomputable section
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure}
open scoped WeakUnits.Geometry.RecursiveEnrichment
open MarkedCompletion.GlobularCylinder (weakUnits marked)
open MarkedCompletion (label)
open Theta.Positive.PureSite
variable (A : Fin 2 → J ⥤ Enriched 3) (X : J ⥤ ThetaModels)
    (f : ∀ j, A j ⋙ fibrant ⟶ X)

theorem theorem_on_cospans (e : ∀ j x, weak (thetaModels 4) ((f j).app x)) :
    Paths A (fun j => comparison (A j) X (f j)) ∧ Span A :=
  common A X _ (fun j => (comparison_iff (A j) X (f j)).mpr (e j))

theorem proposition_12_3 (e : ∀ j x, weak (thetaModels 4) ((f j).app x)) :
    ∃ M : J ⥤ Enriched 3, ∀ j, ∃ p : M ⟶ A j,
      (∀ x, weak (Enrichment.relative 3) (p.app x) ∧
        pointwise _ ((on_leg p).app x)) ∧
      ∀ {x y : J} (u : x ⟶ y),
        weak (Enrichment.relative 3) (M.map u) ↔ weak (Enrichment.relative 3) ((A j).map u) :=
  (theorem_on_cospans A X f e).2

end
end WeakUnits.Geometry.Sites.Diagrams.Free.Enriched
