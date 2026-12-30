module
public import Geometry.TowerUnitSquare
public import Geometry.CylinderDiagramCriterion
public import Geometry.StandardComparisonSpan

@[expose] public section

/-! # The canonical comparison map for strict enrichments realized by a cylinder pushout -/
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
variable (A : J ⥤ Enriched 3) (X : J ⥤ ThetaModels) (f : A ⋙ fibrant ⟶ X)
def comparison : A ⋙ pure ⟶ commonTarget X :=
  CategoryTheory.Functor.whiskerLeft A insertion ≫
    CategoryTheory.Functor.whiskerRight f toPure ≫ commonUnit X

def toCylinder : (A ⋙ raw) ⋙ Standard.cylinders ⟶ X :=
  eqToHom (model_eq A) ≫ f

private theorem across {M N : J ⥤ Pure} {R S : J ⥤ ThetaModels} (i : M ⟶ N)
    (u : N ⟶ S ⋙ toPure) (v : M ⟶ R ⋙ toPure) (r : R ⟶ S)
    (h : i ≫ u = v ≫ CategoryTheory.Functor.whiskerRight r toPure) (g : S ⟶ X) :
    i ≫ u ≫ CategoryTheory.Functor.whiskerRight g toPure ≫ commonUnit X =
      v ≫ CategoryTheory.Functor.whiskerRight (r ≫ g) toPure ≫ commonUnit X := by
  rw [← Category.assoc,h]
  rfl

theorem comparison_eq :
    as_map A (comparison A X f) =
      Standard.cylinderComparison (A ⋙ raw) X (toCylinder A X f) :=
  across X (R := (A ⋙ raw) ⋙ Standard.cylinders) (S := A ⋙ fibrant)
    (eqToHom (diagram_eq A)) (CategoryTheory.Functor.whiskerLeft A insertion)
    (CategoryTheory.Functor.whiskerLeft (A ⋙ raw) Standard.cylindricalUnit)
    (eqToHom (model_eq A)) (square A) f

private theorem unchanged {R S : J ⥤ ThetaModels} (e : R = S) (p : S ⟶ X) :
    (∀ x, weak (thetaModels 4) ((eqToHom e ≫ p).app x)) ↔
      ∀ x, weak (thetaModels 4) (p.app x) := by
  subst S
  rw [eqToHom_refl, Category.id_comp]

theorem comparison_iff :
    Tested A (target_injective X) (comparison A X f) (commonModel X) ↔
      ∀ x, weak (thetaModels 4) (f.app x) := by
  unfold Tested
  rw [comparison_eq, Standard.cylinderCriterion]
  exact unchanged X (model_eq A) f

end
end WeakUnits.Geometry.Sites.Diagrams.Free.Enriched
