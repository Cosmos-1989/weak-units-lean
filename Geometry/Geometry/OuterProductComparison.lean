module
public import Geometry.CompleteSmallFamilies
public import WeakUnits.ProductCompletions

@[expose] public section

/-! # Outer completion and the categorical product cone of simplicial presheaves -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.OuterProducts
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Theta.Positive.Rect.Algebra.DwyerKan
open Theta.Positive.Rect.Multi.OuterStep (obj η)
noncomputable section
variable {I : Type} {n : ℕ} (R : I → Pre (product (n+1)))

abbrev terms := Explicit.terms (fun i => obj (R i))

def comparison : simplicial (obj (Assembly.fullProd R)) ⟶ ∏ᶜ terms R :=
  transform (Products.comparison R) ≫ (Explicit.prodIso (fun i => obj (R i))).hom

theorem projection (i : I) :
    comparison R ≫ Pi.π (terms R) i = transform (Multi.OuterStep.map (Assembly.project R i)) := by
  unfold comparison terms
  rw [Category.assoc,Explicit.prod_projection]
  exact read_injective (Transform.ext fun _ _ _ => rfl)

theorem unique (q : simplicial (obj (Assembly.fullProd R)) ⟶ ∏ᶜ terms R)
    (h : ∀ i, q ≫ Pi.π (terms R) i = transform (Multi.OuterStep.map (Assembly.project R i))) :
    q = comparison R :=
  Pi.hom_ext _ _ fun i => (h i).trans (projection R i).symm

theorem triangle (i : I) :
    transform (η (Assembly.fullProd R)) ≫ comparison R ≫ Pi.π (terms R) i =
      Explicit.project R i ≫ transform (η (R i)) := by
  rw [projection]
  apply read_injective
  exact Multi.OuterStep.natural (Assembly.project R i)

theorem equivalence (d : ∀ i, Input (R i)) : pointwise _ (comparison R) := by
  apply Families.pointwise_comp _ (Families.pointwise_iso _)
  apply (pointwise_iff _).mpr
  intro x
  exact (Pasting.weakMap_iff _).mpr (Pasting.KanTest.of_equiv (Products.compare d x))

end
end WeakUnits.Geometry.Sites.MarkedCompletion.OuterProducts
