module
public import Geometry.CompleteSmallFamilies
public import WeakUnits.CoproductCompletions

@[expose] public section

/-! # The canonical cocone from completed summands to the completion of a sum -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.OuterCoproducts
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Theta.Positive.Rect.Algebra.DwyerKan
open Theta.Positive.Rect.Multi.OuterStep (obj η)
noncomputable section
variable {I : Type} {n : ℕ} (R : I → Pre (product (n+1)))

abbrev terms := Explicit.terms (fun i => obj (R i))

def comparison : ∐ terms R ⟶ simplicial (obj (Assembly.fullSum R)) :=
  (Explicit.sumIso (fun i => obj (R i))).inv ≫ transform (Coproducts.comparison R)

theorem injection (i : I) :
    Sigma.ι (terms R) i ≫ comparison R =
      transform (Multi.OuterStep.map (Assembly.includeSum R i)) := by
  unfold comparison terms
  rw [← Explicit.sum_injection,Category.assoc,Iso.hom_inv_id_assoc]
  exact read_injective (Transform.ext fun _ _ _ => rfl)

theorem unique (q : ∐ terms R ⟶ simplicial (obj (Assembly.fullSum R)))
    (h : ∀ i, Sigma.ι (terms R) i ≫ q = transform (Multi.OuterStep.map (Assembly.includeSum R i))) :
    q = comparison R :=
  Sigma.hom_ext _ _ fun i => (h i).trans (injection R i).symm

theorem triangle (i : I) :
    transform (η (R i)) ≫ Sigma.ι (terms R) i ≫ comparison R =
      Explicit.inject R i ≫ transform (η (Assembly.fullSum R)) := by
  rw [injection]
  apply read_injective
  exact Multi.OuterStep.natural (Assembly.includeSum R i)

theorem equivalence (d : ∀ i, Input (R i)) : pointwise _ (comparison R) := by
  apply Families.pointwise_comp (Families.pointwise_iso (Explicit.sumIso _).symm)
  apply (pointwise_iff _).mpr
  intro x
  exact (Pasting.weakMap_iff _).mpr (Pasting.KanTest.of_equiv (Coproducts.compare d x))

end
end WeakUnits.Geometry.Sites.MarkedCompletion.OuterCoproducts
