module
public import Geometry.SuccessiveOrdinaryTest
public import WeakUnits.EnrichmentFunctors

@[expose] public section

/-! # The equivalence of ordinary truncations is natural on every enriched functor -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Enriched.Successive
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells.Native
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Realized (Chosen Assigned ByLabels entry preferred preferred_labels recursiveTargets)
open Cells.Native.Enrichment.SuccessiveActions (truncation onCategory changeFunctor)
noncomputable section
variable {n : ℕ} {P : Chosen n} {M : Assigned P} (h : ByLabels M)
    {A B : Enrichment.Category n} (F : Enrichment.Functor A B)
variable {C : Enrichment.Category n}

theorem square : Enriched.induced F ⋙ comparison h B = comparison h A ⋙ induced h F := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  exact Enrichment.SuccessiveActions.natural h F (x := x.val) (y := y.val) f

theorem identity (A : Enrichment.Category n) :
    induced h (Enrichment.Functor.id A) = 𝟭 (OrdinaryModel h A) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  change ((entry M (Globular.Arrow.id (A.hom x.val y.val))).val (theta n).pt).components f = f
  have t : entry M (Globular.Arrow.id (A.hom x.val y.val)) = Transform.id _ :=
    M.unit (A.hom x.val y.val)
  rw [t]
  exact Quotient.inductionOn f fun _ => rfl

theorem compose (G : Enrichment.Functor B C) :
    induced h (F.seq G) = induced h F ⋙ induced h G := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  let a := F.arr x.val y.val
  let b := G.arr (F.obj x.val) (F.obj y.val)
  have e := Rect.Direct.component (p := entry M (a.seq b)) (q := (entry M a).thenMap (entry M b))
    (Globular.Realized.ByLabels.compose M h a b) (theta n).pt
  change ((entry M (a.seq b)).val _).components f =
    ((entry M b).val _).components (((entry M a).val _).components f)
  exact Quotient.inductionOn f e.vertices

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Enriched.Successive
